#ifndef F_CPU
#define F_CPU 16000000UL
#endif

#if F_CPU != 16000000UL
#error Este programa requiere un reloj real de 16 MHz
#endif

#include <avr/io.h>
#include <avr/interrupt.h>
#include <avr/wdt.h>
#include <util/atomic.h>
#include <util/delay.h>
#include <stdint.h>
#include <string.h>

#define LINK_TIMEOUT_MS 1000U
#define FRAME_GAP_MS      50U

#define DBG_SIZE 256U
#define DBG_MASK (DBG_SIZE - 1U)

/* D9/PB1 queda exclusivo para OC1A. IN2 izquierdo pasa a D4/PD4. */
#define DIR_MASK (_BV(PB0)|_BV(PB2)|_BV(PB3))
#define DIR_D_MASK _BV(PD4)
#define SERVO_REPOSO_TICKS 5000U
#define SERVO_ACCIONADO_TICKS 1000U
#ifndef LOCAL_BUTTON_ENABLE
#define LOCAL_BUTTON_ENABLE 1 /* Compilar con -DLOCAL_BUTTON_ENABLE=0 en concurso. */
#endif
#define PWM_MASK (_BV(PD6)|_BV(PD5))

// Ultrasonico HC-SR04: TRIG en D7/PD7, ECHO en D3/PD3 (INT1).
#define US_PERIOD_MS   60U
#define US_NONE       999U // Sin eco o fuera de rango: se toma como camino libre.
#define US_SLOW_CM     25U // Por debajo de esto empieza a frenar el avance.
#define US_STOP_CM      5U // Por debajo no avanza (si la pinza esta en reposo).
#define US_MIN_PCT     40U // Velocidad maxima permitida justo antes de US_STOP_CM.
#ifndef DIST_TX_ENABLE
#define DIST_TX_ENABLE  1  // Envia <D:nnn> por TX (HC-05 y USB) cada DIST_TX_MS.
#endif
#define DIST_TX_MS    250U

/* Cambiar a 1 si el cableado de ese motor invierte su sentido. */
#define INVERT_LEFT  0
#define INVERT_RIGHT 0

/* Deshabilitar pronto un WDT activo tras un reset. */
#ifndef FIRMWARE_TEST
void early_wdt_off(void)
    __attribute__((naked, section(".init3"), used));

void early_wdt_off(void)
{
    MCUSR = 0;
    wdt_disable();
}
#endif

static volatile uint8_t servo_remote; /* 0 reposo; 1 accionado. */
static uint16_t tick_us; /* Residuo de Timer2: siempre menor que 1000 us. */
static volatile uint16_t ticks, link_age, generation;
static volatile uint8_t stop_latched, link_live;
static volatile int8_t command_v, command_d;
static volatile uint8_t output_left, output_right;

/* Contadores internos: no se imprimen en el terminal. */
static volatile uint16_t rx_bytes, valid_frames, bad_frames;
static volatile uint16_t rx_errors, frame_overflows, partial_timeouts;
static volatile uint16_t link_timeouts;

/* Payload de movimiento: 13 caracteres sin < y >. */
static char frame[13];
static volatile uint8_t collecting, frame_len, frame_gap;

/* Productor: RX. Consumidor: Timer2. */
static volatile uint8_t dbg_buffer[DBG_SIZE];
static volatile uint8_t dbg_head, dbg_tail;
static uint16_t dbg_shift;
static uint8_t dbg_bits;
static volatile uint16_t debug_dropped;

// Ultrasonico: us_state 0 inactivo, 1 disparado, 2 eco en alto.
static volatile uint8_t us_state, us_new;
static volatile uint16_t us_rise, us_rise_ms, us_raw;
static uint16_t us_dist = US_NONE;
static uint8_t fwd_limit = 100U, grip_closed;

/* Llamar desde una ISR o con interrupciones deshabilitadas. */
static void motors_off(void)
{
    TCCR0A = _BV(WGM00);
    PORTD &= (uint8_t)~PWM_MASK;

    OCR0A = 0;
    OCR0B = 0;

    PORTB &= (uint8_t)~DIR_MASK;
    PORTD &= (uint8_t)~DIR_D_MASK;
    output_left = output_right = 0;
}

static void clear_drive(void)
{
    motors_off();

    command_v = command_d = 0;
    link_live = 0;
    link_age = 0;

    ++generation;
}

static uint8_t signed_percent(const char *s, int8_t *value)
{
    uint16_t n;

    if ((s[0] != '+') && (s[0] != '-'))
        return 0;

    for (uint8_t i = 1; i <= 3; ++i) {
        if ((s[i] < '0') || (s[i] > '9'))
            return 0;
    }

    n = (uint16_t)(s[1] - '0') * 100U
      + (uint16_t)(s[2] - '0') * 10U
      + (uint16_t)(s[3] - '0');

    if (n > 100U)
        return 0;

    *value = (s[0] == '-') ? -(int8_t)n : (int8_t)n;

    return 1;
}

static void process_frame(void)
{
    int8_t v, d;

    if ((frame_len == 4U) && !memcmp(frame, "STOP", 4)) {
        stop_latched = 1;
        clear_drive();
        ++valid_frames;
        return;
    }

    if ((frame_len == 5U) && !memcmp(frame, "RESET", 5)) {
        clear_drive();
        stop_latched = 0;
        ++valid_frames;
        return;
    }

    /* La pinza no modifica link_age, link_live, generation ni STOP. */
    if ((frame_len == 3U) && frame[0] == 'G' && frame[1] == ':'
        && (frame[2] == '0' || frame[2] == '1')) {
        servo_remote = (uint8_t)(frame[2] - '0');
        ++valid_frames;
        return;
    }

    if ((frame_len == 13U)
        && frame[0] == 'V'
        && frame[1] == ':'
        && frame[6] == ','
        && frame[7] == 'D'
        && frame[8] == ':'
        && signed_percent(&frame[2], &v)
        && signed_percent(&frame[9], &d)) {

        ++valid_frames;

        if (!stop_latched) {
            command_v = v;
            command_d = d;
            link_age = 0;
            link_live = 1;
            ++generation;
        }

        return;
    }

    ++bad_frames;
}

/*
 * ASCII imprimible: se muestra directamente.
 * Otros bytes: se muestran como \xHH.
 *
 * Para copiar los bytes sin ninguna conversion,
 * cambiar DEBUG_VISIBLE_BINARY a 0.
 *
 * No espera espacio ni transmite dentro de RX.
 */
#define DEBUG_VISIBLE_BINARY 1

static void capture_byte(uint8_t c)
{
    uint8_t escaped =
        DEBUG_VISIBLE_BINARY && (c < 32U || c > 126U);

    uint8_t count = escaped ? 4U : 1U;
    uint8_t h = dbg_head;
    uint8_t available = (dbg_tail - h - 1U) & DBG_MASK;

    if (available < count) {
        ++debug_dropped;
        return;
    }

    if (escaped) {
        static const char hex[] = "0123456789ABCDEF";

        dbg_buffer[h++] = 92U;  /* Barra inversa. */
        dbg_buffer[h++] = 'x';
        dbg_buffer[h++] = hex[c >> 4];
        dbg_buffer[h++] = hex[c & 15U];
    }
    else {
        dbg_buffer[h++] = c;
    }

    dbg_head = h;
}

static void receive_byte(uint8_t status, uint8_t c)
{
    /*
     * Capturar ANTES de validar, interpretar o descartar.
     * Esto incluye basura y bytes marcados con error UART.
     */
    capture_byte(c);

    ++rx_bytes;

    if (status & (_BV(FE0)|_BV(DOR0)|_BV(UPE0))) {
        ++rx_errors;
        collecting = frame_len = 0;
        return;
    }

    if (c == '<') {
        collecting = 1;
        frame_len = frame_gap = 0;
        return;
    }

    if (!collecting)
        return;

    frame_gap = 0;

    if (c == '>') {
        process_frame();
        collecting = frame_len = 0;
    }
    else if (frame_len < sizeof(frame)) {
        frame[frame_len++] = (char)c;
    }
    else {
        ++frame_overflows;
        collecting = frame_len = 0;
    }
}

ISR(USART_RX_vect)
{
    /* Leer estado antes de vaciar UDR0. */
    uint8_t status = UCSR0A;
    uint8_t c = UDR0;

    receive_byte(status, c);
}

static void tick_1ms(void)
{
    ++ticks;

    if (collecting && (++frame_gap >= FRAME_GAP_MS)) {
        collecting = frame_len = 0;
        ++partial_timeouts;
    }

    if (link_live && (++link_age >= LINK_TIMEOUT_MS)) {
        clear_drive();
        ++link_timeouts;
    }
}

/*
 * Salida de diagnostico PC2/A2.
 * Un bit cada 104 us: 9615.38 bit/s nominales.
 * Sin esperas activas por bit ni por caracter.
 */
static void diagnostic_tx_tick(void)
{
    if (!dbg_bits) {
        if (dbg_tail == dbg_head)
            return;

        uint8_t c = dbg_buffer[dbg_tail];
        dbg_tail = (dbg_tail + 1U) & DBG_MASK;

        dbg_shift = ((uint16_t)c << 1) | (1U << 9);
        dbg_bits = 10;
    }

    if (dbg_shift & 1U)
        PORTC |= _BV(PC2);
    else
        PORTC &= (uint8_t)~_BV(PC2);

    dbg_shift >>= 1;
    --dbg_bits;
}

/* Primero emitir el bit; luego contabilizar tiempo, incluso con cola vacia.
 * 16 MHz / 8 / (207+1) = 104 us. No se pierden los 40/64/... us
 * sobrantes: el tick de 1 ms tiene cuantizacion menor que 104 us. */
ISR(TIMER2_COMPA_vect)
{
    diagnostic_tx_tick();
    tick_us += 104U;
    if (tick_us >= 1000U) {
        tick_us -= 1000U;
        tick_1ms();
    }
}

// Mide el ancho del eco con TCNT1 (0.5 us por cuenta, TOP 39999).
ISR(INT1_vect)
{
    uint16_t t = TCNT1;

    if (PIND & _BV(PD3)) {
        if (us_state == 1U) {
            us_rise = t;
            us_rise_ms = ticks;
            us_state = 2U;
        }
    }
    else if (us_state == 2U) {
        uint16_t w = t - us_rise;
        if (t < us_rise)
            w += 40000U;

        // 1 cm ida y vuelta = 58 us = 116 cuentas. Mas de 19 ms: fuera de rango.
        us_raw = ((uint16_t)(ticks - us_rise_ms) >= 19U) ? US_NONE : (w + 58U) / 116U;
        us_new = 1;
        us_state = 0;
    }
}

/* D positivo: derecha. V=0 siempre detiene. */
static void mix(int8_t v, int8_t d,
                uint8_t *left, uint8_t *right)
{
    uint8_t speed = (v < 0) ? -v : v;
    uint8_t turn = (d < 0) ? -d : d;

    if (!speed) {
        *left = *right = 0;
        return;
    }

    uint8_t inner =
        ((uint16_t)speed * (100U - turn) + 50U) / 100U;

    uint8_t outer =
        speed
        + ((uint16_t)(100U - speed) * turn + 50U) / 100U;

    *left  = (d < 0) ? inner : outer;
    *right = (d < 0) ? outer : inner;
}

static uint8_t duty(uint8_t percent)
{
    return ((uint16_t)percent * 255U + 50U) / 100U;
}

static void motors_apply(int8_t v, uint8_t l, uint8_t r,
                         uint8_t pwm_l, uint8_t pwm_r)
{
    if (!v) {
        motors_off();
        return;
    }

    uint8_t reverse = (v < 0);

    uint8_t dir =
        (reverse ^ INVERT_LEFT) ? 0 : _BV(PB0);
    uint8_t dir_d = (reverse ^ INVERT_LEFT) ? DIR_D_MASK : 0;

    dir |=
        (reverse ^ INVERT_RIGHT) ? _BV(PB3) : _BV(PB2);

    if ((PORTB & DIR_MASK) != dir || (PORTD & DIR_D_MASK) != dir_d) {
        TCCR0A = _BV(WGM00);
        PORTD &= (uint8_t)~PWM_MASK;
        PORTB = (PORTB & (uint8_t)~DIR_MASK) | dir;
        PORTD = (PORTD & (uint8_t)~DIR_D_MASK) | dir_d;
    }

    OCR0A = pwm_l;
    OCR0B = pwm_r;

    TCCR0A = _BV(WGM00)|_BV(COM0A1)|_BV(COM0B1);

    output_left = l;
    output_right = r;
}

static void control_task(void)
{
    static uint16_t applied_generation;

    uint16_t tag;
    int8_t v, d;
    uint8_t l, r;

    ATOMIC_BLOCK(ATOMIC_RESTORESTATE) {
        tag = generation;
        v = command_v;
        d = command_d;
    }

    if (tag == applied_generation)
        return;

    mix(v, d, &l, &r);

    // Freno por distancia: solo limita el avance; retroceder siempre se permite.
    if ((v > 0) && (fwd_limit < 100U)) {
        l = (uint8_t)(((uint16_t)l * fwd_limit + 50U) / 100U);
        r = (uint8_t)(((uint16_t)r * fwd_limit + 50U) / 100U);
    }

    uint8_t pl = duty(l);
    uint8_t pr = duty(r);

    ATOMIC_BLOCK(ATOMIC_RESTORESTATE) {
        if (tag == generation) {
            if (!stop_latched && link_live)
                motors_apply(v, l, r, pl, pr);
            else
                motors_off();

            applied_generation = tag;
        }
    }
}

/* Mismo modo y extremos comprobados en ServoAutito.c.
 * Se evita el transitorio original OCR1A=2000: arranque en reposo=5000. */
static void Servo_Init(void)
{
    PORTB &= (uint8_t)~_BV(PB1);
    DDRB |= _BV(PB1)|_BV(PB5); /* D9 servo; D13 indicador accionado. */
    PORTB &= (uint8_t)~_BV(PB5);
    TCCR1A = 0;
    TCCR1B = 0;
    TIMSK1 = 0;
    TCNT1 = 0;
    ICR1 = 39999U;
    OCR1A = SERVO_REPOSO_TICKS;
    TIFR1 = _BV(ICF1)|_BV(OCF1A)|_BV(OCF1B)|_BV(TOV1);
    TCCR1A = _BV(COM1A1)|_BV(WGM11);
    TCCR1B = _BV(WGM13)|_BV(WGM12)|_BV(CS11);
#if LOCAL_BUTTON_ENABLE
    DDRD &= (uint8_t)~_BV(PD2);
    PORTD |= _BV(PD2); /* Pulsador D2 a GND, activo bajo. */
#endif
}

/* Sin delay: prioridad local mientras esta pulsado, retorno a la ultima
 * consigna remota al liberar. STOP/RESET/timeout solo afectan traccion. */
static void servo_task(void)
{
    ATOMIC_BLOCK(ATOMIC_RESTORESTATE) {
        uint8_t accionado = servo_remote;
#if LOCAL_BUTTON_ENABLE
        if (!(PIND & _BV(PD2))) accionado = 1;
#endif
        grip_closed = accionado;
        uint16_t target = accionado ? SERVO_ACCIONADO_TICKS : SERVO_REPOSO_TICKS;
        if (OCR1A != target) OCR1A = target;
        if (accionado) PORTB |= _BV(PB5);
        else PORTB &= (uint8_t)~_BV(PB5);
    }
}

static uint16_t median3(uint16_t a, uint16_t b, uint16_t c)
{
    if (a > b) { uint16_t x = a; a = b; b = x; }
    if (b > c) b = c;
    return (a > b) ? a : b;
}

static void us_push(uint16_t cm)
{
    static uint16_t hist[3] = { US_NONE, US_NONE, US_NONE };
    static uint8_t i;

    hist[i] = cm;
    i = (i == 2U) ? 0U : i + 1U;
    us_dist = median3(hist[0], hist[1], hist[2]);
}

// Dispara cada US_PERIOD_MS, filtra con mediana de 3 y recalcula fwd_limit.
static void us_task(void)
{
    static uint16_t last_trig;
    uint16_t now, raw = US_NONE;
    uint8_t fresh, timed_out = 0;

    ATOMIC_BLOCK(ATOMIC_RESTORESTATE) {
        now = ticks;
        fresh = us_new;
        us_new = 0;
        raw = us_raw;
    }

    if (fresh)
        us_push(raw);

    if ((uint16_t)(now - last_trig) >= US_PERIOD_MS) {
        last_trig = now;

        ATOMIC_BLOCK(ATOMIC_RESTORESTATE) {
            if (us_state != 0U) {
                us_state = 0;
                timed_out = 1;
            }
        }

        // ECHO trabado en alto o sensor desconectado (pull-up): no disparar.
        if (timed_out || (PIND & _BV(PD3)))
            us_push(US_NONE);

        if (!(PIND & _BV(PD3))) {
            ATOMIC_BLOCK(ATOMIC_RESTORESTATE) { us_state = 1; }
            PORTD |= _BV(PD7);
            _delay_us(12);
            PORTD &= (uint8_t)~_BV(PD7);
        }
    }

    uint8_t lim;

    if (us_dist >= US_SLOW_CM)
        lim = 100U;
    else if (us_dist < US_STOP_CM)
        lim = grip_closed ? US_MIN_PCT : 0U;
    else
        lim = US_MIN_PCT + (uint8_t)(((uint16_t)(100U - US_MIN_PCT) * (us_dist - US_STOP_CM))
                                     / (US_SLOW_CM - US_STOP_CM));

    if (lim != fwd_limit) {
        fwd_limit = lim;
        ATOMIC_BLOCK(ATOMIC_RESTORESTATE) { ++generation; }
    }
}

#if DIST_TX_ENABLE
// Sin esperas: saca a lo sumo un byte por vuelta del lazo principal.
static void dist_tx_task(void)
{
    static char msg[8];
    static uint8_t pos = sizeof(msg);
    static uint16_t last;
    uint16_t now, d = us_dist;

    if (pos < sizeof(msg)) {
        if (UCSR0A & _BV(UDRE0))
            UDR0 = (uint8_t)msg[pos++];
        return;
    }

    ATOMIC_BLOCK(ATOMIC_RESTORESTATE) { now = ticks; }

    if ((uint16_t)(now - last) < DIST_TX_MS)
        return;

    last = now;
    msg[0] = '<'; msg[1] = 'D'; msg[2] = ':';
    msg[3] = (char)('0' + d / 100U);
    msg[4] = (char)('0' + (d / 10U) % 10U);
    msg[5] = (char)('0' + d % 10U);
    msg[6] = '>'; msg[7] = '\n';
    pos = 0;
}
#endif

static void UART_Init(void)
{
    /* UART hardware: PD0 RX, PD1 TX, 9600 8N1. */
    UCSR0B = 0;
    UCSR0A = 0;

    UBRR0H = 0;
    UBRR0L = 103;

    UCSR0C = _BV(UCSZ01)|_BV(UCSZ00);

    while (UCSR0A & _BV(RXC0)) {
        (void)UDR0;
    }

    UCSR0B = _BV(RXEN0)|_BV(TXEN0)|_BV(RXCIE0);

}

/* HC-05/HC-06 ya configurado en modo datos 9600 8N1.
 * No enviar AT al arrancar: la misma UART sirve para USB diagnostico. */
static void Bluetooth_Init(void)
{
    UART_Init();
}

static void hardware_init(void)
{
    cli();

    PORTD &= (uint8_t)~PWM_MASK;
    DDRD |= PWM_MASK|DIR_D_MASK;

    PORTB &= (uint8_t)~DIR_MASK;
    PORTD &= (uint8_t)~DIR_D_MASK;
    DDRB |= DIR_MASK;

    /* Diagnostico TX por A2: reposo alto. */
    PORTC |= _BV(PC2);
    DDRC |= _BV(PC2);

    DDRD &= (uint8_t)~_BV(PD0);
    PORTD |= _BV(PD0);

    /* Timer0: PWM phase correct, /64, 490.196 Hz. */
    TCCR0A = _BV(WGM00);
    TCCR0B = _BV(CS01)|_BV(CS00);
    TCNT0 = 0;
    TIMSK0 = 0;

    motors_off();

    Servo_Init();

    /* Timer2: reloj de bits del diagnostico. */
    TCCR2A = _BV(WGM21);
    TCCR2B = _BV(CS21);
    TCNT2 = 0;
    OCR2A = 207;
    TIFR2 = _BV(OCF2A);
    TIMSK2 = _BV(OCIE2A);

    Bluetooth_Init();

    // Ultrasonico: TRIG en bajo; ECHO con pull-up y INT1 en ambos flancos.
    PORTD &= (uint8_t)~_BV(PD7);
    DDRD |= _BV(PD7);
    DDRD &= (uint8_t)~_BV(PD3);
    PORTD |= _BV(PD3);
    EICRA = (EICRA & (uint8_t)~(_BV(ISC11)|_BV(ISC10))) | _BV(ISC10);
    EIFR = _BV(INTF1);
    EIMSK |= _BV(INT1);

    /* Este programa no escribe datos en TX/PD1. */
    stop_latched = 0;
    link_live = 0;

    wdt_enable(WDTO_1S);

    sei();
}

int main(void)
{
    hardware_init();

    for (;;) {
        wdt_reset();
        control_task();

        servo_task();
        us_task();
#if DIST_TX_ENABLE
        dist_tx_task();
#endif
        /* No imprime variables ni mensajes periodicos. */
    }
}