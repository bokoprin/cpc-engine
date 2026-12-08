#include "ecu.h"
#include <stdlib.h>
#include <string.h>

__no_init int g_shared_temp;

typedef int mutex_t;
static mutex_t g_lock_a;
static mutex_t g_lock_b;
void pthread_mutex_lock(mutex_t* m);
void pthread_mutex_unlock(mutex_t* m);

__ramfunc static int uart_read(char* dst, size_t len) {
    if (len > 0) dst[0] = 'A';
    return (int)len;
}

static int uart_write(const char* src, size_t len) {
    char tx_buf[8];
    /* Deliberate constant-size OOB write (32 > 8) for CWE-120 verification */
    memcpy(tx_buf, src, 32);
    return (int)len;
}

const DeviceOps g_uart_ops = {
    .read = uart_read,
    .write = uart_write
};

static void cmd_ping(const char* buf, size_t len) {
    /* Path-sensitive NULL check: guarded deref should be suppressed */
    int* p = (int*)malloc(sizeof(int));
    if (p != NULL) {
        *p = (int)len;
    }
    free(p);
    /* Deliberate Use-After-Free for CWE-416 verification */
    int bad = *p;
    (void)bad;
    (void)buf;
}

static void cmd_flash(const char* buf, size_t len) {
    /* Lock order A -> B */
    pthread_mutex_lock(&g_lock_a);
    pthread_mutex_lock(&g_lock_b);
    g_uart_ops.write(buf, len);
    pthread_mutex_unlock(&g_lock_b);
    pthread_mutex_unlock(&g_lock_a);
}

static void diag_lock_reverse(int div_arg) {
    /* Lock order B -> A (AB-BA deadlock with cmd_flash!) */
    pthread_mutex_lock(&g_lock_b);
    pthread_mutex_lock(&g_lock_a);
    int r = 100 / div_arg; /* Unguarded div-by-zero */
    (void)r;
    pthread_mutex_unlock(&g_lock_a);
    pthread_mutex_unlock(&g_lock_b);
}

static const CmdHandler g_cmd_table[2] = {
    cmd_ping,
    cmd_flash
};

void dispatch_cmd(int idx, const char* buf, size_t len) {
    if (idx >= 0 && idx < 2) {
        (*g_cmd_table[idx])(buf, len);
    }
    diag_lock_reverse(idx);
}

__interrupt void sensor_isr_task(void) {
    RtosMsg pkt;
    pkt.id = MSG_ID_ALERT;
    pkt.len = 16;
    g_shared_temp = 120;
    send_msg(1, MSG_ID_ALERT, &pkt);
}
