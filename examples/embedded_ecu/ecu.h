#ifndef ECU_H
#define ECU_H
#include <stddef.h>
#include <stdint.h>

typedef enum {
    ST_IDLE = 0,
    ST_ACTIVE = 1,
    ST_FAULT = 2,
    ST_DEAD_RECOVERY = 3, /* Deliberate unreachable dead state */
    ST_MAX = 4
} EcuState;

typedef enum {
    EV_START = 0,
    EV_OVERHEAT = 1,
    EV_RESET = 2,
    EV_MAX = 3
} EcuEvent;

typedef enum {
    MSG_ID_TELEMETRY = 100,
    MSG_ID_ALERT = 101
} MsgId;

typedef struct {
    int id;
    char payload[64];
    size_t len;
} RtosMsg;

typedef void (*CmdHandler)(const char* buf, size_t len);
typedef int (*GuardFn)(int code);
typedef void (*ActionFn)(int code);

typedef struct {
    int (*read)(char* dst, size_t len);
    int (*write)(const char* src, size_t len);
} DeviceOps;

typedef struct {
    EcuState cur_state;
    EcuEvent event;
    GuardFn guard;
    ActionFn action;
    EcuState next_state;
} StmEntry;

int send_msg(int dst_task, int msg_id, const void* data);
int recv_msg(RtosMsg* out);
void post_event(int ev);

extern int g_shared_temp;
extern const DeviceOps g_uart_ops;
void dispatch_cmd(int idx, const char* buf, size_t len);

#endif
