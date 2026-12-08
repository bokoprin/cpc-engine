#include "ecu.h"

static int guard_temp_high(int code) {
    return g_shared_temp > 100 && code >= 0;
}

static void action_start(int code) {
    (void)code;
}

static void action_emergency_stop(int code) {
    char msg[8] = "STOP";
    dispatch_cmd(1, msg, 4);
    (void)code;
}

static void action_recover(int code) {
    (void)code;
}

static const StmEntry g_ecu_stm[] = {
    { ST_IDLE,          EV_START,    0,               action_start,          ST_ACTIVE },
    { ST_ACTIVE,        EV_OVERHEAT, guard_temp_high, action_emergency_stop, ST_FAULT  },
    { ST_FAULT,         EV_RESET,    0,               action_start,          ST_IDLE   },
    { ST_DEAD_RECOVERY, EV_RESET,    0,               action_recover,        ST_IDLE   },
};

void ctrl_task_loop(void) {
    RtosMsg msg;
    if (recv_msg(&msg) == 0) {
        switch (msg.id) {
            case MSG_ID_ALERT:
                post_event(EV_OVERHEAT);
                break;
            case MSG_ID_TELEMETRY:
                if (g_shared_temp > 80) {
                    dispatch_cmd(0, msg.payload, msg.len);
                }
                break;
            default:
                break;
        }
    }
}
