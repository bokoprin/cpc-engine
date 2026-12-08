use crate::lib_models::{LibraryModelDb, LibraryModelsToml};
use anyhow::Result;
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::Path;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StmTableRule {
    pub table_name_contains: String,
    pub cur_state_field: Option<String>,
    pub event_field: Option<String>,
    pub guard_field: Option<String>,
    pub action_field: Option<String>,
    pub next_state_field: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MsgApiRule {
    pub func_name: String,
    /// Argument index (0..=2) carrying the message ID or channel/queue handle.
    pub channel_arg: usize,
    /// Optional second argument index carrying the message ID (if channel_arg is the queue/task).
    pub msg_id_arg: Option<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RegisterCbRule {
    pub func_name: String,
    pub key_arg: usize,
    pub cb_arg: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AnalysisConfig {
    pub stm_tables: Vec<StmTableRule>,
    pub send_apis: Vec<MsgApiRule>,
    pub recv_apis: Vec<MsgApiRule>,
    pub register_cb_apis: Vec<RegisterCbRule>,
    pub lock_apis: Vec<String>,
    pub taint_sources: Vec<String>,
    pub taint_sinks: Vec<(String, String)>,
    #[serde(default)]
    pub library_models: LibraryModelsToml,
}

impl Default for AnalysisConfig {
    fn default() -> Self {
        Self {
            stm_tables: vec![
                StmTableRule {
                    table_name_contains: "stm".into(),
                    cur_state_field: Some("cur_state".into()),
                    event_field: Some("event".into()),
                    guard_field: Some("guard".into()),
                    action_field: Some("action".into()),
                    next_state_field: Some("next_state".into()),
                },
                StmTableRule {
                    table_name_contains: "state_table".into(),
                    cur_state_field: Some("state".into()),
                    event_field: Some("event".into()),
                    guard_field: Some("guard".into()),
                    action_field: Some("handler".into()),
                    next_state_field: Some("next".into()),
                },
                StmTableRule {
                    table_name_contains: "transition".into(),
                    cur_state_field: Some("from".into()),
                    event_field: Some("event".into()),
                    guard_field: Some("guard".into()),
                    action_field: Some("action".into()),
                    next_state_field: Some("to".into()),
                },
            ],
            send_apis: vec![
                MsgApiRule { func_name: "send_msg".into(), channel_arg: 0, msg_id_arg: Some(1) },
                MsgApiRule { func_name: "msg_send".into(), channel_arg: 0, msg_id_arg: Some(1) },
                MsgApiRule { func_name: "post_event".into(), channel_arg: 0, msg_id_arg: None },
                MsgApiRule { func_name: "ipc_send".into(), channel_arg: 0, msg_id_arg: Some(1) },
                MsgApiRule { func_name: "xQueueSend".into(), channel_arg: 0, msg_id_arg: Some(1) },
                MsgApiRule { func_name: "msgsnd".into(), channel_arg: 0, msg_id_arg: Some(1) },
                MsgApiRule { func_name: "uv_async_send".into(), channel_arg: 0, msg_id_arg: None },
                MsgApiRule { func_name: "uv_queue_work".into(), channel_arg: 1, msg_id_arg: None },
                MsgApiRule { func_name: "uv_write".into(), channel_arg: 1, msg_id_arg: None },
            ],
            recv_apis: vec![
                MsgApiRule { func_name: "recv_msg".into(), channel_arg: 0, msg_id_arg: None },
                MsgApiRule { func_name: "msg_recv".into(), channel_arg: 0, msg_id_arg: None },
                MsgApiRule { func_name: "ipc_recv".into(), channel_arg: 0, msg_id_arg: None },
                MsgApiRule { func_name: "xQueueReceive".into(), channel_arg: 0, msg_id_arg: None },
                MsgApiRule { func_name: "msgrcv".into(), channel_arg: 0, msg_id_arg: None },
                MsgApiRule { func_name: "uv_read_start".into(), channel_arg: 0, msg_id_arg: None },
            ],
            register_cb_apis: vec![
                RegisterCbRule { func_name: "register_handler".into(), key_arg: 0, cb_arg: 1 },
                RegisterCbRule { func_name: "register_callback".into(), key_arg: 0, cb_arg: 1 },
                RegisterCbRule { func_name: "set_callback".into(), key_arg: 0, cb_arg: 1 },
                RegisterCbRule { func_name: "uv_async_init".into(), key_arg: 1, cb_arg: 2 },
                RegisterCbRule { func_name: "uv_timer_start".into(), key_arg: 0, cb_arg: 1 },
                RegisterCbRule { func_name: "uv_read_start".into(), key_arg: 0, cb_arg: 2 },
                RegisterCbRule { func_name: "uv_queue_work".into(), key_arg: 1, cb_arg: 2 },
                RegisterCbRule { func_name: "uv_listen".into(), key_arg: 0, cb_arg: 2 },
                RegisterCbRule { func_name: "pthread_create".into(), key_arg: 0, cb_arg: 2 },
            ],
            lock_apis: vec![
                "pthread_mutex_lock".into(),
                "uv_mutex_lock".into(),
                "xSemaphoreTake".into(),
                "spin_lock".into(),
                "mtx_lock".into(),
                "uv_rwlock_wrlock".into(),
            ],
            taint_sources: vec![
                "recv".into(),
                "recvfrom".into(),
                "recv_msg".into(),
                "read".into(),
                "fread".into(),
                "fgets".into(),
                "getenv".into(),
                "xQueueReceive".into(),
                "msgrcv".into(),
                "uv_read_start".into(),
            ],
            taint_sinks: vec![
                ("memcpy".into(), "CPP-MEM-001".into()),
                ("memmove".into(), "CPP-MEM-002".into()),
                ("memset".into(), "CPP-MEM-003".into()),
                ("strcpy".into(), "CPP-STR-001".into()),
                ("strcat".into(), "CPP-STR-002".into()),
                ("sprintf".into(), "CPP-FMT-001".into()),
                ("vsprintf".into(), "CPP-FMT-002".into()),
                ("snprintf".into(), "CPP-FMT-003".into()),
                ("malloc".into(), "CPP-ALLOC-001".into()),
                ("calloc".into(), "CPP-ALLOC-002".into()),
                ("realloc".into(), "CPP-ALLOC-003".into()),
                ("free".into(), "CPP-ALLOC-004".into()),
                ("system".into(), "CPP-CMD-001".into()),
                ("popen".into(), "CPP-CMD-002".into()),
            ],
            library_models: LibraryModelsToml::default(),
        }
    }
}

impl AnalysisConfig {
    pub fn load_or_default(path: Option<&Path>) -> Result<Self> {
        if let Some(p) = path {
            if p.exists() {
                let text = fs::read_to_string(p)?;
                return Ok(toml::from_str(&text)?);
            }
        }
        Ok(Self::default())
    }

    pub fn build_library_db(&self) -> LibraryModelDb {
        let mut db = LibraryModelDb::builtin();
        db.merge_toml(self.library_models.clone());
        db
    }
}
