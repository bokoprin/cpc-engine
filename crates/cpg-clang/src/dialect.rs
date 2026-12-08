//! Embedded compiler dialect shims (IAR, Keil, Renesas CC-RX/CC-RL, Green Hills)
//! and build interceptor (`compile_commands.json` generator).

use anyhow::{ensure, Context, Result};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum CompilerDialect {
    Auto,
    Gnu,
    Iar,
    Keil,
    Renesas,
    Ghs,
}

impl CompilerDialect {
    pub fn parse(s: &str) -> Self {
        match s.to_ascii_lowercase().as_str() {
            "gnu" | "gcc" | "clang" => Self::Gnu,
            "iar" => Self::Iar,
            "keil" | "armcc" => Self::Keil,
            "renesas" | "ccrx" | "ccrl" => Self::Renesas,
            "ghs" | "greenhills" => Self::Ghs,
            _ => Self::Auto,
        }
    }

    /// Returns Clang-compatible `-D` macro shims to emulate vendor keywords cleanly.
    pub fn compat_flags(self) -> Vec<String> {
        let mut flags = Vec::new();
        let add_iar = matches!(self, Self::Iar);
        let add_keil = matches!(self, Self::Keil);
        let add_renesas = matches!(self, Self::Renesas);
        let add_ghs = matches!(self, Self::Ghs);

        if add_iar {
            for d in [
                "-D__interrupt=",
                "-D__no_init=",
                "-D__root=",
                "-D__ramfunc=",
                "-D__task=",
                "-D__intrinsic=",
                "-D__packed=__attribute__((packed))",
            ] {
                flags.push(d.to_string());
            }
        }
        if add_keil {
            for d in ["-D__irq=", "-D__fiq=", "-D__at(x)=", "-D__value_in_regs="] {
                flags.push(d.to_string());
            }
        }
        if add_renesas {
            for d in ["-D__far=", "-D__near=", "-D__sectop(x)=0", "-D__secend(x)=0"] {
                flags.push(d.to_string());
            }
        }
        if add_ghs {
            for d in ["-D__ghs__=1", "-D__interrupt="] {
                flags.push(d.to_string());
            }
        }
        flags
    }
}

/// Escapes an arbitrary Rust string as a safe Python double-quoted string literal.
fn py_str_literal(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\x00"),
            c if (c as u32) < 0x20 => {
                use std::fmt::Write;
                let _ = write!(&mut out, "\\x{:02x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

struct DirCleanupGuard(PathBuf);

impl Drop for DirCleanupGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Runs an arbitrary build command (e.g. `make -j4`) with CC/CXX wrapper shims
/// that intercept every compilation call and emit a real `compile_commands.json`.
pub fn intercept_build(
    work_dir: &Path,
    build_cmd: &[String],
    out_compile_commands: &Path,
) -> Result<usize> {
    ensure!(!build_cmd.is_empty(), "empty build command");
    let shim_dir = work_dir.join(format!(".cpg_intercept_{}", std::process::id()));
    let _ = fs::remove_dir_all(&shim_dir);
    fs::create_dir_all(&shim_dir)?;
    let _cleanup = DirCleanupGuard(shim_dir.clone());

    let log_file = shim_dir.join("invocations.ndjson");
    let cc_wrap = shim_dir.join("cpg-cc");
    let cxx_wrap = shim_dir.join("cpg-cxx");

    let real_cc = std::env::var("CC")
        .ok()
        .filter(|s| !s.trim().is_empty())
        .unwrap_or_else(|| "gcc".to_string());
    let real_cxx = std::env::var("CXX")
        .ok()
        .filter(|s| !s.trim().is_empty())
        .unwrap_or_else(|| "g++".to_string());

    let write_wrapper = |path: &Path, real_bin: &str| -> Result<()> {
        let script = format!(
            r#"#!/usr/bin/env python3
import json, os, shlex, subprocess, sys
try:
    import fcntl
except ImportError:
    fcntl = None

real_cmd = shlex.split({real_bin})
args = real_cmd + sys.argv[1:]
cwd = os.getcwd()
log_path = {log}
exts = (".c", ".cc", ".cpp", ".cxx", ".C", ".m", ".mm")
sources = [a for a in sys.argv[1:] if a.endswith(exts) and not a.startswith("-")]
if sources:
    with open(log_path, "a", encoding="utf-8") as f:
        if fcntl is not None:
            fcntl.flock(f.fileno(), fcntl.LOCK_EX)
        try:
            for a in sources:
                rec = {{"directory": cwd, "file": os.path.abspath(a), "arguments": args}}
                f.write(json.dumps(rec) + "\n")
            f.flush()
        finally:
            if fcntl is not None:
                fcntl.flock(f.fileno(), fcntl.LOCK_UN)
sys.exit(subprocess.call(args))
"#,
            real_bin = py_str_literal(real_bin),
            log = py_str_literal(&log_file.to_string_lossy()),
        );
        fs::write(path, script)?;
        #[cfg(unix)]
        fs::set_permissions(path, fs::Permissions::from_mode(0o755))?;
        Ok(())
    };

    write_wrapper(&cc_wrap, &real_cc)?;
    write_wrapper(&cxx_wrap, &real_cxx)?;

    let status = Command::new(&build_cmd[0])
        .args(&build_cmd[1..])
        .current_dir(work_dir)
        .env("CC", cc_wrap.to_string_lossy().as_ref())
        .env("CXX", cxx_wrap.to_string_lossy().as_ref())
        .status()
        .with_context(|| format!("failed to execute build command: {:?}", build_cmd))?;
    ensure!(status.success(), "intercepted build failed with {}", status);

    let mut entries = Vec::new();
    if log_file.exists() {
        for line in fs::read_to_string(&log_file)?.lines() {
            let trimmed = line.trim();
            if !trimmed.is_empty() {
                entries.push(trimmed.to_string());
            }
        }
    }

    let json = format!("[\n{}\n]\n", entries.join(",\n"));
    fs::write(out_compile_commands, json)?;
    Ok(entries.len())
}
