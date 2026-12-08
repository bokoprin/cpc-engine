//! Embedded compiler dialect shims (IAR, Keil, Renesas CC-RX/CC-RL, Green Hills)
//! and build interceptor (`compile_commands.json` generator).

use anyhow::{ensure, Context, Result};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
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

    let log_file = shim_dir.join("invocations.ndjson");
    let cc_wrap = shim_dir.join("cpg-cc");
    let cxx_wrap = shim_dir.join("cpg-cxx");

    let write_wrapper = |path: &Path, real_bin: &str| -> Result<()> {
        let script = format!(
            r#"#!/usr/bin/env python3
import json, os, subprocess, sys
real = "{real_bin}"
args = [real] + sys.argv[1:]
cwd = os.getcwd()
for a in sys.argv[1:]:
    if a.endswith((".c", ".cc", ".cpp", ".cxx")) and not a.startswith("-"):
        rec = {{"directory": cwd, "file": os.path.abspath(a), "arguments": args}}
        with open("{log}", "a") as f:
            f.write(json.dumps(rec) + "\n")
        break
sys.exit(subprocess.call(args))
"#,
            real_bin = real_bin,
            log = log_file.display()
        );
        fs::write(path, script)?;
        #[cfg(unix)]
        fs::set_permissions(path, fs::Permissions::from_mode(0o755))?;
        Ok(())
    };

    write_wrapper(&cc_wrap, "gcc")?;
    write_wrapper(&cxx_wrap, "g++")?;

    let status = Command::new(&build_cmd[0])
        .args(&build_cmd[1..])
        .current_dir(work_dir)
        .env("CC", format!("python3 {}", cc_wrap.display()))
        .env("CXX", format!("python3 {}", cxx_wrap.display()))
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
    let _ = fs::remove_dir_all(&shim_dir);
    Ok(entries.len())
}
