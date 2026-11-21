//! **`verified`:** the gate of `core/VERIFIED.md`.
//!
//! Charon extracts `core/ir` (crate `lemma-ir`) to LLBC under `target/verified`, Aeneas
//! translates the LLBC to Lean in `core/verified/Generated`, and Lake builds the
//! refinement proofs in `core/verified`. The gate fails when Charon or Aeneas reports an
//! error or an unsupported item, when the translation contains `sorry` or an axiom, when
//! a Lean file outside `Generated` warns, and when a proven theorem depends on an axiom
//! beyond `propext`, `Classical.choice` and `Quot.sound`.

use std::fs;
use std::path::Path;
use std::process::Command;

const IR_REL: &str = "core/ir";
const VERIFIED_REL: &str = "core/verified";
const GENERATED_DIR: &str = "Generated";
/// The file Aeneas writes for crate `lemma_ir`; any other file means unsupported items
/// (Aeneas writes templates for external definitions it cannot translate).
const GENERATED_FILE: &str = "LemmaIr.lean";
const NAMESPACE: &str = "LemmaIr";
const LLBC_REL: &str = "target/verified/lemma_ir.llbc";
const STANDARD_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

pub fn run(workspace: &Path) -> Result<(), String> {
    let llbc = workspace.join(LLBC_REL);
    let llbc_dir = llbc
        .parent()
        .expect("BUG: the LLBC path has a parent directory");
    fs::create_dir_all(llbc_dir).map_err(|e| format!("create {}: {e}", llbc_dir.display()))?;
    if llbc.exists() {
        fs::remove_file(&llbc).map_err(|e| format!("remove {}: {e}", llbc.display()))?;
    }

    eprintln!("xtask: verified charon (core/ir to {LLBC_REL})");
    let llbc_arg = llbc
        .to_str()
        .ok_or_else(|| format!("non UTF-8 path {}", llbc.display()))?;
    run_tool(
        Command::new("charon")
            .args([
                "cargo",
                "--preset=aeneas",
                "--error-on-warnings",
                "--dest-file",
                llbc_arg,
            ])
            .current_dir(workspace.join(IR_REL)),
        "charon",
    )?;
    if !llbc.is_file() {
        return Err(format!("charon wrote no {}", llbc.display()));
    }

    let verified = workspace.join(VERIFIED_REL);
    let generated = verified.join(GENERATED_DIR);
    if generated.exists() {
        fs::remove_dir_all(&generated)
            .map_err(|e| format!("remove {}: {e}", generated.display()))?;
    }
    eprintln!("xtask: verified aeneas (to {VERIFIED_REL}/{GENERATED_DIR})");
    let verified_arg = verified
        .to_str()
        .ok_or_else(|| format!("non UTF-8 path {}", verified.display()))?;
    run_tool(
        Command::new("aeneas")
            .args([
                "-backend",
                "lean",
                "-dest",
                verified_arg,
                "-subdir",
                GENERATED_DIR,
                "-namespace",
                NAMESPACE,
                "-warnings-as-errors",
                "-abort-on-error",
                "-no-progress-bar",
                llbc_arg,
            ])
            .current_dir(workspace),
        "aeneas",
    )?;
    check_generated(&generated)?;

    eprintln!("xtask: verified lake exe cache get");
    run_tool(
        Command::new("lake")
            .args(["exe", "cache", "get"])
            .current_dir(&verified),
        "lake exe cache get",
    )?;
    eprintln!("xtask: verified lake build");
    let output = run_tool(
        Command::new("lake").arg("build").current_dir(&verified),
        "lake build",
    )?;
    check_lean_output(&output)
}

/// Runs a tool, echoes its output, and returns it; fails on a non-zero exit.
fn run_tool(cmd: &mut Command, label: &str) -> Result<String, String> {
    let output = cmd
        .output()
        .map_err(|e| format!("failed to run {label}: {e}"))?;
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    print!("{combined}");
    if !output.status.success() {
        return Err(format!(
            "{label} exited with status {:?}",
            output.status.code()
        ));
    }
    Ok(combined)
}

/// The translation is the one expected file, with no `sorry` and no axiom.
fn check_generated(generated: &Path) -> Result<(), String> {
    let entries =
        fs::read_dir(generated).map_err(|e| format!("read {}: {e}", generated.display()))?;
    let mut names = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|e| format!("read {}: {e}", generated.display()))?;
        names.push(entry.file_name().to_string_lossy().into_owned());
    }
    names.sort();
    if names != [GENERATED_FILE] {
        return Err(format!(
            "aeneas wrote {names:?} into {}; expected only {GENERATED_FILE} (other files are templates for items it could not translate)",
            generated.display()
        ));
    }
    let path = generated.join(GENERATED_FILE);
    let text = fs::read_to_string(&path).map_err(|e| format!("read {}: {e}", path.display()))?;
    check_translation(&text).map_err(|e| format!("{}: {e}", path.display()))
}

fn check_translation(text: &str) -> Result<(), String> {
    for (index, line) in text.lines().enumerate() {
        let code = match line.find("--") {
            Some(comment) => &line[..comment],
            None => line,
        };
        for word in code.split(|c: char| !(c.is_alphanumeric() || c == '_')) {
            if matches!(word, "sorry" | "admit" | "axiom" | "opaque") {
                return Err(format!(
                    "line {}: `{word}`: the translation is incomplete",
                    index + 1
                ));
            }
        }
    }
    Ok(())
}

/// Lean warnings and errors outside `Generated`, and non-standard axioms, fail the gate.
fn check_lean_output(output: &str) -> Result<(), String> {
    let mut axiom_reports = 0;
    for line in output.lines() {
        let trimmed = line.trim_start();
        for prefix in ["warning:", "error:"] {
            if let Some(rest) = trimmed.strip_prefix(prefix) {
                let location = rest.trim_start();
                let generated = location.starts_with(&format!("{GENERATED_DIR}/"))
                    || location.starts_with(&format!("./{GENERATED_DIR}/"));
                if !generated {
                    return Err(format!("lake build reported (warnings are errors): {line}"));
                }
            }
        }
        if let Some(index) = line.find("depends on axioms: [") {
            axiom_reports += 1;
            let list = &line[index + "depends on axioms: [".len()..];
            let list = list
                .split(']')
                .next()
                .expect("BUG: split yields at least one part");
            for axiom in list.split(',').map(str::trim) {
                if !STANDARD_AXIOMS.contains(&axiom) {
                    return Err(format!("non-standard axiom `{axiom}`: {line}"));
                }
            }
        } else if line.contains("does not depend on any axioms") {
            axiom_reports += 1;
        }
    }
    if axiom_reports == 0 {
        return Err(
            "lake build printed no `#print axioms` report (LemmaVerified/Axioms.lean)".to_string(),
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const AXIOMS_OK: &str =
        "info: LemmaVerified/Axioms.lean:3:0: 'x' depends on axioms: [propext, Quot.sound]\n";

    #[test]
    fn generated_warnings_pass_and_others_fail() {
        let generated = format!("warning: Generated/LemmaIr.lean:5:0: unused\n{AXIOMS_OK}");
        assert_eq!(check_lean_output(&generated), Ok(()));
        let ours = format!("warning: LemmaVerified/Analysis.lean:5:0: unused\n{AXIOMS_OK}");
        assert!(check_lean_output(&ours)
            .unwrap_err()
            .contains("warnings are errors"));
        let core = format!("warning: ../lean/LemmaCore/Basic.lean:1:0: unused\n{AXIOMS_OK}");
        assert!(check_lean_output(&core).is_err());
    }

    #[test]
    fn non_standard_axioms_fail() {
        let sorry = "info: A.lean:1:0: 'x' depends on axioms: [propext, sorryAx]\n";
        assert!(check_lean_output(sorry).unwrap_err().contains("sorryAx"));
        assert!(check_lean_output("info: 'x' does not depend on any axioms\n").is_ok());
        assert!(check_lean_output("Build completed successfully.\n")
            .unwrap_err()
            .contains("no `#print axioms` report"));
    }

    #[test]
    fn incomplete_translations_fail() {
        assert_eq!(
            check_translation("def f : Nat := 1 -- not an axiom\n"),
            Ok(())
        );
        assert!(check_translation("def f : Nat := sorry\n").is_err());
        assert!(check_translation("axiom f : Nat\n").is_err());
    }
}
