//! **`verified`:** the gate of the verified core.
//!
//! Charon extracts `engine/src/core` through the `engine/verification/extraction` harness to LLBC under `target/verified`, Aeneas
//! translates the LLBC to Lean in `engine/verification/lean/Generated`, and Lake builds the
//! specification and the proofs in `engine/verification/lean`. The gate fails when Charon or Aeneas reports a
//! warning, error or unsupported item, when the translation contains `sorry` or an axiom, when
//! a Lean file outside `Generated` warns, and when a proven theorem depends on an axiom
//! beyond `propext`, `Classical.choice` and `Quot.sound`.
//!
//! **`translate`:** the translation alone, with nothing excluded. Aeneas continues past an error, so its output is the list of what is
//! left to make translatable. The command fails until that list is empty.

mod cache;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const LEAN_REL: &str = "engine/verification/lean";
const GENERATED_DIR: &str = "Generated";
const CORE_REL: &str = "engine/verification/extraction";
const CORE_LLBC_REL: &str = "target/verified/lemma_ir.llbc";
const CORE_DEST_REL: &str = "target/verified/ir";
/// Any additional output, including an external definition template, fails extraction.
const CORE_FILES: [&str; 2] = ["Funs.lean", "Types.lean"];
const CORE_NAMESPACE: &str = "Lemma";
const STANDARD_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

pub fn run(workspace: &Path, fresh: bool) -> Result<(), String> {
    cache::run(workspace, fresh || std::env::var_os("CI").is_some())
}

pub fn fingerprint(workspace: &Path) -> Result<String, String> {
    cache::portable(workspace)
}

pub fn record(workspace: &Path) -> Result<(), String> {
    cache::record(workspace)
}

pub fn ci(workspace: &Path) -> Result<(), String> {
    let key = fingerprint(workspace)?;
    if cache::recorded(workspace, &key)? {
        eprintln!("xtask: Core inputs match the reviewed fingerprint {key}");
        return Ok(());
    }
    run(workspace, true)
}

fn verify(workspace: &Path) -> Result<String, String> {
    let llbc = extract(workspace, CORE_REL, CORE_LLBC_REL)?;

    let verified = workspace.join(LEAN_REL);
    translate_llbc(
        workspace,
        &llbc,
        LEAN_REL,
        CORE_NAMESPACE,
        &["-warnings-as-errors", "-abort-on-error"],
    )?;
    let translated = cache::generated(&verified)?;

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
    check_lean_output(&output)?;
    let source = fs::read_to_string(verified.join("Proofs/Axioms.lean"))
        .map_err(|e| format!("read Proofs/Axioms.lean: {e}"))?;
    check_reports(&source, &output)?;
    audit_declarations(workspace, &verified)?;
    eprintln!("xtask: kernel replay of all modules and their dependencies");
    run_tool(
        Command::new("lake")
            .args(["env", "leanchecker", "--fresh", "--verbose", "CheckAxioms"])
            .current_dir(&verified),
        "leanchecker",
    )?;
    Ok(translated)
}

/// Import every source module, including proofs outside the public import graph.
fn audit_declarations(workspace: &Path, verified: &Path) -> Result<(), String> {
    let mut source = String::from("import Lean\n");
    for library in ["Generated", "Specification", "Proofs"] {
        for file in crate::source_files(&verified.join(library), "lean")? {
            let path = file
                .strip_prefix(verified)
                .expect("BUG: file outside Lean source tree");
            let module = utf8(&path.with_extension(""))?.replace(std::path::MAIN_SEPARATOR, ".");
            source.push_str(&format!("import {module}\n"));
        }
    }
    source.push_str(include_str!("check_axioms.lean"));
    let file = workspace.join("target/verified/CheckAxioms.lean");
    fs::write(&file, source).map_err(|e| format!("write {}: {e}", file.display()))?;
    run_tool(
        Command::new("lake")
            .args(["env", "lean", "-R"])
            .arg(workspace.join("target/verified"))
            .arg("-o")
            .arg(verified.join(".lake/build/lib/lean/CheckAxioms.olean"))
            .arg(file)
            .current_dir(verified),
        "Lean declaration audit",
    )?;
    Ok(())
}

fn check_reports(source: &str, output: &str) -> Result<(), String> {
    let mut expected = std::collections::BTreeMap::new();
    for name in source
        .lines()
        .filter_map(|line| line.trim().strip_prefix("#print axioms "))
    {
        *expected.entry(name.trim()).or_insert(0usize) += 1;
    }
    for name in [
        "Lemma.Proofs.answering",
        "Lemma.Link.planRefines",
        "Lemma.Proofs.listsRefines",
        "Lemma.Proofs.queryCorrect",
        "Lemma.Proofs.requiredCorrect",
        "Lemma.Proofs.queryWork",
        "Lemma.Proofs.requiredWork",
        "Lemma.Proofs.admitted_runtime",
        "Lemma.Proofs.admitted_completion",
        "Lemma.Link.Admission.validated_verdict",
    ] {
        if !expected.contains_key(name) {
            return Err(format!("Proofs/Axioms.lean omits {name}"));
        }
    }
    for line in output.lines() {
        let Some((prefix, _)) = line
            .split_once("' depends on axioms: [")
            .or_else(|| line.split_once("' does not depend on any axioms"))
        else {
            continue;
        };
        if let Some((_, name)) = prefix.rsplit_once('\'') {
            if let Some(count) = expected.get_mut(name) {
                *count = count.saturating_sub(1);
            }
        }
    }
    for (name, count) in expected {
        if count != 0 {
            return Err(format!("missing axiom report for {name}"));
        }
    }
    Ok(())
}

/// Translates the entire IR through its extraction harness to Lean and fails on anything it cannot translate.
pub fn run_translate(workspace: &Path) -> Result<(), String> {
    let llbc = extract(workspace, CORE_REL, CORE_LLBC_REL)?;
    translate_llbc(
        workspace,
        &llbc,
        CORE_DEST_REL,
        CORE_NAMESPACE,
        &["-warnings-as-errors"],
    )?;
    check_generated(&workspace.join(CORE_DEST_REL).join(GENERATED_DIR))
}

/// Keep the extractor on the exact module included by the published engine.
fn check_ir_source(workspace: &Path) -> Result<toml_edit::DocumentMut, String> {
    let harness = workspace.join(CORE_REL);
    let manifest = fs::read_to_string(harness.join("Cargo.toml"))
        .map_err(|e| format!("read the IR extraction manifest: {e}"))?
        .parse::<toml_edit::DocumentMut>()
        .map_err(|e| format!("parse the IR extraction manifest: {e}"))?;
    let path = manifest
        .get("lib")
        .and_then(|lib| lib.get("path"))
        .and_then(toml_edit::Item::as_str)
        .ok_or("the IR harness must specify the engine source as its library path")?;
    let actual = harness
        .join(path)
        .canonicalize()
        .map_err(|e| format!("IR library: {e}"))?;
    let expected = workspace
        .join("engine/src/core/lib.rs")
        .canonicalize()
        .map_err(|e| format!("engine IR: {e}"))?;
    if actual != expected {
        return Err(format!(
            "IR extraction uses {} instead of {}",
            actual.display(),
            expected.display()
        ));
    }
    Ok(manifest)
}

/// Charon on the crate at `crate_rel`; returns the path of the LLBC it wrote.
fn extract(workspace: &Path, crate_rel: &str, llbc_rel: &str) -> Result<PathBuf, String> {
    check_ir_source(workspace)?;
    let llbc = workspace.join(llbc_rel);
    let llbc_dir = llbc
        .parent()
        .expect("BUG: the LLBC path has a parent directory");
    fs::create_dir_all(llbc_dir).map_err(|e| format!("create {}: {e}", llbc_dir.display()))?;
    if llbc.exists() {
        fs::remove_file(&llbc).map_err(|e| format!("remove {}: {e}", llbc.display()))?;
    }
    eprintln!("xtask: charon ({crate_rel} to {llbc_rel})");
    let output = run_tool(
        Command::new("charon")
            .args([
                "cargo",
                "--preset=aeneas",
                "--error-on-warnings",
                "--dest-file",
                utf8(&llbc)?,
            ])
            .current_dir(workspace.join(crate_rel)),
        "charon",
    )?;
    crate::warnings::reject_warnings_in_output("charon", &output)?;
    if !llbc.is_file() {
        return Err(format!("charon wrote no {}", llbc.display()));
    }
    Ok(llbc)
}

/// Aeneas from `llbc` to Lean in `Generated` under `dest_rel`, which it replaces.
fn translate_llbc(
    workspace: &Path,
    llbc: &Path,
    dest_rel: &str,
    namespace: &str,
    flags: &[&str],
) -> Result<(), String> {
    let dest = workspace.join(dest_rel);
    let generated = dest.join(GENERATED_DIR);
    if generated.exists() {
        fs::remove_dir_all(&generated)
            .map_err(|e| format!("remove {}: {e}", generated.display()))?;
    }
    fs::create_dir_all(&dest).map_err(|e| format!("create {}: {e}", dest.display()))?;
    eprintln!("xtask: aeneas (to {dest_rel}/{GENERATED_DIR})");
    let output = run_tool(
        Command::new("aeneas")
            .args(["-backend", "lean", "-dest", utf8(&dest)?])
            .args([
                "-split-files",
                "-subdir",
                GENERATED_DIR,
                "-namespace",
                namespace,
            ])
            .args(flags)
            .arg("-no-progress-bar")
            .arg(utf8(llbc)?)
            .current_dir(workspace),
        "aeneas",
    )?;
    crate::warnings::reject_warnings_in_output("aeneas", &output)
}

fn utf8(path: &Path) -> Result<&str, String> {
    path.to_str()
        .ok_or_else(|| format!("non UTF-8 path {}", path.display()))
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

/// Check every module before Lean can import it.
fn check_generated(generated: &Path) -> Result<(), String> {
    let entries =
        fs::read_dir(generated).map_err(|e| format!("read {}: {e}", generated.display()))?;
    let mut names = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|e| format!("read {}: {e}", generated.display()))?;
        names.push(entry.file_name().to_string_lossy().into_owned());
    }
    names.sort();
    if names != CORE_FILES {
        return Err(format!(
            "aeneas wrote {names:?} into {}; expected only {CORE_FILES:?} (other files are templates for items it could not translate)",
            generated.display()
        ));
    }
    for name in CORE_FILES {
        let path = generated.join(name);
        let text =
            fs::read_to_string(&path).map_err(|e| format!("read {}: {e}", path.display()))?;
        check_translation(&text).map_err(|e| format!("{}: {e}", path.display()))?;
    }
    Ok(())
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
    let mut lines = output.lines();
    while let Some(line) = lines.next() {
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
        if let Some((_, first)) = line.split_once("depends on axioms: [") {
            let mut list = first.to_owned();
            while !list.contains(']') {
                let continuation = lines
                    .next()
                    .ok_or_else(|| format!("incomplete axiom report: {line}"))?;
                list.push(' ');
                list.push_str(continuation);
            }
            let (axioms, _) = list
                .split_once(']')
                .expect("BUG: checked for closing bracket");
            for axiom in axioms.split(',').map(str::trim) {
                if !STANDARD_AXIOMS.contains(&axiom) {
                    return Err(format!("non-standard axiom `{axiom}`: {line}"));
                }
            }
            axiom_reports += 1;
        } else if line.contains("does not depend on any axioms") {
            axiom_reports += 1;
        }
    }
    if axiom_reports == 0 {
        return Err(
            "lake build printed no `#print axioms` report (Proofs/Axioms.lean)".to_string(),
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn translation_uses_engine_ir() {
        check_ir_source(&crate::versions::workspace_root()).unwrap();
    }

    const AXIOMS_OK: &str =
        "info: Proofs/Axioms.lean:3:0: 'x' depends on axioms: [propext, Quot.sound]\n";

    #[test]
    fn each_named_report_is_required() {
        let source = fs::read_to_string(
            crate::versions::workspace_root()
                .join(LEAN_REL)
                .join("Proofs/Axioms.lean"),
        )
        .unwrap();
        let reports = source
            .lines()
            .filter_map(|line| line.strip_prefix("#print axioms "))
            .map(|name| format!("'{name}' does not depend on any axioms\n"))
            .collect::<String>();
        assert_eq!(check_reports(&source, &reports), Ok(()));
        let other = reports.replace("Lemma.Proofs.answering'", "Lemma.Proofs.queryWork'");
        assert_eq!(
            check_reports(&source, &other),
            Err("missing axiom report for Lemma.Proofs.answering".into())
        );
        let omitted = source.replace("#print axioms Lemma.Proofs.answering\n", "");
        assert_eq!(
            check_reports(&omitted, &reports),
            Err("Proofs/Axioms.lean omits Lemma.Proofs.answering".into())
        );
    }

    #[test]
    fn checks_full_wrapped_axiom_reports() {
        let start = "info: Proofs/Axioms.lean:157:0: 'Lemma.Proofs.Approximate.square_root_classification_monitored' depends on axioms: [propext,";
        let valid = format!("{start}\n Classical.choice,\n Quot.sound]\n");
        assert_eq!(check_lean_output(&valid), Ok(()));
        let forbidden = format!("{start}\n Classical.choice,\n sorryAx]\n");
        assert_eq!(
            check_lean_output(&forbidden),
            Err(format!("non-standard axiom `sorryAx`: {start}"))
        );
        assert!(check_lean_output(&format!("{AXIOMS_OK}{start}\n Classical.choice")).is_err());
    }

    #[test]
    fn generated_warnings_pass_and_others_fail() {
        let generated = format!("warning: Generated/Funs.lean:5:0: unused\n{AXIOMS_OK}");
        assert_eq!(check_lean_output(&generated), Ok(()));
        let ours = format!("warning: Proofs/Analysis.lean:5:0: unused\n{AXIOMS_OK}");
        assert!(check_lean_output(&ours)
            .unwrap_err()
            .contains("warnings are errors"));
        let other = format!("warning: Aeneas/Basic.lean:1:0: unused\n{AXIOMS_OK}");
        assert!(check_lean_output(&other).is_err());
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
    fn split_translation_rejects_external_templates_and_incomplete_modules() {
        let dir = crate::versions::workspace_root()
            .join("target")
            .join(format!("translation-test-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let types = dir.join("Types.lean");
        let funs = dir.join("Funs.lean");
        fs::write(&types, "abbrev Label := Nat\n").unwrap();
        assert!(check_generated(&dir).is_err());
        fs::write(&funs, "def root : Label := 0\n").unwrap();
        assert_eq!(check_generated(&dir), Ok(()));
        let external = dir.join("FunsExternal_Template.lean");
        fs::write(&external, "def root : Label := 0\n").unwrap();
        assert!(check_generated(&dir).is_err());
        fs::remove_file(external).unwrap();
        fs::write(&types, "opaque Label : Type\n").unwrap();
        assert!(check_generated(&dir).is_err());
        fs::write(&types, "abbrev Label := Nat\n").unwrap();
        fs::write(&funs, "axiom root : Label\n").unwrap();
        assert!(check_generated(&dir).is_err());
        fs::remove_dir_all(dir).unwrap();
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
