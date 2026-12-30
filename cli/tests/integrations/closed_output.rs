//! A reader that stops early (`lemma show shop | head`) or a full disk is not a crash.

use std::path::Path;
use std::process::{Command, Output, Stdio};
use tempfile::TempDir;

const SHOP: &str = "spec shop

data price: number

rule doubled:
  price * 2
";

fn shop() -> TempDir {
    let workspace = TempDir::new().expect("workspace");
    std::fs::write(workspace.path().join("shop.lemma"), SHOP).expect("shop.lemma");
    workspace
}

fn lemma(workspace: &Path, args: &[&str]) -> Command {
    let mut command = Command::new(assert_cmd::cargo::cargo_bin!("lemma"));
    command
        .current_dir(workspace)
        .args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    command
}

/// The writing end of a pipe nobody reads.
fn closed_pipe() -> Stdio {
    let (reader, writer) = std::io::pipe().expect("pipe");
    drop(reader);
    writer.into()
}

fn run(command: &mut Command) -> Output {
    command.output().expect("lemma must start")
}

#[test]
fn closed_stdout_ends_quietly() {
    let workspace = shop();
    for args in [
        &["show", "shop"][..],
        &["show", "shop", "--json"],
        &["specs"],
        &["specs", "--json"],
        &["evaluate", "shop", "price=2", "now=2026-03-15T12:00:00Z"],
        &[
            "evaluate",
            "shop",
            "price=2",
            "now=2026-03-15T12:00:00Z",
            "--explain",
        ],
        &[
            "evaluate",
            "shop",
            "price=2",
            "now=2026-03-15T12:00:00Z",
            "--json",
        ],
        &["format", "--stdout", "shop.lemma"],
    ] {
        let output = run(lemma(workspace.path(), args).stdout(closed_pipe()));
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(0), "{args:?}: {stderr}");
        assert_eq!(stderr, "", "{args:?}");
    }
}

#[test]
fn closed_stdout_and_stderr_end_quietly() {
    let workspace = shop();
    let output = run(lemma(workspace.path(), &["show", "shop"])
        .stdout(closed_pipe())
        .stderr(closed_pipe()));
    assert_eq!(output.status.code(), Some(0));
}

#[test]
fn closed_stderr_does_not_stop_format() {
    let workspace = TempDir::new().expect("workspace");
    for name in ["a.lemma", "b.lemma"] {
        std::fs::write(
            workspace.path().join(name),
            format!("spec {} rule one: 1", &name[..1]),
        )
        .expect("unformatted file");
    }
    let output = run(lemma(workspace.path(), &["format", "."]).stderr(closed_pipe()));
    assert_eq!(output.status.code(), Some(0));
    for name in ["a.lemma", "b.lemma"] {
        let formatted = std::fs::read_to_string(workspace.path().join(name)).expect("file");
        assert_eq!(
            formatted,
            format!("spec {}\n\nrule one:\n  1\n", &name[..1]),
            "{name}"
        );
    }
}

#[test]
fn closed_stderr_keeps_the_exit_code_of_an_error() {
    let workspace = shop();
    for args in [&["show", "nothing"][..], &["evaluate", "nothing"]] {
        let output = run(lemma(workspace.path(), args).stderr(closed_pipe()));
        assert_eq!(output.status.code(), Some(1), "{args:?}");
    }
}

#[cfg(target_os = "linux")]
#[test]
fn full_disk_is_an_error() {
    use std::io::Write;
    let workspace = shop();
    for args in [
        &["show", "shop"][..],
        &["specs"],
        &["evaluate", "shop", "price=2", "now=2026-03-15T12:00:00Z"],
        &["format", "--stdout", "shop.lemma"],
    ] {
        let mut full = std::fs::OpenOptions::new()
            .write(true)
            .open("/dev/full")
            .expect("/dev/full");
        let error = full.write_all(b"x").expect_err("writing to /dev/full");
        assert_eq!(error.kind(), std::io::ErrorKind::StorageFull);
        let output = run(lemma(workspace.path(), args).stdout(full));
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(1), "{args:?}: {stderr}");
        assert_eq!(
            stderr,
            format!("[command_error] Error: Could not write output: {error}\n"),
            "{args:?}"
        );
    }
}
