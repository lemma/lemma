use std::{
    fs,
    process::{Command, Output},
};

fn run(source: &str, args: &[&str]) -> Output {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("checks.lemma"), source).unwrap();
    Command::new(env!("CARGO_BIN_EXE_lemma"))
        .arg("test")
        .arg("--path")
        .arg(dir.path())
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn report_runs_past_failures_and_filters_suites() {
    let source = "test spec charges
test correct: true
test incorrect: false
test again: true
test spec free
test no_charge: 0 is 0";
    let output = run(source, &["--json"]);
    assert_eq!(output.status.code(), Some(1));
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]));
    assert_eq!(report["passed"], 3);
    assert_eq!(report["failed"], 1);
    assert_eq!(report["tests"][1]["name"], "incorrect");
    assert_eq!(report["tests"][1]["line"], 3);
    assert_eq!(
        report["tests"][1]["failure"]["violations"],
        serde_json::json!([])
    );
    let output = run(source, &["free"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        String::from_utf8(output.stdout).unwrap().lines().last(),
        Some("1 passed, 0 failed")
    );
}
#[test]
fn empty_selections_fail() {
    for (source, args, message) in [
        ("spec app\nrule active: true", vec![], "No test specs found"),
        (
            "test spec prices\ntest ok: true",
            vec!["absent"],
            "No test spec named 'absent'",
        ),
    ] {
        let output = run(source, &args);
        assert_eq!(output.status.code(), Some(1));
        assert!(output.stdout.is_empty());
        assert!(String::from_utf8(output.stderr).unwrap().contains(message));
        let mut json_args = args;
        json_args.push("--json");
        let failure = run(source, &json_args);
        assert!(failure.stderr.is_empty());
        let report: serde_json::Value = serde_json::from_slice(&failure.stdout).unwrap();
        assert_eq!(report["diagnostics"][0]["code"], "invalid_argument");
        assert!(report["diagnostics"][0]["message"]
            .as_str()
            .unwrap()
            .contains(message));
    }
}

#[test]
fn invalid_assertions_fail_during_planning_with_a_json_diagnostic() {
    let output = run("test spec invalid\ntest fee: 5", &["--json"]);
    assert_eq!(output.status.code(), Some(1));
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["tests"], serde_json::json!([]));
    assert!(
        report["diagnostics"][0]["message"]
            .as_str()
            .unwrap()
            .ends_with("Test 'fee' must return a boolean"),
        "{report}"
    );
}

#[test]
fn human_report_identifies_the_version_and_explains_the_failed_calculation() {
    let output = run(
        "book store
test spec charges 2026
rule fee: 5
test waived: fee is 0
test next: true",
        &[],
    );
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        String::from_utf8(output.stdout).unwrap(),
        "FAIL store charges 2026.waived (checks.lemma:4:1)
  Expected true, got false
waived: false
└─ fee is 0
   └─ fee: 5
PASS store charges 2026.next (checks.lemma:5:1)
1 passed, 1 failed
"
    );
}

#[test]
fn evaluation_skips_a_broken_local_test_while_the_runner_reports_it() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("prices.lemma"),
        "test spec checks\nuses absent\ntest fee: absent.fee is 5\nspec prices\nrule free: true",
    )
    .unwrap();
    let command = |name: &str, args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_lemma"))
            .arg(name)
            .arg("--path")
            .arg(dir.path())
            .args(args)
            .output()
            .unwrap()
    };
    let result = command("evaluate", &["prices", "now=2026"]);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let tests = command("test", &["--json"]);
    assert_eq!(tests.status.code(), Some(1));
    let report: serde_json::Value = serde_json::from_slice(&tests.stdout).unwrap();
    let message = report["diagnostics"][0]["message"]
        .as_str()
        .expect("command error");
    assert!(message.contains("absent"), "{message}");
    assert!(
        !message.contains("╭") && !message.contains('\x1b'),
        "{message}"
    );
    assert!(tests.stderr.is_empty());
    assert_eq!(report["tests"], serde_json::json!([]));
}
