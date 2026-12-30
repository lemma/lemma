use assert_cmd::cargo::cargo_bin_cmd;
use std::fs;
use tempfile::TempDir;

fn stderr(dir: &TempDir, args: &[&str]) -> String {
    let output = cargo_bin_cmd!("lemma")
        .current_dir(dir.path())
        .args(args)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    let text = String::from_utf8(output.stderr).unwrap();
    assert!(!text.contains('\x1b'), "{text}");
    text
}

#[test]
fn commands_render_each_problem_once_in_source_order() {
    let dir = TempDir::new().unwrap();
    fs::write(
        dir.path().join("pricing.lemma"),
        "spec pricing\ndata currency: text\nrule euro: \"€\" is currncy\nrule fee: 10 + true\n",
    )
    .unwrap();
    for args in [
        &["specs"][..],
        &["show", "pricing"],
        &["evaluate", "pricing"],
        &["test"],
        &["install", "--all"],
    ] {
        let text = stderr(&dir, args);
        assert_eq!(text.matches("[unknown_property]").count(), 1, "{text}");
        assert_eq!(
            text.matches("Did you mean `currency`?").count(),
            1,
            "{text}"
        );
        assert!(!text.contains("Replace `currncy`"), "{text}");
        assert!(text.contains("pricing.lemma:3:19"), "{text}");
        assert!(text.contains("3 │ rule euro: \"€\" is currncy"), "{text}");
        assert_eq!(text.matches("[incompatible_operands]").count(), 1, "{text}");
        assert!(text.contains("pricing.lemma:4:11"), "{text}");
        assert!(
            text.find("[unknown_property]").unwrap()
                < text.find("[incompatible_operands]").unwrap()
        );
    }
}

#[test]
fn duplicate_across_files_has_one_header_and_two_source_excerpts() {
    let dir = TempDir::new().unwrap();
    for name in ["invoice.lemma", "payment.lemma"] {
        fs::write(dir.path().join(name), "spec invoice\nrule total: 25").unwrap();
    }
    let text = stderr(&dir, &["specs"]);
    assert_eq!(text.matches("[duplicate_spec]").count(), 1, "{text}");
    assert_eq!(text.matches("1 │ spec invoice").count(), 2, "{text}");
    for expected in [
        "invoice.lemma:1:1",
        "payment.lemma:1:1",
        "First declaration",
        "Duplicate declaration",
    ] {
        assert_eq!(text.matches(expected).count(), 1, "{text}");
    }
}

#[test]
fn duplicate_in_one_file_has_one_frame_in_declaration_order() {
    let dir = TempDir::new().unwrap();
    fs::write(
        dir.path().join("fees.lemma"),
        "spec fees\nrule amount: 20\nrule amount: 10",
    )
    .unwrap();
    let text = stderr(&dir, &["show", "fees"]);
    assert_eq!(text.matches("fees.lemma:3:1").count(), 1, "{text}");
    assert!(text.find("2 │ rule amount: 20").unwrap() < text.find("3 │ rule amount: 10").unwrap());
}

#[test]
fn markdown_format_reports_the_real_document_line_and_column() {
    let dir = TempDir::new().unwrap();
    fs::write(
        dir.path().join("guide.md"),
        "Costs in €\r\n\r\n```lemma\r\n\r\n  spec billing\r\n  rule tax: 3 ** 5\r\n```\r\n",
    )
    .unwrap();
    let text = stderr(&dir, &["format", "guide.md"]);
    assert!(text.contains("guide.md:6:16"), "{text}");
    assert!(text.contains("6 │   rule tax: 3 ** 5"), "{text}");
    assert_eq!(text.matches("Expected an expression").count(), 1);
    assert!(!text.contains("volatile"));
}

#[test]
fn parse_error_at_eof_is_visible_even_without_color() {
    let dir = TempDir::new().unwrap();
    fs::write(
        dir.path().join("invoice.lemma"),
        "spec invoice\nrule total:",
    )
    .unwrap();
    for args in [&["specs"][..], &["format", "invoice.lemma"]] {
        let text = stderr(&dir, args);
        assert!(
            text.contains("[parsing] Error: Expected an expression at the end of the document."),
            "{text}"
        );
        assert!(text.contains("invoice.lemma:2:12"), "{text}");
        assert!(text.contains("2 │ rule total:"), "{text}");
        assert!(text.contains("╰─"), "{text}");
    }
}

#[test]
fn shared_imports_report_each_distinct_location_once() {
    let dir = TempDir::new().unwrap();
    fs::write(
        dir.path().join("billing.lemma"),
        "spec pricing\ndata quantity: number\nrule net: quanity * 20\nrule tax: quanity * 4\nspec invoice\nuses pricing\nrule due: pricing.net + pricing.tax",
    ).unwrap();
    let text = stderr(&dir, &["specs"]);
    assert_eq!(text.matches("[unknown_property]").count(), 2, "{text}");
    assert_eq!(text.matches("billing.lemma:3:11").count(), 1, "{text}");
    assert_eq!(text.matches("billing.lemma:4:11").count(), 1, "{text}");
}

#[test]
fn invalid_dates_name_the_argument_without_a_synthetic_file() {
    let dir = TempDir::new().unwrap();
    fs::write(
        dir.path().join("billing.lemma"),
        "spec billing\nrule amount: 25",
    )
    .unwrap();
    for (argument, args) in [
        ("effective", &["show", "billing", "--effective=missing"][..]),
        (
            "effective",
            &[
                "evaluate",
                "billing",
                "--interactive",
                "--effective=missing",
            ],
        ),
        ("now", &["evaluate", "billing", "now=missing"]),
    ] {
        assert_eq!(
            stderr(&dir, args),
            format!("[invalid_argument] Error: {argument}: Expected a selection date.\n")
        );
    }
}

fn json_failure(dir: &TempDir, args: &[&str]) -> serde_json::Value {
    let output = cargo_bin_cmd!("lemma")
        .current_dir(dir.path())
        .args(args)
        .arg("--json")
        .output()
        .unwrap();
    assert!(!output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(
        report["diagnostics"].as_array().unwrap().len(),
        1,
        "{report}"
    );
    report["diagnostics"][0].clone()
}

#[test]
fn json_commands_preserve_source_edits_and_argument_errors() {
    let dir = TempDir::new().unwrap();
    fs::write(
        dir.path().join("pricing.lemma"),
        "spec pricing\ndata quantity: number\nrule total: quanity * 20",
    )
    .unwrap();
    for args in [
        &["evaluate", "pricing"][..],
        &["run", "pricing"],
        &["show", "pricing"],
        &["specs"],
        &["test"],
    ] {
        let issue = json_failure(&dir, args);
        assert_eq!(issue["code"], "unknown_property", "{args:?} {issue}");
        assert_eq!(issue["source"]["line"], 3);
        assert_eq!(issue["suggestions"][0]["replacement"], "quantity");
    }
    let issue = json_failure(&dir, &["evaluate", "pricing", "--unknown"]);
    assert_eq!(issue["code"], "invalid_argument");
    assert_eq!(issue["details"]["path"], "--unknown");
    assert_eq!(issue["message"], "Unknown argument.");
    let typo = json_failure(&dir, &["evaluate", "pricing", "--ruls", "total"]);
    assert_eq!(typo["help"], "Did you mean `--rules`?");
    let output = cargo_bin_cmd!("lemma")
        .current_dir(dir.path())
        .args(["evaluate", "pricing", "--ruls", "total"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    let text = String::from_utf8(output.stderr).unwrap();
    assert_eq!(text.matches("[invalid_argument]").count(), 1, "{text}");
    assert_eq!(text.matches("Did you mean `--rules`?").count(), 1, "{text}");
    let repeated = json_failure(&dir, &["evaluate", "pricing", "--json"]);
    assert_eq!(repeated["message"], "Supply this argument only once.");
}

#[test]
fn json_evaluation_suggests_only_available_names() {
    let dir = TempDir::new().unwrap();
    fs::write(
        dir.path().join("pricing.lemma"),
        "spec pricing\ndata quantity: number\nrule total: quantity * 20",
    )
    .unwrap();
    let issue = json_failure(&dir, &["evaluate", "pricing", "--rules", "totl"]);
    assert_eq!(issue["code"], "unknown_rule", "{issue}");
    assert_eq!(issue["details"]["path"], "totl");
    assert_eq!(issue["details"]["suggestion"], "total");
    let issue = json_failure(&dir, &["evaluate", "pricing", "quanity=5"]);
    assert_eq!(issue["details"]["suggestion"], "quantity", "{issue}");
    for pair in [["quantity=3", "quanity=5"], ["quanity=5", "quantity=3"]] {
        let issue = json_failure(&dir, &["evaluate", "pricing", pair[0], pair[1]]);
        assert_eq!(issue["code"], "unknown_input");
        assert!(issue["help"].is_null(), "{issue}");
    }
    let issue = json_failure(
        &dir,
        &["evaluate", "pricing", "--explain", "--explain-levels", "0"],
    );
    assert_eq!(issue["details"]["path"], "explain_levels", "{issue}");
}
