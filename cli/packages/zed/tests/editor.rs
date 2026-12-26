//! Run the shipped Zed queries against the same source opened by the CLI LSP test.
use std::process::Command;

fn captures(query: &str) -> Vec<(String, String)> {
    let output = Command::new("tree-sitter")
        .args([
            "query",
            "--config-path",
            "tests/tree-sitter.json",
            "--grammar-path",
            "grammars/tree-sitter-lemma",
            query,
            "../../tests/integrations/fixtures_zed_overtime.lemma",
        ])
        .output()
        .expect("tree-sitter must be installed by the dev shell");
    assert!(
        output.status.success() && output.stderr.is_empty(),
        "{output:?}"
    );
    // The pinned tree-sitter CLI prints one line per capture, including its range.
    String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .filter_map(|line| line.trim_start().strip_prefix("capture: "))
        .map(|line| {
            let (_, capture) = line.split_once(" - ").unwrap();
            let (kind, range) = capture.split_once(", start: ").unwrap();
            let (_, text) = range.split_once(", text: ").unwrap();
            (kind.to_owned(), text.trim_matches('`').to_owned())
        })
        .collect()
}

#[test]
fn overtime_outline_and_highlights() {
    let outline = captures("languages/lemma/outline.scm");
    let expected = [
        ("book", "@payroll/contracts"),
        ("spec", "shift"),
        ("data", "hours"),
        ("spec", "timesheet"),
        ("spec", "overtime"),
        ("meta", "directive"),
        ("Rule", "overtime_hours"),
        ("rule", "shift_start"),
        ("rule", "tolerance"),
    ]
    .into_iter()
    .flat_map(|(keyword, name)| {
        [
            ("item".into(), format!("{keyword} {name}")),
            ("context".into(), keyword.into()),
            ("name".into(), name.into()),
        ]
    })
    .collect::<Vec<(String, String)>>();
    assert_eq!(outline, expected);

    let highlights = captures("languages/lemma/highlights.scm");
    for (kind, text) in [
        ("namespace", "@payroll/contracts"),
        ("type", "overtime"),
        ("property", "hours"),
        ("property", "directive"),
        ("keyword", "Rule"),
        ("function", "overtime_hours"),
        ("keyword", "with"),
        ("variable", "employee"),
        ("punctuation", "."),
        ("keyword.control", "unless"),
        ("keyword.control", "then"),
        ("constant", "2026-01-01T09:30:00+01:00"),
        ("constant", "08:30:00Z"),
        ("number", "1.5e-6"),
    ] {
        assert!(
            highlights.contains(&(kind.into(), text.into())),
            "missing @{kind} for {text}: {highlights:?}"
        );
    }
}
