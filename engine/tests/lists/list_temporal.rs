//! Pinned vs unpinned row spec bodies; source rows follow the consumer.

use crate::document;

use crate::lists::*;
#[test]
fn pinned_row_spec_body_applies_to_source_and_evaluate_data_rows() {
    let engine = load_files(&[
        (
            "employee.lemma",
            r#"
spec employee 2024-01-01
data name: text
data salary: number
rule bonus:
  salary * 10%

spec employee 2025-01-01
data name: text
data salary: number
rule bonus:
  salary * 20%
"#,
        ),
        (
            "payroll.lemma",
            r#"
spec payroll
uses employee 2024
data staff: employee list
  -> add name: "Ada", salary: 100
rule source_bonus:
  (staff -> first).bonus
rule evaluate_bonus:
  (staff -> last).bonus
"#,
        ),
    ]);
    let response = engine
        .evaluate(
            "payroll",
            &crate::temporal::date(2026, 1, 1),
            &crate::temporal::date(2026, 1, 1),
            data([(
                "staff",
                InputValue::Rows(vec![
                    data([
                        ("name", InputValue::Text("Ada".into())),
                        ("salary", InputValue::Integer(100)),
                    ]),
                    data([
                        ("name", InputValue::Text("Grace".into())),
                        ("salary", InputValue::Integer(100)),
                    ]),
                ]),
            )]),
        )
        .unwrap();
    assert_eq!(value(&response, "source_bonus"), "10");
    assert_eq!(value(&response, "evaluate_bonus"), "10");
}

#[test]
fn unpinned_row_spec_follows_consumer_slice() {
    let engine = load_files(&[
        (
            "employee.lemma",
            r#"
spec employee 2024-01-01
data name: text
data salary: number
rule bonus:
  salary * 10%

spec employee 2025-01-01
data name: text
data salary: number
rule bonus:
  salary * 20%
"#,
        ),
        (
            "payroll.lemma",
            r#"
spec payroll 2024-01-01
uses employee
data staff: employee list
  -> add name: "Ada", salary: 100
rule source_bonus:
  (staff -> first).bonus
"#,
        ),
    ]);
    let response = engine
        .evaluate(
            "payroll",
            &crate::temporal::date(2025, 6, 1),
            &crate::temporal::date(2025, 6, 1),
            Data::new(),
        )
        .unwrap();
    assert_eq!(value(&response, "source_bonus"), "20");
}

#[test]
fn source_rows_change_through_consumer_temporal_rows() {
    let engine = load_files(&[(
        "payroll.lemma",
        r#"
spec employee
data name: text

spec payroll 2024-01-01
uses employee
data staff: employee list
  -> add name: "Ada"
rule first_name:
  (staff -> first).name

spec payroll 2025-01-01
uses employee
data staff: employee list
  -> add name: "Grace"
rule first_name:
  (staff -> first).name
"#,
    )]);
    let in_2024 = engine
        .evaluate(
            "payroll",
            &crate::temporal::date(2024, 6, 1),
            &crate::temporal::date(2024, 6, 1),
            Data::new(),
        )
        .unwrap();
    let in_2025 = engine
        .evaluate(
            "payroll",
            &crate::temporal::date(2025, 6, 1),
            &crate::temporal::date(2025, 6, 1),
            Data::new(),
        )
        .unwrap();
    assert_eq!(value(&in_2024, "first_name"), "Ada");
    assert_eq!(value(&in_2025, "first_name"), "Grace");
}

#[test]
fn unpinned_consumer_rejects_row_spec_interface_change() {
    let err = document::files_planning_error(&[
        (
            "employee.lemma",
            r#"
spec employee 2024-01-01
data name: text
data salary: number

spec employee 2025-01-01
data name: text
data pay: number
"#,
        ),
        (
            "payroll.lemma",
            r#"
spec payroll
uses employee
data staff: employee list
  -> add name: "Ada", salary: 1
"#,
        ),
    ]);
    assert_eq!(&err, "payroll.lemma:14..27: 'payroll' depends on 'employee', but 'payroll' has no effective date and the first 'employee' starts at 2024-01-01. Give 'payroll' an effective_from on or after 2024-01-01, or add a 'employee' without effective_from.");
}
