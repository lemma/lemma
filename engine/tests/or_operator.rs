#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;
const SMALL_STACK: usize = 256 * 1024;

#[test]
fn global_or_truth_veto_and_precedence_semantics() {
    let engine = document::load_ok(
        r#"
spec logical_or
rule blocked: veto "blocked"
rule left_blocked: veto "left blocked"
rule right_blocked: veto "right blocked"
rule true_false: true or false
rule false_false: false or false
rule true_veto: true or blocked
rule false_veto: false or blocked
rule veto_true: blocked or true
rule veto_false: blocked or false
rule first_veto: left_blocked or right_blocked
rule and_binds_tighter: false or true and false
rule left_and_before_or: true and false or true
rule grouped_or: (false or true) and false
"#,
    );
    let response = engine
        .evaluate("logical_or", "2026", "2026", lemma_engine::data! {})
        .unwrap();

    assert!(matches!(
        response["true_false"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert!(matches!(
        response["false_false"].value(),
        Some(lemma_engine::Value::Boolean(false))
    ));
    assert!(matches!(
        response["true_veto"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert!(matches!(
        response["veto_true"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert!(matches!(
        response["and_binds_tighter"].value(),
        Some(lemma_engine::Value::Boolean(false))
    ));
    assert!(matches!(
        response["left_and_before_or"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert!(matches!(
        response["grouped_or"].value(),
        Some(lemma_engine::Value::Boolean(false))
    ));

    for name in ["false_veto", "veto_false"] {
        assert_eq!(
            response[name]
                .violations()
                .first()
                .and_then(|v| v.message.as_deref()),
            Some("blocked"),
            "{name}"
        );
    }
    assert_eq!(
        response["first_veto"]
            .violations()
            .first()
            .and_then(|v| v.message.as_deref()),
        Some("left blocked")
    );
}

#[test]
fn global_or_absorbs_or_propagates_missing_data_in_both_orders() {
    let a = document::evaluate(
        r#"
spec logical_or_missing
data missing_flag: boolean
data expensive: boolean
rule true_expensive: true or expensive
rule false_expensive: false or expensive
rule missing_true: missing_flag or true
rule missing_false: missing_flag or false
"#,
        "logical_or_missing",
    );
    for rule in ["true_expensive", "missing_true"] {
        assert_eq!(a[rule].format(), Some("true"));
        assert!(document::present_paths(&a, rule).is_empty());
    }
    assert_eq!(
        document::present_paths(&a, "false_expensive"),
        ["expensive"]
    );
    assert_eq!(
        document::present_paths(&a, "missing_false"),
        ["missing_flag"]
    );
}

#[test]
fn value_list_compound_predicates_use_global_or_and_and_precedence() {
    let engine = document::load_ok(
        r#"
spec value_predicates
data fares: number list
  -> add 3, 4, 9, 12
data qualifying: number list
  -> add 3, 9, 12
rule selected:
  fares -> where(> 5 or is 3) -> sum
rule selected_then_chained:
  fares -> where(> 5 or is 3) -> where < 10 -> sum
rule nested:
  fares -> where((> 5 and < 10) or is 3) -> sum
rule all_qualifying:
  qualifying -> all(> 5 or is 3)
rule not_all_qualifying:
  fares -> all(> 5 or is 3)
rule any_qualifying:
  fares -> any(> 10 or is 3)
"#,
    );
    let response = engine
        .evaluate("value_predicates", "2026", "2026", lemma_engine::data! {})
        .unwrap();

    assert_eq!(response["selected"], 24);
    assert_eq!(response["selected_then_chained"], 12);
    assert_eq!(response["nested"], 12);
    assert!(matches!(
        response["all_qualifying"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert!(matches!(
        response["not_all_qualifying"].value(),
        Some(lemma_engine::Value::Boolean(false))
    ));
    assert!(matches!(
        response["any_qualifying"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn value_predicate_true_disjunct_absorbs_missing_sibling_for_one_row() {
    let engine = document::load_ok(
        r#"
spec value_predicate_missing
data threshold: number
data fares: number list
  -> add 3
rule selected:
  fares -> where(> threshold or is 3) -> count
"#,
    );
    let response = engine
        .evaluate(
            "value_predicate_missing",
            "2026",
            "2026",
            lemma_engine::data! {},
        )
        .unwrap();
    assert_eq!(response["selected"], 1);
    assert!(response["selected"].open().is_empty());
}

#[test]
fn any_compound_predicate_visits_a_later_vetoed_row() {
    let engine = document::load_ok(
        r#"
spec applicant
data name: text
data adult: boolean
rule eligible: adult
  unless name is "Blocked" then veto "blocked applicant"

spec applications
uses applicant
data applicants: applicant list
  -> add name: "Ready", adult: true
  -> add name: "Blocked", adult: false
rule accepted:
  applicants -> any(eligible or adult)
"#,
    );
    let response = engine
        .evaluate("applications", "2026", "2026", lemma_engine::data! {})
        .unwrap();
    // A successful any is decisive even if a later row has no value.
    assert!(matches!(
        response["accepted"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert!(response["accepted"].violations().is_empty());
    let blocked = response.get("applicants.2.eligible").unwrap();
    let failures = blocked.violations();
    assert_eq!(failures.len(), 1);
    assert_eq!(failures[0].path, "applicants.2.eligible");
    assert_eq!(failures[0].message.as_deref(), Some("blocked applicant"));
}

#[test]
fn instance_predicate_or_evaluates_each_row_once() {
    let engine = document::load_ok(
        r#"
spec person
data name: text
data adult: boolean
data guardian: boolean

spec household
uses person
data people: person list
  -> add name: "Ada", adult: true, guardian: false
  -> add name: "Grace", adult: false, guardian: true
  -> add name: "Edsger", adult: false, guardian: false
rule admitted:
  people -> where(adult or guardian)
rule admitted_count:
  admitted -> count
"#,
    );
    let response = engine
        .evaluate("household", "2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(response["admitted_count"], 2);
}

#[test]
fn compound_predicate_rejects_bare_and_comma_forms() {
    for (predicate, expected) in [
        ("where > 5 or is 3", "where(> 5 or is 3)"),
        ("where(> 5, is 3)", "found ','"),
        ("where(amount > 5, amount is 3)", "takes one argument"),
        ("where()", "expected an expression"),
    ] {
        let error = document::load_err(format!(
            r#"
spec row
data amount: number
spec predicates
uses row
data fares: number list
  -> add 3, 9
data rows: row list
  -> add amount: 3
rule bad:
  {} -> {predicate}
"#,
            if predicate.contains("amount") {
                "rows"
            } else {
                "fares"
            }
        ));
        assert!(
            error.to_ascii_lowercase().contains(expected),
            "{predicate}: expected {expected:?} in error, got: {error}"
        );
    }
}

#[test]
fn value_list_rejects_instance_predicate_form() {
    for predicate in ["where(amount > 5)", "where(amount > 5 or amount is 3)"] {
        let code = format!(
            r#"
spec predicates
data amount: number
data fares: number list
  -> add 3, 9
rule bad:
  fares -> {predicate}
"#
        );
        let error = document::plan_all(&mut lemma_engine::Engine::new(), code.as_str())
            .expect_err("wrong predicate form");
        let lemma_engine::Error::Source(issue) = error else {
            panic!("{error:?}")
        };
        let at = issue.source.unwrap();
        let message = issue.message;
        assert_eq!(message, "expected a list of instances");
        assert_eq!(&code[at.start..at.end], "fares");
    }
}

#[test]
fn instance_list_rejects_value_predicate_form() {
    for (predicate, expected) in [("where(> 5)", "> 5"), ("where(> 5 or is 3)", "is 3")] {
        let code = format!(
            r#"
spec employee
data salary: number
spec payroll
uses employee
data staff: employee list
  -> add salary: 1
rule bad:
  staff -> {predicate}
"#
        );
        let error = document::plan_all(&mut lemma_engine::Engine::new(), code.as_str())
            .expect_err("wrong predicate form");
        let lemma_engine::Error::Source(issue) = error else {
            panic!("{error:?}")
        };
        let at = issue.source.unwrap();
        let message = issue.message;
        assert_eq!(message, "Cannot compare spec instance and number.");
        assert_eq!(&code[at.start..at.end], expected);
    }
}

#[test]
fn nested_command_owns_its_commas_inside_instance_predicate() {
    let engine = document::load_ok(
        r#"
spec rate
data weight: number
data volume: number
data price: number

spec parcel
data amount: number

spec shipping
uses rate
uses parcel
data rates: rate list
  -> key weight, volume
  -> add weight: 1, volume: 2, price: 5
data parcel_weight: number
  -> default 1
data parcel_volume: number
  -> default 2
data parcels: parcel list
  -> add amount: 3
rule kept:
  parcels -> where((rates -> find parcel_weight, parcel_volume).price > 0 or amount is 3)
rule kept_count:
  kept -> count
"#,
    );
    let response = engine
        .evaluate("shipping", "2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(response["kept_count"], 1);
}

#[test]
fn formatter_preserves_logical_precedence_and_predicate_call_form() {
    let source = r#"
spec row
data amount: number
data adult: boolean
data guardian: boolean

spec formatting
uses row
data a: boolean
data b: boolean
data c: boolean
data rows: row list
rule grouped_or: a or b and c
rule forced_parens: (a or b) and c
rule not_call: not (a) or b
rule not_right: a or not b
rule selected: rows -> where((amount > 5 and amount < 10) or amount is 3)
"#;
    let formatted = lemma_engine::formatting::format_source(
        source,
        lemma_engine::parsing::source::SourceType::Volatile,
    )
    .expect("format");
    assert!(formatted.contains("rule grouped_or:"), "{formatted}");
    assert!(formatted.contains("a or b and c"), "{formatted}");
    assert!(formatted.contains("rule forced_parens:"), "{formatted}");
    assert!(formatted.contains("(a or b) and c"), "{formatted}");
    assert!(formatted.contains("not a or b"), "{formatted}");
    assert!(!formatted.contains("not(a) or b"), "{formatted}");
    assert!(formatted.contains("a or not b"), "{formatted}");
    assert!(
        formatted.contains("rows\n    -> where(amount > 5 and amount < 10 or amount is 3)"),
        "{formatted}"
    );
    assert_eq!(
        lemma_engine::formatting::format_source(
            &formatted,
            lemma_engine::parsing::source::SourceType::Volatile
        )
        .expect("reformat"),
        formatted
    );
}

#[test]
fn or_chain_of_many_terms_plans_and_evaluates_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(|| {
            let body = std::iter::repeat_n("false", 20_000)
                .collect::<Vec<_>>()
                .join(" or ");
            let engine = document::load_ok(format!("spec chain\nrule r: {body}\n"));
            let response = engine
                .evaluate("chain", "2026", "2026", lemma_engine::data! {})
                .unwrap();
            assert_eq!(response["r"].format(), Some("false"));
        })
        .expect("spawn small-stack thread")
        .join()
        .expect("test body must not panic");
}

#[test]
fn true_or_explanation_peels_to_the_deciding_disjunct() {
    let engine = document::load_ok(
        r#"
spec explain_or
data a: boolean
data b: boolean
rule r: a or b
"#,
    );
    let response = engine
        .evaluate("explain_or", "2026", "2026", lemma_engine::data! {"a":true})
        .expect("evaluate");
    assert_eq!(response["r"].format(), Some("true"));
    let graph = response["r"].explain();
    assert_eq!(graph.root().expect("or").reads.len(), 1);
    assert_eq!(graph.to_string(), "r: true\n└─ a or b\n   └─ a: true");
}

#[test]
fn false_or_explanation_lists_operands() {
    let engine = document::load_ok(
        r#"
spec explain_or_false
data a: boolean
data b: boolean
rule r: a or b
"#,
    );
    let response = engine
        .evaluate(
            "explain_or_false",
            "2026",
            "2026",
            lemma_engine::data! {"a":false,"b":false},
        )
        .expect("evaluate");
    assert_eq!(response["r"].format(), Some("false"));
    let graph = response["r"].explain();
    assert_eq!(graph.root().expect("or").reads.len(), 2);
    assert_eq!(
        graph.to_string(),
        "r: false\n└─ a or b\n   ├─ a: false\n   └─ b: false"
    );
}

#[test]
fn bare_not_before_or_negates_one_operand() {
    let answer = document::evaluate(
        r#"
spec prefix
rule bare_or: not true or true
rule grouped_or: not(true or true)
rule bare_and: not false and false
rule cross: false and not true or true
"#,
        "prefix",
    );
    assert_eq!(answer["bare_or"].format(), Some("true"));
    assert_eq!(answer["grouped_or"].format(), Some("false"));
    assert_eq!(answer["bare_and"].format(), Some("false"));
    assert_eq!(answer["cross"].format(), Some("true"));
}

#[test]
fn date_relative_suffix_then_or_parses() {
    let engine = document::load_ok(
        r#"
spec dates
uses lemma units
data x: boolean
rule r: now in past 3 day or x
"#,
    );
    let response = engine
        .evaluate(
            "dates",
            "2026",
            "2026-03-07",
            lemma_engine::data! {"x": true, },
        )
        .unwrap();
    assert!(matches!(
        response["r"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn unless_condition_accepts_or() {
    let engine = document::load_ok(
        r#"
spec grant
data a: boolean
data b: boolean
rule r: 0
  unless a or b then 1
"#,
    );
    let response = engine
        .evaluate(
            "grant",
            "2026",
            "2026",
            lemma_engine::data! {"a": false, "b": true},
        )
        .unwrap();
    assert_eq!(response["r"], 1);
}

#[test]
fn unless_equality_or_still_evaluates_without_dispatch_peel() {
    let engine = document::load_ok(
        r#"
spec grant
data x: number
data y: number
rule r: 0
  unless x is 1 or y is 2 then 1
"#,
    );
    let response = engine
        .evaluate(
            "grant",
            "2026",
            "2026",
            lemma_engine::data! {"x": 0, "y": 2},
        )
        .unwrap();
    assert_eq!(response["r"], 1);
}

#[test]
fn or_is_reserved_in_any_case() {
    for name in ["or", "OR", "Or"] {
        let error = document::load_err(format!(
            r#"
spec reserved
data {name}: boolean
"#
        ));
        assert!(
            error.to_ascii_lowercase().contains("or"),
            "{name}: expected reserved-keyword error, got: {error}"
        );
    }
}

#[test]
fn unless_or_false_does_not_drop_the_other_operand() {
    let a = document::evaluate(
        r#"
spec unless_or
data flag: boolean
rule r: 0
  unless flag or false then 1
"#,
        "unless_or",
    );
    assert_eq!(document::present_paths(&a, "r"), ["flag"]);
}

#[test]
fn unless_and_false_drops_the_arm() {
    let engine = document::load_ok(
        r#"
spec unless_and
data flag: boolean
rule r: 0
  unless flag and false then 1
"#,
    );
    let missing = engine
        .evaluate("unless_and", "2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(missing["r"], 0);
}

#[test]
fn show_wire_uses_or_with_nested_and_operands() {
    use lemma_engine::parsing::{ExpressionKind, LogicalConnective};
    let plan = document::load_ok(
        r#"
spec show_or
data a: boolean
data b: boolean
data c: boolean
rule decision: a or b and c
"#,
    )
    .plan("show_or")
    .unwrap();
    let expr = &plan.show("2026").unwrap().declaration.rules[0].expression;
    let ExpressionKind::Logical {
        connective: LogicalConnective::Or,
        steps,
        ..
    } = expr.table.kind(expr.root)
    else {
        panic!("expected or")
    };
    assert_eq!(steps.len(), 1);
    let ExpressionKind::Logical {
        connective: LogicalConnective::And,
        steps,
        ..
    } = expr.table.kind(steps[0].operand)
    else {
        panic!("expected nested and")
    };
    assert_eq!(steps.len(), 1);
}
