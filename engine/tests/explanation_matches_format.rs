#![cfg(feature = "compiler")]

//! Explanation text uses the source formatter's spelling: `items -> sum cost`,
//! not a second printer's `items -> sum(cost)`.

#[path = "support/document.rs"]
pub mod document;

use lemma_engine::{
    data, formatting::format_source, parsing::source::SourceType, Data, InputValue, Outcome,
};

const LINES: &str = r#"
spec line
data qty: number
data cost: number
rule subtotal: qty * cost
"#;

const RATES: &str = r#"
spec freight_rate
data weight: measure
  -> unit kilogram: 1.00
data volume: measure
  -> unit liter: 1.00
data band: weight range
data volume_band: volume range
data price: measure
  -> unit eur: 1.00
"#;

fn order_spec(body: &str) -> String {
    format!(
        r#"{LINES}
spec order
uses line
data items: line list
  -> with qty: 2, cost: 3
  -> with qty: 1, cost: 4
data n: 1
data flag: false
data fares: number list
  -> with 89, 120, 64
rule out:
  {body}
"#
    )
}

fn freight_spec(body: &str) -> String {
    format!(
        r#"{RATES}
spec order
uses freight_rate
data rates: freight_rate list
  -> key band, volume_band
  -> with band: 0 kilogram...5 kilogram, volume_band: 0 liter...2 liter, price: 6.95 eur
data parcel_weight: freight_rate.weight
data parcel_volume: freight_rate.volume
rule out:
  {body}
"#
    )
}

/// The formatted `rule out:` body line and its `unless` conditions.
fn formatted_out(code: &str) -> (String, Vec<String>) {
    let formatted = format_source(code, SourceType::Volatile).expect("spec must format");
    let mut lines = formatted
        .lines()
        .skip_while(|line| line.trim() != "rule out:")
        .skip(1);
    let body = lines
        .next()
        .unwrap_or_else(|| panic!("no body after `rule out:` in:\n{formatted}"))
        .trim()
        .to_string();
    let conditions = lines
        .take_while(|line| line.starts_with("  unless "))
        .map(|line| {
            let clause = line.trim().strip_prefix("unless ").expect("unless line");
            let (condition, _) = clause
                .split_once(" then ")
                .unwrap_or_else(|| panic!("single-line unless clause expected: {line}"));
            condition.trim().to_string()
        })
        .collect();
    (body, conditions)
}

fn evaluate_out(code: &str, data: Data) -> Outcome {
    document::load_ok(code)
        .evaluate(
            "order",
            "2026-03-07T12:00:00Z",
            "2026-03-07T12:00:00Z",
            data,
        )
        .expect("evaluation must succeed")
        .get("out")
        .expect("out in answer")
}

fn assert_body_matches_format(code: &str, data: Data) {
    let (body, _) = formatted_out(code);
    let outcome = evaluate_out(code, data);
    assert_eq!(
        outcome.explain().body(),
        body,
        "explanation body must equal formatted source"
    );
}
#[test]
fn reductions_match_format() {
    for body in [
        "items -> sum cost",
        "items -> sum(cost * 2)",
        "(items -> sum cost) * 2",
        "2 * (items -> sum cost)",
        "items -> avg cost",
        "items -> min cost",
        "items -> max cost",
        "items -> product cost",
        "fares -> sum",
    ] {
        assert_body_matches_format(&order_spec(body), Data::new());
    }
}

#[test]
fn reduction_bare_form_is_source_form() {
    let outcome = evaluate_out(&order_spec("items -> sum cost"), Data::new());
    assert_eq!(outcome.explain().body(), "items -> sum cost");
    let formatted = outcome.explain().to_string();
    assert_eq!(formatted.lines().nth(1), Some("└─ items -> sum cost"));
}

#[test]
fn row_rule_arguments_match_format() {
    for body in [
        "items -> sum subtotal",
        "items -> max subtotal",
        "items -> where subtotal > 3 -> count",
        "items -> sort subtotal desc -> count",
        "(items -> sum subtotal) * 2",
    ] {
        assert_body_matches_format(&order_spec(body), Data::new());
    }
}

#[test]
fn sort_matches_format() {
    for body in [
        "(items -> sort cost desc -> first).qty",
        "items -> sort(cost * 2) desc -> count",
        "fares -> sort desc -> first",
    ] {
        assert_body_matches_format(&order_spec(body), Data::new());
    }
}

#[test]
fn predicates_match_format() {
    for body in [
        "items -> any cost > 3",
        "items -> all cost > 0",
        "items -> where cost > 3 -> count",
        "items -> any(cost > 3 and qty > 1)",
        "items -> where(cost > 3 and qty > 1) -> count",
        "fares -> where >= 100 -> count",
        "fares -> any(>= n + 1)",
    ] {
        assert_body_matches_format(&order_spec(body), Data::new());
    }
}

#[test]
fn top_and_find_match_format() {
    for body in [
        "items -> top 1 -> count",
        "items -> top n -> count",
        "fares -> find 2",
        "fares -> find(n + 1)",
    ] {
        assert_body_matches_format(&order_spec(body), Data::new());
    }
}

#[test]
fn find_with_keys_matches_format() {
    let data = data! {
        "parcel_weight": InputValue::Amount(1.into(), "kilogram".into()),
        "parcel_volume": InputValue::Amount(1.into(), "liter".into()),
    };
    let freight = freight_spec("(rates -> find parcel_weight, parcel_volume).price");
    let (body, _) = formatted_out(&freight);
    let result = evaluate_out(&freight, data.clone());
    assert_eq!(result.format(), Some("6.95 eur"));
    assert_eq!(result.explain().body(), body);
    let single_range = freight
        .replace("volume_band: volume range", "volume_band: volume")
        .replace("0 liter...2 liter", "1 liter");
    let (body, _) = formatted_out(&single_range);
    let result = evaluate_out(&single_range, data);
    assert_eq!(result.format(), Some("6.95 eur"));
    assert_eq!(result.explain().body(), body);
}

#[test]
fn math_prefix_matches_format() {
    for body in [
        "sqrt(n) * 2",
        "(sqrt n) * (sqrt n)",
        "2 * sqrt n",
        "sqrt(n + 1)",
    ] {
        assert_body_matches_format(&order_spec(body), Data::new());
    }
}

#[test]
fn binary_operands_use_precedence_and_preserve_command_and_not_grouping() {
    for (body, expected) in [
        ("(sqrt n) * (sqrt n)", "sqrt n * sqrt n"),
        ("2 * sqrt n", "2 * sqrt n"),
        ("2 * (items -> sum cost)", "2 * (items -> sum cost)"),
        ("(items -> sum cost) > 5", "items -> sum(cost) > 5"),
        ("items -> sum cost", "items -> sum cost"),
        ("sqrt n", "sqrt n"),
        ("n > 0 and not flag", "n > 0 and not flag"),
        ("(not flag) and n > 0", "not(flag) and n > 0"),
    ] {
        let code = order_spec(body);
        let (formatted, _) = formatted_out(&code);
        assert_eq!(formatted, expected, "format of `{body}`");
        assert_eq!(evaluate_out(&code, Data::new()).explain().body(), expected);
    }
}

#[test]
fn unless_condition_matches_format() {
    let code = order_spec("0\n  unless items -> sum(cost) > 5 then 1");
    let (_, conditions) = formatted_out(&code);
    let [condition] = conditions.as_slice() else {
        panic!("one unless condition expected, got {conditions:?}");
    };
    let outcome = evaluate_out(&code, Data::new());
    let graph = outcome.explain();
    assert_eq!(graph.body(), "1");
    let choice = graph.root().expect("out choice");
    assert_eq!(choice.member.as_deref(), Some("out"));
    assert_eq!(choice.op, "choose");
    let reads = choice
        .reads
        .iter()
        .map(|&id| graph[id].expression())
        .collect::<Vec<_>>();
    assert_eq!(reads, [condition.as_str(), "1"]);
}

#[test]
fn imported_reduction_qualifies_the_list_and_outer_member_only() {
    let source = r#"
spec line
data qty: number
data cost: number

spec order
uses line
data items: line list
  -> with qty: 2, cost: 3
data surcharge: 1
rule total: items -> sum (qty * items.cost + surcharge)

spec invoice
uses order
rule amount: order.total
"#;
    let answer = document::evaluate(source, "invoice");
    assert_eq!(answer["amount"], 7);
    let total = answer["amount"]
        .explain()
        .iter()
        .find(|step| step.path() == "order.total")
        .expect("imported total");
    assert_eq!(
        total.body().as_deref(),
        Some("order.items -> sum(qty * items.cost + order.surcharge)")
    );
}
