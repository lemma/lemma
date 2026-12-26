#![cfg(feature = "compiler")]

use lemma_engine::{
    data, Answer, Data, Engine, Explanation,
    InputValue::{Amount, Permille},
    Outcome, Requirement,
};
use rust_decimal::Decimal;

fn evaluate(source: &str, spec: &str, inputs: Data) -> Answer {
    let mut engine = Engine::new();
    engine.load(source).unwrap();
    engine
        .evaluate(spec, "2026-03-07", "2026-03-07", inputs)
        .unwrap()
}

fn step<'a>(graph: &'a [Explanation], expression: &str) -> &'a Explanation {
    graph
        .iter()
        .rev()
        .find(|step| step.expression() == expression)
        .unwrap_or_else(|| {
            panic!(
                "missing expression {expression:?} in {:?}",
                graph.iter().map(|s| s.expression()).collect::<Vec<_>>()
            )
        })
}

fn assert_result(outcome: &Outcome, name: &str, expected: &str) {
    let graph = outcome.explain();
    let root = graph.last().expect("root");
    assert_eq!(root.member.as_deref(), Some(name));
    assert_eq!(root.format(), Some(expected));
    assert_eq!(outcome.format(), Some(expected));
    assert!(root.violations().is_empty());
}

fn assert_binary(
    graph: &[Explanation],
    expression: &str,
    op: &str,
    left: &str,
    right: &str,
    result: &str,
) {
    let operation = step(graph, expression);
    assert_eq!(operation.op, op);
    assert_eq!(operation.format(), Some(result));
    assert_eq!(
        operation
            .reads
            .iter()
            .map(|&i| graph[i].expression())
            .collect::<Vec<_>>(),
        [left, right]
    );
}

fn assert_reference(graph: &[Explanation], name: &str, display: &str) {
    let reference = step(graph, name);
    let &[target] = reference.reads.as_slice() else {
        panic!("expected a single reference to {name}")
    };
    let member = &graph[target];
    assert_eq!(member.member.as_deref(), Some(name));
    assert_eq!(member.format(), Some(display));
    assert_eq!(reference.format(), Some(display));
}

fn assert_literals(graph: &[Explanation], literals: &[&str]) {
    for &literal in literals {
        let leaf = step(graph, literal);
        assert!(leaf.reads.is_empty(), "literal {literal}");
        assert_eq!(leaf.format(), Some(literal));
    }
}

fn assert_json(outcome: &Outcome) {
    let graph = outcome.explain();
    let json = serde_json::to_value(graph).unwrap();
    assert_eq!(json["body"], graph.body());
    let steps = json["steps"].as_array().expect("steps");
    assert_eq!(steps.len(), graph.len());
    for (serialized, step) in steps.iter().zip(graph.iter()) {
        assert_eq!(serialized["op"], step.op);
        assert_eq!(serialized["expression"], step.expression());
        assert_eq!(
            serialized["reads"],
            serde_json::to_value(&step.reads).unwrap()
        );
        assert_eq!(
            serialized["formatted"],
            serde_json::to_value(step.format()).unwrap()
        );
    }
}

fn assert_failed_base(body: &str, left: &str) {
    let source = format!(
        r#"
spec demo
data age: number
rule base: veto "no rate"
  unless age < 70 then 10
rule main: {body}
"#
    );
    let answer = evaluate(&source, "demo", data! {"age":80});
    let graph = answer["main"].explain();
    assert_eq!(graph.body(), body);
    let root = graph.last().expect("main");
    let &[lhs, rhs] = root.reads.as_slice() else {
        panic!("both operands required")
    };
    assert_eq!(graph[lhs].expression(), left);
    assert_eq!(graph[lhs].format(), Some(left));
    let mut reference = &graph[rhs];
    if body == "50 in 0...base" {
        assert_eq!(reference.expression(), "0...base");
        let &[lo, hi] = reference.reads.as_slice() else {
            panic!("range endpoints")
        };
        assert_eq!(graph[lo].expression(), "0");
        reference = &graph[hi];
    }
    assert_eq!(reference.expression(), "base");
    let &[index] = reference.reads.as_slice() else {
        panic!("base reference")
    };
    assert_eq!(graph[index].member.as_deref(), Some("base"));
    for step in [root, reference, &graph[index]] {
        assert!(step.value().is_none());
        let [cause] = step.violations() else {
            panic!("expected a single violation")
        };
        assert_eq!(cause.requirement, Requirement::Stated);
        assert_eq!(cause.message.as_deref(), Some("no rate"));
    }
    for literal in [left, "0"] {
        assert!(!graph
            .to_string()
            .lines()
            .any(|line| line.trim_start() == format!("├─ {literal}")
                || line.trim_start() == format!("└─ {literal}")));
    }
}

#[test]
fn explanation_pure_literal_divide_keeps_json_omits_ascii() {
    let answer = evaluate(
        r#"
spec t
rule dep: 5 / 2
"#,
        "t",
        data! {},
    );
    let result = &answer["dep"];
    let graph = result.explain();
    assert_result(result, "dep", "2.5");
    assert_eq!(graph.body(), "5 / 2");
    assert_binary(graph, "5 / 2", "div", "5", "2", "2.5");
    assert_literals(graph, &["5", "2"]);
    assert_json(result);
    assert_eq!(
        graph.to_string(),
        "dep: 2.5
└─ 5 / 2"
    );
}

#[test]
fn explanation_mixed_divide_keeps_data_and_literal_json_omits_literal_ascii() {
    let answer = evaluate(
        r#"
spec t
data n: 10
rule out: n / 2
"#,
        "t",
        data! {},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "5");
    assert_eq!(graph.body(), "n / 2");
    assert_binary(graph, "n / 2", "div", "n", "2", "5");
    assert_literals(graph, &["2"]);
    assert_reference(graph, "n", "10");
    assert_json(result);
    assert_eq!(
        graph.to_string(),
        "out: 5
└─ n / 2
   └─ n: 10"
    );
}

#[test]
fn explanation_product_literal_kept_in_json_omitted_in_ascii() {
    let answer = evaluate(
        r#"
spec t
data labor: 100
rule surcharge: labor * 25%
"#,
        "t",
        data! {},
    );
    let result = &answer["surcharge"];
    let graph = result.explain();
    assert_result(result, "surcharge", "25");
    assert_eq!(graph.body(), "labor * 25%");
    assert_binary(graph, "labor * 25%", "mul", "labor", "25%", "25");
    assert_reference(graph, "labor", "100");
    assert_eq!(step(graph, "25%").format(), Some("25%"));
    assert_json(result);
    assert_eq!(
        graph.to_string(),
        "surcharge: 25
└─ labor * 25%
   └─ labor: 100"
    );
}

#[test]
fn explanation_comparison_right_veto_compose() {
    assert_failed_base("100 > base", "100");
}

#[test]
fn explanation_range_literal_right_veto_compose() {
    assert_failed_base("0...base", "0");
}

#[test]
fn explanation_range_containment_right_veto_compose() {
    assert_failed_base("50 in 0...base", "50");
}

#[test]
fn explanation_unless_default_matched() {
    let answer = evaluate(
        r#"
spec t
data x: text -> option "a" -> option "b"
rule out: 1 unless x is "b" then 2
"#,
        "t",
        data! {"x":"a"},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "1");
    assert_eq!(graph.body(), "1");
    assert_reference(graph, "x", "a");
    assert!(graph.iter().all(|s| s.expression() != "2"));
    assert_eq!(graph.to_string(), "out: 1\n└─ x: a");
}

#[test]
fn explanation_compose_with_data_operands() {
    let answer = evaluate(
        r#"
spec t
data money: measure -> unit eur: 1
data price: 100 eur
data quantity: number
data q: 3
rule total: price * q
"#,
        "t",
        data! {},
    );
    let result = &answer["total"];
    let graph = result.explain();
    assert_result(result, "total", "300 eur");
    assert_eq!(graph.body(), "price * q");
    assert_binary(graph, "price * q", "mul", "price", "q", "300 eur");
    assert_reference(graph, "price", "100 eur");
    assert_reference(graph, "q", "3");
}

#[test]
fn explanation_rule_addition_expands_both_rules() {
    let answer = evaluate(
        r#"
spec t
data n: number
data x: 5
rule base: x * 2
rule a: base + 1
rule b: a + base
"#,
        "t",
        data! {},
    );
    let result = &answer["b"];
    let graph = result.explain();
    assert_result(result, "b", "21");
    assert_eq!(graph.body(), "a + base");
    assert_binary(graph, "a + base", "add", "a", "base", "21");
    assert_binary(graph, "base + 1", "add", "base", "1", "11");
    assert_binary(graph, "x * 2", "mul", "x", "2", "10");
    assert_literals(graph, &["1", "2"]);
    assert_reference(graph, "x", "5");
    assert_reference(graph, "a", "11");
    assert_reference(graph, "base", "10");
}

#[test]
fn explanation_veto_missing_data() {
    let answer = evaluate(
        r#"
spec t
data n: number
rule out: n * 2
"#,
        "t",
        data! {},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_eq!(graph.body(), "n * 2");
    let root = graph.last().unwrap();
    assert_eq!(root.op, "mul");
    let &[lhs, rhs] = root.reads.as_slice() else {
        panic!("both operands required")
    };
    assert_eq!(graph[lhs].expression(), "n");
    assert_eq!(graph[rhs].expression(), "2");
    assert_literals(graph, &["2"]);
    let &[n] = graph[lhs].reads.as_slice() else {
        panic!("n reference")
    };
    assert_eq!(graph[n].member.as_deref(), Some("n"));
    for step in [root, &graph[lhs], &graph[n]] {
        assert!(step.value().is_none());
        let [cause] = step.violations() else {
            panic!("single violation")
        };
        assert_eq!(cause.path, "n");
        assert_eq!(cause.requirement, Requirement::Present);
    }
    assert_eq!(
        graph.to_string(),
        "out: Required data 'n' was not provided.
└─ n * 2
   └─ n: Required data 'n' was not provided."
    );
}

#[test]
fn explanation_always_built_by_engine() {
    let answer = evaluate(
        r#"
spec t
data n: number
data x: 5
rule out: x + 1
"#,
        "t",
        data! {},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "6");
    assert_eq!(graph.body(), "x + 1");
    assert_json(result);
}

#[test]
fn explanation_json_compact_for_net_salary() {
    let answer = evaluate(
        include_str!("fixtures/nl/tax/net_salary.lemma"),
        "net_salary",
        data! {"gross_salary":Amount(5000.into(),"eur".into()),"pay_period":"month"},
    );
    let graph = answer["net_salary"].explain();
    assert_eq!(graph.last().unwrap().member.as_deref(), Some("net_salary"));
    let lines = serde_json::to_string_pretty(graph).unwrap().lines().count();
    assert!(lines < 6000, "net_salary explanation grew to {lines} lines");
}

#[test]
fn explanation_logical_and_in_body() {
    let answer = evaluate(
        r#"
spec t
data contract_start: 2020-01-01
data contract_end: 2030-01-01
data current_date: 2025-01-01
rule active: current_date >= contract_start and current_date <= contract_end
"#,
        "t",
        data! {},
    );
    let result = &answer["active"];
    let graph = result.explain();
    assert_eq!(
        graph.body(),
        "current_date >= contract_start and current_date <= contract_end"
    );
    assert_result(result, "active", "true");
    assert_reference(graph, "current_date", "2025-01-01");
    assert_reference(graph, "contract_start", "2020-01-01");
    assert_reference(graph, "contract_end", "2030-01-01");
}

#[test]
fn explanation_unit_conversion() {
    let answer = evaluate(
        r#"
spec t
data weight: measure -> unit kg: 1 -> unit gram: 0.001
data w: 2 kg
rule in_grams: w as gram
"#,
        "t",
        data! {},
    );
    let result = &answer["in_grams"];
    let graph = result.explain();
    assert_result(result, "in_grams", "2000 gram");
    assert_eq!(graph.body(), "w as gram");
    assert_eq!(graph.root().unwrap().op, "conversion");
    assert_reference(graph, "w", "2 kg");
    assert!(graph
        .to_string()
        .lines()
        .any(|line| line.ends_with("1 gram is 0.001 kg")));
    assert_eq!(graph.last().unwrap().reads.len(), 1);
}

#[test]
fn zero_conversion_explains_the_declared_scale() {
    let answer = evaluate(
        "spec freight
data mass: measure -> unit kg: 1 -> unit gram: 0.001
data empty_load: 0 gram
rule weight: empty_load as kg",
        "freight",
        data! {},
    );
    let result = &answer["weight"];
    assert_result(result, "weight", "0 kg");
    let graph = result.explain();
    assert_eq!(graph.root().unwrap().op, "conversion");
    assert!(graph
        .to_string()
        .lines()
        .any(|line| line.ends_with("1 kg is 1000 gram")));
}

#[test]
fn explanation_money_product_keeps_caller_unit_on_data_and_rule() {
    let answer = evaluate(
        r#"
spec sales
data money: measure
  -> unit eur: 1
  -> unit cny: 0.13
data cost_delivered: money
data total_markup_pct: 15%
rule final_sales_price: cost_delivered * (100% + total_markup_pct)
rule cost_in_cny: cost_delivered as cny
"#,
        "sales",
        data! {"cost_delivered":Amount(Decimal::new(55321,2).into(),"cny".into())},
    );
    let result = &answer["final_sales_price"];
    let graph = result.explain();
    assert_result(result, "final_sales_price", "636.1915 cny");
    assert_binary(
        graph,
        "cost_delivered * (100% + total_markup_pct)",
        "mul",
        "cost_delivered",
        "100% + total_markup_pct",
        "636.1915 cny",
    );
    assert_reference(graph, "cost_delivered", "553.21 cny");
    assert_reference(graph, "total_markup_pct", "15%");
    assert!(graph.iter().all(|step| step.op != "conversion"));
    for outcome in [result, &answer["cost_delivered"]] {
        assert!(outcome.amount_in("eur").is_some());
        assert!(outcome.amount_in("cny").is_some());
    }
    let formatted = graph.to_string();
    assert_eq!(
        formatted.lines().next(),
        Some("final_sales_price: 636.1915 cny")
    );
    assert!(formatted
        .lines()
        .any(|line| line.ends_with("cost_delivered: 553.21 cny")));
    assert_result(&answer["cost_in_cny"], "cost_in_cny", "553.21 cny");
    let conversion = answer["cost_in_cny"].explain();
    assert_eq!(conversion.body(), "cost_delivered as cny");
    assert_eq!(conversion.root().unwrap().op, "conversion");
}

#[test]
fn explanation_money_product_keeps_caller_eur_when_input_is_eur() {
    let answer = evaluate(
        r#"
spec sales
data money: measure
  -> unit eur: 1
  -> unit cny: 0.13
data cost_delivered: money
data total_markup_pct: 15%
rule final_sales_price: cost_delivered * (100% + total_markup_pct)
"#,
        "sales",
        data! {"cost_delivered":Amount(Decimal::new(7192,2).into(),"eur".into())},
    );
    let result = &answer["final_sales_price"];
    let graph = result.explain();
    assert_result(result, "final_sales_price", "82.708 eur");
    assert_binary(
        graph,
        "cost_delivered * (100% + total_markup_pct)",
        "mul",
        "cost_delivered",
        "100% + total_markup_pct",
        "82.708 eur",
    );
    assert_reference(graph, "cost_delivered", "71.92 eur");
}

#[test]
fn explain_parameter_gates_explanation_build() {
    let answer = evaluate(
        r#"
spec t
data x: text -> option "a" -> option "b"
rule out: 1 unless x is "b" then 2
"#,
        "t",
        data! {"x":"a"},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert!(std::ptr::eq(graph, result.explain()));
    assert_result(result, "out", "1");
    assert_reference(graph, "x", "a");
}

#[test]
fn explanation_nary_sum_is_compose_add_with_sibling_operands() {
    let answer = evaluate(
        r#"
spec t
data a: 1
data b: 2
data c: 3
rule out: a + b + c
"#,
        "t",
        data! {},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "6");
    assert_eq!(graph.body(), "a + b + c");
    assert_binary(graph, "a + b + c", "add", "a + b", "c", "6");
    assert_binary(graph, "a + b", "add", "a", "b", "3");
    assert_reference(graph, "a", "1");
    assert_reference(graph, "b", "2");
    assert_reference(graph, "c", "3");
    assert_eq!(
        graph.to_string(),
        "out: 6
└─ a + b + c
   ├─ a: 1
   ├─ b: 2
   └─ c: 3"
    );
}

#[test]
fn explanation_nary_product_is_compose_multiply_with_sibling_operands() {
    let answer = evaluate(
        r#"
spec t
data a: 2
data b: 3
data c: 5
rule out: a * b * c
"#,
        "t",
        data! {},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "30");
    assert_eq!(graph.body(), "a * b * c");
    assert_binary(graph, "a * b * c", "mul", "a * b", "c", "30");
    assert_binary(graph, "a * b", "mul", "a", "b", "6");
    assert_reference(graph, "a", "2");
    assert_reference(graph, "b", "3");
    assert_reference(graph, "c", "5");
    assert_eq!(
        graph.to_string(),
        "out: 30
└─ a * b * c
   ├─ a: 2
   ├─ b: 3
   └─ c: 5"
    );
}

#[test]
fn explanation_sum_keeps_product_operand_as_multiply_compose() {
    let answer = evaluate(
        r#"
spec t
data a: 1
data b: 2
data c: 3
data d: 4
rule out: a + b * c + d
"#,
        "t",
        data! {},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "11");
    assert_eq!(graph.body(), "a + b * c + d");
    assert_binary(graph, "a + b * c + d", "add", "a + b * c", "d", "11");
    assert_binary(graph, "a + b * c", "add", "a", "b * c", "7");
    assert_binary(graph, "b * c", "mul", "b", "c", "6");
    assert_reference(graph, "a", "1");
    assert_reference(graph, "b", "2");
    assert_reference(graph, "c", "3");
    assert_reference(graph, "d", "4");
    assert_eq!(
        graph.to_string(),
        "out: 11
└─ a + b * c + d
   ├─ a: 1
   ├─ b * c
   │  ├─ b: 2
   │  └─ c: 3
   └─ d: 4"
    );
}

#[test]
fn explanation_subtract_keeps_binary_compose_with_add_left_operand() {
    let answer = evaluate(
        r#"
spec t
data a: 1
data b: 2
data c: 3
rule out: a + b - c
"#,
        "t",
        data! {},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "0");
    assert_eq!(graph.body(), "a + b - c");
    assert_binary(graph, "a + b - c", "sub", "a + b", "c", "0");
    assert_binary(graph, "a + b", "add", "a", "b", "3");
    assert_reference(graph, "a", "1");
    assert_reference(graph, "b", "2");
    assert_reference(graph, "c", "3");
    assert_eq!(
        graph.to_string(),
        "out: 0
└─ a + b - c
   ├─ a + b
   │  ├─ a: 1
   │  └─ b: 2
   └─ c: 3"
    );
}

#[test]
fn explanation_right_grouped_sum_matches_flat_add_compose() {
    let answer = evaluate(
        r#"
spec t
data a: 1
data b: 2
data c: 3
rule out: a + (b + c)
"#,
        "t",
        data! {},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "6");
    assert_eq!(graph.body(), "a + b + c");
    assert_binary(graph, "a + b + c", "add", "a", "b + c", "6");
    assert_binary(graph, "b + c", "add", "b", "c", "5");
    assert_reference(graph, "a", "1");
    assert_reference(graph, "b", "2");
    assert_reference(graph, "c", "3");
    assert_eq!(
        graph.to_string(),
        "out: 6
└─ a + b + c
   ├─ a: 1
   ├─ b: 2
   └─ c: 3"
    );
}

#[test]
fn explanation_right_grouped_literal_sum_flattens() {
    let answer = evaluate(
        r#"
spec t
rule out: 2 + (3 + 5)
"#,
        "t",
        data! {},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "10");
    assert_eq!(graph.body(), "2 + 3 + 5");
    assert_binary(graph, "2 + 3 + 5", "add", "2", "3 + 5", "10");
    assert_binary(graph, "3 + 5", "add", "3", "5", "8");
    assert_literals(graph, &["2", "3", "5"]);
    assert_eq!(
        graph.to_string(),
        "out: 10
└─ 2 + 3 + 5"
    );
}

#[test]
fn explanation_left_chain_literal_sum_flattens() {
    let answer = evaluate(
        r#"
spec t
rule out: 2 + 3 + 5
"#,
        "t",
        data! {},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "10");
    assert_eq!(graph.body(), "2 + 3 + 5");
    assert_binary(graph, "2 + 3 + 5", "add", "2 + 3", "5", "10");
    assert_binary(graph, "2 + 3", "add", "2", "3", "5");
    assert_literals(graph, &["2", "3", "5"]);
    assert_eq!(
        graph.to_string(),
        "out: 10
└─ 2 + 3 + 5"
    );
}

#[test]
fn explanation_literal_sum_keeps_source_order() {
    let answer = evaluate(
        r#"
spec t
rule out: 5 + (1 + 3)
"#,
        "t",
        data! {},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "9");
    assert_eq!(graph.body(), "5 + 1 + 3");
    assert_binary(graph, "5 + 1 + 3", "add", "5", "1 + 3", "9");
    assert_binary(graph, "1 + 3", "add", "1", "3", "4");
    assert_literals(graph, &["5", "1", "3"]);
    assert_eq!(
        graph.to_string(),
        "out: 9
└─ 5 + 1 + 3"
    );
}

#[test]
fn explanation_deep_literal_sum_flattens() {
    let answer = evaluate(
        r#"
spec t
rule out: 2 + (3 + (4 + 5))
"#,
        "t",
        data! {},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "14");
    assert_eq!(graph.body(), "2 + 3 + 4 + 5");
    assert_binary(graph, "2 + 3 + 4 + 5", "add", "2", "3 + 4 + 5", "14");
    assert_binary(graph, "3 + 4 + 5", "add", "3", "4 + 5", "12");
    assert_binary(graph, "4 + 5", "add", "4", "5", "9");
    assert_literals(graph, &["2", "3", "4", "5"]);
    assert_eq!(
        graph.to_string(),
        "out: 14
└─ 2 + 3 + 4 + 5"
    );
}

#[test]
fn explanation_right_grouped_literal_product_keeps_source_order() {
    let answer = evaluate(
        r#"
spec t
rule out: 5 * (1 * 3)
"#,
        "t",
        data! {},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "15");
    assert_eq!(graph.body(), "5 * 1 * 3");
    assert_binary(graph, "5 * 1 * 3", "mul", "5", "1 * 3", "15");
    assert_binary(graph, "1 * 3", "mul", "1", "3", "3");
    assert_literals(graph, &["5", "1", "3"]);
    assert_eq!(
        graph.to_string(),
        "out: 15
└─ 5 * 1 * 3"
    );
}

#[test]
fn explanation_literal_sum_with_data_keeps_sibling_operands() {
    let answer = evaluate(
        r#"
spec t
data x: 7
rule out: (2 + 3) + x
"#,
        "t",
        data! {},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "12");
    assert_eq!(graph.body(), "2 + 3 + x");
    assert_binary(graph, "2 + 3 + x", "add", "2 + 3", "x", "12");
    assert_binary(graph, "2 + 3", "add", "2", "3", "5");
    assert_literals(graph, &["2", "3"]);
    assert_reference(graph, "x", "7");
    assert_eq!(
        graph.to_string(),
        "out: 12
└─ 2 + 3 + x
   └─ x: 7"
    );
}

#[test]
fn explanation_literal_sum_keeps_identity_zero() {
    let answer = evaluate(
        r#"
spec t
rule out: (2 + 3) + 0
"#,
        "t",
        data! {},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "5");
    assert_eq!(graph.body(), "2 + 3 + 0");
    assert_binary(graph, "2 + 3 + 0", "add", "2 + 3", "0", "5");
    assert_binary(graph, "2 + 3", "add", "2", "3", "5");
    assert_literals(graph, &["2", "3", "0"]);
    assert_eq!(
        graph.to_string(),
        "out: 5
└─ 2 + 3 + 0"
    );
}

#[test]
fn explanation_literal_product_keeps_identity_one() {
    let answer = evaluate(
        r#"
spec t
rule out: (2 * 3) * 1
"#,
        "t",
        data! {},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "6");
    assert_eq!(graph.body(), "2 * 3 * 1");
    assert_binary(graph, "2 * 3 * 1", "mul", "2 * 3", "1", "6");
    assert_binary(graph, "2 * 3", "mul", "2", "3", "6");
    assert_literals(graph, &["2", "3", "1"]);
    assert_eq!(
        graph.to_string(),
        "out: 6
└─ 2 * 3 * 1"
    );
}

#[test]
fn explanation_sum_of_folded_add_and_subtract_flattens() {
    let answer = evaluate(
        r#"
spec t
rule out: 1 + (2 + (3 - 5))
"#,
        "t",
        data! {},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "1");
    assert_eq!(graph.body(), "1 + 2 + (3 - 5)");
    assert_binary(graph, "1 + 2 + (3 - 5)", "add", "1", "2 + (3 - 5)", "1");
    assert_binary(graph, "2 + (3 - 5)", "add", "2", "3 - 5", "0");
    assert_binary(graph, "3 - 5", "sub", "3", "5", "-2");
    assert_literals(graph, &["1", "2", "3", "5"]);
    assert_eq!(
        graph.to_string(),
        "out: 1
└─ 1 + 2 + (3 - 5)"
    );
}

#[test]
fn explanation_product_of_folded_multiply_and_divide_flattens() {
    let answer = evaluate(
        r#"
spec t
rule out: 2 * (3 * (4 / 5))
"#,
        "t",
        data! {},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "4.8");
    assert_eq!(graph.body(), "2 * 3 * (4 / 5)");
    assert_binary(graph, "2 * 3 * (4 / 5)", "mul", "2", "3 * (4 / 5)", "4.8");
    assert_binary(graph, "3 * (4 / 5)", "mul", "3", "4 / 5", "2.4");
    assert_binary(graph, "4 / 5", "div", "4", "5", "0.8");
    assert_literals(graph, &["2", "3", "4", "5"]);
    assert_eq!(
        graph.to_string(),
        "out: 4.8
└─ 2 * 3 * (4 / 5)"
    );
}

#[test]
fn explanation_sum_with_subtract_keeps_subtract_as_one_summand() {
    let answer = evaluate(
        r#"
spec t
rule out: 2 + (3 - 5)
"#,
        "t",
        data! {},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "0");
    assert_eq!(graph.body(), "2 + (3 - 5)");
    assert_binary(graph, "2 + (3 - 5)", "add", "2", "3 - 5", "0");
    assert_binary(graph, "3 - 5", "sub", "3", "5", "-2");
    assert_literals(graph, &["2", "3", "5"]);
    assert_eq!(
        graph.to_string(),
        "out: 0
└─ 2 + (3 - 5)"
    );
}

#[test]
fn explanation_sum_with_rule_ref_stays_binary() {
    let answer = evaluate(
        r#"
spec t
rule inner: 3 + 5
rule out: 2 + inner
"#,
        "t",
        data! {},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "10");
    assert_eq!(graph.body(), "2 + inner");
    assert_binary(graph, "2 + inner", "add", "2", "inner", "10");
    assert_binary(graph, "3 + 5", "add", "3", "5", "8");
    assert_literals(graph, &["2", "3", "5"]);
    assert_reference(graph, "inner", "8");
    assert_eq!(
        graph.to_string(),
        "out: 10
└─ 2 + inner
   └─ inner: 8
      └─ 3 + 5"
    );
}

#[test]
fn identity_rule_display_prefers_caller_unit_over_suggest() {
    let answer = evaluate(
        r#"
spec pricing
data money: measure
  -> unit eur: 1
  -> unit inr: 0.0092
  -> suggest 100 inr
rule out: money
"#,
        "pricing",
        data! {"money":Amount(Decimal::new(184,2).into(),"eur".into())},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "1.84 eur");
    assert_reference(graph, "money", "1.84 eur");
    let amount = answer["money"].amount_in("eur").unwrap();
    assert_eq!(amount.numerator().limbs, [46]);
    assert_eq!(amount.denominator().limbs, [25]);
    assert!(answer["money"].amount_in("inr").is_some());
}

#[test]
fn identity_rule_display_uses_fill_unit_when_unbound() {
    let answer = evaluate(
        r#"
spec pricing
data money: measure
  -> unit eur: 1
  -> unit inr: 0.0092
  -> default 100 inr
rule out: money
"#,
        "pricing",
        data! {},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "100 inr");
    assert_reference(graph, "money", "100 inr");
}

#[test]
fn identity_rule_display_prefers_caller_unit_over_fill() {
    let answer = evaluate(
        r#"
spec pricing
data money: measure
  -> unit eur: 1
  -> unit inr: 0.0092
  -> default 100 inr
rule out: money
"#,
        "pricing",
        data! {"money":Amount(200.into(),"eur".into())},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "200 eur");
    assert_reference(graph, "money", "200 eur");
}

#[test]
fn as_unit_wins_over_suggest_on_identity_rule() {
    let answer = evaluate(
        r#"
spec pricing
data money: measure
  -> unit eur: 1
  -> unit inr: 0.0092
  -> suggest 100 inr
rule out: money as eur
"#,
        "pricing",
        data! {"money":Amount(100.into(),"inr".into())},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "0.92 eur");
    assert_eq!(graph.body(), "money as eur");
}

#[test]
fn measure_sum_display_uses_left_operand_unit_on_conflict() {
    let answer = evaluate(
        r#"
spec wallets
data money: measure
  -> unit eur: 1
  -> unit cny: 0.13
data price1: money
data price2: money
rule total: price1 + price2
"#,
        "wallets",
        data! {"price1":Amount(10.into(),"eur".into()),"price2":Amount(20.into(),"cny".into())},
    );
    let result = &answer["total"];
    let graph = result.explain();
    assert_result(result, "total", "12.6 eur");
    assert_reference(graph, "price1", "10 eur");
    assert_reference(graph, "price2", "20 cny");
    assert!(result.amount_in("eur").is_some());
    assert!(result.amount_in("cny").is_some());
}

#[test]
fn measure_sum_display_left_wins_when_operands_swapped() {
    let answer = evaluate(
        r#"
spec wallets
data money: measure
  -> unit eur: 1
  -> unit cny: 0.13
data price1: money
data price2: money
rule total: price2 + price1
"#,
        "wallets",
        data! {"price1":Amount(10.into(),"eur".into()),"price2":Amount(20.into(),"cny".into())},
    );
    let result = &answer["total"];
    let graph = result.explain();
    assert_result(result, "total", "96.9230769230769230769230769231 cny");
    assert_reference(graph, "price1", "10 eur");
    assert_reference(graph, "price2", "20 cny");
    assert!(result.amount_in("eur").is_some());
    assert!(result.amount_in("cny").is_some());
}

#[test]
fn identity_ratio_rule_display_uses_suggest_unit() {
    let answer = evaluate(
        r#"
spec rates
data r: ratio
  -> suggest 25 permille
rule out: r
"#,
        "rates",
        data! {"r":Permille(25.into())},
    );
    let result = &answer["out"];
    let graph = result.explain();
    assert_result(result, "out", "25%%");
    assert_reference(graph, "r", "25%%");
}

#[test]
fn caller_units_follow_the_supplied_instance_and_stay_local_to_the_answer() {
    let mut engine = Engine::new();
    engine
        .load(
            "spec exchange
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data fee: money -> default 1 eur
rule doubled: fee * 2
rule converted: fee as eur
spec invoice
uses bank: exchange
rule price: bank.doubled",
        )
        .unwrap();
    let plan = engine.plan("invoice").unwrap();
    let pounds = plan
        .evaluate(
            "2026",
            "2026",
            data! {"bank.rate":2,"bank.fee":Amount(3.into(),"bank.money.gbp".into())},
        )
        .unwrap();
    let euros = plan
        .evaluate(
            "2026",
            "2026",
            data! {"bank.rate":3,"bank.fee":Amount(8.into(),"eur".into())},
        )
        .unwrap();
    let defaults = plan
        .evaluate("2026", "2026", data! {"bank.rate":4})
        .unwrap();
    for (answer, display) in [
        (&pounds, "6 bank.money.gbp"),
        (&euros, "16 eur"),
        (&defaults, "2 eur"),
    ] {
        assert_result(&answer["price"], "price", display);
        assert_result(&answer.get("bank.doubled").unwrap(), "doubled", display);
    }
    let converted = pounds.get("bank.converted").unwrap();
    assert_result(&converted, "converted", "6 eur");
    assert_eq!(
        pounds["price"].amount_in("eur").unwrap().numerator().limbs,
        [12]
    );
    assert!(pounds["price"].open().is_empty());
}

#[test]
fn supplied_dates_and_times_keep_precision_offsets_and_exact_instants() {
    use lemma_engine::InputValue::{Date, Time};
    let answer = evaluate(
        "spec timetable
data service_date: date
data departure: date
data local_time: time
rule day_of_service: service_date
rule starts_at: departure
rule departure_clock: local_time
rule at_midnight_utc: departure is 2026-03-07T00:00:00.123456Z
rule same_clock: local_time is 09:30:00.123456Z",
        "timetable",
        data! {
            "service_date":Date("2026-03-07".into()),
            "departure":Date("2026-03-07T02:00:00.123456+02:00".into()),
            "local_time":Time("11:30:00.123456+02:00".into())
        },
    );
    for (name, expected) in [
        ("day_of_service", "2026-03-07"),
        ("starts_at", "2026-03-07T02:00:00.123456+02:00"),
        ("departure_clock", "11:30:00.123456+02:00"),
        ("at_midnight_utc", "true"),
        ("same_clock", "true"),
    ] {
        assert_result(&answer[name], name, expected);
    }
}
