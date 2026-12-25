#![cfg(feature = "compiler")]

//! Exact outcomes and dependency edges must agree before and after explanation.

#[path = "support/explain.rs"]
mod explain;

use explain::evaluate;
use lemma_engine::{data, Engine, Explanation, Requirement};

#[test]
fn explain_true_false_response_rule_value_parity() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec parity_oracle
data price: 100
data qty: 3
rule line: price * qty
rule total: line
"#,
        )
        .unwrap();
    let plan = engine.plan("parity_oracle").unwrap();
    let run = || {
        plan.evaluate("2026", "2026", data! {"price":100,"qty":3})
            .unwrap()
    };
    let without = run();
    let with = run();
    assert_eq!(without.iter().len(), with.iter().len());
    for ((name, left), (other, right)) in without.iter().zip(with.iter()) {
        assert_eq!(name, other);
        let graph = right.explain();
        assert_eq!(graph.root().unwrap().member.as_deref(), Some(name));
        assert_eq!(left.format(), right.format());
        assert_eq!(left.format(), graph.root().unwrap().format());
        assert_eq!(
            serde_json::to_value(left.value()).unwrap(),
            serde_json::to_value(right.value()).unwrap()
        );
        assert!(left.violations().is_empty());
        assert!(right.violations().is_empty());
    }
    assert_eq!(with["total"], 300);
}

#[test]
fn folded_sqrt_product_explanation_embeds_both_sqrt_two_rules() {
    let product = evaluate(
        r#"
spec fold_embed_oracle
rule sqrt_two: sqrt 2
rule sqrt_product: sqrt_two * sqrt_two
"#,
        "fold_embed_oracle",
        "sqrt_product",
        data! {},
        "2026",
    );
    let before = product.format();
    let graph = product.explain();
    let root = graph.root().unwrap();
    assert_eq!(root.format(), before);
    assert_eq!(root.op, "mul");
    assert_eq!(root.reads.len(), 2);
    let json = serde_json::to_value(graph).unwrap();
    let steps = json["steps"].as_array().unwrap();
    assert_eq!(
        steps.iter().filter(|s| s["member"] == "sqrt_two").count(),
        1
    );
    for &read in &root.reads {
        let reference = &steps[read];
        assert_eq!(reference["expression"], "sqrt_two");
        assert!(!reference["formatted"].as_str().unwrap().is_empty());
        let &[target] = graph[read].reads.as_slice() else {
            panic!("expected a single rule reference")
        };
        assert_eq!(steps[target]["member"], "sqrt_two");
    }
    // The root is rounded to 28 decimals, so the exact product is not 2.
    assert_ne!(product, 2);
}

fn assert_choice<'a>(
    graph: &'a [Explanation],
    choice: &Explanation,
    guard: &str,
    held: &str,
    winner: &str,
) -> &'a Explanation {
    assert_eq!(choice.op, "choose");
    let &[condition, selected] = choice.reads.as_slice() else {
        panic!("choice must read one guard and one winner")
    };
    assert_eq!(graph[condition].expression(), guard);
    assert_eq!(graph[condition].format(), Some(held));
    assert_eq!(graph[selected].expression(), winner);
    assert_eq!(graph[selected].format(), choice.format());
    &graph[selected]
}

#[test]
fn static_true_unless_winner_explains_winner_not_default() {
    let out = evaluate(
        r#"
spec static_true_unless_oracle
rule out: 1 unless true then 2
"#,
        "static_true_unless_oracle",
        "out",
        data! {},
        "2026",
    );
    assert_eq!(out, 2);
    let graph = out.explain();
    assert_choice(graph, graph.root().unwrap(), "true", "true", "2");
    assert_eq!(graph.body(), "2");
}

#[test]
fn static_false_unless_explains_default_without_false_winner() {
    let out = evaluate(
        r#"
spec static_false_unless_oracle
rule out: 1 unless false then 2
"#,
        "static_false_unless_oracle",
        "out",
        data! {},
        "2026",
    );
    assert_eq!(out, 1);
    let graph = out.explain();
    assert_choice(graph, graph.root().unwrap(), "false", "false", "1");
    assert_eq!(graph.body(), "1");
}

#[test]
fn multi_hop_rule_ref_embeds_nest() {
    let c = evaluate(
        r#"
spec multi_hop_oracle
rule a: 10
rule b: a
rule c: b
"#,
        "multi_hop_oracle",
        "c",
        data! {},
        "2026",
    );
    assert_eq!(c, 10);
    let graph = c.explain();
    let json = serde_json::to_value(graph).unwrap();
    let steps = json["steps"].as_array().unwrap();
    assert_eq!(steps.iter().filter(|s| s["member"] == "b").count(), 1);
    let mut node = graph.root().unwrap();
    for (name, target) in [("c", "b"), ("b", "a")] {
        assert_eq!(node.member.as_deref(), Some(name));
        assert_eq!(node.expression(), target);
        let &[read] = node.reads.as_slice() else {
            panic!("expected one rule link")
        };
        node = &graph[read];
        assert_eq!(node.member.as_deref(), Some(target));
    }
    assert_eq!(node.format(), Some("10"));
}

#[test]
fn nested_piecewise_outer_taken_explains_inner_winner() {
    let out = evaluate(
        r#"
spec nested_piecewise_oracle
data outer: true
data inner: true
rule inner_choice: 2 unless inner then 3
rule out: 1 unless outer then inner_choice
"#,
        "nested_piecewise_oracle",
        "out",
        data! {"outer":true,"inner":true},
        "2026",
    );
    assert_eq!(out, 3);
    let graph = out.explain();
    let root = graph.root().unwrap();
    let reference = assert_choice(graph, root, "outer", "true", "inner_choice");
    assert_eq!(serde_json::to_value(root).unwrap()["formatted"], "3");
    assert_eq!(
        graph
            .iter()
            .filter(|s| s.member.as_deref() == Some("inner_choice"))
            .count(),
        1
    );
    let &[read] = reference.reads.as_slice() else {
        panic!("expected inner choice")
    };
    assert_eq!(graph[read].member.as_deref(), Some("inner_choice"));
    assert_choice(graph, &graph[read], "inner", "true", "3");
}

#[test]
fn vetoed_unit_conversion_explains_with_veto_result() {
    let as_kg = evaluate(
        r#"
spec veto_conversion_oracle
data mass: measure -> unit kg: 1
data zero: 0
rule as_kg: (1 / zero) as kg
"#,
        "veto_conversion_oracle",
        "as_kg",
        data! {},
        "2026",
    );
    assert!(as_kg.value().is_none());
    let graph = as_kg.explain();
    let root = graph.root().unwrap();
    let [cause] = root.violations() else {
        panic!("expected division by zero")
    };
    assert_eq!(cause.requirement, Requirement::DivisorNotZero);
    let json = serde_json::to_value(graph).unwrap();
    assert!(json["steps"]
        .as_array()
        .unwrap()
        .iter()
        .any(|s| s["member"] == "zero" && s["formatted"] == "0"));
    assert_eq!(
        graph.to_string().lines().next(),
        Some("as_kg: Division by zero is not allowed.")
    );
}

const ROUTE: &str = r#"
spec leg
data area: number
rule length: sqrt area
spec route
uses outbound: leg
uses inbound: leg
rule difference: outbound.length - inbound.length
rule reverse: inbound.length - outbound.length
rule quotient: outbound.length / inbound.length
rule longer: outbound.length > inbound.length
"#;

/// The step that defines the value read by an operand: the last read of a
/// reference or projection, followed until a declared member.
fn defining(graph: &[Explanation], mut id: usize) -> &Explanation {
    while graph[id].member.is_none() {
        id = *graph[id]
            .reads
            .last()
            .expect("a reference leads to its definition");
    }
    &graph[id]
}

/// `sqrt 2` rounded to a multiple of `10^-28`, times a power of two: the denominator is
/// `sqrt 2`'s divided by that power.
fn root_two_json(denominator: &str) -> serde_json::Value {
    serde_json::json!({"type":"number","value":{
        "negative":false,
        "numerator":"7071067811865475244008443621",
        "denominator":denominator
    }})
}

const ROOT_TWO: &str = "5000000000000000000000000000";
const ROOT_EIGHT: &str = "2500000000000000000000000000";

#[test]
fn operand_order_and_rule_references_hold_across_spec_instances() {
    let mut engine = Engine::new();
    engine.load(ROUTE).unwrap();
    let answer = engine
        .evaluate(
            "route",
            "2026",
            "2026",
            data! {"outbound.area": 8, "inbound.area": 2},
        )
        .unwrap();
    for (rule, op, order) in [
        ("difference", "sub", ["outbound", "inbound"]),
        ("reverse", "sub", ["inbound", "outbound"]),
        ("quotient", "div", ["outbound", "inbound"]),
        ("longer", "gt", ["outbound", "inbound"]),
    ] {
        let graph = answer[rule].explain();
        let root = graph.root().unwrap();
        assert_eq!(root.op, op, "{rule}");
        assert_eq!(root.member.as_deref(), Some(rule));
        assert_eq!(root.spec, "route");
        assert_eq!(root.instance(), "");
        assert_eq!(root.reads.len(), 2, "{rule}");
        for (&read, instance) in root.reads.iter().zip(order) {
            let reference = &graph[read];
            assert_eq!(
                reference.expression(),
                format!("{instance}.length"),
                "{rule}"
            );
            assert_eq!(reference.spec, "route");
            let length = defining(graph, read);
            assert_eq!(length.member.as_deref(), Some("length"), "{rule}");
            assert_eq!(length.op, "sqrt");
            assert_eq!(length.spec, "leg");
            assert_eq!(length.instance(), instance, "{rule}");
            assert_eq!(length.path(), format!("{instance}.length"));
            let (supplied, root) = if instance == "outbound" {
                (8, ROOT_EIGHT)
            } else {
                (2, ROOT_TWO)
            };
            assert_eq!(
                serde_json::to_value(length.value()).unwrap(),
                root_two_json(root),
                "{rule}"
            );
            // The reference carries the value of its own instance.
            assert_eq!(
                serde_json::to_value(reference.value()).unwrap(),
                serde_json::to_value(length.value()).unwrap()
            );
            let &[argument] = length.reads.as_slice() else {
                panic!("the root reads one argument")
            };
            let area = defining(graph, argument);
            assert_eq!(area.op, "given");
            assert_eq!(area.path(), format!("{instance}.area"));
            assert!(area.value().unwrap() == rust_decimal::Decimal::from(supplied));
        }
        // Each instance is defined once, however often it is read.
        for instance in order {
            assert_eq!(
                graph
                    .iter()
                    .filter(|step| step.member.as_deref() == Some("length")
                        && step.instance() == instance)
                    .count(),
                1,
                "{rule}"
            );
        }
    }
    // The rounded `sqrt 8` is twice the rounded `sqrt 2`.
    let value = |rule: &str| serde_json::to_value(answer[rule].value()).unwrap();
    assert_eq!(value("difference"), root_two_json(ROOT_TWO));
    let mut negated = root_two_json(ROOT_TWO);
    negated["value"]["negative"] = true.into();
    assert_eq!(value("reverse"), negated);
    assert_eq!(answer["quotient"], 2);
    assert!(matches!(
        answer["longer"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

const SURVEY: &str = r#"
spec plot
data label: text
data area: number
rule side: sqrt area
spec survey
uses plot
data plots: plot list
rule spread: (plots -> find 2).side - (plots -> find 1).side
rule excess: (plots -> find 3).side - (plots -> find 1).side
rule total: plots -> sum side
"#;

fn survey(areas: &[i64]) -> lemma_engine::Answer {
    let mut engine = Engine::new();
    engine.load(SURVEY).unwrap();
    let mut input = lemma_engine::Data::new();
    input.insert(
        "plots",
        lemma_engine::InputValue::Rows(
            areas
                .iter()
                .map(|area| data! {"label": "plot", "area": *area})
                .collect(),
        ),
    );
    engine.evaluate("survey", "2026", "2026", input).unwrap()
}

#[test]
fn equal_rows_keep_their_own_steps_and_operand_order() {
    // Rows one and three have the same area and so the same side.
    let answer = survey(&[2, 8, 2]);
    for (rule, rows) in [("spread", [2, 1]), ("excess", [3, 1])] {
        let graph = answer[rule].explain();
        let root = graph.root().unwrap();
        assert_eq!(root.op, "sub", "{rule}");
        assert_eq!(root.reads.len(), 2, "{rule}");
        let mut defined = Vec::new();
        for (&read, row) in root.reads.iter().zip(rows) {
            assert_eq!(
                graph[read].expression(),
                format!("(plots -> find {row}).side"),
                "{rule}"
            );
            let side = defining(graph, read);
            assert_eq!(side.op, "sqrt");
            assert_eq!(side.spec, "plot");
            assert_eq!(side.instance(), format!("plots.{row}"), "{rule}");
            assert_eq!(side.path(), format!("plots.{row}.side"));
            let &[argument] = side.reads.as_slice() else {
                panic!("the root reads one argument")
            };
            assert_eq!(
                defining(graph, argument).path(),
                format!("plots.{row}.area")
            );
            defined.push(std::ptr::from_ref(side));
        }
        assert_ne!(defined[0], defined[1], "{rule}");
    }
    // Equal sides subtract to zero and still come from two separate rows.
    assert_eq!(answer["excess"], 0);
    assert_eq!(
        serde_json::to_value(answer["spread"].value()).unwrap(),
        root_two_json(ROOT_TWO)
    );

    let graph = answer["total"].explain();
    let root = graph.root().unwrap();
    assert_eq!(root.op, "sum");
    let (&list, elements) = root.reads.split_first().expect("the list");
    assert_eq!(graph[list].expression(), "plots");
    assert_eq!(elements.len(), 3);
    for (index, &element) in elements.iter().enumerate() {
        let row = index + 1;
        assert_eq!(graph[element].positions, [row]);
        assert_eq!(defining(graph, element).path(), format!("plots.{row}.side"));
    }
    assert_eq!(
        serde_json::to_value(answer["total"].value()).unwrap(),
        root_two_json("1250000000000000000000000000")
    );
}

#[test]
fn violation_sources_keep_row_order_in_the_explanation() {
    let answer = survey(&[2, -8, -2]);
    let outcome = &answer["total"];
    assert!(outcome.value().is_none());
    let sources = |violations: &[lemma_engine::Violation]| {
        violations
            .iter()
            .map(|source| (source.path.clone(), format!("{:?}", source.requirement)))
            .collect::<Vec<_>>()
    };
    let expected = [
        ("plots.2.side".to_owned(), "InsideDomain".to_owned()),
        ("plots.3.side".to_owned(), "InsideDomain".to_owned()),
    ];
    assert_eq!(sources(&outcome.violations()), expected);
    let graph = outcome.explain();
    assert_eq!(sources(graph.root().unwrap().violations()), expected);
    assert_eq!(sources(&outcome.violations()), expected);
}

/// Everything a caller can learn from an answer without an explanation:
/// each root's exact value, its ordered violation sources and its dependencies.
fn observed(answer: &lemma_engine::Answer, paths: &[&str]) -> Vec<serde_json::Value> {
    answer
        .iter()
        .map(|(name, outcome)| {
            serde_json::json!({
                "name": name,
                "value": outcome.value(),
                "violations": outcome.violations(),
                "needs_nothing": outcome.needed().is_empty(),
                "needed": paths
                    .iter()
                    .map(|path| outcome.needed().contains(path))
                    .collect::<Vec<_>>(),
            })
        })
        .collect()
}

/// Request every explanation and text of an answer.
fn inspect(answer: &lemma_engine::Answer) {
    for (_, outcome) in answer.iter() {
        std::hint::black_box(outcome.format());
        let graph = outcome.explain();
        for step in graph {
            std::hint::black_box((
                step.format(),
                step.value().is_some(),
                step.violations().len(),
            ));
        }
        std::hint::black_box((serde_json::to_string(graph).unwrap(), graph.to_string()));
    }
}

#[test]
fn explanations_and_texts_change_no_result_violation_or_dependency() {
    let mut engine = Engine::new();
    engine.load(ROUTE).unwrap();
    let plan = engine.plan("route").unwrap();
    let paths = ["outbound.area", "inbound.area", "outbound.length"];
    for input in [
        || data! {"outbound.area": 8, "inbound.area": 2},
        || data! {"outbound.area": 8},
        || data! {},
        || data! {"outbound.area": -8, "inbound.area": -2},
        || data! {"outbound.area": 8, "inbound.area": 0},
    ] {
        let plain = observed(&plan.evaluate("2026", "2026", input()).unwrap(), &paths);

        let inspected_first = plan.evaluate("2026", "2026", input()).unwrap();
        inspect(&inspected_first);
        assert_eq!(observed(&inspected_first, &paths), plain);

        let both = plan.evaluate("2026", "2026", input()).unwrap();
        assert_eq!(observed(&both, &paths), plain);
        inspect(&both);
        assert_eq!(observed(&both, &paths), plain);
        inspect(&both);
        assert_eq!(observed(&both, &paths), plain);
    }
}

#[test]
fn explanations_and_texts_change_no_row_result() {
    let paths = ["plots", "plots.1.area", "plots.2.area", "plots.3.area"];
    for areas in [&[2, 8, 2][..], &[2, -8, -2], &[2], &[]] {
        let plain = observed(&survey(areas), &paths);
        let inspected = survey(areas);
        inspect(&inspected);
        assert_eq!(observed(&inspected, &paths), plain);
        let both = survey(areas);
        assert_eq!(observed(&both, &paths), plain);
        inspect(&both);
        assert_eq!(observed(&both, &paths), plain);
    }
}
