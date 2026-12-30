#![cfg(feature = "compiler")]

//! Explanations retain evaluated guard outcomes, operands and rule references.

#[path = "support/document.rs"]
pub mod document;

use lemma_engine::{data, Answer, Explanation, ExplanationGraph, InputValue};

fn explained<'a>(
    answer: &'a Answer,
    rule: &str,
    expected: &str,
) -> (&'a ExplanationGraph, &'a Explanation) {
    let outcome = &answer[rule];
    assert_eq!(outcome.format(), Some(expected));
    let graph = outcome.explain();
    let root = graph.root().expect("rule");
    assert_eq!(root.member.as_deref(), Some(rule));
    assert_eq!(root.format(), Some(expected));
    (graph, root)
}

fn assert_reads(graph: &ExplanationGraph, step: &Explanation, expected: &[(&str, Option<&str>)]) {
    let texts: Vec<_> = step
        .reads
        .iter()
        .map(|&id| graph[id].expression())
        .collect();
    let actual: Vec<_> = texts
        .iter()
        .zip(&step.reads)
        .map(|(text, &id)| (text.as_str(), graph[id].format()))
        .collect();
    assert_eq!(actual, expected);
}

fn choice<'a>(
    graph: &'a ExplanationGraph,
    step: &'a Explanation,
    guards: &[(&str, &str)],
    selected: &str,
) -> &'a Explanation {
    assert_eq!(step.op, "choose");
    let (result, conditions) = step.reads.split_last().expect("selected value");
    let actual = conditions
        .iter()
        .map(|&id| {
            let condition = &graph[id];
            (
                condition.expression(),
                condition.format().expect("guard value"),
            )
        })
        .collect::<Vec<_>>();
    let actual: Vec<_> = actual
        .iter()
        .map(|(text, value)| (text.as_str(), *value))
        .collect();
    assert_eq!(actual, guards);
    assert_eq!(graph[*result].expression(), selected);
    assert_eq!(step.format(), graph[*result].format());
    assert_eq!(step.body().as_deref(), Some(selected));
    if std::ptr::eq(graph.root().expect("root"), step) {
        assert_eq!(graph.body(), selected);
    }
    &graph[conditions[0]]
}

fn member<'a>(graph: &'a ExplanationGraph, instance: &str, name: &str) -> &'a Explanation {
    graph
        .iter()
        .find(|step| step.instance() == instance && step.member.as_deref() == Some(name))
        .unwrap_or_else(|| panic!("missing {instance}.{name} in {graph}"))
}

#[test]
fn static_false_comparison_unless_explains_flipped_fact() {
    let answer = document::evaluate(
        r#"
spec flipped_cmp
rule out: true
  unless 5 < 3 then false
"#,
        "flipped_cmp",
    );
    let (graph, root) = explained(&answer, "out", "true");
    choice(graph, root, &[("5 < 3", "false")], "true");
}

#[test]
fn static_false_literal_unless_explains_falsified_arm() {
    let answer = document::evaluate(
        r#"
spec falsified_literal
rule out: 1 unless false then 2
"#,
        "falsified_literal",
    );
    let (graph, root) = explained(&answer, "out", "1");
    choice(graph, root, &[("false", "false")], "1");
}

#[test]
fn static_true_unless_explains_held_winning_condition() {
    let answer = document::evaluate(
        r#"
spec held_true
rule out: 1 unless true then 2
"#,
        "held_true",
    );
    let (graph, root) = explained(&answer, "out", "2");
    choice(graph, root, &[("true", "true")], "2");
}

#[test]
fn static_true_comparison_unless_explains_winning_comparison() {
    let answer = document::evaluate(
        r#"
spec held_cmp
rule out: 1 unless 5 > 3 then 2
"#,
        "held_cmp",
    );
    let (graph, root) = explained(&answer, "out", "2");
    choice(graph, root, &[("5 > 3", "true")], "2");
}

#[test]
fn static_true_winner_omits_shadowed_earlier_arms() {
    let answer = document::evaluate(
        r#"
spec shadowed
data x: boolean
rule out: 1 unless x then 2 unless true then 3
"#,
        "shadowed",
    );
    let (graph, root) = explained(&answer, "out", "3");
    choice(graph, root, &[("true", "true")], "3");
}

#[test]
fn partial_dead_arm_among_live_piecewise_narrates_dead() {
    let answer = document::load_ok(
        r#"
spec partial_dead
data x: boolean
rule out: 1 unless false then 2 unless x then 3
"#,
    )
    .evaluate("partial_dead", "2026", "2026", data! {"x": true})
    .expect("evaluate");
    let (graph, root) = explained(&answer, "out", "3");
    choice(graph, root, &[("x", "true")], "3");
}

#[test]
fn and_false_conjunct_static_states_false_literal() {
    let answer = document::evaluate(
        r#"
spec and_false_flag
data flag: boolean
rule out: 1 unless flag and false then 2
"#,
        "and_false_flag",
    );
    let (graph, root) = explained(&answer, "out", "1");
    let guard = choice(graph, root, &[("flag and false", "false")], "1");
    assert_reads(graph, guard, &[("flag", None), ("false", Some("false"))]);
    assert_eq!(graph.to_string(), "out: 1\n└─ flag and false is false");
}

#[test]
fn bound_and_false_states_failing_left_conjunct() {
    let answer = document::load_ok(
        r#"
spec bound_and
data a: boolean
data b: boolean
rule out: "ok"
  unless a and b then "both"
"#,
    )
    .evaluate("bound_and", "2026", "2026", data! {"a": false, "b": true})
    .expect("evaluate");
    let (graph, root) = explained(&answer, "out", "ok");
    let guard = choice(graph, root, &[("a and b", "false")], "\"ok\"");
    assert_reads(graph, guard, &[("a", Some("false"))]);
    assert!(graph
        .to_string()
        .lines()
        .any(|line| line.ends_with("a and b is false")));
}

#[test]
fn and_false_right_conjunct_decides_over_missing_left_sibling() {
    let answer = document::load_ok(
        r#"
spec and_missing_sibling
data flag: boolean
data model: text
rule out: 0
  unless flag and model is "c" then 3
"#,
    )
    .evaluate("and_missing_sibling", "2026", "2026", data! {"model": "b"})
    .expect("evaluate");
    let (graph, root) = explained(&answer, "out", "0");
    let guard = choice(graph, root, &[("flag and model is \"c\"", "false")], "0");
    assert_reads(
        graph,
        guard,
        &[("flag", None), ("model is \"c\"", Some("false"))],
    );
    assert!(graph
        .to_string()
        .lines()
        .any(|line| line.ends_with("flag and model is \"c\" is false")));
    let text = graph.to_string();
    assert!(
        text.lines()
            .all(|line| !line.split_whitespace().any(|token| token == "flag:")),
        "{text}"
    );
}

#[test]
fn and_missing_left_explanation_narrates_deciding_right_operand() {
    let answer = document::load_ok(
        r#"
spec and_body_narration
data flag: boolean
data model: text
rule r: flag and model is "c"
"#,
    )
    .evaluate("and_body_narration", "2026", "2026", data! {"model": "b"})
    .expect("evaluate");
    let (graph, _) = explained(&answer, "r", "false");
    assert_eq!(member(graph, "", "model").format(), Some("b"));
    assert!(graph
        .to_string()
        .lines()
        .any(|line| line.ends_with("model: b")));
}

#[test]
fn and_short_circuit_left_fail_omits_right_from_cause() {
    let answer = document::load_ok(
        r#"
spec short_and
data a: boolean
data b: boolean
rule out: "ok"
  unless a and b then "both"
"#,
    )
    .evaluate("short_and", "2026", "2026", data! {"a": false})
    .expect("evaluate");
    let (graph, root) = explained(&answer, "out", "ok");
    let guard = choice(graph, root, &[("a and b", "false")], "\"ok\"");
    assert_reads(graph, guard, &[("a", Some("false"))]);
    assert!(graph
        .to_string()
        .lines()
        .any(|line| line.ends_with("a and b is false")));
}

#[test]
fn or_both_false_states_full_expression_with_both_premises() {
    let answer = document::load_ok(
        r#"
spec short_or
data a: boolean
data b: boolean
rule out: "ok"
  unless a or b then "either"
"#,
    )
    .evaluate("short_or", "2026", "2026", data! {"a": false, "b": false})
    .expect("evaluate");
    let (graph, root) = explained(&answer, "out", "ok");
    let guard = choice(graph, root, &[("a or b", "false")], "\"ok\"");
    assert_reads(graph, guard, &[("a", Some("false")), ("b", Some("false"))]);
}

#[test]
fn and_right_comparison_fail_states_flipped_fact() {
    let answer = document::load_ok(
        r#"
spec rental_view
data active: boolean
data views_consumed: number
data max_views: number
rule can_view: false
  unless active and views_consumed < max_views then true
"#,
    )
    .evaluate(
        "rental_view",
        "2026",
        "2026",
        data! {"active": true, "views_consumed": 6, "max_views": 5},
    )
    .expect("evaluate");
    let (graph, root) = explained(&answer, "can_view", "false");
    let guard = choice(
        graph,
        root,
        &[("active and views_consumed < max_views", "false")],
        "false",
    );
    assert_reads(
        graph,
        guard,
        &[
            ("active", Some("true")),
            ("views_consumed < max_views", Some("false")),
        ],
    );
    assert!(graph
        .to_string()
        .lines()
        .any(|line| line.ends_with("active and views_consumed < max_views is false")));
}

#[test]
fn and_left_comparison_fail_omits_unbound_right() {
    let answer = document::load_ok(
        r#"
spec left_fail
data code: text
data amount: number
rule out: "no"
  unless code is "NL" and amount > 0 then "yes"
"#,
    )
    .evaluate("left_fail", "2026", "2026", data! {"code": "BE"})
    .expect("evaluate");
    let (graph, root) = explained(&answer, "out", "no");
    let guard = choice(
        graph,
        root,
        &[("code is \"NL\" and amount > 0", "false")],
        "\"no\"",
    );
    assert_reads(graph, guard, &[("code is \"NL\"", Some("false"))]);
    assert!(graph
        .to_string()
        .lines()
        .any(|line| line.ends_with("code is \"NL\" and amount > 0 is false")));
}

#[test]
fn mixed_static_false_then_static_true_only_held_cause() {
    let answer = document::evaluate(
        r#"
spec mixed_static
rule out: 0 unless 1 < 0 then 1 unless true then 2
"#,
        "mixed_static",
    );
    let (graph, root) = explained(&answer, "out", "2");
    choice(graph, root, &[("true", "true")], "2");
}

#[test]
fn distinct_sqrt_product_preserves_both_sqrt_preimages() {
    let answer = document::evaluate(
        r#"
spec sqrt_product
rule out: (sqrt 4) * (sqrt 9)
"#,
        "sqrt_product",
    );
    let (graph, _) = explained(&answer, "out", "6");
    assert_eq!(graph.body(), "sqrt 4 * sqrt 9");
    let json = serde_json::to_value(graph).expect("serialize explanation");
    let steps = json["steps"].as_array().expect("serialized steps");
    assert_eq!(
        steps
            .iter()
            .filter(|step| step["op"] == "sqrt")
            .map(|step| step["expression"].as_str().expect("source"))
            .collect::<Vec<_>>(),
        ["sqrt 4", "sqrt 9"]
    );
}

#[test]
fn sqrt_of_distinct_literals_fold_still_explains_sqrts() {
    let answer = document::evaluate(
        r#"
spec sqrt_rules
rule a: sqrt 4
rule b: sqrt 9
rule out: a * b
"#,
        "sqrt_rules",
    );
    let (graph, _) = explained(&answer, "out", "6");
    assert_eq!(graph.body(), "a * b");
    let json = serde_json::to_value(graph).expect("serialize explanation");
    let steps = json["steps"].as_array().expect("serialized steps");
    assert_eq!(
        steps
            .iter()
            .filter(|step| step["op"] == "sqrt")
            .map(|step| step["expression"].as_str().expect("source"))
            .collect::<Vec<_>>(),
        ["sqrt 4", "sqrt 9"]
    );
    assert_eq!(
        steps
            .iter()
            .filter_map(|step| step["member"].as_str())
            .collect::<Vec<_>>(),
        ["a", "b", "out"]
    );
}

#[test]
fn named_compound_measure_literal_explains_named_unit() {
    let answer = document::evaluate(
        r#"
spec named_rate
uses lemma units
data money: measure
  -> unit eur: 1
data rate: measure
  -> unit eur_per_hour: eur/hour
rule out: 50 eur_per_hour
"#,
        "named_rate",
    );
    let (graph, _) = explained(&answer, "out", "50 eur_per_hour");
    assert_eq!(graph.body(), "50 eur_per_hour");
}

#[test]
fn nested_identity_elim_keeps_inner_fold_in_explanation() {
    let answer = document::evaluate(
        r#"
spec nested_identity
rule out: (exp(log(5))) + 0
"#,
        "nested_identity",
    );
    let out = &answer["out"];
    let graph = out.explain();
    let root = graph.root().expect("rule");
    assert_eq!(root.member.as_deref(), Some("out"));
    assert_eq!(graph.body(), "exp log 5 + 0");
    // `log` and `exp` each round to 28 decimals, so the result is not the fraction 5.
    assert_eq!(out.format(), Some("4.9999999999999999999999999999"));
    let first = &graph[root.reads[0]];
    assert_eq!(first.expression(), "exp log 5");
    assert_eq!(first.format(), Some("4.9999999999999999999999999999"));
}

#[test]
fn nested_exponential_retains_both_authored_calls() {
    let answer = document::evaluate(
        r#"
spec nested_identity
rule out: (exp(log(5))) + 0
"#,
        "nested_identity",
    );
    let graph = answer["out"].explain();
    let sum = graph.root().expect("rule");
    assert_eq!(sum.op, "add");
    let &[exponential, zero] = sum.reads.as_slice() else {
        panic!("the sum must read the exponential and the literal")
    };
    assert_eq!(graph[zero].op, "number");
    assert_eq!(graph[zero].expression(), "0");
    assert_eq!(graph[exponential].op, "exp");
    assert_eq!(graph[exponential].expression(), "exp log 5");
    let &[logarithm] = graph[exponential].reads.as_slice() else {
        panic!("the exponential must read the logarithm")
    };
    assert_eq!(graph[logarithm].op, "log");
    assert_eq!(graph[logarithm].expression(), "log 5");
    let &[argument] = graph[logarithm].reads.as_slice() else {
        panic!("the logarithm must read its argument")
    };
    assert_eq!(graph[argument].op, "number");
    assert!(graph[argument].value().unwrap() == rust_decimal::Decimal::from(5));
    assert_eq!(
        graph
            .iter()
            .filter(|step| matches!(step.op.as_str(), "exp" | "log"))
            .count(),
        2
    );
}

#[test]
fn identity_elim_times_one_keeps_product_in_explanation() {
    let answer = document::evaluate(
        r#"
spec identity_times_one
data x: 2
rule out: x * 1
"#,
        "identity_times_one",
    );
    let (graph, _) = explained(&answer, "out", "2");
    assert_eq!(graph.body(), "x * 1");
}

#[test]
fn identity_elim_plus_zero_keeps_sum_in_explanation() {
    let answer = document::evaluate(
        r#"
spec identity_plus_zero
data x: 2
rule out: x + 0
"#,
        "identity_plus_zero",
    );
    let (graph, _) = explained(&answer, "out", "2");
    assert_eq!(graph.body(), "x + 0");
}

#[test]
fn identity_elim_divide_by_one_keeps_divide_in_explanation() {
    let answer = document::evaluate(
        r#"
spec identity_div_one
data x: 2
rule out: x / 1
"#,
        "identity_div_one",
    );
    let (graph, _) = explained(&answer, "out", "2");
    assert_eq!(graph.body(), "x / 1");
}

#[test]
fn identity_elim_power_one_keeps_power_in_explanation() {
    let answer = document::evaluate(
        r#"
spec identity_pow_one
data x: 2
rule out: x ^ 1
"#,
        "identity_pow_one",
    );
    let (graph, _) = explained(&answer, "out", "2");
    assert_eq!(graph.body(), "x ^ 1");
}

#[test]
fn number_as_number_conversion_appears_in_explanation() {
    let answer = document::evaluate(
        r#"
spec as_number
rule out: 100 as number
"#,
        "as_number",
    );
    let (graph, _) = explained(&answer, "out", "100");
    assert_eq!(graph.body(), "100 as number");
    let json = serde_json::to_value(graph).expect("serialize explanation");
    let steps = json["steps"].as_array().expect("serialized steps");
    let conversion = steps.last().expect("conversion");
    assert_eq!(conversion["op"], "conversion");
    assert_eq!(conversion["expression"], graph.body());
}

#[test]
fn measure_as_unit_conversion_narrated_when_folded() {
    let answer = document::load_ok(
        r#"
spec measure_as
uses lemma units
data mass: units.mass
  -> suggest 2 kilogram
rule out: mass as gram
"#,
    )
    .evaluate(
        "measure_as",
        "2026",
        "2026",
        data! {"mass": InputValue::Amount(2.into(), "kilogram".into())},
    )
    .expect("evaluate");
    let (graph, _) = explained(&answer, "out", "2000 gram");
    assert_eq!(graph.body(), "mass as gram");
    let json = serde_json::to_value(graph).expect("serialize explanation");
    let steps = json["steps"].as_array().expect("serialized steps");
    let conversion = steps.last().expect("conversion");
    assert_eq!(conversion["op"], "conversion");
    assert_eq!(conversion["expression"], graph.body());
}

#[test]
fn sum_reorder_still_explains_source_operand_identity() {
    let answer = document::evaluate(
        r#"
spec sum_order
rule out: 2 + 1
"#,
        "sum_order",
    );
    let (graph, root) = explained(&answer, "out", "3");
    assert_eq!(graph.body(), "2 + 1");
    let json = serde_json::to_value(graph).expect("serialize explanation");
    let steps = json["steps"].as_array().expect("serialized steps");
    assert_eq!(json["body"], "2 + 1");
    assert_eq!(steps.last().expect("sum")["op"], "add");
    assert_reads(graph, root, &[("2", Some("2")), ("1", Some("1"))]);
}

#[test]
fn static_unless_explain_false_value_parity() {
    let engine = document::load_ok(
        r#"
spec parity_static
rule out: true unless 5 < 3 then false
"#,
    );
    let evaluate = || {
        engine
            .evaluate("parity_static", "2026", "2026", data! {})
            .expect("evaluate")
    };
    let without = evaluate();
    let with = evaluate();
    let graph = with["out"].explain();
    assert_eq!(graph.root().expect("root").format(), Some("true"));
    assert_eq!(without["out"].format(), with["out"].format());
    assert!(without["out"].violations().is_empty());
    assert!(with["out"].violations().is_empty());
    assert!(std::ptr::eq(graph, with["out"].explain()));
}

#[test]
fn explain_lower_unless_condition_veto_does_not_change_value() {
    let engine = document::load_ok(
        r#"
spec lower_veto
data x: number
rule out: 1
  unless 1 / x > 0 then 99
  unless true then 2
"#,
    );
    let evaluate = || {
        engine
            .evaluate("lower_veto", "2026", "2026", lemma_engine::data! {"x":0})
            .expect("evaluate")
    };
    let without = evaluate();
    assert_eq!(without["out"], 2);
    let with = evaluate();
    let out = &with["out"];
    let tip = out
        .explain()
        .last()
        .expect("explanation of the winning rule");
    assert_eq!(*out, 2);
    assert!(tip.value().expect("winner") == rust_decimal::Decimal::from(2));
}

#[test]
fn chained_static_unless_on_rule_ref() {
    let answer = document::evaluate(
        r#"
spec chained_ref
rule base: 1 unless false then 9
rule out: base
"#,
        "chained_ref",
    );
    let (graph, root) = explained(&answer, "out", "1");
    let base = member(graph, "", "base");
    assert_eq!(root.op, "name");
    assert_eq!(root.reads.len(), 1);
    assert!(std::ptr::eq(&graph[root.reads[0]], base));
    choice(graph, base, &[("false", "false")], "1");
    let json = serde_json::to_value(graph).expect("serialize explanation");
    assert_eq!(json["steps"][root.reads[0]]["member"], "base");
}

#[test]
fn runtime_falsified_unless_still_flips() {
    let answer = document::evaluate(
        r#"
spec runtime_flip
data n: 5
rule out: true unless n < 3 then false
"#,
        "runtime_flip",
    );
    let (graph, root) = explained(&answer, "out", "true");
    choice(graph, root, &[("n < 3", "false")], "true");
}

#[test]
fn last_match_wins_static_true_over_earlier_true() {
    let answer = document::evaluate(
        r#"
spec two_true
rule out: 0 unless true then 1 unless true then 2
"#,
        "two_true",
    );
    let (graph, root) = explained(&answer, "out", "2");
    choice(graph, root, &[("true", "true")], "2");
}

#[test]
fn held_and_cause_stops_at_rule_ref_not_dependency_data() {
    let answer = document::load_ok(
        r#"
spec premium_membership
uses lemma units
data start: date
data length: units.calendar
rule valid: now in start...start + length

spec film_access
uses premium_membership
data type: text
  -> option "rental"
  -> option "purchase"
data views_consumed: number
data premium_member: boolean
rule max_views: 3
  unless premium_membership.valid then 10
  unless premium_member then 5
rule can_view: no
  unless type is "rental" and views_consumed < max_views then yes
  unless type is "purchase" then yes
"#,
    )
    .evaluate(
        "film_access",
        "2026",
        "2026",
        data! {"type": "rental", "views_consumed": 3, "premium_member": true},
    )
    .expect("evaluate");
    let (graph, root) = explained(&answer, "can_view", "true");
    choice(
        graph,
        root,
        &[
            ("type is \"purchase\"", "false"),
            ("type is \"rental\" and views_consumed < max_views", "true"),
        ],
        "yes",
    );
    let guard = &graph[root.reads[1]];
    let comparison = &graph[guard.reads[1]];
    assert_reads(
        graph,
        comparison,
        &[("views_consumed", Some("3")), ("max_views", Some("5"))],
    );
    let limit = member(graph, "", "max_views");
    let reference = &graph[comparison.reads[1]];
    assert_eq!(reference.op, "name");
    assert!(std::ptr::eq(&graph[reference.reads[0]], limit));
    assert_eq!(limit.format(), Some("5"));
    choice(graph, limit, &[("premium_member", "true")], "5");
    assert_eq!(
        graph.to_string(),
        "\
can_view: true
├─ type is not \"purchase\"
│  └─ type: rental
└─ type is \"rental\" and views_consumed < max_views
   ├─ views_consumed: 3
   └─ max_views: 5
      └─ premium_member: true"
    );
}

#[test]
fn held_literal_is_cause_omits_restated_data() {
    let answer = document::load_ok(
        r#"
spec rental_only
data type: text
rule out: no
  unless type is "rental" then yes
"#,
    )
    .evaluate("rental_only", "2026", "2026", data! {"type": "rental"})
    .expect("evaluate");
    let (graph, root) = explained(&answer, "out", "true");
    choice(graph, root, &[("type is \"rental\"", "true")], "yes");
    assert_eq!(graph.to_string(), "out: true\n└─ type is \"rental\"");
}

#[test]
fn not_taken_literal_is_keeps_actual_data_value() {
    let answer = document::load_ok(
        r#"
spec film_access
data type: text
  -> option "rental"
  -> option "purchase"
data views_consumed: number
data max_views: number
rule can_view: no
  unless type is "rental" and views_consumed < max_views then yes
  unless type is "purchase" then yes
"#,
    )
    .evaluate(
        "film_access",
        "2026",
        "2026",
        data! {"type": "rental", "views_consumed": 6, "max_views": 5},
    )
    .expect("evaluate");
    let (graph, root) = explained(&answer, "can_view", "false");
    let guard = choice(
        graph,
        root,
        &[
            ("type is \"purchase\"", "false"),
            ("type is \"rental\" and views_consumed < max_views", "false"),
        ],
        "no",
    );
    assert_reads(
        graph,
        guard,
        &[("type", Some("rental")), ("\"purchase\"", Some("purchase"))],
    );
}

const DEFERRED_RULE_WIRE: &str = r#"
spec source_spec
data x: number
rule computed: x * 2

spec inner
data slot: number
rule use_slot: slot
rule half: slot / 2

spec outer
uses src: source_spec
  -> with x: 5
uses i: inner
  -> with slot: src.computed
rule r: i.slot
rule r_div: i.slot / 2
rule r_use: i.use_slot
rule r_half: i.half
"#;

fn assert_wire(rule: &str, result: &str, inner: Option<&str>) {
    let answer = document::evaluate(DEFERRED_RULE_WIRE, "outer");
    assert_eq!(answer[rule].format(), Some(result));
    let graph = answer[rule].explain();
    let computed = member(graph, "src", "computed");
    assert_eq!(computed.expression(), "src.x * 2");
    assert_eq!(computed.body().as_deref(), Some("src.x * 2"));
    assert_eq!(computed.format(), Some("10"));
    assert_eq!(member(graph, "src", "x").format(), Some("5"));
    let owner = match inner {
        Some(name) => member(graph, "i", name),
        None => graph.root().expect("outer rule"),
    };
    assert_eq!(owner.format(), Some(result));
    let operand = if owner.op == "div" {
        &graph[owner.reads[0]]
    } else {
        owner
    };
    let slot = &graph[*operand.reads.last().expect("slot read")];
    assert_eq!(slot.path(), "i.slot");
    let [wire] = slot.reads.as_slice() else {
        panic!("slot must have exactly one binding")
    };
    let projection = &graph[*wire];
    assert_eq!(projection.op, "project");
    let target = &graph[*projection.reads.last().expect("projected calculation")];
    assert!(std::ptr::eq(target, computed));
    let text = graph.to_string();
    assert!(
        text.lines().any(|line| line.ends_with("src.computed: 10")),
        "{text}"
    );
    assert!(
        text.lines().any(|line| line.ends_with("src.x: 5")),
        "{text}"
    );
}

#[test]
fn deferred_with_rule_wire_explains_as_rule_ref() {
    assert_wire("r", "10", None);
}

#[test]
fn deferred_with_rule_wire_expands_under_arithmetic() {
    assert_wire("r_div", "5", None);
}

#[test]
fn deferred_with_rule_wire_expands_inside_instance_rule() {
    assert_wire("r_use", "10", Some("use_slot"));
}

#[test]
fn deferred_with_rule_wire_expands_inside_instance_arithmetic() {
    assert_wire("r_half", "5", Some("half"));
}
