#![cfg(feature = "compiler")]

//! Missing inputs and violation sources per outcome.
#[path = "support/document.rs"]
pub mod document;
use document::present_paths;
use lemma_engine::{Answer, Data, Engine, Requirement};

fn assert_gate(answer: &Answer, name: &str, decision: &str, possible: &[&str]) {
    assert_eq!(present_paths(answer, name), [decision]);
    for path in possible {
        assert!(answer[name].needed().contains(path), "{path}");
    }
}
// --- H. AND / Piecewise control release precision ---
//
// These cases pin the behavioral invariants tested by the deleted data_releases_* unit tests in
// execution_plan.rs and extend coverage with one new case (h5) that the old precomputed
// release table could not satisfy: a path released by two distinct control nodes, each blocking
// one route, where the old code over-reported the path as still missing.

/// Porting data_releases_and_does_not_release_path_still_reachable_outside:
/// When the AND short-circuits (flag=false), `expensive` is still needed for the
/// default body — it must remain in missing_data.
#[test]
fn h1_and_short_circuit_does_not_release_path_reachable_via_default_body() {
    let engine = document::load_ok(
        r#"
spec demo
data flag: boolean
data expensive: number
rule main: expensive
  unless flag and (expensive > 100) then 0
"#,
    );
    let mut data = lemma_engine::Data::new();
    data.insert("flag", false);
    let response = engine.evaluate("demo", "2026", data).expect("evaluate");
    let outcome = &response["main"];
    let md = outcome.needed();
    assert!(
        md.contains("expensive"),
        "expensive is still needed via default body; must not be released when flag=false: {outcome:?}"
    );
}

// Porting data_releases_nested_and_each_node_has_own_entry:
// a and b and c — when a=false, both b and c must be released.
#[test]
fn h2_nested_and_first_false_releases_all_right_operands() {
    let engine = document::load_ok(
        r#"
spec demo
data a: boolean
data b: boolean
data c: boolean
rule main: a and b and c
"#,
    );
    let mut data = lemma_engine::Data::new();
    data.insert("a", false);
    let response = engine.evaluate("demo", "2026", data).expect("evaluate");
    let outcome = &response["main"];
    let md = outcome.needed();
    assert!(
        !md.contains("b"),
        "b must be released when a=false (outer And short-circuits): {outcome:?}"
    );
    assert!(
        !md.contains("c"),
        "c must be released when a=false (outer And short-circuits): {outcome:?}"
    );
}

// Nested AND: when a=true but b=false, c is released and a is not listed.
#[test]
fn h3_nested_and_middle_false_releases_rightmost_only() {
    let engine = document::load_ok(
        r#"
spec demo
data a: boolean
data b: boolean
data c: boolean
rule main: a and b and c
"#,
    );
    let mut data = lemma_engine::Data::new();
    data.insert("a", true);
    data.insert("b", false);
    let response = engine.evaluate("demo", "2026", data).expect("evaluate");
    let outcome = &response["main"];
    let md = outcome.needed();
    assert!(
        !md.contains("c"),
        "c must be released when b=false (inner And short-circuits): {outcome:?}"
    );
    assert!(
        !md.contains("a"),
        "a is supplied, must not appear: {outcome:?}"
    );
    assert!(
        !md.contains("b"),
        "b is supplied, must not appear: {outcome:?}"
    );
}

// Porting data_releases_piecewise_taken_multi_edge_releases_shared_body:
// `shared` appears in both the default body and flag_a's arm body. When flag_b
// arm is Taken, all routes to `shared` are dead — it must not appear in missing_data.
#[test]
fn h4_piecewise_taken_arm_releases_shared_body_all_routes_dead() {
    let engine = document::load_ok(
        r#"
spec demo
data shared: number
data flag_a: boolean
data flag_b: boolean
rule main: shared
  unless flag_a then shared
  unless flag_b then 0
"#,
    );
    // flag_b arm is taken: default body (shared) and flag_a body (shared) are both dead.
    let mut data = lemma_engine::Data::new();
    data.insert("flag_b", true);
    let response = engine.evaluate("demo", "2026", data).expect("evaluate");
    let outcome = &response["main"];
    let md = outcome.needed();
    assert!(
        !md.contains("shared"),
        "all routes to shared are dead when flag_b arm is taken; must be released: {outcome:?}"
    );
    assert!(
        !md.contains("flag_a"),
        "flag_a's arm is dead when flag_b arm is taken: {outcome:?}"
    );
}

// Porting data_releases_piecewise_not_taken_releases_arm_body /
// data_releases_piecewise_default_wins_releases_unless_bodies:
// When the unless condition is false (arm NOT taken, default wins), the arm body is not
// needed and must not appear in missing_data.
#[test]
fn h5_piecewise_arm_not_taken_arm_body_absent_from_missing_data() {
    let engine = document::load_ok(
        r#"
spec demo
data flag: boolean
data expensive: number
rule main: 1
  unless flag then expensive
"#,
    );
    let mut data = lemma_engine::Data::new();
    data.insert("flag", false);
    let response = engine.evaluate("demo", "2026", data).expect("evaluate");
    let outcome = &response["main"];
    let md = outcome.needed();
    assert!(
        !md.contains("expensive"),
        "flag=false → default wins → arm body expensive must be released: {outcome:?}"
    );
}

// New precision case — two distinct piecewise control nodes each blocking one route to
// `expensive`.
//
// Spec structure (two rules, because Lemma does not allow nested `unless` in expressions):
// ```
// rule guarded: expensive
//   unless flag_inner then 0
//
// rule main: expensive
//   unless flag_outer then guarded
// ```
//
// The NormalForm DAG for `main` (after rule inlining) contains:
//   P_outer = Piecewise(flag_outer): default=expensive, arm=P_inner
//   P_inner = Piecewise(flag_inner): default=expensive, arm=0
//
// Routes to `expensive`:
//   Route 1: P_outer default body  → dead when P_outer arm is Taken (flag_outer=true)
//   Route 2: P_inner default body  → dead when P_inner arm is Taken (flag_inner=true)
//
// When flag_outer=true AND flag_inner=true, and `expensive` not provided:
//   - P_outer Taken: Route 1 dead. Result comes from P_inner.
//   - P_inner Taken: Route 2 dead. Result = 0.
//   - Every route to `expensive` is blocked → `expensive` must not appear in missing_data.
//
// Why the precomputed release table (before Part 3) fails:
// `fill_structural_needed` walks all DAG nodes, so structural_needed["main"] includes
// `expensive` via both routes. Then:
// - P_outer arm-taken analysis: slots["expensive"] = {default_leaf, P_inner} — P_inner
//   also carries expensive, so dead_children={default_leaf} does not cover all slots →
//   not released.
// - P_inner arm-taken analysis: bypass_leaves(main_root, skip=P_inner) traverses P_outer
//   and collects `expensive` from P_outer's default body → expensive is in bypass →
//   released_for_dead_children skips it.
//
// Result: released={}, expensive remains in structural_needed−bound → over-reported.
//
// The decision-aware reachability walk (Part 3) prunes from the actual root with actual
// control decisions simultaneously and correctly finds `expensive` unreachable.
//
// This test pins the precision case that the walk must satisfy.
#[test]
fn h6_two_control_nodes_each_blocking_one_route_expensive_released() {
    let engine = document::load_ok(
        r#"
spec demo
data flag_outer: boolean
data flag_inner: boolean
data expensive: number

rule guarded: expensive
  unless flag_inner then 0

rule main: expensive
  unless flag_outer then guarded
"#,
    );
    let mut data = lemma_engine::Data::new();
    data.insert("flag_outer", true);
    data.insert("flag_inner", true);
    let response = engine.evaluate("demo", "2026", data).expect("evaluate");
    let outcome = &response["main"];
    let md = outcome.needed();
    assert!(
        !md.contains("expensive"),
        "both routes to expensive are blocked by two independent piecewise decisions; \
         expensive must be released — not over-reported as missing: {outcome:?}"
    );
}

// --- A. Complete vs incomplete ---

#[test]
fn a1_full_overlay_all_missing_data_empty() {
    let engine = document::load_ok(
        r#"
spec demo
data a: number
data b: number
rule main: a + b
"#,
    );
    let response = engine
        .evaluate("demo", "2026", lemma_engine::data! {"a":1,"b":2})
        .expect("evaluate");
    let main = &response["main"];
    assert!(main.value().is_some(), "{main:?}");
    assert!(main.needed().is_empty(), "{main:?}");
}

#[test]
fn a2_no_inputs_lists_all_operands_in_declaration_order() {
    let engine = document::load_ok(
        r#"
spec demo
data a: number
data b: number
data c: number
rule main: a + b + c
"#,
    );
    let response = engine.evaluate("demo", "2026", Data::new()).unwrap();
    assert_eq!(present_paths(&response, "main"), &["a", "b", "c"]);
}

#[test]
fn a3_partial_overlay_omits_supplied_keys() {
    let engine = document::load_ok(
        r#"
spec demo
data a: number
data b: number
data c: number
rule main: a + b + c
"#,
    );
    let mut data = Data::new();
    data.insert("a", 1);
    let response = engine.evaluate("demo", "2026", data).unwrap();
    assert_eq!(present_paths(&response, "main"), &["b", "c"]);
}

#[test]
fn a4_prefill_absent_suggest_present_in_missing_data() {
    let engine = document::load_ok(
        r#"
spec demo
data prefilled: 10
data suggested: number -> suggest 5
data required: number
rule main: prefilled + suggested + required
"#,
    );
    let response = engine
        .evaluate("demo", "2026", lemma_engine::data! {})
        .expect("evaluate");
    let md = response["main"].needed();
    assert!(!md.contains("prefilled"));
    assert!(md.contains("suggested"));
    assert!(md.contains("required"));
}

// --- B. Per-rule scoping ---

#[test]
fn b1_two_rules_do_not_cross_leak_missing_data() {
    let engine = document::load_ok(
        r#"
spec demo
data x: number
data y: number
rule r1: x
rule r2: y
"#,
    );
    let response = engine.evaluate("demo", "2026", Data::new()).unwrap();
    assert_eq!(present_paths(&response, "r1"), &["x"]);
    assert_eq!(present_paths(&response, "r2"), &["y"]);
}

#[test]
fn b2_r1_needs_no_y_and_reads_no_r2() {
    let engine = document::load_ok(
        r#"
spec demo
data x: number
data y: number
rule r1: x
rule r2: y
"#,
    );
    let response = engine.evaluate("demo", "2026", Data::new()).unwrap();
    let r1 = response.get("r1").unwrap();
    assert_eq!(present_paths(&response, "r1"), ["x"]);
    assert!(!r1.needed().contains("y"));
    assert!(r1
        .explain()
        .iter()
        .all(|step| !matches!(step.member.as_deref(), Some("r2" | "y"))));
}

#[test]
fn b3_shared_unbound_input_listed_on_both_rules() {
    let engine = document::load_ok(
        r#"
spec demo
data s: number
data t: number
rule r1: s + 1
rule r2: s + t
"#,
    );
    let response = engine.evaluate("demo", "2026", Data::new()).unwrap();
    assert_eq!(present_paths(&response, "r1"), ["s"]);
    assert_eq!(present_paths(&response, "r2"), ["s", "t"]);
    let response = engine
        .evaluate("demo", "2026", lemma_engine::data! {"s":3})
        .unwrap();
    assert!(response["r1"].needed().is_empty());
    assert_eq!(present_paths(&response, "r2"), ["t"]);
    assert!(!response["r2"].needed().contains("s"));
}

#[test]
fn b4_only_incomplete_sibling_has_non_empty_missing_data() {
    let engine = document::load_ok(
        r#"
spec demo
data ready: 1
data need: number
rule ok: ready
rule incomplete: need
"#,
    );
    let response = engine.evaluate("demo", "2026", Data::new()).unwrap();
    assert!(
        response["ok"].needed().is_empty(),
        "ok must have empty missing_data: {:?}",
        present_paths(&response, "ok")
    );
    assert_eq!(present_paths(&response, "incomplete"), &["need"]);
}
// --- C. Unless / piecewise ---

const CHOOSER: &str = r#"
spec chooser
data mode: text -> options "simple", "complex"
data simple_input: number
data complex_input_a: number
data complex_input_b: number
rule result: veto "pick mode"
  unless mode is "simple" then simple_input
  unless mode is "complex" then complex_input_a + complex_input_b
"#;
#[test]
fn c1_mode_unbound_lists_mode_and_live_arm_inputs() {
    let engine = document::load_ok(CHOOSER);
    let response = engine
        .evaluate("chooser", "2026", lemma_engine::data! {})
        .expect("evaluate");
    let outcome = &response["result"];
    let md = outcome.needed();
    assert!(md.contains("mode"), "mode: {outcome:?}");
    assert!(
        md.contains("simple_input"),
        "default/simple live: {outcome:?}"
    );
    assert!(
        md.contains("complex_input_a"),
        "complex arm live while mode unbound: {outcome:?}"
    );
    assert!(
        md.contains("complex_input_b"),
        "complex arm live while mode unbound: {outcome:?}"
    );
}

#[test]
fn c2_mode_simple_prunes_complex_inputs() {
    let engine = document::load_ok(CHOOSER);
    let mut data = lemma_engine::Data::new();
    data.insert("mode", "simple");
    let response = engine.evaluate("chooser", "2026", data).expect("evaluate");
    let outcome = &response["result"];
    let md = outcome.needed();
    assert!(
        !md.contains("complex_input_a"),
        "complex pruned: {outcome:?}"
    );
    assert!(
        !md.contains("complex_input_b"),
        "complex pruned: {outcome:?}"
    );
    assert!(
        md.contains("simple_input"),
        "simple_input still missing: {outcome:?}"
    );
    assert!(!md.contains("mode"), "mode supplied: {outcome:?}");
}

#[test]
fn c3_mode_complex_prunes_simple_input() {
    let engine = document::load_ok(CHOOSER);
    let mut data = lemma_engine::Data::new();
    data.insert("mode", "complex");
    let response = engine.evaluate("chooser", "2026", data).expect("evaluate");
    let outcome = &response["result"];
    let md = outcome.needed();
    assert!(!md.contains("simple_input"), "simple pruned: {outcome:?}");
    assert!(md.contains("complex_input_a"), "{outcome:?}");
    assert!(md.contains("complex_input_b"), "{outcome:?}");
}

#[test]
fn c4_unless_wins_releases_default_arm_data() {
    // Default arm uses `expensive`; unless arm uses `threshold`. When unless wins,
    // on_arm_taken releases default-only paths — expensive absent from missing_data.
    let engine = document::load_ok(
        r#"
spec demo
uses lemma std
data expensive: number
data threshold: number
rule main: expensive * 2
  unless std.now > 1970-01-01 then threshold + 1
"#,
    );
    let mut data = lemma_engine::Data::new();
    data.insert(
        "std.now",
        lemma_engine::InputValue::Date("2026-03-07".into()),
    );
    data.insert("threshold", 4);
    let response = engine.evaluate("demo", "2026", data).expect("evaluate");
    let outcome = &response["main"];
    let md = outcome.needed();
    assert!(
        !md.contains("expensive"),
        "unless win must release default-only expensive: {outcome:?}"
    );
    assert!(!md.contains("threshold"), "threshold supplied: {outcome:?}");
    assert!(
        md.is_empty(),
        "no unbound live inputs when unless wins with threshold: {outcome:?}"
    );
}

#[test]
fn c5_statically_dead_unless_arm_data_absent() {
    let engine = document::load_ok(
        r#"
spec demo
data flag: boolean
rule main: 1
  unless flag and (1 > 2) then 2
"#,
    );
    let response = engine
        .evaluate("demo", "2026", lemma_engine::data! {})
        .expect("evaluate");
    let outcome = &response["main"];
    let md = outcome.needed();
    assert!(
        !md.contains("flag"),
        "statically dead unless must not require flag: {outcome:?}"
    );
    assert!(
        outcome.value().is_some(),
        "statically collapsed default must evaluate: {:?}",
        outcome
    );
}

// --- D. And / remaining-live ---

#[test]
fn d1_false_and_does_not_list_right_operand() {
    let engine = document::load_ok(
        r#"
spec demo
data flag: boolean
data expensive: number
rule main: flag and expensive > 0
"#,
    );
    let mut data = lemma_engine::Data::new();
    data.insert("flag", false);
    let response = engine.evaluate("demo", "2026", data).expect("evaluate");
    let outcome = &response["main"];
    let md = outcome.needed();
    assert!(
        !md.contains("expensive"),
        "false and must not need expensive: {outcome:?}"
    );
}

#[test]
fn d2_left_missing_still_lists_remaining_operands() {
    let engine = document::load_ok(
        r#"
spec demo
data a: number
data b: number
data c: number
rule main: a + b + c
"#,
    );
    let response = engine
        .evaluate("demo", "2026", lemma_engine::data! {})
        .expect("evaluate");
    let outcome = &response["main"];
    let md = outcome.needed();
    assert!(md.contains("a"), "{outcome:?}");
    assert!(md.contains("b"), "{outcome:?}");
    assert!(md.contains("c"), "{outcome:?}");
}

// Product left MissingData must still walk the loading embed so unless last-match
// dead edges record. `is_smoker=true` (last unless) prunes former/years.
#[test]
fn d3_product_missing_left_still_prunes_unless_under_right_embed() {
    let engine = document::load_ok(
        r#"
spec demo
data missing_factor: number
data is_smoker: boolean
data is_former_smoker: boolean
data years_since_quit: number
rule loading: 1
  unless is_former_smoker then years_since_quit + 1
  unless is_smoker then 2
rule main: missing_factor * loading
"#,
    );
    let mut data = lemma_engine::Data::new();
    data.insert("is_smoker", true);
    let response = engine.evaluate("demo", "2026", data).expect("evaluate");
    let outcome = &response["main"];
    let md = outcome.needed();
    assert!(
        md.contains("missing_factor"),
        "live unbound product operand must remain: {outcome:?}"
    );
    assert!(
        !md.contains("is_former_smoker"),
        "former arm must be dead when last unless is_smoker=true: {outcome:?}"
    );
    assert!(
        !md.contains("years_since_quit"),
        "years_since_quit must be dead when last unless is_smoker=true: {outcome:?}"
    );
}

// And Propagate (left MissingData) with a decided right conjunct: `is_smoker`
// settles `loading` to 2, so the former-smoker arms add nothing to missing_data.
#[test]
fn d4_and_propagate_with_decided_right_lists_left_only() {
    let engine = document::load_ok(
        r#"
spec demo
data missing_flag: boolean
data is_smoker: boolean
data is_former_smoker: boolean
data years_since_quit: number
rule loading: 1
  unless is_former_smoker then years_since_quit + 1
  unless is_smoker then 2
rule main: missing_flag and (loading > 0)
"#,
    );
    let mut data = lemma_engine::Data::new();
    data.insert("is_smoker", true);
    let response = engine.evaluate("demo", "2026", data).expect("evaluate");
    let outcome = &response["main"];
    let md = outcome.needed();
    assert!(
        md.contains("missing_flag"),
        "propagating left MissingData must remain listed: {outcome:?}"
    );
    assert!(
        !md.contains("is_former_smoker"),
        "decided right conjunct adds no missing data: {outcome:?}"
    );
    assert!(
        !md.contains("years_since_quit"),
        "decided right conjunct adds no missing data: {outcome:?}"
    );
}

fn assert_sources(
    engine: &Engine,
    data: impl Fn() -> Data,
    expected: &[(&str, Requirement, Option<&str>)],
) {
    for explain in [false, true] {
        let answer = engine.evaluate("demo", "2026", data()).unwrap();
        let main = &answer["main"];
        if explain {
            let root = main.explain().root().expect("main");
            assert_eq!(
                serde_json::to_value(root.violations()).unwrap(),
                serde_json::to_value(main.violations()).unwrap()
            );
        }
        assert!(main.value().is_none());
        let sources = main.violations();
        assert_eq!(sources.len(), expected.len(), "{sources:?}");
        for (source, (path, requirement, message)) in sources.iter().zip(expected) {
            assert_eq!(source.path, *path);
            assert_eq!(&source.requirement, requirement);
            assert_eq!(source.message.as_deref(), *message);
            if *requirement == Requirement::Present {
                assert!(main.needed().contains(path), "{path}: {main:?}");
            }
        }
        assert_eq!(
            main.needed().is_empty(),
            expected
                .iter()
                .all(|(_, req, _)| *req != Requirement::Present)
        );
    }
}

#[test]
fn d5b_zero_divisor_is_checked_after_the_dividend_is_supplied() {
    let engine = document::load_ok(
        r#"
spec demo
data loading: number
data denom: number
rule main: loading / denom
"#,
    );
    assert_sources(
        &engine,
        || lemma_engine::data! {"denom":0},
        &[("loading", Requirement::Present, None)],
    );
    assert_sources(
        &engine,
        || lemma_engine::data! {"denom":0,"loading":1},
        &[("main", Requirement::DivisorNotZero, None)],
    );
}

// Product inverse term is a present zero: clear unbound factors that cannot un-veto.
#[test]
fn d5c_zero_divisor_is_checked_after_both_factors_are_supplied() {
    let engine = document::load_ok(
        r#"
spec demo
data a: number
data b: number
data c: number
rule main: a * b / c
"#,
    );
    assert_sources(
        &engine,
        || lemma_engine::data! {"c":0},
        &[
            ("a", Requirement::Present, None),
            ("b", Requirement::Present, None),
        ],
    );
    assert_sources(
        &engine,
        || lemma_engine::data! {"a":1,"b":2,"c":0},
        &[("main", Requirement::DivisorNotZero, None)],
    );
}

#[test]
fn d5_product_collects_division_and_missing_input_sources() {
    let engine = document::load_ok(
        r#"
spec demo
data denom: number
data is_smoker: boolean
data is_former_smoker: boolean
data years_since_quit: number
rule loading: 1
  unless is_former_smoker then years_since_quit + 1
  unless is_smoker then 2
rule main: (1 / denom) * loading
"#,
    );
    assert_sources(
        &engine,
        || lemma_engine::data! {"denom":0},
        &[
            ("main", Requirement::DivisorNotZero, None),
            ("is_smoker", Requirement::Present, None),
        ],
    );
    assert_sources(
        &engine,
        || lemma_engine::data! {"denom":0,"is_smoker":true},
        &[("main", Requirement::DivisorNotZero, None)],
    );
}

#[test]
fn d6_product_collects_stated_and_missing_input_sources() {
    let engine = document::load_ok(
        r#"
spec demo
data age: number
data is_smoker: boolean
data is_former_smoker: boolean
data years_since_quit: number
rule base: veto "no rate"
  unless age < 70 then 10
rule loading: 1
  unless is_former_smoker then years_since_quit + 1
  unless is_smoker then 2
rule main: base * loading
"#,
    );
    assert_sources(
        &engine,
        || lemma_engine::data! {"age":80},
        &[
            ("base", Requirement::Stated, Some("no rate")),
            ("is_smoker", Requirement::Present, None),
        ],
    );
    assert_sources(
        &engine,
        || lemma_engine::data! {"age":80,"is_smoker":true},
        &[("base", Requirement::Stated, Some("no rate"))],
    );
}

#[test]
fn d7_product_preserves_both_missing_and_stated_sources() {
    let engine = document::load_ok(
        r#"
spec demo
data missing_factor: number
data age: number
rule base: veto "no rate"
  unless age < 70 then 10
rule main: missing_factor * base
"#,
    );
    assert_sources(
        &engine,
        || lemma_engine::data! {"age":80},
        &[
            ("missing_factor", Requirement::Present, None),
            ("base", Requirement::Stated, Some("no rate")),
        ],
    );
    assert_sources(
        &engine,
        || lemma_engine::data! {"age":80,"missing_factor":1},
        &[("base", Requirement::Stated, Some("no rate"))],
    );
}

#[test]
fn d8_and_missing_left_is_missing_data_despite_later_definitive_veto() {
    let engine = document::load_ok(
        r#"
spec demo
data missing_flag: boolean
data age: number
rule base: veto "no rate"
  unless age < 70 then 10
rule main: missing_flag and (base > 0)
"#,
    );
    for explain in [false, true] {
        let answer = engine
            .evaluate("demo", "2026", lemma_engine::data! {"age":80})
            .expect("evaluate");
        let main = &answer["main"];
        assert!(main.value().is_none());
        let sources = main.violations();
        let first = sources.first().expect("missing left flag");
        assert_eq!(first.requirement, lemma_engine::Requirement::Present);
        assert_eq!(first.path, "missing_flag");
        assert_eq!(sources.len(), 2);
        assert_eq!(sources[1].requirement, Requirement::Stated);
        assert_eq!(sources[1].path, "base");
        assert_eq!(sources[1].message.as_deref(), Some("no rate"));
        if explain {
            assert_eq!(
                main.explain().to_string().lines().next(),
                Some("main: Required data 'missing_flag' was not provided., no rate")
            );
        }
        assert!(main.needed().contains("missing_flag"));
        assert!(!main.needed().contains("age"));
    }
}

// `false and veto` answers false: unbound left is outcome-relevant because a false binding
// does not need the right conjunct.
#[test]
fn d8c_false_and_later_definitive_veto_answers_false() {
    let engine = document::load_ok(
        r#"
spec demo
data missing_flag: boolean
data age: number
rule base: veto "no rate"
  unless age < 70 then 10
rule main: missing_flag and (base > 0)
"#,
    );
    let mut data = Data::new();
    data.insert("missing_flag", false);
    data.insert("age", 80);
    let response = engine.evaluate("demo", "2026", data).unwrap();
    let main = &response["main"];
    assert!(matches!(
        main.value(),
        Some(lemma_engine::Value::Boolean(false))
    ));
    assert!(main.violations().is_empty());
    assert!(main.needed().is_empty());
}

#[test]
fn d8b_and_left_definitive_veto_is_value_right_is_visited() {
    let engine = document::load_ok(
        r#"
spec demo
rule x: veto "left veto"
rule y: veto "right veto"
rule z: x and y
"#,
    );
    for explain in [false, true] {
        let answer = engine
            .evaluate("demo", "2026", lemma_engine::data! {})
            .expect("evaluate");
        let z = &answer["z"];
        assert!(z.value().is_none());
        assert!(z.needed().is_empty());
        assert_eq!(
            z.violations()
                .iter()
                .map(|s| s.message.as_deref())
                .collect::<Vec<_>>(),
            [Some("left veto"), Some("right veto")]
        );
        assert_eq!(
            z.violations()
                .first()
                .expect("left veto")
                .message
                .as_deref(),
            Some("left veto")
        );
        if explain {
            let graph = z.explain();
            let root = graph.root().expect("and");
            assert_eq!(
                root.violations()
                    .first()
                    .expect("left veto")
                    .message
                    .as_deref(),
                Some("left veto")
            );
            assert_eq!(
                root.reads
                    .iter()
                    .map(|&id| graph[id].expression.as_str())
                    .collect::<Vec<_>>(),
                ["x", "y"]
            );
        }
    }
}
/// Comparison left MissingData must still walk right embed so unless last-match prunes
/// (parity with d3 product operand order).
#[test]
fn d9_comparison_missing_left_still_prunes_unless_under_right_embed() {
    let engine = document::load_ok(
        r#"
spec demo
data missing_threshold: number
data is_smoker: boolean
data is_former_smoker: boolean
data years_since_quit: number
rule loading: 1
  unless is_former_smoker then years_since_quit + 1
  unless is_smoker then 2
rule main: missing_threshold > loading
"#,
    );
    let mut data = lemma_engine::Data::new();
    data.insert("is_smoker", true);
    let response = engine.evaluate("demo", "2026", data).expect("evaluate");
    let outcome = &response["main"];
    let md = outcome.needed();
    assert!(
        md.contains("missing_threshold"),
        "live unbound comparison left must remain: {outcome:?}"
    );
    assert!(
        !md.contains("is_former_smoker"),
        "former arm must be dead when last unless is_smoker=true: {outcome:?}"
    );
    assert!(
        !md.contains("years_since_quit"),
        "years_since_quit must be dead when last unless is_smoker=true: {outcome:?}"
    );
}

#[test]
fn d10_comparison_preserves_both_missing_and_stated_sources() {
    let engine = document::load_ok(
        r#"
spec demo
data missing_threshold: number
data age: number
rule base: veto "no rate"
  unless age < 70 then 10
rule main: missing_threshold > base
"#,
    );
    assert_sources(
        &engine,
        || lemma_engine::data! {"age":80},
        &[
            ("missing_threshold", Requirement::Present, None),
            ("base", Requirement::Stated, Some("no rate")),
        ],
    );
    assert_sources(
        &engine,
        || lemma_engine::data! {"age":80,"missing_threshold":1},
        &[("base", Requirement::Stated, Some("no rate"))],
    );
}

#[test]
fn d11_range_preserves_both_missing_and_stated_sources() {
    let engine = document::load_ok(
        r#"
spec demo
data missing_threshold: number
data age: number
rule base: veto "no rate"
  unless age < 70 then 10
rule main: missing_threshold...base
"#,
    );
    assert_sources(
        &engine,
        || lemma_engine::data! {"age":80},
        &[
            ("missing_threshold", Requirement::Present, None),
            ("base", Requirement::Stated, Some("no rate")),
        ],
    );
    assert_sources(
        &engine,
        || lemma_engine::data! {"age":80,"missing_threshold":1},
        &[("base", Requirement::Stated, Some("no rate"))],
    );
}

#[test]
fn d12_containment_preserves_both_missing_and_stated_sources() {
    let engine = document::load_ok(
        r#"
spec demo
data missing_threshold: number
data age: number
rule base: veto "no rate"
  unless age < 70 then 10
rule main: missing_threshold in 0...base
"#,
    );
    assert_sources(
        &engine,
        || lemma_engine::data! {"age":80},
        &[
            ("missing_threshold", Requirement::Present, None),
            ("base", Requirement::Stated, Some("no rate")),
        ],
    );
    assert_sources(
        &engine,
        || lemma_engine::data! {"age":80,"missing_threshold":1},
        &[("base", Requirement::Stated, Some("no rate"))],
    );
}

#[test]
fn d13_comparison_with_known_left_operand_reports_stated_source() {
    let engine = document::load_ok(
        r#"
spec demo
data age: number
rule base: veto "no rate"
  unless age < 70 then 10
rule main: 100 > base
"#,
    );
    assert_sources(
        &engine,
        || lemma_engine::data! {"age":80},
        &[("base", Requirement::Stated, Some("no rate"))],
    );
}

#[test]
fn d14_range_with_known_left_operand_reports_stated_source() {
    let engine = document::load_ok(
        r#"
spec demo
data age: number
rule base: veto "no rate"
  unless age < 70 then 10
rule main: 0...base
"#,
    );
    assert_sources(
        &engine,
        || lemma_engine::data! {"age":80},
        &[("base", Requirement::Stated, Some("no rate"))],
    );
}

#[test]
fn d15_containment_with_known_left_operand_reports_stated_source() {
    let engine = document::load_ok(
        r#"
spec demo
data age: number
rule base: veto "no rate"
  unless age < 70 then 10
rule main: 50 in 0...base
"#,
    );
    assert_sources(
        &engine,
        || lemma_engine::data! {"age":80},
        &[("base", Requirement::Stated, Some("no rate"))],
    );
}

// --- E. Embeds / references ---

#[test]
fn e1_rule_ref_surfaces_inner_unbound_on_outer_missing_data() {
    let engine = document::load_ok(
        r#"
spec inner
data slot: number
rule half: slot / 2

spec outer
uses i: inner
rule r: i.half + 1
"#,
    );
    let response = engine.evaluate("outer", "2026", Data::new()).unwrap();
    assert_eq!(
        present_paths(&response, "r"),
        &["i.slot"],
        "outer must list unbound slot under import alias"
    );
}

#[test]
fn e2_with_rule_ref_binding_omitted_from_missing_data() {
    let code = r#"
spec bag
data weight: number
data item_cost: number
rule total: weight * item_cost

spec calc
uses bag
  -> with item_cost: item_cost
data kind: text -> options "red", "blue"
rule item_cost: 1
  unless kind is "blue" then 2
rule total: bag.total
"#;
    let mut engine = Engine::new();
    engine.load(("with_bind.lemma", code)).unwrap();
    let response = engine.evaluate("calc", "2026", Data::new()).unwrap();
    assert_eq!(
        present_paths(&response, "total"),
        &["bag.weight", "kind"],
        "live unbound inputs; with-bound bag.item_cost omitted"
    );
}

#[test]
fn e3_nested_input_key_matches_show_data_key() {
    let engine = document::load_ok(
        r#"
spec inner
data slot: number
rule half: slot / 2

spec outer
uses i: inner
rule r: i.half
"#,
    );
    let response = engine.evaluate("outer", "2026", Data::new()).unwrap();
    let md = present_paths(&response, "r");
    assert_eq!(md, &["i.slot"], "nested unbound under uses alias");
    let inner = engine.plan("inner", "2026").unwrap();
    assert!(inner
        .show()
        .declaration
        .data
        .iter()
        .any(|d| d.reference.name == "slot"));
    let supplied = engine
        .evaluate("outer", "2026", lemma_engine::data! {"i.slot":6})
        .unwrap();
    assert_eq!(supplied["r"], 3);
}

// --- F. Explain parity ---

#[test]
fn f1_explain_true_false_same_missing_data_and_outcomes() {
    let engine = document::load_ok(
        r#"
spec demo
data a: number
data b: number
rule main: a + b
"#,
    );
    let evaluate = || {
        engine
            .evaluate("demo", "2026", lemma_engine::data! {"a":1})
            .expect("evaluate")
    };
    let plain = evaluate();
    let explained = evaluate();
    let graph = explained["main"].explain();
    for main in [&plain["main"], &explained["main"]] {
        assert!(main.value().is_none());
        assert!(main.needed().contains("b"));
        assert!(!main.needed().contains("a"));
        assert_eq!(main.format(), None);
        assert_eq!(
            serde_json::to_value(main.violations()).expect("sources"),
            serde_json::to_value(graph.root().expect("main").violations())
                .expect("explained sources")
        );
    }
}

#[test]
fn f2_fully_supplied_with_explain_missing_data_empty() {
    let engine = document::load_ok(
        r#"
spec demo
data a: number
rule main: a
"#,
    );
    let response = engine
        .evaluate("demo", "2026", lemma_engine::data! {"a":9})
        .expect("evaluate");
    let main = &response["main"];
    assert!(!main.explain().is_empty());
    assert!(main.needed().is_empty(), "{main:?}");
}

// --- G. Structure / show keys / order ---

#[test]
fn g2_every_missing_data_key_exists_in_show() {
    let engine = document::load_ok(
        r#"
spec demo
data a: number
data b: number
rule main: a + b
"#,
    );
    let response = engine.evaluate("demo", "2026", Data::new()).unwrap();
    let md = present_paths(&response, "main");
    assert_eq!(md, &["a", "b"]);
    let plan = engine.plan("demo", "2026").unwrap();
    let declared = plan
        .show()
        .declaration
        .data
        .iter()
        .map(|d| d.reference.to_string())
        .collect::<Vec<_>>();
    assert_eq!(md, declared);
}

// Reference-bound chain: local `code` inherits type from dependency `prev.code`,
// dependency slot is bound via `with prev.code: code`, and rule references `prev.name`
// which needs `prev.code`. The ultimate promptable target is `code`, not `prev.code`.
//
// Bug: `show.data` is empty while `missing_data` contains `code`.
// Both must agree: every key in `missing_data` must exist in `show.data`.
#[test]
fn g2b_reference_bound_chain_missing_data_key_exists_in_show() {
    let engine = document::load_ok(
        r#"
spec prev
data code: text -> options "AA", "BB"
rule name: veto "no code"
  unless code is "AA" then "Alpha"
  unless code is "BB" then "Beta"

spec current
uses prev
  -> with code: code
data code: prev.code -> option "SS"
rule name: prev.name
"#,
    );
    let response = engine.evaluate("current", "2026", Data::new()).unwrap();
    let md = present_paths(&response, "name");

    assert_eq!(md, ["code"]);
    let plan = engine.plan("current", "2026").unwrap();
    assert!(plan
        .show()
        .declaration
        .data
        .iter()
        .any(|d| d.reference.name == "code"));
    assert!(!response["name"].needed().contains("prev.code"));
}
fn assert_attach_invariant(response: &Answer) {
    let mut count = 0;
    for (name, result) in response.iter() {
        for source in result.violations() {
            if source.requirement == Requirement::Present {
                count += 1;
                assert!(!result.needed().is_empty(), "{name}");
                assert!(result.needed().contains(&source.path), "{name}: {source:?}");
            }
        }
    }
    assert!(count > 0);
}
/// Continue-eval paths that still settle MissingData must satisfy attach: veto path ∈ list.
#[test]
fn g4_attach_invariant_holds_after_continue_eval() {
    let engine = document::load_ok(
        r#"
spec demo
data missing_threshold: number
data is_smoker: boolean
data is_former_smoker: boolean
data years_since_quit: number
rule loading: 1
  unless is_former_smoker then years_since_quit + 1
  unless is_smoker then 2
rule main: missing_threshold > loading
"#,
    );
    let mut data = Data::new();
    data.insert("is_smoker", true);
    let comparison = engine.evaluate("demo", "2026", data).unwrap();
    assert_attach_invariant(&comparison);
    assert!(
        present_paths(&comparison, "main").contains(&"missing_threshold".to_string()),
        "comparison continue-eval must keep live unbound left: {:?}",
        present_paths(&comparison, "main")
    );

    let engine = document::load_ok(
        r#"
spec demo
data missing_flag: boolean
data is_smoker: boolean
data is_former_smoker: boolean
data years_since_quit: number
rule loading: 1
  unless is_former_smoker then years_since_quit + 1
  unless is_smoker then 2
rule main: missing_flag and (loading > 0)
"#,
    );
    let mut data = Data::new();
    data.insert("is_smoker", true);
    let and_case = engine.evaluate("demo", "2026", data).unwrap();
    assert_attach_invariant(&and_case);
    assert!(
        present_paths(&and_case, "main").contains(&"missing_flag".to_string()),
        "and continue-eval must keep live unbound left: {:?}",
        present_paths(&and_case, "main")
    );

    let engine = document::load_ok(
        r#"
spec demo
data a: number
data b: number
data c: number
rule main: a + b + c
"#,
    );
    let product = engine.evaluate("demo", "2026", Data::new()).unwrap();
    assert_attach_invariant(&product);
    assert!(
        present_paths(&product, "main").contains(&"a".to_string()),
        "product continue-eval must keep first missing operand: {:?}",
        present_paths(&product, "main")
    );
}

// Engine::evaluate must never attach MissingData veto with empty or mismatched missing_data.
#[test]
fn g5_engine_run_never_attaches_empty_missing_data() {
    let engine = document::load_ok(
        r#"
spec demo
data a: number
data b: number
rule main: a + b
"#,
    );
    assert_attach_invariant(&engine.evaluate("demo", "2026", Data::new()).unwrap());

    let engine = document::load_ok(
        r#"
spec demo
data missing_threshold: number
data is_smoker: boolean
data is_former_smoker: boolean
data years_since_quit: number
rule loading: 1
  unless is_former_smoker then years_since_quit + 1
  unless is_smoker then 2
rule main: missing_threshold > loading
"#,
    );
    let mut data = Data::new();
    data.insert("is_smoker", true);
    assert_attach_invariant(&engine.evaluate("demo", "2026", data).unwrap());

    let engine = document::load_ok(
        r#"
spec inner
data slot: number
rule half: slot / 2

spec outer
uses i: inner
rule r: i.half + 1
"#,
    );
    let nested = engine.evaluate("outer", "2026", Data::new()).unwrap();
    assert_attach_invariant(&nested);
    assert_eq!(
        present_paths(&nested, "r"),
        &["i.slot"],
        "nested uses arm must pin qualified missing key"
    );
}
const TWO_HOP_LOOKUP: &str = r#"
spec table
data code: text
rule lookup: code

spec header
uses message_type_table: table
rule lookup: message_type_table.lookup

spec message
uses h: header
rule via: h.lookup
"#;

/// Two-hop ImportRule: veto key and missing_data list must both be
/// `h.message_type_table.code` (issue 98 attach shape).
#[test]
fn g6_two_hop_import_rule_attach_invariant() {
    let engine = document::load_ok(TWO_HOP_LOOKUP);
    for explain in [false, true] {
        let response = engine
            .evaluate("message", "2026", lemma_engine::data! {})
            .expect("evaluate");
        let via = &response["via"];
        let sources = via.violations();
        let [source] = sources.as_slice() else {
            panic!("expected one missing input: {sources:?}")
        };
        assert_eq!(source.requirement, lemma_engine::Requirement::Present);
        assert_eq!(source.path, "h.message_type_table.code");
        assert!(via.needed().contains(&source.path));
        if explain {
            assert_eq!(
                via.explain().to_string().lines().next(),
                Some("via: Required data 'h.message_type_table.code' was not provided.")
            );
        }
        assert!(via.needed().contains("h.message_type_table.code"));
    }
}

// Owner declaring a local `data code` must not steal the nested field's qualify.
#[test]
fn g6b_two_hop_import_rule_name_collision_still_qualifies() {
    let engine = document::load_ok(
        r#"
spec table
data code: text
rule lookup: code

spec header
uses message_type_table: table
rule lookup: message_type_table.lookup

spec message
data code: text
uses h: header
rule via: h.lookup
"#,
    );
    let response = engine.evaluate("message", "2026", Data::new()).unwrap();
    assert_attach_invariant(&response);
    assert_eq!(
        present_paths(&response, "via"),
        ["h.message_type_table.code"]
    );
    assert!(!response["via"].needed().contains("code"));
}

#[test]
fn g3_missing_data_order_follows_evaluation_order() {
    let engine = document::load_ok(CHOOSER);
    let response = engine.evaluate("chooser", "2026", Data::new()).unwrap();
    assert_gate(
        &response,
        "result",
        "mode",
        &["complex_input_a", "complex_input_b", "simple_input"],
    );
}

// --- Evaluation-order missing_data (decision-tree preorder) ---

#[test]
fn missing_data_asks_control_before_gated_body() {
    let engine = document::load_ok(
        r#"
spec demo
data expensive: number
data flag: boolean
rule main: expensive unless flag then 0
"#,
    );
    let unbound = engine.evaluate("demo", "2026", Data::new()).unwrap();
    assert_gate(&unbound, "main", "flag", &["expensive"]);
    let gated = engine
        .evaluate("demo", "2026", lemma_engine::data! {"flag":true})
        .unwrap();
    assert!(gated["main"].needed().is_empty());
    assert_eq!(gated["main"], 0);
}

#[test]
fn missing_data_last_unless_first_mixed_scrutinees() {
    let engine = document::load_ok(
        r#"
spec demo
data x: number
data y: number
data a: boolean
data b: boolean
rule r: 0 unless a then x unless b then y
"#,
    );
    let response = engine.evaluate("demo", "2026", Data::new()).unwrap();
    assert_gate(&response, "r", "b", &["y", "a", "x"]);
}

#[test]
fn missing_data_arithmetic_left_to_right() {
    let engine = document::load_ok(
        r#"
spec demo
data zebra: number
data alpha: number
rule total: alpha + zebra
"#,
    );
    let response = engine.evaluate("demo", "2026", Data::new()).unwrap();
    assert_eq!(
        present_paths(&response, "total"),
        &["alpha", "zebra"],
        "sum operands in evaluation order, not declaration order"
    );
}

#[test]
fn missing_data_folded_matches_unfolded_piecewise_order() {
    let expected = ["mode", "complex_input_a", "complex_input_b", "simple_input"];

    let folded = document::load_ok(CHOOSER);
    let folded_response = folded.evaluate("chooser", "2026", Data::new()).unwrap();
    assert_gate(&folded_response, "result", expected[0], &expected[1..]);

    let unfolded = document::load_ok(
        r#"
spec chooser
data mode: text -> options "simple", "complex"
data simple_input: number
data complex_input_a: number
data complex_input_b: number
rule result: veto "pick mode"
  unless mode is "simple" and true then simple_input
  unless mode is "complex" then complex_input_a + complex_input_b
"#,
    );
    let unfolded_response = unfolded.evaluate("chooser", "2026", Data::new()).unwrap();
    assert_gate(&unfolded_response, "result", expected[0], &expected[1..]);
}

#[test]
fn missing_data_interleaved_mixed_scrutinees() {
    let code = r#"
spec chooser
data mode: text -> options "simple", "complex"
data priority: text -> options "low", "high"
data simple_input: number
data complex_input_a: number
data complex_input_b: number
rule result: veto "pick mode"
  unless mode is "simple" then simple_input
  unless priority is "high" then 100
  unless mode is "complex" then complex_input_a + complex_input_b
"#;
    let engine = document::load_ok(code);

    let unbound = engine.evaluate("chooser", "2026", Data::new()).unwrap();
    assert_gate(
        &unbound,
        "result",
        "mode",
        &[
            "complex_input_a",
            "complex_input_b",
            "priority",
            "simple_input",
        ],
    );
    let complex = engine
        .evaluate("chooser", "2026", lemma_engine::data! {"mode":"complex"})
        .unwrap();
    assert_eq!(
        present_paths(&complex, "result"),
        ["complex_input_a", "complex_input_b"]
    );
    assert!(!complex["result"].needed().contains("priority"));
    assert!(!complex["result"].needed().contains("simple_input"));
    let high = engine
        .evaluate("chooser", "2026", lemma_engine::data! {"priority":"high"})
        .unwrap();
    assert_gate(
        &high,
        "result",
        "mode",
        &["complex_input_a", "complex_input_b"],
    );
    assert!(!high["result"].needed().contains("simple_input"));
    let middle = engine
        .evaluate(
            "chooser",
            "2026",
            lemma_engine::data! {"mode":"simple","priority":"high"},
        )
        .unwrap();
    assert!(middle["result"].needed().is_empty());
    assert_eq!(middle["result"], 100);
}
// --- OrderedDispatch expression-scrutinee missing_data ---
//
// Comparison unless-arms fold to OrderedDispatch. A bare DataPath scrutinee leaves
// MissingData as None (then-arm stays live). Expression scrutinees store MissingData;
// reachable must treat that like an open scrutinee so gated `y` stays on missing_data.

fn gated_number_spec(condition: &str) -> String {
    format!(
        r#"
spec demo
data x: number
data y: number
rule z: 0 unless {condition} then y
"#
    )
}

fn unbound_missing(condition: &str) -> Vec<String> {
    let engine = document::load_ok(gated_number_spec(condition));
    let answer = engine.evaluate("demo", "2026", Data::new()).unwrap();
    assert_eq!(present_paths(&answer, "z"), ["x"]);
    ["x", "y"]
        .into_iter()
        .filter(|key| answer["z"].needed().contains(key))
        .map(str::to_owned)
        .collect()
}
#[test]
fn ordered_dispatch_expression_scrutinee_unbound_keeps_then_arm() {
    let cases = [
        ("product", "5 * x > 3"),
        ("sum", "x + 1 > 3"),
        ("power", "x ^ 2 > 3"),
        ("subtract", "x - 1 > 3"),
        ("divide", "x / 2 > 3"),
        ("negate", "-x > 3"),
        ("mathop", "abs(x) > 3"),
        ("floor", "x -> floor > 3"),
        ("mirrored", "3 < 5 * x"),
    ];
    for (label, condition) in cases {
        let md = unbound_missing(condition);
        assert_eq!(
            md,
            vec!["x".to_string(), "y".to_string()],
            "{label} ({condition}): unbound expression scrutinee must keep then-arm y, got {md:?}"
        );
    }
}

#[test]
fn ordered_dispatch_bare_and_piecewise_unbound_keep_then_arm() {
    let cases = [
        ("bare", "x > 3"),
        ("is", "x is 3"),
        ("in_range", "x in 0...3"),
        ("and_true", "x > 3 and true"),
    ];
    for (label, condition) in cases {
        let md = unbound_missing(condition);
        assert_eq!(
            md,
            vec!["x".to_string(), "y".to_string()],
            "{label} ({condition}): unbound must list x and y, got {md:?}"
        );
    }
}

#[test]
fn ordered_dispatch_decided_false_releases_then_arm() {
    let cases = [
        ("product", "5 * x > 3", "0"),
        ("power", "x ^ 2 > 3", "1"),
        ("in_range", "x in 0...3", "5"),
    ];
    for (label, condition, x) in cases {
        let engine = document::load_ok(gated_number_spec(condition));
        let mut data = Data::new();
        data.insert("x", x.parse::<i64>().unwrap());
        let response = engine.evaluate("demo", "2026", data).unwrap();
        assert_eq!(response["z"], 0, "{label}");
        assert!(response["z"].needed().is_empty(), "{label}");
    }
}

#[test]
fn ordered_dispatch_scrutinee_computation_veto_does_not_ask_then_arm() {
    let engine = document::load_ok(
        r#"
spec demo
data x: number
data denom: number
data y: number
rule z: 0 unless x / denom > 3 then y
"#,
    );
    let mut data = Data::new();
    data.insert("x", 1);
    data.insert("denom", 0);
    let response = engine.evaluate("demo", "2026", data).unwrap();
    let z = &response["z"];
    assert!(z.needed().is_empty());
    let sources = z.violations();
    assert_eq!(sources.len(), 1);
    assert_eq!(sources[0].requirement, Requirement::DivisorNotZero);
}

// A rule reading another rule whose value came through nested `uses` rows lists the
// row keys that rule found: the reference cell holds the rule's value, and its row
// reads were recorded when the rule itself was evaluated.
#[test]
fn rule_reference_keeps_the_missing_row_keys_of_the_rule_it_reads() {
    let engine = document::load_ok(
        r#"
spec pricing

data base_price: number
  -> minimum 0

rule final_price:
  base_price * 2


spec line

uses pricing

data quantity: number

rule line_total:
  pricing.final_price * quantity


spec order

uses line

rule order_total:
  line.line_total

rule unit_price:
  order_total / line.quantity
"#,
    );
    let response = engine.evaluate("order", "2026", Data::new()).unwrap();
    assert_eq!(
        present_paths(&response, "unit_price"),
        ["line.pricing.base_price", "line.quantity"]
    );
}
