#![cfg(feature = "compiler")]

use lemma_engine::Engine;

#[test]
fn show_data_lists_only_inputs_rules_need() {
    let code = r#"
spec t
data used: 4
data unused: 5
rule r: used
"#;
    let mut engine = Engine::new();
    engine.load(code).unwrap();
    let plan = engine.plan("t").unwrap();
    let names = plan
        .show("2026")
        .unwrap()
        .declaration
        .data
        .iter()
        .map(|d| d.reference.name.as_str())
        .collect::<Vec<_>>();
    assert_eq!(names, ["used", "unused"]);
    assert_eq!(plan.needed_by("2026", "used").unwrap(), ["r"]);
    assert_eq!(
        plan.needed_by("2026", "unused").unwrap(),
        Vec::<&str>::new()
    );
}

#[test]
fn show_omits_dead_unless_data_from_data_section() {
    let code = r#"
spec t
data used: 4
data dead: 5
rule r: used * dead
 unless true then 1
"#;
    let mut engine = Engine::new();
    engine.load(code).unwrap();
    let plan = engine.plan("t").unwrap();
    let names = plan
        .show("2026")
        .unwrap()
        .declaration
        .data
        .iter()
        .map(|d| d.reference.name.as_str())
        .collect::<Vec<_>>();
    assert_eq!(names, ["used", "dead"]);
    for name in names {
        assert!(plan.needed_by("2026", name).unwrap().is_empty());
    }
}

#[test]
fn show_keeps_live_arm_data_under_unless_inlined_divide_rule() {
    let code = r#"
spec t
data dead: 5
rule dep: 5 / 2
rule r: dead
 unless dep < 4 then 1
"#;
    let mut engine = Engine::new();
    engine.load(code).unwrap();
    let plan = engine.plan("t").unwrap();
    let names = plan
        .show("2026")
        .unwrap()
        .declaration
        .data
        .iter()
        .map(|d| d.reference.name.as_str())
        .collect::<Vec<_>>();
    assert_eq!(names, ["dead"]);
    assert_eq!(plan.needed_by("2026", "dead").unwrap(), ["r"]);
}

#[test]
fn show_dead_under_unless_nested_arithmetic_stays_in_types_only() {
    let code = r#"
spec t
data dead: 5
rule r: dead
 unless (1 + 2) * 3 / 4 < 10 then 1
"#;
    let mut engine = Engine::new();
    engine.load(code).unwrap();
    let plan = engine.plan("t").unwrap();
    let names = plan
        .show("2026")
        .unwrap()
        .declaration
        .data
        .iter()
        .map(|d| d.reference.name.as_str())
        .collect::<Vec<_>>();
    assert_eq!(names, ["dead"]);
    assert!(plan.needed_by("2026", "dead").unwrap().is_empty());
}

#[test]
fn show_library_spec_with_no_rules_lists_types_not_data() {
    let code = r#"
spec base_types
data currency: text
  -> option "EUR"
  -> option "USD"
data rate: ratio
  -> maximum 100%
"#;
    let mut engine = Engine::new();
    engine.load(code).unwrap();
    let plan = engine.plan("base_types").unwrap();
    let names = plan
        .show("2026")
        .unwrap()
        .declaration
        .data
        .iter()
        .map(|d| d.reference.name.as_str())
        .collect::<Vec<_>>();
    assert_eq!(names, ["currency", "rate"]);
    assert!(plan.show("2026").unwrap().declaration.rules.is_empty());
    for name in names {
        assert!(plan.needed_by("2026", name).unwrap().is_empty());
    }
}

#[test]
fn show_needed_by_rules_transitive_through_chain_embeds() {
    let code = r#"
spec t
data x0: number
rule r1: x0 + 1
rule r2: r1 + 1
rule r3: r2 + 1
"#;
    let mut engine = Engine::new();
    engine.load(code).unwrap();
    let plan = engine.plan("t").unwrap();
    let names = plan
        .show("2026")
        .unwrap()
        .declaration
        .data
        .iter()
        .map(|d| d.reference.name.as_str())
        .collect::<Vec<_>>();
    assert_eq!(names, ["x0"]);
    assert_eq!(plan.needed_by("2026", "x0").unwrap(), ["r1", "r2", "r3"]);
    assert_eq!(plan.depends_on("2026", "r3").unwrap(), ["r2"]);
}

#[test]
fn show_needed_by_rules_transitive_through_diamond_embeds() {
    let code = r#"
spec t
data a: number
data b: number
rule left: a + 1
rule right: b + 1
rule tip: left + right
"#;
    let mut engine = Engine::new();
    engine.load(code).unwrap();
    let plan = engine.plan("t").unwrap();
    let names = plan
        .show("2026")
        .unwrap()
        .declaration
        .data
        .iter()
        .map(|d| d.reference.name.as_str())
        .collect::<Vec<_>>();
    assert_eq!(names, ["a", "b"]);
    assert_eq!(plan.needed_by("2026", "a").unwrap(), ["left", "tip"]);
    assert_eq!(plan.needed_by("2026", "b").unwrap(), ["right", "tip"]);
    assert_eq!(plan.depends_on("2026", "tip").unwrap(), ["left", "right"]);
}

#[test]
fn show_needed_by_rules_through_rule_target_with_binding() {
    let code = r#"
spec inner
data slot: number

spec source_spec
data x0: number
rule computed: x0 * 2

spec outer
uses i: inner
  -> with slot: src.computed
uses src: source_spec
rule r: i.slot
"#;
    let mut engine = Engine::new();
    engine.load(code).unwrap();
    let plan = engine.plan("outer").unwrap();
    let names = plan
        .show("2026")
        .unwrap()
        .declaration
        .data
        .iter()
        .map(|d| d.reference.name.as_str())
        .collect::<Vec<_>>();
    assert_eq!(names, ["i", "src"]);
    assert_eq!(
        engine
            .plan("source_spec")
            .unwrap()
            .needed_by("2026", "x0")
            .unwrap(),
        ["computed"]
    );
    assert_eq!(plan.needed_by("2026", "src.x0").unwrap(), ["r"]);
}
