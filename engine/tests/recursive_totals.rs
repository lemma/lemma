#![cfg(feature = "compiler")]
use lemma_engine::{data, Engine};

const SHEET: &str = "global spec settings
data factor: number

spec line
uses settings
data amount: number
data parts: line list
rule total: amount * settings.factor + (parts -> sum parts.total)

spec sheet
uses line
data lines: line list
rule overall: lines -> sum lines.total
rule line_count: lines -> count";

#[test]
fn recursive_rows_share_one_global_input() {
    let mut engine = Engine::new();
    engine.load(SHEET).unwrap();
    let plan = engine.plan("sheet").unwrap();
    let empty = plan.evaluate("2026", "2026", data! {}).unwrap();
    assert_eq!(empty["overall"], 0);
    assert_eq!(empty["line_count"], 0);
    let tree = plan.evaluate("2026", "2026", data! {"lines":[{"amount":3, "parts":[{"amount":4}, {"amount":5}]}], "settings.factor":2}).unwrap();
    assert_eq!(tree["overall"], 24);
    assert_eq!(tree["line_count"], 1);
    let missing = plan
        .evaluate(
            "2026",
            "2026",
            data! {"lines":[{"amount":3,"parts":[{"amount":4}]}]},
        )
        .unwrap();
    assert!(missing["overall"].needed().contains("settings.factor"));
    assert_eq!(
        plan.needed_by("2026", "settings.factor").unwrap(),
        ["overall"]
    );
}

const TREE: &str = "
spec tracks
uses units: lemma std
data track_length: units.length
data distance: units.length
    -> unit lap: track_in_meter
data energy: measure
    -> unit kcal: 1
data burn: measure
    -> unit kcal_per_meter: kcal/meter
    -> unit kcal_per_lap: kcal/lap
rule track_in_meter:
    track_length as meter as number

spec part
uses units: lemma std
uses tracks
    -> with track_length: track_length
data track_length: units.length
data rate: tracks.burn
rule effort:
    rate

spec node
uses units: lemma std
uses part
    -> with track_length: track_length
data segments: number
data children: node list
rule track_length:
    segments * 10 meter
rule total:
    part.effort + (children -> sum children.total)

spec node_data
uses units: lemma std
uses part
    -> with track_length: track_length
data track_length: units.length
rule total:
    part.effort

spec tree
uses units: lemma std
uses leaf: node
    -> with segments: 5
uses trunk: node
    -> with segments: 5
    -> with children: leaf
rule tree_total:
    trunk.total
";

#[test]
fn named_child_inherits_its_own_rate_and_unit_size() {
    let mut engine = Engine::new();
    engine.load(TREE).unwrap();
    let plan = engine.plan("tree").unwrap();
    let missing = plan.evaluate("2026", "2026", data! {}).unwrap();
    assert_eq!(
        missing["tree_total"]
            .violations()
            .into_iter()
            .map(|cause| cause.path)
            .collect::<Vec<_>>(),
        ["trunk.part.rate", "leaf.part.rate"]
    );
    let tree = plan
        .evaluate(
            "2026",
            "2026",
            data! {"leaf.part.rate":"100 kcal_per_lap", "trunk.part.rate":"100 kcal_per_lap"},
        )
        .unwrap();
    let value = tree["tree_total"].amount_in("kcal_per_meter").unwrap();
    assert_eq!(value.numerator().limbs, [4]);
    assert_eq!(value.denominator().limbs, [1]);
}

#[test]
fn explicit_row_rate_overrides_the_named_source() {
    let mut engine = Engine::new();
    engine.load(TREE).unwrap();
    let tree = engine
        .evaluate(
            "tree",
            "2026",
            "2026",
            data! {
                "leaf.part.rate":"100 kcal_per_lap",
                "trunk.part.rate":"100 kcal_per_lap",
                "trunk.children.1.part.rate":"150 kcal_per_lap"
            },
        )
        .unwrap();
    let value = tree["tree_total"].amount_in("kcal_per_meter").unwrap();
    assert_eq!(value.numerator().limbs, [5]);
    assert_eq!(value.denominator().limbs, [1]);
}

#[test]
fn direct_recursive_root_shares_its_repository_input() {
    let mut engine = Engine::new();
    engine.load(SHEET).unwrap();
    let result = engine
        .evaluate(
            "line",
            "2026",
            "2026",
            data! {"amount":3,"parts":[{"amount":5}],"settings.factor":2},
        )
        .unwrap();
    assert_eq!(result["total"], 16);
}
