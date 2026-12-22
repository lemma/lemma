#![cfg(feature = "compiler")]

//! One spec version imported at two instants is two templates: a pinned `uses` plans
//! the target at the pin, an unpinned one at the consumer's instant, and their own
//! unpinned imports resolve at those instants.

#[path = "support/document.rs"]
pub mod document;
use document::load_ok as load;
use lemma_engine::data;
const LEAF_AND_MID: &str = r#"
spec leaf 2025-01-01
rule v: 1

spec leaf 2026-01-01
rule v: 2

spec mid 2025-01-01
uses j: leaf
rule v: j.v
"#;

#[test]
fn pinned_and_unpinned_import_of_one_version_read_their_own_instants() {
    let engine = load(format!(
        "{LEAF_AND_MID}
spec app 2026-06-01
uses old: mid 2025-03-01
uses current: mid
rule from_old: old.v
rule from_current: current.v
"
    ));
    assert_eq!(
        engine
            .evaluate("app", "2026-06-01", "2026-06-01", data! {})
            .unwrap()["from_old"],
        1
    );
    assert_eq!(
        engine
            .evaluate("app", "2026-06-01", "2026-06-01", data! {})
            .unwrap()["from_current"],
        2
    );
}

#[test]
fn row_spec_show_is_the_slice_the_list_rows_use() {
    let engine = load(format!(
        "{LEAF_AND_MID}
spec app 2026-06-01
uses current: mid
data rows: current list
rule total: rows -> sum v
"
    ));
    let plan = engine.plan("app").unwrap();
    let answer = plan
        .evaluate("2026-06-01", "2026-06-01", data! {"rows":[{},{}]})
        .unwrap();
    assert_eq!(answer["total"], 4);
    let leaves = answer["total"]
        .explain()
        .iter()
        .filter(|s| s.spec == "leaf" && s.member.as_deref() == Some("v"))
        .map(|s| s.format())
        .collect::<Vec<_>>();
    assert_eq!(leaves, [Some("2"), Some("2")]);
}

#[test]
fn unpinned_import_first_then_pinned_read_their_own_instants() {
    let engine = load(format!(
        "{LEAF_AND_MID}
spec app 2026-06-01
uses current: mid
uses old: mid 2025-03-01
rule from_current: current.v
rule from_old: old.v
"
    ));
    assert_eq!(
        engine
            .evaluate("app", "2026-06-01", "2026-06-01", data! {})
            .unwrap()["from_current"],
        2
    );
    assert_eq!(
        engine
            .evaluate("app", "2026-06-01", "2026-06-01", data! {})
            .unwrap()["from_old"],
        1
    );
}
