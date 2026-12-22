//! Consumers read the same declaration with independent bindings.
use crate::{cheapest, fixture::LogisticsFixture, imports, sharing};
use lemma_engine::{data, Engine};
use std::collections::BTreeSet;
#[test]
fn two_consumers_share_one_row_template_arc() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec body
data n: number
rule doubled: n * 2

spec left
uses body
data items: body list
  -> with n: 1
rule out: items -> sum doubled

spec right
uses body
data items: body list
  -> with n: 2
rule out: items -> sum doubled

spec root
uses l: left
uses r: right
rule total: l.out + r.out
"#,
        )
        .unwrap();
    for name in ["left", "right"] {
        assert_eq!(imports(&engine, name), BTreeSet::from(["body".to_owned()]));
    }
    assert_eq!(
        imports(&engine, "root"),
        BTreeSet::from(["body".to_owned(), "left".to_owned(), "right".to_owned()])
    );
    assert_eq!(
        engine
            .specs()
            .filter(|s| s.declaration.name == "body")
            .count(),
        1
    );
    let a = engine.evaluate("root", "2026", "2026", data! {}).unwrap();
    assert_eq!(a["total"], 6);
    assert_eq!(a.get("l.out").unwrap(), 2);
    assert_eq!(a.get("r.out").unwrap(), 4);
}
#[test]
fn uses_import_registers_its_template() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec knoop
data n: number
rule doubled: n * 2

spec consumer
uses k: knoop
  -> with n: 4
rule out: k.doubled
"#,
        )
        .unwrap();
    assert_eq!(
        imports(&engine, "consumer"),
        BTreeSet::from(["knoop".to_owned()])
    );
    assert_eq!(
        engine
            .evaluate("consumer", "2026", "2026", data! {})
            .unwrap()["out"],
        8
    );
}
#[test]
fn rule_built_rows_register_their_template() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec knoop
data n: number
rule doubled: n * 2

spec consumer
uses knoop
rule rows: knoop list -> with n: 4 -> with n: 5
rule out: rows -> sum doubled
"#,
        )
        .unwrap();
    assert_eq!(
        imports(&engine, "consumer"),
        BTreeSet::from(["knoop".to_owned()])
    );
    assert_eq!(
        engine
            .evaluate("consumer", "2026", "2026", data! {})
            .unwrap()["out"],
        18
    );
}
#[test]
fn rate_shop_quotes_share_row_templates() {
    let (embedded, layout) = sharing::logistics_sharing();
    assert!(embedded.catalog_json.is_none());
    let mut engine = Engine::new();
    engine.load(&embedded.source).unwrap();
    let shop = imports(&engine, LogisticsFixture::SPEC_NAME);
    for carrier in &layout.carriers {
        for service in &layout.services {
            let quote = layout.quote_spec(carrier, service);
            assert!(shop.contains(&quote));
            let reachable = imports(&engine, &quote);
            for row in ["rate_cell", "fuel_bracket", "zip_zone"] {
                assert!(reachable.contains(row));
                assert_eq!(
                    engine.specs().filter(|s| s.declaration.name == row).count(),
                    1
                );
            }
        }
    }
    assert_eq!(cheapest(&engine, LogisticsFixture::inputs()), "23.690115");
}
