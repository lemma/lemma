//! Inspect catalog ownership through declared list rows.
use crate::{
    cheapest,
    fixture::LogisticsFixture,
    imports,
    sharing::{self, SharingLayout},
};
use lemma_engine::{data, parsing::DataValue, Engine};
use std::collections::{BTreeMap, BTreeSet};

fn row_counts(engine: &Engine, spec: &str) -> BTreeMap<String, usize> {
    let declaration = engine.specs().find(|s| s.declaration.name == spec).unwrap();
    declaration
        .declaration
        .data
        .iter()
        .filter_map(|field| {
            let DataValue::Definition {
                list: Some(list), ..
            } = &field.value
            else {
                return None;
            };
            Some((field.reference.name.clone(), list.rows.len()))
        })
        .collect()
}
fn total_rows(counts: &BTreeMap<String, usize>) -> usize {
    counts.values().sum()
}

fn rows_at(counts: &BTreeMap<String, usize>, path: &str) -> usize {
    *counts
        .get(path)
        .unwrap_or_else(|| panic!("missing list path {path} in {counts:?}"))
}

fn catalog_row_counts(
    engine: &Engine,
    layout: &SharingLayout,
) -> BTreeMap<String, BTreeMap<String, usize>> {
    let ups = &layout.carriers[0];
    let fedex = &layout.carriers[1];
    let ground = layout.services[0];
    [
        layout.rates_spec(ups, ground),
        layout.rates_spec(fedex, ground),
        layout.quote_spec(ups, ground),
        layout.quote_spec(fedex, ground),
        format!("zones_{ups}"),
        "fuel_ground".to_string(),
        LogisticsFixture::SPEC_NAME.to_string(),
    ]
    .into_iter()
    .map(|spec| {
        let counts = row_counts(engine, &spec);
        (spec, counts)
    })
    .collect()
}

fn assert_list_rows(counts: &BTreeMap<String, BTreeMap<String, usize>>, layout: &SharingLayout) {
    let ups = &layout.carriers[0];
    let fedex = &layout.carriers[1];
    let ground = layout.services[0];
    let rates_ups = &counts[&layout.rates_spec(ups, ground)];
    let rates_fedex = &counts[&layout.rates_spec(fedex, ground)];

    assert_eq!(total_rows(rates_ups), layout.cells_per_card());
    assert_eq!(total_rows(rates_fedex), layout.cells_per_card());
    assert_eq!(rows_at(rates_ups, "cells"), layout.cells_per_card());
    let zones_ups = &counts[&format!("zones_{ups}")];
    assert_eq!(
        total_rows(zones_ups),
        layout.services.len() * layout.zip_count,
        "a carrier's chart holds one zone list per service"
    );
    assert_eq!(
        rows_at(&counts["fuel_ground"], "brackets"),
        layout.fuel_rows
    );
    for spec in [
        layout.quote_spec(ups, ground),
        layout.quote_spec(fedex, ground),
        LogisticsFixture::SPEC_NAME.to_string(),
    ] {
        assert!(
            counts[&spec].is_empty(),
            "{spec} declares no list; it reads its imports' lists through their templates: {:?}",
            counts[&spec]
        );
    }
}

#[test]
fn nested_uses_share_list_bodies() {
    let (embedded, layout) = sharing::logistics_sharing();
    let mut engine = Engine::new();
    engine.load(&embedded.source).unwrap();
    let counts = catalog_row_counts(&engine, &layout);
    assert_list_rows(&counts, &layout);
    assert_eq!(cheapest(&engine, LogisticsFixture::inputs()), "23.690115");
}
#[test]
fn nested_uses_share_one_store_allocation() {
    let (embedded, layout) = sharing::logistics_sharing();
    let mut engine = Engine::new();
    engine.load(&embedded.source).unwrap();
    let mut owners = BTreeSet::new();
    for spec in engine.specs() {
        let name = &spec.declaration.name;
        for field in row_counts(&engine, name).into_keys() {
            assert!(owners.insert((name.clone(), field)));
        }
    }
    assert_eq!(owners.len(), 10);
    let shop = imports(&engine, LogisticsFixture::SPEC_NAME);
    assert!(row_counts(&engine, LogisticsFixture::SPEC_NAME).is_empty());
    for carrier in &layout.carriers {
        for service in &layout.services {
            let consumer = layout.quote_spec(carrier, service);
            let rates = layout.rates_spec(carrier, service);
            let zones = format!("zones_{carrier}");
            assert!(shop.contains(&consumer));
            assert!(owners.contains(&(rates.clone(), "cells".to_owned())));
            assert!(owners.contains(&(zones.clone(), format!("{service}_zones"))));
            let sources = imports(&engine, &consumer);
            assert!(
                sources.contains(&rates)
                    && sources.contains(&zones)
                    && sources.contains("fuel_ground")
            );
            assert!(row_counts(&engine, &consumer).is_empty());
        }
    }
    assert_eq!(layout.pipelines(), 4);
}
#[test]
fn nested_list_reference_fields_still_eval() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec item
data name: text
data qty: number

spec catalog
uses item
data items: item list
  -> key name
  -> with name: "a", qty: qty

data qty: number
rule first_qty: (items -> find "a").qty

spec wrapper
uses c: catalog
  -> with qty: qty

data qty: number
rule out: c.first_qty
"#,
        )
        .unwrap();
    let answer = engine
        .evaluate("wrapper", "2026", "2026", data! {"qty":7})
        .unwrap();
    assert_eq!(answer["out"], 7);
    assert_eq!(rows_at(&row_counts(&engine, "catalog"), "items"), 1);
    assert!(row_counts(&engine, "wrapper").is_empty());
    assert_eq!(
        imports(&engine, "wrapper"),
        BTreeSet::from(["catalog".to_owned(), "item".to_owned()])
    );
}
