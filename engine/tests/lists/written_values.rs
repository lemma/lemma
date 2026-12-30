//! Every value written on a data declaration is a default, whatever its form,
//! type or unit. Supplied data replaces it. Only a `-> with` under a uses line
//! seals, and it seals the one slot it binds.

use crate::lists::*;
use lemma_engine::{parsing::PrimitiveKind, InputKind};

fn kind(engine: &Engine, spec: &str, path: &str) -> InputKind {
    engine
        .plan(spec)
        .expect("plan")
        .input_kind("2026-10-05", path)
        .unwrap_or_else(|error| panic!("{path}: {error}"))
}

fn kind_error(engine: &Engine, spec: &str, path: &str) -> String {
    engine
        .plan(spec)
        .expect("plan")
        .input_kind("2026-10-05", path)
        .expect_err("expected no input")
        .to_string()
}

fn properties(engine: &Engine, spec: &str) -> serde_json::Value {
    engine
        .plan(spec)
        .expect("plan")
        .input_schema("2026-10-05")
        .expect("schema")["properties"]
        .clone()
}

const TIERS: &str = r#"
spec tier
data code: text
data fee: number
data minimum: number

spec shop
uses tier
data tiers: tier list
  -> key code
  -> add code: "gold", fee: 6, minimum: selected
  -> add code: "silver", fee: 3, minimum: 1
rule selected: (tiers -> find "gold").fee
rule lowest: tiers -> sum minimum
"#;

#[test]
fn a_list_that_reads_itself_through_a_key_scan_keeps_its_defaults() {
    let engine = load_ok(TIERS);
    let answer = evaluate(&engine, "shop", Data::new());
    assert_eq!(value(&answer, "selected"), "6");
    assert_eq!(value(&answer, "lowest"), "7");
}

#[test]
fn a_key_scan_reads_the_field_supplied_for_a_written_row() {
    let engine = load_ok(TIERS);
    let answer = evaluate(
        &engine,
        "shop",
        data([("tiers.1.fee", InputValue::Integer(60))]),
    );
    assert_eq!(value(&answer, "selected"), "60");
    assert!(answer["selected"].known().contains("tiers.1.fee"));
    assert_eq!(value(&answer, "lowest"), "61");
    let answer = evaluate(
        &engine,
        "shop",
        data([("tiers.2.fee", InputValue::Integer(60))]),
    );
    assert_eq!(value(&answer, "selected"), "6");
}

#[test]
fn data_replaces_a_field_that_reads_the_key_scan() {
    let engine = load_ok(TIERS);
    let answer = evaluate(
        &engine,
        "shop",
        data([("tiers.1.minimum", InputValue::Integer(100))]),
    );
    assert_eq!(value(&answer, "lowest"), "101");
    let answer = evaluate(
        &engine,
        "shop",
        data([("tiers.2.minimum", InputValue::Integer(100))]),
    );
    assert_eq!(value(&answer, "lowest"), "106");
}

#[test]
fn a_key_scan_reads_the_keys_supplied_for_written_rows() {
    let engine = load_ok(TIERS);
    let answer = evaluate(
        &engine,
        "shop",
        data([
            ("tiers.1.code", InputValue::Text("bronze".into())),
            ("tiers.2.code", InputValue::Text("gold".into())),
        ]),
    );
    assert_eq!(value(&answer, "selected"), "3");
}

#[test]
fn each_field_of_a_list_that_reads_itself_is_an_input() {
    let engine = load_ok(TIERS);
    for path in ["tiers.1.fee", "tiers.1.minimum", "tiers.2.fee"] {
        assert_eq!(
            kind(&engine, "shop", path),
            InputKind::Scalar(PrimitiveKind::Number),
            "{path}"
        );
    }
    assert_eq!(
        kind(&engine, "shop", "tiers.1.code"),
        InputKind::Scalar(PrimitiveKind::Text)
    );
}

#[test]
fn a_row_of_a_list_that_reads_itself_needs_the_field_it_leaves_open() {
    let engine = load_ok(TIERS.replace(", minimum: 1", ""));
    let answer = evaluate(&engine, "shop", Data::new());
    assert_eq!(value(&answer, "selected"), "6");
    assert_eq!(present_paths(&answer, "lowest"), vec!["tiers.2.minimum"]);
    let answer = evaluate(
        &engine,
        "shop",
        data([("tiers.2.minimum", InputValue::Integer(4))]),
    );
    assert_eq!(value(&answer, "lowest"), "10");
}

const SLOTS: &str = r#"
spec slot
data shift: time range
rule open: 10:00Z in shift

spec written
uses slot
data slots: slot list
  -> add shift: 11:00+02:00...17:00+02:00
  -> add shift: 13:00+02:00...17:00+02:00
rule opens: slots -> where(open) -> count
"#;

#[test]
fn data_replaces_a_written_range_of_zoned_times() {
    let engine = load_ok(SLOTS);
    assert_eq!(
        value(&evaluate(&engine, "written", Data::new()), "opens"),
        "1"
    );
    let answer = evaluate(
        &engine,
        "written",
        data([(
            "slots.2.shift",
            InputValue::Range(Box::new((
                InputValue::Time("09:00+00:00".into()),
                InputValue::Time("12:00+00:00".into()),
            ))),
        )]),
    );
    assert_eq!(value(&answer, "opens"), "2");
    assert_eq!(
        kind(&engine, "written", "slots.2.shift"),
        InputKind::Scalar(PrimitiveKind::TimeRange)
    );
}

const REFERENCES: &str = r#"
spec line
data qty: number
data price: number -> default 4
rule amount: qty * price

spec order
uses line
data q1: number -> default 2
data lines: line list
  -> add qty: q1, price: 5
  -> add qty: 3
rule total: lines -> sum amount
"#;

#[test]
fn a_written_reference_is_a_default() {
    let engine = load_ok(REFERENCES);
    assert_eq!(
        value(&evaluate(&engine, "order", Data::new()), "total"),
        "22"
    );
    let answer = evaluate(&engine, "order", data([("q1", InputValue::Integer(10))]));
    assert_eq!(value(&answer, "total"), "62");
    let answer = evaluate(
        &engine,
        "order",
        data([("lines.1.qty", InputValue::Integer(7))]),
    );
    assert_eq!(value(&answer, "total"), "47");
    assert_eq!(
        kind(&engine, "order", "lines.1.qty"),
        InputKind::Scalar(PrimitiveKind::Number)
    );
}

#[test]
fn a_written_value_and_the_default_of_its_field_are_both_replaced() {
    let engine = load_ok(REFERENCES);
    let answer = evaluate(
        &engine,
        "order",
        data([("lines.1.price", InputValue::Integer(1))]),
    );
    assert_eq!(value(&answer, "total"), "14");
    let answer = evaluate(
        &engine,
        "order",
        data([("lines.2.price", InputValue::Integer(1))]),
    );
    assert_eq!(value(&answer, "total"), "13");
    assert_eq!(
        kind(&engine, "order", "lines.2.price"),
        InputKind::Scalar(PrimitiveKind::Number)
    );
}

#[test]
fn a_row_needs_the_field_it_leaves_open() {
    let engine = load_ok(REFERENCES.replace("-> add qty: 3", "-> add price: 2"));
    let answer = evaluate(&engine, "order", Data::new());
    assert_eq!(present_paths(&answer, "total"), vec!["lines.2.qty"]);
    assert_eq!(answer["total"].open().paths(), ["lines.2.qty"]);
    // The missing field is open for these rows. An empty replacement
    // needs no quantity, so the path is not unconditionally required.
    assert!(answer["total"].required().unwrap().is_empty());
    let empty = evaluate(
        &engine,
        "order",
        data([("lines", InputValue::Rows(vec![]))]),
    );
    assert_eq!(value(&empty, "total"), "0");
    let answer = evaluate(
        &engine,
        "order",
        data([("lines.2.qty", InputValue::Integer(3))]),
    );
    assert_eq!(value(&answer, "total"), "16");
}

const IMPORTS: &str = r#"
spec article
data price: number

spec line
uses article
data qty: number
rule amount: qty * article.price

spec order
uses line
data p1: number -> default 5
data lines: line list
  -> add qty: 2, article.price: p1
  -> add qty: 3, article.price: 10
rule total: lines -> sum amount
"#;

#[test]
fn a_reference_written_for_a_field_of_an_import_is_a_default() {
    let engine = load_ok(IMPORTS);
    assert_eq!(
        value(&evaluate(&engine, "order", Data::new()), "total"),
        "40"
    );
    let answer = evaluate(&engine, "order", data([("p1", InputValue::Integer(1))]));
    assert_eq!(value(&answer, "total"), "32");
    let answer = evaluate(
        &engine,
        "order",
        data([("lines.1.article.price", InputValue::Integer(1))]),
    );
    assert_eq!(value(&answer, "total"), "32");
    let answer = evaluate(
        &engine,
        "order",
        data([("lines.2.article.price", InputValue::Integer(1))]),
    );
    assert_eq!(value(&answer, "total"), "13");
    assert_eq!(
        kind(&engine, "order", "lines.1.article.price"),
        InputKind::Scalar(PrimitiveKind::Number)
    );
}

#[test]
fn a_row_needs_the_field_of_an_import_it_leaves_open() {
    let engine = load_ok(IMPORTS.replace("qty: 3, article.price: 10", "qty: 3"));
    let answer = evaluate(&engine, "order", Data::new());
    assert_eq!(
        present_paths(&answer, "total"),
        vec!["lines.2.article.price"]
    );
    assert_eq!(answer["total"].open().paths(), ["lines.2.article.price"]);
    let answer = evaluate(
        &engine,
        "order",
        data([("lines.2.article.price", InputValue::Integer(10))]),
    );
    assert_eq!(value(&answer, "total"), "40");
}

const PACKS: &str = r#"
spec pack
data weight: number
data load: measure
  -> unit gram: 1
  -> unit piece: weight
rule grams: load as gram as number

spec store
uses pack
data packs: pack list
  -> add weight: 5, load: 2 piece
  -> add weight: 7, load: 3 gram
rule total: packs -> sum grams
"#;

#[test]
fn data_replaces_an_amount_written_in_a_unit_that_the_row_rates() {
    let engine = load_ok(PACKS);
    assert_eq!(
        value(&evaluate(&engine, "store", Data::new()), "total"),
        "13"
    );
    let answer = evaluate(
        &engine,
        "store",
        data([("packs.1.load", InputValue::Amount(4.into(), "piece".into()))]),
    );
    assert_eq!(value(&answer, "total"), "23");
    let answer = evaluate(
        &engine,
        "store",
        data([("packs.1.load", InputValue::Amount(9.into(), "gram".into()))]),
    );
    assert_eq!(value(&answer, "total"), "12");
    // The written amount stays in pieces of the weight that the request supplies.
    let answer = evaluate(
        &engine,
        "store",
        data([("packs.1.weight", InputValue::Integer(100))]),
    );
    assert_eq!(value(&answer, "total"), "203");
    assert_eq!(
        kind(&engine, "store", "packs.1.load"),
        InputKind::Scalar(PrimitiveKind::Measure)
    );
}

#[test]
fn data_replaces_an_amount_written_in_a_unit_of_its_own_row() {
    let engine = load_ok(PACKS);
    let answer = evaluate(
        &engine,
        "store",
        data([("packs.2.load", InputValue::Amount(1.into(), "gram".into()))]),
    );
    assert_eq!(value(&answer, "total"), "11");
    let answer = evaluate(
        &engine,
        "store",
        data([("packs.2.load", InputValue::Amount(1.into(), "piece".into()))]),
    );
    assert_eq!(value(&answer, "total"), "17");
    assert_eq!(
        kind(&engine, "store", "packs.2.load"),
        InputKind::Scalar(PrimitiveKind::Measure)
    );
}

#[test]
fn a_row_needs_the_amount_it_leaves_open() {
    let engine = load_ok(PACKS.replace("weight: 7, load: 3 gram", "weight: 7"));
    let answer = evaluate(&engine, "store", Data::new());
    assert_eq!(present_paths(&answer, "total"), vec!["packs.2.load"]);
}

const VERSIONS: &str = r#"
spec item 2020
data price: number
data qty: number -> default 1
rule cost: price * qty

spec item 2025
data price: number
data qty: number -> default 4
rule cost: price * qty * 2

spec shop 2020
uses item
data items: item list
  -> add price: 3
  -> add price: 3, qty: 2
rule total: items -> sum cost
"#;

fn total_at(engine: &Engine, date: &str, data: Data) -> String {
    let answer = engine.evaluate("shop", date, date, data).expect("evaluate");
    value(&answer, "total")
}

#[test]
fn data_replaces_a_field_written_on_a_row_of_a_versioned_spec() {
    let engine = load_ok(VERSIONS);
    // In 2021 a row costs price * qty and qty defaults to 1.
    assert_eq!(total_at(&engine, "2021-10-05", Data::new()), "9");
    assert_eq!(
        total_at(
            &engine,
            "2021-10-05",
            data([("items.2.qty", InputValue::Integer(10))])
        ),
        "33"
    );
    assert_eq!(
        total_at(
            &engine,
            "2021-10-05",
            data([("items.1.qty", InputValue::Integer(10))])
        ),
        "36"
    );
    // In 2026 a row costs price * qty * 2 and qty defaults to 4.
    assert_eq!(total_at(&engine, "2026-10-05", Data::new()), "36");
    assert_eq!(
        total_at(
            &engine,
            "2026-10-05",
            data([("items.2.qty", InputValue::Integer(10))])
        ),
        "84"
    );
    assert_eq!(
        total_at(
            &engine,
            "2026-10-05",
            data([("items.1.price", InputValue::Integer(10))])
        ),
        "92"
    );
    let plan = engine.plan("shop").expect("plan");
    for date in ["2021-10-05", "2026-10-05"] {
        for path in ["items.1.qty", "items.2.qty", "items.1.price"] {
            assert_eq!(
                plan.input_kind(date, path).expect(path),
                InputKind::Scalar(PrimitiveKind::Number),
                "{path} at {date}"
            );
        }
    }
}

const CART: &str = r#"
spec line
data name: text
data price: number
rule cost: price

spec cart
uses line
data items: line list
 -> add name: "cut", price: 2
 -> add name: "drill"
rule total: items -> sum cost
rule head: (items -> first).name
rule tail: (items -> last).name

spec main
uses c: cart -> with items.2.price: 7
rule result: c.total
rule head: c.head
rule tail: c.tail
"#;

#[test]
fn a_numbered_binding_leaves_every_other_field_of_the_list_open() {
    let engine = load_ok(CART);
    assert_eq!(
        value(&evaluate(&engine, "main", Data::new()), "result"),
        "9"
    );
    let answer = evaluate(
        &engine,
        "main",
        data([("c.items.1.price", InputValue::Integer(5))]),
    );
    assert_eq!(value(&answer, "result"), "12");
    let answer = evaluate(
        &engine,
        "main",
        data([("c.items.1.name", InputValue::Text("saw".into()))]),
    );
    assert_eq!(value(&answer, "head"), "saw");
    let answer = evaluate(
        &engine,
        "main",
        data([("c.items.2.name", InputValue::Text("bit".into()))]),
    );
    assert_eq!(value(&answer, "tail"), "bit");
    assert_eq!(
        kind(&engine, "main", "c.items.1.price"),
        InputKind::Scalar(PrimitiveKind::Number)
    );
    for path in ["c.items.1.name", "c.items.2.name"] {
        assert_eq!(
            kind(&engine, "main", path),
            InputKind::Scalar(PrimitiveKind::Text),
            "{path}"
        );
    }
    let properties = properties(&engine, "main");
    for path in ["c.items.1.price", "c.items.1.name", "c.items.2.name"] {
        assert!(properties.get(path).is_some(), "{path}: {properties}");
    }
}

#[test]
fn a_numbered_binding_seals_its_slot() {
    let engine = load_ok(CART);
    let error = evaluate_err(
        &engine,
        "main",
        data([("c.items.2.price", InputValue::Integer(5))]),
    );
    assert_sealed(&error, "c.items.2.price");
    assert_eq!(
        kind_error(&engine, "main", "c.items.2.price"),
        "Unknown input path 'c.items.2.price'."
    );
    assert!(properties(&engine, "main").get("c.items.2.price").is_none());
}

#[test]
fn a_list_with_a_numbered_binding_cannot_be_replaced() {
    let engine = load_ok(CART);
    let error = evaluate_err(
        &engine,
        "main",
        data([("c.items", InputValue::Rows(vec![]))]),
    );
    assert_sealed(&error, "c.items");
    assert_eq!(
        kind_error(&engine, "main", "c.items"),
        "Invalid input at c.items: This property is sealed and cannot be supplied."
    );
    assert!(properties(&engine, "main").get("c.items").is_none());
}

#[test]
fn a_numbered_binding_replaces_the_value_its_row_writes_and_seals_the_slot() {
    let engine =
        load_ok(CART.replace("-> add name: \"drill\"", "-> add name: \"drill\", price: 3"));
    assert_eq!(
        value(&evaluate(&engine, "main", Data::new()), "result"),
        "9"
    );
    let error = evaluate_err(
        &engine,
        "main",
        data([("c.items.2.price", InputValue::Integer(5))]),
    );
    assert_sealed(&error, "c.items.2.price");
    assert_eq!(
        kind_error(&engine, "main", "c.items.2.price"),
        "Unknown input path 'c.items.2.price'."
    );
    // The cart on its own keeps the written value as a default.
    assert_eq!(value(&evaluate(&engine, "cart", Data::new()), "total"), "5");
    let answer = evaluate(
        &engine,
        "cart",
        data([("items.2.price", InputValue::Integer(10))]),
    );
    assert_eq!(value(&answer, "total"), "12");
}

const CARRIED: &str = r#"
spec article
data price: number
data since: date

spec line
uses article
data qty: number -> default 1
rule amount: qty * article.price

spec order
uses line
uses l1: line -> with article.since: 2026-01-01
data lines: line list
  -> add l1
  -> add qty: 3, article.price: 10, article.since: 2026-03-01
rule total: lines -> sum amount
rule recent: lines -> where(article.since >= 2026-02-01) -> count
"#;

#[test]
fn a_named_instance_carries_its_seal_into_its_row() {
    let engine = load_ok(CARRIED);
    let error = evaluate_err(
        &engine,
        "order",
        data([(
            "lines.1.article.since",
            InputValue::Date("2026-05-05".into()),
        )]),
    );
    assert!(matches!(
        error,
        lemma_engine::Error::Input(lemma_engine::runtime::RequestError::InvalidPath(1))
    ));
    assert_eq!(
        kind_error(&engine, "order", "lines.1.article.since"),
        "Unknown input path 'lines.1.article.since'."
    );
}

#[test]
fn the_seal_of_a_named_instance_leaves_the_other_rows_and_fields_open() {
    let engine = load_ok(CARRIED);
    let price = data([("l1.article.price", InputValue::Integer(2))]);
    let answer = evaluate(&engine, "order", price);
    assert_eq!(value(&answer, "total"), "32");
    assert_eq!(value(&answer, "recent"), "1");
    let answer = evaluate(
        &engine,
        "order",
        data([
            ("l1.article.price", InputValue::Integer(2)),
            (
                "lines.2.article.since",
                InputValue::Date("2026-01-05".into()),
            ),
        ]),
    );
    assert_eq!(value(&answer, "recent"), "0");
    let answer = evaluate(
        &engine,
        "order",
        data([
            ("l1.article.price", InputValue::Integer(2)),
            ("lines.1.article.price", InputValue::Integer(7)),
        ]),
    );
    assert_eq!(value(&answer, "total"), "37");
    assert_eq!(
        kind(&engine, "order", "lines.2.article.since"),
        InputKind::Scalar(PrimitiveKind::Date)
    );
    assert_eq!(
        kind(&engine, "order", "lines.1.article.price"),
        InputKind::Scalar(PrimitiveKind::Number)
    );
}

const NAMED: &str = r#"
spec part
data w: number

spec line
uses part
data parts: part list
  -> add w: 1
  -> add w: 2
rule weight: parts -> sum w

spec order
uses line
uses l1: line
data lines: line list -> add l1
rule total: lines -> sum weight
"#;

#[test]
fn a_list_nested_in_a_named_row_is_supplied_through_the_instance() {
    let engine = load_ok(NAMED);
    assert_eq!(
        value(&evaluate(&engine, "order", Data::new()), "total"),
        "3"
    );
    let error = evaluate_err(
        &engine,
        "order",
        data([("lines.1.parts.1.w", InputValue::Integer(10))]),
    );
    assert!(matches!(
        error,
        lemma_engine::Error::Input(lemma_engine::runtime::RequestError::InvalidPath(0))
    ));
    assert_eq!(
        kind_error(&engine, "order", "lines.1.parts.1.w"),
        "Unknown input path 'lines.1.parts.1.w'."
    );
    assert!(properties(&engine, "order")
        .get("lines.1.parts.1.w")
        .is_none());
    let answer = evaluate(
        &engine,
        "order",
        data([("l1.parts.1.w", InputValue::Integer(10))]),
    );
    assert_eq!(value(&answer, "total"), "12");
    assert_eq!(
        kind(&engine, "order", "l1.parts.1.w"),
        InputKind::Scalar(PrimitiveKind::Number)
    );
    let rows = InputValue::Rows(vec![data([("w", InputValue::Integer(5))])]);
    let answer = evaluate(&engine, "order", data([("lines.1.parts", rows)]));
    assert_eq!(value(&answer, "total"), "5");
    assert_eq!(kind(&engine, "order", "lines.1.parts"), InputKind::Rows);
}

#[test]
fn written_products_in_a_book_accept_price_overrides() {
    let engine = load_ok(
        r#"
spec ware
data name: text
data price: number

spec catalog
uses ware
data products: ware list
  -> add name: "tea", price: 4
  -> add name: "milk", price: 2
rule value: products -> sum price

spec shop
uses global catalog
rule total: catalog.value
"#,
    );
    assert_eq!(value(&evaluate(&engine, "shop", Data::new()), "total"), "6");
    assert_eq!(
        value(
            &evaluate(
                &engine,
                "shop",
                data([("catalog.products.1.price", InputValue::Integer(10))])
            ),
            "total"
        ),
        "12"
    );
}

#[test]
fn portable_catalog_keeps_defaults_and_seals_after_loading() {
    use lemma_engine::core::math::rationals::{from_i64, same};
    use lemma_engine::runtime::{ExecutionPlan, Input, ReqVal, ResultValue, Value};
    let encoded = lemma_engine::compile(
        "cart.lemma",
        CART,
        lemma_engine::Selection {
            book: None,
            name: "main",
            instant: 0,
        },
        &lemma_engine::ResourceLimits::representation(),
    )
    .unwrap()
    .into_bytes()
    .unwrap();
    let plan = ExecutionPlan::from_bytes(&encoded, encoded.len()).unwrap();
    let mut input = Input::default();
    input
        .set(&plan, "c.items.1.price", ReqVal::Num(from_i64(11)))
        .unwrap();
    let mut answer = plan.evaluate(input).unwrap();
    let Some(ResultValue::Value(Value::Number(total))) = answer.get("result").unwrap() else {
        panic!("expected the sum of the supplied and bound prices")
    };
    assert!(same(&total, &from_i64(18)));
    let mut sealed = Input::default();
    sealed
        .set(&plan, "c.items.2.price", ReqVal::Num(from_i64(11)))
        .unwrap();
    assert!(plan.evaluate(sealed).is_err());
}

#[test]
fn a_key_scan_keeps_the_size_check_on_its_list() {
    let engine = load_ok(TIERS.replace("-> key code", "-> key code -> minimum 1 -> maximum 2"));
    assert_eq!(evaluate(&engine, "shop", Data::new())["selected"], 6);
    let answer = evaluate(&engine, "shop", lemma_engine::data! {"tiers":[]});
    for rule in ["selected", "lowest"] {
        let v = answer[rule].violations();
        assert_eq!(v[0].requirement, Requirement::Minimum);
        assert_eq!(v[0].path, "tiers");
    }
}
