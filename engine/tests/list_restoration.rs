#![cfg(feature = "compiler")]
use lemma_engine::{data, Engine, InputKind, InputValue, Plan};
fn plan(source: &str) -> Plan {
    let mut e = Engine::new();
    e.load(source).unwrap();
    e.plan("main").unwrap()
}
#[test]
fn value_list_cells() {
    let p = plan(
        "spec main
data fares: number list -> add 10, 20, 30
rule total: fares -> sum",
    );
    assert!(matches!(
        p.input_kind("2026", "fares.2"),
        Ok(InputKind::Scalar(_))
    ));
    assert_eq!(
        p.evaluate("2026", "2026", data! {"FARES.2":5}).unwrap()["total"],
        45
    );
    assert_eq!(
        p.evaluate("2026", "2026", data! {"fares.1":1,"fares.3":3})
            .unwrap()["total"],
        24
    );
    assert_eq!(p.evaluate("2026", "2026", data! {}).unwrap()["total"], 60);
    assert!(p.evaluate("2026", "2026", data! {"fares.4":1}).is_err());
    assert!(p
        .evaluate("2026", "2026", data! {"fares.1":1,"fares.01":5})
        .is_err());
    assert!(p
        .evaluate(
            "2026",
            "2026",
            data! {"fares.1":1,"fares":InputValue::List(vec![1.into()])}
        )
        .is_err());
}
#[test]
fn nested_cells() {
    let p = plan(
        r#"spec trip
data rate: number
data money: measure
 -> unit eur: 1
 -> unit gbp: rate
data prices: money list -> add 1 eur, 2 gbp
data name: text
data stops: text list -> add "Utrecht", "Gouda"
spec main
uses trip
data legs: trip list -> add name: "first"
rule origin: (legs -> first).stops -> first
rule total: trip.prices -> sum"#,
    );
    assert_eq!(
        p.evaluate("2026", "2026", data! {"legs.1.stops.1":"Zeist"})
            .unwrap()["origin"]
            .format(),
        Some("Zeist")
    );
    assert_eq!(
        p.evaluate(
            "2026",
            "2026",
            data! {"trip.rate":3,"trip.prices.1":"5 gbp"}
        )
        .unwrap()["total"]
            .format(),
        Some("21 eur")
    );
}
const CART: &str = r#"spec fee
data extra: number -> default 0
spec line
uses fee
data name: text
data price: number
rule cost: price + fee.extra
spec cart
uses line
data items: line list
 -> add name: "cut"
 -> add name: "drill"
rule total: items -> sum cost
spec main
uses c: cart -> with items.2.price: 7
data amount: number
rule result: c.total"#;
#[test]
fn numbered_binding() {
    let p = plan(CART);
    assert!(p.input_kind("2026", "c.items.1.price").is_ok());
    assert!(p.input_kind("2026", "c.items.2.price").is_err());
    let schema = p.input_schema("2026").unwrap();
    let properties = &schema["properties"];
    assert!(properties.get("c.items.1.price").is_some(), "{schema}");
    assert!(properties.get("c.items.2.price").is_none());
    assert!(properties.get("c.items.1.name").is_some());
    assert_eq!(
        p.evaluate("2026", "2026", data! {}).unwrap()["result"]
            .open()
            .paths(),
        ["c.items.1.price"]
    );
    assert_eq!(
        p.evaluate("2026", "2026", data! {"c.items.1.price":5})
            .unwrap()["result"],
        12
    );
    assert!(p
        .evaluate("2026", "2026", data! {"c.items.2.price":9})
        .is_err());
    assert!(p
        .evaluate("2026", "2026", data! {"c.items":InputValue::Rows(vec![])})
        .is_err());
    let p = plan(&CART.replace(
        "price: 7",
        "price: 7, items.1.price: amount, items.2.fee.extra: 1",
    ));
    assert_eq!(
        p.evaluate("2026", "2026", data! {"amount":5}).unwrap()["result"],
        13
    );
}
#[test]
fn unused_row_fields() {
    let p = plan(
        "spec item
data name: text
data score: number
data bonus: number
rule scaled: score * bonus
spec main
uses item -> with bonus: 2
rule built: item list -> add score: 5
rule later: built -> avg scaled",
    );
    assert_eq!(p.evaluate("2026", "2026", data! {}).unwrap()["later"], 10);
}
#[test]
fn nested_binding() {
    let source = r#"spec leaf
data name: text
data q: number
spec branch
uses leaf
data leaves: leaf list
 -> add name: "saw", q: 1
 -> add name: "drill"
data name: text
rule total: leaves -> sum q
spec tree
uses branch
data branches: branch list
 -> add name: "first"
 -> add name: "second"
rule total: branches -> sum total
spec main
uses t: tree -> with branches.1.leaves.2.q: 4
rule result: t.total"#;
    let p = plan(source);
    assert_eq!(
        p.evaluate("2026", "2026", data! {"t.branches.2.leaves.2.q":5})
            .unwrap()["result"],
        11
    );
    assert!(p
        .evaluate("2026", "2026", data! {"t.branches.1.leaves.2.q":5})
        .is_err());
    let both = plan(&source.replace("2.q: 4", "2.q: 4, branches.2.leaves.2.q: 9"));
    assert_eq!(
        both.evaluate("2026", "2026", data! {}).unwrap()["result"],
        15
    );
    let replaced = plan(&source.replace("leaves.2.q: 4", "leaves.1.q: 4"));
    let answer = replaced
        .evaluate(
            "2026",
            "2026",
            data! {
                "t.branches.1.leaves.2.q": 3, "t.branches.2.leaves.2.q": 5
            },
        )
        .unwrap();
    assert_eq!(answer["result"], 13);
    assert!(replaced
        .evaluate("2026", "2026", data! {"t.branches.1.leaves.1.q":7})
        .is_err());
}
#[test]
fn numbered_key_and_conflicts() {
    let src = r#"spec article
data code: text -> default "A"
data price: number
spec store
uses article
data products: article list
 -> key code
 -> add price: 5
 -> add code: "B", price: 7
spec main
uses shop: store -> with products.1.code: "C"
rule price: (shop.products -> find "C").price"#;
    assert_eq!(
        plan(src).evaluate("2026", "2026", data! {}).unwrap()["price"],
        5
    );
    let second = plan(&src.replace("1.code", "2.code"));
    assert_eq!(
        second.evaluate("2026", "2026", data! {}).unwrap()["price"],
        7
    );
    for (from, to) in [
        ("1.code: \"C\"", "1.code: \"B\""),
        ("1.code", "0.code"),
        ("1.code", "3.code"),
        ("1.code", "1.unknown"),
    ] {
        let mut e = Engine::new();
        e.load(&src.replace(from, to)).unwrap();
        assert!(
            e.plan("main")
                .and_then(|plan| plan.show("2026").map(drop))
                .is_err(),
            "{to}"
        );
    }
}

#[test]
fn recursive_row_configuration_is_distinct_from_an_import_cycle() {
    let mut e = Engine::new();
    e.load(
        "spec folder
uses folder -> with depth: next_depth
data depth: number
data folders: folder list
rule next_depth: depth + 1
rule deepest: depth unless folders -> count > 0 then folders -> max folders.deepest",
    )
    .unwrap();
    let answer = e
        .evaluate(
            "folder",
            "2026",
            "2026",
            data! {"depth":1,"folders":[{"folders":[{}]}]},
        )
        .unwrap();
    assert_eq!(answer["deepest"], 3);

    let mut cyclic = Engine::new();
    cyclic
        .load(
            "spec folder
uses folder -> with depth: next_depth
data depth: number
rule next_depth: depth + 1",
        )
        .unwrap();
    let err = cyclic.plan("folder").err().expect("ordinary import cycle");
    assert!(err.to_string().contains("cannot reference itself"), "{err}");
}

#[test]
fn cell_changes_still_check_list_constraints() {
    let p = plan(
        "spec main
data fare: number -> minimum 0
data fares: fare list -> add 1, 2
rule total: fares -> sum",
    );
    assert!(
        !p.evaluate("2026", "2026", data! {"fares.2":-1}).unwrap()["total"]
            .violations()
            .is_empty()
    );
}

#[test]
fn nested_import_requires_only_the_fields_used_by_a_built_row() {
    let src = "spec charges
data fee: number -> default 3
data discount: number
spec line
uses charges
data quantity: number
rule cost: quantity * charges.fee
spec main
uses line
rule items: line list -> add quantity: 2
rule total: items -> sum cost";
    assert_eq!(
        plan(src).evaluate("2026", "2026", data! {}).unwrap()["total"],
        6
    );
    let mut engine = Engine::new();
    engine
        .load(&src.replace("charges.fee", "charges.discount"))
        .unwrap();
    let err = engine.plan("main").err().expect("required discount");
    assert!(err.to_string().contains("discount"), "{err}");
}

#[test]
fn named_row_inherits_nested_inputs() {
    for default in ["", " -> default 1"] {
        let p = plan(&format!(
            "spec tariff
data fee: number{default}
spec trip
uses tariff
rule total: tariff.fee
spec main
uses trip
uses outward: trip
data legs: trip list -> add outward
rule cost: legs -> sum total
rule original: outward.total"
        ));
        let a = p
            .evaluate("2026", "2026", data! {"outward.tariff.fee":9})
            .unwrap();
        assert_eq!(a["original"], 9);
        assert_eq!(a["cost"], 9);
        let b = p
            .evaluate(
                "2026",
                "2026",
                data! {"outward.tariff.fee":9,"legs.1.tariff.fee":3},
            )
            .unwrap();
        assert_eq!(b["original"], 9);
        assert_eq!(b["cost"], 3);
        if default.is_empty() {
            assert_eq!(
                p.evaluate("2026", "2026", data! {}).unwrap()["cost"]
                    .open()
                    .paths(),
                ["outward.tariff.fee"]
            );
        }
    }
}

#[test]
fn named_row_inherits_instance_list() {
    let p = plan(
        "spec leaf
data q: number
spec node
uses leaf
data kinds: leaf list
rule s: kinds -> sum kinds.q
spec main
uses node
uses m: node
data more: node list -> add m
rule direct: m.s
rule copied: more -> sum more.s",
    );
    let kinds = || InputValue::Rows(vec![data! {"q":5}]);
    let a = p
        .evaluate("2026", "2026", data! {"m.kinds":kinds()})
        .unwrap();
    assert_eq!(a["direct"], 5);
    assert_eq!(a["copied"], 5);
    let b = p
        .evaluate(
            "2026",
            "2026",
            data! {"m.kinds":kinds(),"more.1.kinds":InputValue::Rows(vec![])},
        )
        .unwrap();
    assert_eq!(b["direct"], 5);
    assert_eq!(b["copied"], 0);
}

#[test]
fn named_row_inherits_value_list() {
    for default in ["", r#" -> add "Utrecht""#] {
        let p = plan(&format!(
            "spec trip
data stops: text list{default}
rule n: stops -> count
spec main
uses trip
uses outward: trip
data legs: trip list -> add outward
rule size: legs -> count
rule stops: legs -> sum n"
        ));
        assert_eq!(p.evaluate("2026", "2026", data! {}).unwrap()["size"], 1);
        let stops = || InputValue::List(vec!["Gouda".into(), "Delft".into()]);
        assert_eq!(
            p.evaluate("2026", "2026", data! {"outward.stops":stops()})
                .unwrap()["stops"],
            2
        );
        assert_eq!(
            p.evaluate(
                "2026",
                "2026",
                data! {"outward.stops":stops(),"legs.1.stops":InputValue::List(vec![])}
            )
            .unwrap()["stops"],
            0
        );
    }
}

#[test]
fn fares_with_named_and_inline_legs() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec stop
data fee: number

spec trip
uses stop
data halts: stop list
  -> add fee: 1
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data name: text
data stops: text list
  -> add "Utrecht", "Gouda"
data prices: money list
  -> add 1 eur, 2 gbp

spec fares_probe
uses trip
uses return_trip: trip
uses sealed_trip: trip
  -> with stops: stops
data stops: text list -> add "Delft"
data fares: number list -> add 10, 20, 30
data small: number
  -> maximum 100
data capped: small list
  -> add 1, 2
data unfilled: number list
data legs: trip list
  -> add name: "first"
  -> add sealed_trip
rule total:
  fares -> sum
rule count_fares:
  fares -> count
rule capped_total:
  capped -> sum
rule unfilled_total:
  unfilled -> sum
rule first_leg:
  (legs -> first).stops
rule last_leg:
  (legs -> last).stops
rule outward:
  trip.stops
rule inward:
  return_trip.stops
rule sealed:
  sealed_trip.stops
rule price_total:
  trip.prices -> sum
"#,
        )
        .unwrap();
    let p = engine.plan("fares_probe").unwrap();
    let a = p.evaluate("2026", "2026", data! {"fares.2":5}).unwrap();
    assert_eq!(a["total"], 45);
    assert_eq!(a["count_fares"], 3);
    assert_eq!(p.evaluate("2026", "2026", data! {}).unwrap()["total"], 60);
    assert!(p
        .evaluate("2026", "2026", data! {"legs.2.stops.1":"Zeist"})
        .is_err());
}

#[test]
fn named_row_sources_keep_distinct_lists() {
    let p = plan(
        "spec fee
data price: number
spec trip
uses fee
data fares: fee list -> add price: 1
rule total: fares -> sum price
spec main
uses trip
uses left: trip
uses right: trip
data legs: trip list -> add left, right
rule cost: legs -> sum total",
    );
    let fares = |v: i64| InputValue::Rows(vec![data! {"price":v}]);
    assert_eq!(
        p.evaluate(
            "2026",
            "2026",
            data! {"left.fares":fares(9),"right.fares":fares(2)}
        )
        .unwrap()["cost"],
        11
    );
    assert_eq!(
        p.evaluate(
            "2026",
            "2026",
            data! {"left.fares":fares(9),"legs.1.fares":fares(4)}
        )
        .unwrap()["cost"],
        5
    );
    assert_eq!(
        p.evaluate(
            "2026",
            "2026",
            data! {"left.fares":InputValue::Rows(vec![])}
        )
        .unwrap()["cost"],
        1
    );
    assert_eq!(
        p.evaluate(
            "2026",
            "2026",
            data! {"left.fares":fares(9),"legs":InputValue::Rows(vec![data!{}])}
        )
        .unwrap()["cost"],
        1
    );
}

#[test]
fn keyed_list_in_named_row_uses_the_source_keys() {
    let p = plan(
        r#"spec fee
data code: text
data price: number
spec trip
uses fee
data fares: fee list -> key code
rule total: (fares -> find "day").price
spec main
uses trip
uses outward: trip
data legs: trip list -> add outward
rule cost: legs -> sum total"#,
    );
    let fares = InputValue::Rows(vec![data! {"code":"day","price":8}]);
    assert_eq!(
        p.evaluate("2026", "2026", data! {"outward.fares":fares})
            .unwrap()["cost"],
        8
    );
}

#[test]
fn named_row_keeps_sealed_nested_inputs() {
    let p = plan(
        "spec tariff
data fee: number
spec trip
uses tariff -> with fee: 7
rule total: tariff.fee
spec main
uses trip
uses outward: trip
data legs: trip list -> add outward
rule cost: legs -> sum total",
    );
    assert_eq!(p.evaluate("2026", "2026", data! {}).unwrap()["cost"], 7);
    assert!(p
        .evaluate("2026", "2026", data! {"legs.1.tariff.fee":3})
        .is_err());
}

#[test]
fn nested_amount_uses_the_receiving_rows_rate() {
    let p = plan(
        "spec tariff
data rate: number
data money: measure
 -> unit eur: 1
 -> unit usd: rate
data fee: money
rule cost: fee as eur as number
spec trip
uses tariff
rule total: tariff.cost
spec main
uses trip
uses outward: trip
data legs: trip list -> add outward
rule cost: legs -> sum total
rule original: outward.total",
    );
    let a = p
        .evaluate(
            "2026",
            "2026",
            data! {"outward.tariff.fee":"3 usd","outward.tariff.rate":4,"legs.1.tariff.rate":2},
        )
        .unwrap();
    assert_eq!(a["original"], 12);
    assert_eq!(a["cost"], 6);
}

#[test]
fn nested_list_falls_back_in_the_import_that_declares_it() {
    let p = plan(
        "spec tariff
data fees: number list -> add 1
rule total: fees -> sum
spec trip
uses tariff
rule total: tariff.total
spec main
uses trip
uses outward: trip
data legs: trip list -> add outward
rule cost: legs -> sum total",
    );
    let fees = || InputValue::List(vec![9.into()]);
    assert_eq!(
        p.evaluate("2026", "2026", data! {"outward.tariff.fees":fees()})
            .unwrap()["cost"],
        9
    );
    assert_eq!(
        p.evaluate(
            "2026",
            "2026",
            data! {"outward.tariff.fees":fees(),"legs.1.tariff.fees":InputValue::List(vec![])}
        )
        .unwrap()["cost"],
        0
    );
    assert_eq!(
        p.evaluate(
            "2026",
            "2026",
            data! {"outward.tariff.fees":fees(),"legs":InputValue::Rows(vec![data!{}])}
        )
        .unwrap()["cost"],
        1
    );
}

#[test]
fn template_list_uses_parent_rates() {
    let p = plan(
        r#"spec rate
data percent: number

spec line
uses rate
data rates: rate list
data price: number
rule gross: price * (rates -> sum rates.percent)

spec main
uses rate
uses line
  -> with rates: rates
data rates: rate list
data lines: line list
rule total: lines -> sum lines.gross
"#,
    );
    for (prices, total) in [(vec![5], 15), (vec![10, 20], 90)] {
        let rates = InputValue::Rows(vec![data! {"percent":1}, data! {"percent":2}]);
        let lines = InputValue::Rows(
            prices
                .into_iter()
                .map(|price| data! {"price":price})
                .collect(),
        );
        assert_eq!(
            p.evaluate("2026", "2026", data! {"rates":rates,"lines":lines})
                .unwrap()["total"],
            total
        );
    }
    assert!(p
        .evaluate(
            "2026",
            "2026",
            data! {"lines.1.rates":InputValue::Rows(vec![])}
        )
        .is_err());
}

#[test]
fn bound_items_in_written_and_appended_bins() {
    let p = plan(
        r#"spec item
data code: text

spec bin
uses item
data items: item list

spec main
uses i1: item
  -> with code: "x"
uses b1: bin
  -> with items: i1
uses bin
data bins: bin list
  -> add b1
rule extended: bins -> add b1
rule first_code: ((bins -> first).items -> first).code
rule last_code: ((extended -> last).items -> first).code"#,
    );
    let a = p.evaluate("2026", "2026", data! {}).unwrap();
    for name in ["first_code", "last_code"] {
        assert_eq!(a[name].format(), Some("x"));
    }
    assert!(p
        .evaluate("2026", "2026", data! {"bins.1.items.1.code":"y"})
        .is_err());
}

#[test]
fn consumer_binds_a_named_rows_list() {
    let p = plan(
        r#"spec leaf
data q: number

spec node
uses leaf
data kinds: leaf list
rule s: kinds -> sum kinds.q

spec template
uses node
uses m: node
data more: node list -> add m
rule by_name: m.s
rule by_list: more -> sum more.s

spec main
uses leaf
uses one: leaf -> with q: 5
uses t: template -> with m.kinds: one
rule via_naam: t.by_name
rule via_lijst: t.by_list
"#,
    );
    let a = p.evaluate("2026", "2026", data! {}).unwrap();
    assert_eq!(a["via_naam"], 5);
    assert_eq!(a["via_lijst"], 5);
    assert!(p
        .evaluate("2026", "2026", data! {"t.m.kinds":InputValue::Rows(vec![])})
        .is_err());
}

#[test]
fn configured_template_inherits_the_named_rows_open_sibling() {
    let plan = plan(
        "spec tariff
data rate: number
data fee: number
spec trip
uses tariff
rule cost: tariff.fee * tariff.rate
spec main
uses trip -> with tariff.rate: 3
uses outward: trip
data legs: trip list -> add outward
rule total: legs -> sum cost",
    );
    let missing = plan.evaluate("2026", "2026", data! {}).unwrap();
    assert_eq!(missing["total"].violations()[0].path, "outward.tariff.fee");
    assert_eq!(missing["total"].open().paths(), ["outward.tariff.fee"]);
    let inherited = plan
        .evaluate("2026", "2026", data! {"outward.tariff.fee":7})
        .unwrap();
    assert_eq!(inherited["total"], 21);
    let supplied = plan
        .evaluate(
            "2026",
            "2026",
            data! {"outward.tariff.fee":7,"legs.1.tariff.fee":8},
        )
        .unwrap();
    assert_eq!(supplied["total"], 24);
    assert!(plan
        .evaluate("2026", "2026", data! {"legs.1.tariff.rate":4})
        .is_err());
}
