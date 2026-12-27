use crate::lists::*;
use lemma_engine::data;

#[test]
fn size_limits_are_inclusive_on_every_kind_of_list() {
    for (declaration, one, two, three) in [
        (
            "number list",
            data! {"items":[7]},
            data! {"items":[7,8]},
            data! {"items":[7,8,9]},
        ),
        (
            "small list",
            data! {"items":[{}]},
            data! {"items":[{},{}]},
            data! {"items":[{},{},{}]},
        ),
        (
            "spec list -> options small, medium",
            data! {"items":[{"spec":"small"}]},
            data! {"items":[{"spec":"small"},{"spec":"medium"}]},
            data! {"items":[{"spec":"small"},{"spec":"medium"},{"spec":"small"}]},
        ),
    ] {
        let engine = load_ok(format!(
            "spec small
data weight: number
spec medium
data weight: number
spec shipment
uses small
uses medium
data items: {declaration}
  -> minimum 1
  -> maximum 2
rule size: items -> count
rule separate: 42"
        ));
        let plan = engine.plan("shipment").unwrap();
        for (request, expected) in [(one, 1), (two, 2)] {
            let answer = plan.evaluate("2026", "2026", request).unwrap();
            assert_eq!(answer["size"], expected, "{declaration}");
        }
        for (request, expected) in [
            (Data::new(), Requirement::Minimum),
            (three, Requirement::Maximum),
        ] {
            let answer = plan.evaluate("2026", "2026", request).unwrap();
            assert_eq!(answer["separate"], 42);
            let violations = answer["size"].violations();
            assert_eq!(violations.len(), 1, "{declaration}");
            assert_eq!(violations[0].path, "items", "{declaration}");
            assert_eq!(violations[0].requirement, expected);
        }
        let bounds = plan.bounds("2026", "items").unwrap();
        assert_eq!(
            bounds.iter().map(ToString::to_string).collect::<Vec<_>>(),
            ["minimum: 1", "maximum: 2"]
        );
        let schema = plan.input_schema("2026").unwrap();
        let items = &schema["properties"]["items"];
        assert_eq!(items["minItems"], 1, "{schema}");
        assert_eq!(items["maxItems"], 2);
        for (cap, expected) in [(1, 1), (12, 2)] {
            let schema = plan.input_schema_with_max_items("2026", cap).unwrap();
            assert_eq!(schema["properties"]["items"]["maxItems"], expected);
        }
    }
}

#[test]
fn inherited_size_and_item_constraints_are_independent() {
    let engine = load_ok(
        "spec scoring
data score: number -> minimum 10
data scores: score list -> minimum 1 -> maximum 4 -> add 12
data finals: scores -> maximum 2 -> add 13
rule total: finals -> sum",
    );
    let plan = engine.plan("scoring").unwrap();
    let schema = plan.input_schema("2026").unwrap();
    let finals = &schema["properties"]["finals"];
    let sizes = plan.bounds("2026", "finals").unwrap();
    assert_eq!(
        sizes.iter().map(ToString::to_string).collect::<Vec<_>>(),
        ["minimum: 1", "maximum: 2"]
    );
    assert_eq!(finals["minItems"], 1);
    assert_eq!(finals["maxItems"], 2);
    assert_eq!(finals["items"]["x-lemma-bounds"][0]["value"], "10");
    assert_eq!(evaluate(&engine, "scoring", Data::new())["total"], 25);
    for (input, failure) in [
        (
            data! {"finals":InputValue::List(vec![])},
            Requirement::Minimum,
        ),
        (data! {"finals":[10,11,12]}, Requirement::Maximum),
        (data! {"finals":[9]}, Requirement::Minimum),
    ] {
        let answer = evaluate(&engine, "scoring", input);
        assert_eq!(answer["total"].violations()[0].requirement, failure);
    }
}

#[test]
fn zero_and_written_defaults_are_checked_on_the_effective_list() {
    let engine = load_ok(
        "spec booking
data guests: text list -> add \"Mia\" -> minimum 0 -> maximum 0
rule size: guests -> count",
    );
    let answer = evaluate(&engine, "booking", Data::new());
    assert_eq!(
        answer["size"].violations()[0].requirement,
        Requirement::Maximum
    );
    assert_eq!(
        evaluate(
            &engine,
            "booking",
            data! {"guests":InputValue::List(vec![])}
        )["size"],
        0
    );
}

#[test]
fn invalid_list_size_declarations_fail_during_planning() {
    for (commands, reason) in [
        ("minimum -1", "whole number"),
        ("maximum 1.5", "whole number"),
        ("maximum 2 -> minimum 3", "greater than"),
        ("minimum 0 -> minimum 1", "duplicate minimum"),
        ("maximum 4 -> maximum 2", "duplicate maximum"),
    ] {
        let message = load_planning_err(&format!(
            "spec booking\ndata guests: text list -> {commands}"
        ));
        assert!(message.contains(reason), "{message}");
    }
}

#[test]
fn keyed_lists_check_size_before_lookup_and_keep_row_overrides() {
    let engine = load_ok(
        "spec ware
data code: text
data price: number
spec catalog
uses ware
data items: ware list
  -> key code
  -> minimum 1
  -> maximum 1
  -> add code: \"tea\", price: 4
rule price: (items -> find \"tea\").price",
    );
    assert_eq!(
        evaluate(&engine, "catalog", data! {"items.1.price":7})["price"],
        7
    );
    let answer = evaluate(&engine, "catalog", data! {"items":[]});
    let violations = answer["price"].violations();
    assert_eq!(violations[0].path, "items");
    assert_eq!(violations[0].requirement, Requirement::Minimum);
}

#[test]
fn nested_row_counts_are_checked_per_parent() {
    let engine = load_ok(
        "spec parcel
data weights: number list -> minimum 1 -> maximum 2
rule weight: weights -> sum
spec shipment
uses parcel
data parcels: parcel list -> minimum 1
rule total: parcels -> sum weight",
    );
    let answer = evaluate(
        &engine,
        "shipment",
        data! {"parcels":[{"weights":[2,3]}, {"weights":[4,5,6]}]},
    );
    let violations = answer["total"].violations();
    assert_eq!(violations[0].path, "parcels.2.weights");
    assert_eq!(violations[0].requirement, Requirement::Maximum);
}
