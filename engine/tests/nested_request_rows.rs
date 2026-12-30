#![cfg(feature = "compiler")]

//! Rows inside rows of a request: the units, dates and errors of a field at any depth.
use lemma_engine::{data, Data, Engine, Error, InputValue, Plan};

const CRATE: &str = "spec crate
data money: measure
  -> unit eur: 1.00
  -> unit cent: 0.01
data weight: measure
  -> unit kilogram: 1
  -> unit gram: 0.001
data contents: crate list
data price: money
data mass: weight
data discount: ratio
data packed: date
data note: text
rule cost: price - price * discount + (contents -> sum contents.cost)
rule load: mass + (contents -> sum contents.load)
rule packed_on: packed
";

fn plan() -> Plan {
    let mut engine = Engine::new();
    engine.load(CRATE).expect("load crates");
    engine.plan("crate").expect("plan crates")
}

fn rows(rows: Vec<Data>) -> InputValue {
    InputValue::Rows(rows)
}

fn nested(inner: Data) -> Data {
    data! {
        "price": "10 eur", "discount": "10%", "mass": "1 kilogram", "packed": InputValue::Date("2026-01-05".into()),
        "contents": rows(vec![
            data! {"price": "2 eur", "discount": "0%", "mass": "200 gram", "packed": InputValue::Date("2026-01-04".into())},
            data! {
                "Price": "300 cent", "discount": "50%", "mass": "300 gram",
                "packed": InputValue::Date("2026-01-03T10:00:00+02:00".into()),
                "Contents": rows(vec![inner])
            }
        ])
    }
}

fn inner() -> Data {
    data! {"price": "80 cent", "discount": "25%", "mass": "500 gram", "packed": InputValue::Date("2026-01-02".into())}
}

#[test]
fn nested_fields_keep_their_value_unit_and_date() {
    let plan = plan();
    let answer = plan
        .evaluate("2026", "2026", nested(inner()))
        .expect("evaluate crates");
    let shown = |path: &str| {
        let outcome = answer.get(path).unwrap_or_else(|| panic!("no {path}"));
        outcome.format().map(str::to_owned)
    };
    let text = |text: &str| Some(text.to_owned());
    assert_eq!(shown("cost"), text("13.1 eur"));
    assert_eq!(shown("contents.2.price"), text("300 cent"));
    assert_eq!(shown("contents.2.contents.1.price"), text("80 cent"));
    assert_eq!(shown("contents.2.contents.1.mass"), text("500 gram"));
    assert_eq!(shown("contents.2.contents.1.discount"), text("25%"));
    assert_eq!(shown("contents.1.packed"), text("2026-01-04"));
    assert_eq!(
        shown("contents.2.packed"),
        text("2026-01-03T10:00:00+02:00")
    );
    let explanation = answer["load"].explain();
    let step = explanation
        .iter()
        .find(|step| step.path() == "contents.2.contents.1.mass")
        .expect("the mass of the innermost crate");
    assert_eq!(step.format(), Some("500 gram"));
}

fn rejected(request: Data) -> Error {
    match plan().evaluate("2026", "2026", request) {
        Ok(_) => panic!("the request must be rejected"),
        Err(error) => error,
    }
}

#[test]
fn an_unknown_row_field_suggests_a_field_the_row_does_not_supply() {
    let mut engine = Engine::new();
    engine
        .load(
            "spec line
data price: number
spec invoice
uses line
data lines: line list
rule total: lines -> sum price",
        )
        .expect("load invoice");
    let plan = engine.plan("invoice").expect("plan invoice");
    let rejected = |row| {
        let request = data! {"lines": rows(vec![Data::new(), row])};
        match plan.evaluate("2026", "2026", request) {
            Ok(_) => panic!("the request must be rejected"),
            Err(error) => error,
        }
    };
    let error = rejected(data! {"prise": 1});
    let Error::UnknownInput {
        path,
        suggestion: Some(suggestion),
    } = &error
    else {
        panic!("expected an unknown member, not {error:?}")
    };
    assert_eq!(path, "lines.2.prise");
    assert_eq!(suggestion, "lines.2.price");
    for supplied in [
        data! {"price": 1, "prise": 1},
        data! {"prise": 1, "price": 1},
    ] {
        let error = rejected(supplied);
        let Error::UnknownInput {
            path,
            suggestion: None,
        } = &error
        else {
            panic!("expected an invalid path, not {error:?}")
        };
        assert_eq!(path, "lines.2.prise");
    }
}

#[test]
fn errors_name_the_whole_path_of_a_nested_field_as_written() {
    for (inner, field) in [
        (data! {"prise": "1 eur"}, "prise"),
        (data! {"price": "1 dollar"}, "price"),
        (
            data! {"packed": InputValue::Date("yesterday".into())},
            "packed",
        ),
        (
            data! {"note": rows(vec![data! {"price": "1 eur"}])},
            "note.1.price",
        ),
    ] {
        let message = rejected(nested(inner)).to_string();
        let path = format!("contents.2.Contents.1.{field}");
        assert!(message.contains(&path), "{message}");
    }
}

#[test]
fn a_missing_nested_field_is_reported_at_its_row() {
    let answer = plan()
        .evaluate("2026", "2026", nested(data! {"mass": "1 gram"}))
        .expect("evaluate crates");
    let paths: Vec<_> = answer["cost"]
        .violations()
        .into_iter()
        .map(|violation| violation.path)
        .collect();
    assert_eq!(
        paths,
        [
            "contents.2.contents.1.price",
            "contents.2.contents.1.discount"
        ]
    );
}

/// Rows below a supplied row, in a spec with two versions, values and rows written in the spec,
/// and an input with a suggested value.
#[test]
fn nested_rows_keep_the_written_rows_and_the_version_of_the_spec() {
    let label = "spec label
data fee: number
data tint: text
";
    let spec = "uses label
uses red: label -> with tint: \"red\"
uses blue: label -> with tint: \"blue\"
data labels: label list -> add red, blue
data rates: number list -> add 1, 2
data waste: number -> suggest 5
data packed: date
data contents: crate list
data cost: number
rule fees: labels -> sum labels.fee
rule rated: rates -> sum
rule total: cost + fees + rated + waste + (contents -> sum contents.total)
";
    let source = format!(
        "{label}spec crate\n{spec}rule version: 1\nspec crate 2026-07-01\ndata surcharge: number\n{spec}rule version: surcharge\n"
    );
    let mut engine = Engine::new();
    engine.load(&source).expect("load crates");
    let plan = engine.plan("crate").expect("plan crates");
    let date = || InputValue::Date("2026-01-02".into());
    let request = || {
        let innermost = data! {
            "cost": 1000, "packed": date(), "waste": 3, "rates.2": 40,
            "labels.1.fee": 10, "labels.2.fee": 20
        };
        let middle = data! {
            "contents": rows(vec![innermost]), "cost": 100, "packed": date(), "waste": 0,
            "rates": [7, 8, 9],
            "labels": rows(vec![data! {"fee": 5, "tint": "green"}])
        };
        data! {
            "contents": rows(vec![middle]), "cost": 1, "packed": date(), "waste": 0,
            "labels.1.fee": 0, "labels.2.fee": 0
        }
    };
    for (at, extra) in [("2026-01", false), ("2026-08", true)] {
        let mut request = request();
        if extra {
            request.insert("contents.1.contents.1.surcharge", 6);
        }
        let answer = plan.evaluate(at, at, request).expect("evaluate crates");
        let shown = |path: &str| answer.get(path).and_then(|o| o.format().map(str::to_owned));
        // 1000 + 30 + (1 + 40) + 3
        let innermost = 1074;
        // 100 + 5 + 24
        let middle = 129 + innermost;
        assert_eq!(shown("total"), Some((4 + middle).to_string()));
        assert_eq!(shown("contents.1.fees"), Some("5".into()));
        assert_eq!(shown("contents.1.contents.1.rated"), Some("41".into()));
        assert_eq!(
            shown("contents.1.contents.1.labels.2.tint"),
            Some("blue".into())
        );
        let version = if extra { "6" } else { "1" };
        assert_eq!(shown("contents.1.contents.1.version"), Some(version.into()));
    }
    // The first version does not have the surcharge.
    let mut request = request();
    request.insert("contents.1.contents.1.surcharge", 6);
    let Err(error) = plan.evaluate("2026-01", "2026-01", request) else {
        panic!("the first version has no surcharge")
    };
    assert!(
        error
            .to_string()
            .contains("contents.1.contents.1.surcharge"),
        "{error}"
    );
}

/// A dotted name below a row leads to the inner row, not to the field of the row itself.
#[test]
fn a_dotted_name_below_a_row_needs_the_inner_list() {
    let dotted = || data! {"price": "1 eur", "contents.1.price": "2 eur"};
    let error = rejected(nested(dotted())).to_string();
    assert_eq!(
        error,
        "The request has no row 'contents.2.contents.1.contents.1'. Supply the list with all of its rows."
    );
    let mut inner = dotted();
    inner.insert(
        "contents",
        rows(vec![data! {"discount": "0%", "contents": rows(vec![])}]),
    );
    inner.insert("discount", "0%");
    let answer = plan()
        .evaluate("2026", "2026", nested(inner))
        .expect("evaluate crates");
    let shown = |path: &str| answer.get(path).and_then(|o| o.format().map(str::to_owned));
    let row = "contents.2.contents.1";
    assert_eq!(shown(&format!("{row}.price")), Some("1 eur".into()));
    assert_eq!(
        shown(&format!("{row}.contents.1.price")),
        Some("2 eur".into())
    );
    assert_eq!(shown(&format!("{row}.cost")), Some("3 eur".into()));
}
