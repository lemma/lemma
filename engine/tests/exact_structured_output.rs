#![cfg(feature = "compiler")]

//! Structured results of exact values: what a reader of the serialized
//! documents can rely on without parsing display text.

use lemma_engine::core::math::rationals::from_i64;
use lemma_engine::runtime::{ExecutionPlan, Input, ReqVal, ResultValue, Segment};
use lemma_engine::{compile, data, Answer, Engine, Plan, ResourceLimits, Selection};
use serde_json::{json, to_value, Value as Json};

const FILE: &str = "exact_values.lemma";
const SOURCE: &str = include_str!("fixtures/exact/exact_values.lemma");

fn engine() -> Engine {
    let mut engine = Engine::new();
    engine.load((FILE, SOURCE)).unwrap();
    engine
}

fn plan() -> Plan {
    engine().plan("exact_values").unwrap()
}

fn validate(def: &str, doc: &Json) {
    let mut schema: Json = serde_json::from_str(include_str!("../schemas/api.v1.json")).unwrap();
    schema.as_object_mut().unwrap().remove("anyOf");
    schema["$ref"] = json!(format!("#/$defs/{def}"));
    let validator = jsonschema::validator_for(&schema).unwrap();
    let errors = validator
        .iter_errors(doc)
        .map(|err| format!("{}: {err}", err.instance_path()))
        .collect::<Vec<_>>();
    assert!(errors.is_empty(), "{def}: {}", errors.join("\n"));
}

#[test]
fn exact_response_fixture_matches_engine_output_and_schema() {
    let answer = plan()
        .evaluate("2026", "2026", data! {"area": 2, "offset": 0})
        .unwrap();
    let document = to_value(&answer).unwrap();
    let fixture: Json = serde_json::from_str(include_str!("fixtures/api/response_exact.json"))
        .expect("response_exact.json");
    assert_eq!(fixture, document);
    validate("Answer", &document);
    for (name, outcome) in answer.iter() {
        let graph = to_value(outcome.explain()).unwrap();
        validate("ExplanationGraph", &graph);
        // The last step is the result itself, with the same exact value.
        let root = graph["steps"].as_array().unwrap().last().unwrap();
        assert_eq!(root["value"], document[name]["value"], "{name}");
    }
}

#[test]
fn a_root_is_a_number_and_an_amount_keeps_its_dimension() {
    let answer = plan()
        .evaluate("2026", "2026", data! {"area": 2, "offset": 0})
        .unwrap();
    let document = to_value(&answer).unwrap();
    for (name, kind) in [
        ("third", "number"),
        ("root", "number"),
        ("shifted", "number"),
        ("two_roots", "number"),
        ("squared", "number"),
        ("sine", "number"),
        ("recovered", "number"),
        ("diagonal", "amount"),
    ] {
        assert_eq!(document[name]["value"]["type"], kind, "{name}");
    }
    let root = json!({
        "negative": false,
        "numerator": "7071067811865475244008443621",
        "denominator": "5000000000000000000000000000"
    });
    assert_eq!(document["root"]["value"]["value"], root);
    assert_eq!(document["diagonal"]["value"]["value"][0], root);
    assert!(document["reciprocal"]["value"].is_null());
    // The product of the rounded root with itself is exact, and it is not 2.
    assert_eq!(
        document["recovered"]["value"]["value"],
        json!({
            "negative": false,
            "numerator": "49999999999999999999999999999314242287890508342735591641",
            "denominator": "25000000000000000000000000000000000000000000000000000000"
        })
    );
}

/// The decimal digits of `base ^ exponent`.
fn power_digits(base: u32, exponent: u32) -> String {
    let mut digits = vec![1_u32];
    for _ in 0..exponent {
        let mut carry = 0;
        for digit in &mut digits {
            let product = *digit * base + carry;
            *digit = product % 10;
            carry = product / 10;
        }
        while carry > 0 {
            digits.push(carry % 10);
            carry /= 10;
        }
    }
    digits
        .iter()
        .rev()
        .map(|digit| char::from_digit(*digit, 10).expect("BUG: a decimal digit"))
        .collect()
}

#[test]
fn structured_values_carry_every_exact_component() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec components
data amount: number
rule tiny: 1 / (3 ^ 200)
rule near_one: 1 + 1 / (10 ^ 40)
rule negative: 0 - 7 / 3
rule root: sqrt amount
rule scaled_root: 0 - (3 * sqrt amount) / 5
"#,
        )
        .unwrap();
    let answer = engine
        .evaluate("components", "2026", "2026", data! {"amount": 2})
        .unwrap();
    let value = |name: &str| to_value(answer[name].value()).unwrap();
    let rational = |negative: bool, numerator: &str, denominator: &str| json!({"negative": negative, "numerator": numerator, "denominator": denominator});
    assert_eq!(
        value("tiny"),
        json!({"type": "number", "value": rational(false, "1", &power_digits(3, 200))})
    );
    let scale = power_digits(10, 40);
    assert_eq!(
        value("near_one"),
        json!({"type": "number", "value": rational(
            false,
            &format!("1{}1", "0".repeat(39)),
            &scale
        )})
    );
    assert_eq!(
        value("negative"),
        json!({"type": "number", "value": rational(true, "7", "3")})
    );
    // A root that is not rational is the nearest multiple of 10^-28, and the rest is exact.
    assert_eq!(
        value("root"),
        json!({"type": "number", "value": rational(
            false,
            "7071067811865475244008443621",
            "5000000000000000000000000000"
        )})
    );
    assert_eq!(
        value("scaled_root"),
        json!({"type": "number", "value": rational(
            true,
            "21213203435596425732025330863",
            "25000000000000000000000000000"
        )})
    );
}

/// `r000 = amount / 3` and `r(n) = r(n-1) + r(n-1)`: every rule reads its
/// predecessor twice.
fn doubling(rules: usize) -> Answer {
    let mut code = String::from("spec doubling\ndata amount: number\nrule r000: amount / 3\n");
    for index in 1..=rules {
        let previous = index - 1;
        code.push_str(&format!(
            "rule r{index:03}: r{previous:03} + r{previous:03}\n"
        ));
    }
    let mut engine = Engine::new();
    engine.load(code.as_str()).unwrap();
    engine
        .evaluate("doubling", "2026", "2026", data! {"amount": 2})
        .unwrap()
}

/// Write every number of a document as zero, so that its size no longer
/// depends on how many digits a source offset or a step index has.
fn without_number_widths(document: &mut Json) {
    let mut pending = vec![document];
    while let Some(node) = pending.pop() {
        match node {
            Json::Number(number) => *number = 0.into(),
            Json::Array(items) => pending.extend(items),
            Json::Object(fields) => pending.extend(fields.values_mut()),
            _ => {}
        }
    }
}

/// Steps, edges, bytes outside value payloads and number widths, and the
/// longest value payload in the explanation of the last rule of a doubling chain.
fn doubling_sizes(rules: usize) -> (usize, usize, usize, usize) {
    let answer = doubling(rules);
    let last = &answer[format!("r{rules:03}").as_str()];
    let graph = last.explain();
    let fraction = to_value(last.value()).unwrap()["value"].clone();
    assert_eq!(fraction["numerator"], power_digits(2, rules as u32 + 1));
    assert_eq!(fraction["denominator"], "3");
    let mut document = to_value(graph).unwrap();
    let mut payload = 0;
    for step in document["steps"].as_array_mut().unwrap() {
        let fields = step.as_object_mut().unwrap();
        for field in ["value", "formatted"] {
            if let Some(removed) = fields.remove(field) {
                payload = payload.max(removed.to_string().len());
            }
        }
    }
    let edges = graph.iter().map(|step| step.reads.len()).sum();
    without_number_widths(&mut document);
    (graph.len(), edges, document.to_string().len(), payload)
}

#[test]
fn explanation_of_a_shared_chain_grows_linearly() {
    let sizes = [16, 32, 48, 64].map(doubling_sizes);
    let growth = |part: fn(&(usize, usize, usize, usize)) -> usize| {
        sizes
            .windows(2)
            .map(|pair| part(&pair[1]) - part(&pair[0]))
            .collect::<Vec<_>>()
    };
    // Sixteen more rules add the same number of steps, edges and bytes each time.
    for (name, added) in [
        ("steps", growth(|size| size.0)),
        ("edges", growth(|size| size.1)),
        (
            "bytes outside value payloads and number widths",
            growth(|size| size.2),
        ),
    ] {
        assert!(added[0] > 0, "{name}");
        assert_eq!(added, [added[0]; 3], "{name}");
    }
    // Each rule is explained once although it is read twice.
    let answer = doubling(64);
    let graph = answer["r064"].explain();
    for index in 0..=64 {
        let name = format!("r{index:03}");
        assert_eq!(
            graph
                .iter()
                .filter(|step| step.member.as_deref() == Some(name.as_str()))
                .count(),
            1,
            "{name}"
        );
    }
    // A value payload holds one numerator of at most `rules + 2` bits.
    let (.., smallest) = sizes[0];
    let (.., largest) = sizes[3];
    assert!(
        largest <= smallest + 3 * (64 - 16),
        "{smallest} to {largest}"
    );
}

/// Collect every number in a document together with the field that holds it.
fn numbers(document: &Json) -> Vec<(String, u64)> {
    let mut found = Vec::new();
    let mut pending = vec![(String::new(), document)];
    while let Some((field, node)) = pending.pop() {
        match node {
            Json::Number(number) => found.push((
                field,
                number
                    .as_u64()
                    .expect("an unsigned integer in the document"),
            )),
            Json::Array(items) => pending.extend(items.iter().map(|item| (field.clone(), item))),
            Json::Object(fields) => {
                pending.extend(fields.iter().map(|(name, item)| (name.clone(), item)));
            }
            _ => {}
        }
    }
    found
}

#[test]
fn no_heap_identifier_reaches_the_structured_output() {
    let source = format!("{SOURCE}data padding: number list\nrule padded: padding -> sum\n");
    let mut engine = Engine::new();
    engine.load((FILE, source.as_str())).unwrap();
    let plan = engine.plan("exact_values").unwrap();
    let rules = [
        "third",
        "root",
        "shifted",
        "two_roots",
        "squared",
        "diagonal",
        "recovered",
        "reciprocal",
    ];
    // More request data moves every later cell of the evaluation heap.
    let documents = [0_i64, 1, 500].map(|padding| {
        let answer = plan
            .evaluate(
                "2026",
                "2026",
                data! {
                    "area": 2,
                    "offset": 0,
                    "padding": lemma_engine::InputValue::List(
                        (0..padding).map(lemma_engine::InputValue::Integer).collect()
                    )
                },
            )
            .unwrap();
        rules.map(|rule| {
            json!({
                "outcome": to_value(&answer[rule]).unwrap(),
                "explanation": to_value(answer[rule].explain()).unwrap(),
            })
        })
    });
    assert_eq!(documents[0], documents[1]);
    assert_eq!(documents[0], documents[2]);

    for document in &documents[0] {
        let steps = document["explanation"]["steps"].as_array().unwrap();
        for (index, step) in steps.iter().enumerate() {
            // An edge names an earlier step of the same document.
            for read in step["reads"].as_array().unwrap() {
                assert!((read.as_u64().unwrap() as usize) < index);
            }
        }
        // Every other number is a source offset or a unit exponent.
        for (field, number) in numbers(document) {
            match field.as_str() {
                "reads" => assert!((number as usize) < steps.len()),
                "start" | "end" => assert!((number as usize) <= source.len(), "{field}"),
                "value" => assert_eq!(number, 1, "the exponent of meter"),
                other => panic!("unexpected number {number} in field {other}"),
            }
        }
    }
}

fn portable() -> ExecutionPlan {
    let bytes = compile(
        FILE,
        SOURCE,
        Selection {
            repository: None,
            name: "exact_values",
            instant: 0,
        },
        &ResourceLimits::representation(),
    )
    .expect("compile")
    .into_bytes()
    .expect("encode");
    ExecutionPlan::from_bytes(&bytes, bytes.len()).expect("admit the portable artifact")
}

#[test]
fn source_and_portable_artifact_give_the_same_structured_results() {
    let source = plan();
    let portable = portable();
    let rules = [
        "area",
        "offset",
        "third",
        "root",
        "shifted",
        "two_roots",
        "squared",
        "diagonal",
        "sine",
        "recovered",
        "reciprocal",
    ];
    for (area, offset) in [
        (Some(2), Some(0)),
        (Some(9), Some(4)),
        (Some(-2), Some(3)),
        (None, None),
    ] {
        let mut direct = lemma_engine::Data::new();
        let mut input = Input::default();
        for (name, supplied) in [("area", area), ("offset", offset)] {
            if let Some(number) = supplied {
                direct.insert(name, number);
                let key = portable
                    .key(&[Segment::Member(name.into())])
                    .expect("declared input");
                input.supply(key, ReqVal::Num(from_i64(number)));
            }
        }
        let expected = source.evaluate("2026", "2026", direct).unwrap();
        let mut actual = portable.evaluate(input).unwrap();
        for rule in rules {
            let context = format!("{rule} with area {area:?} and offset {offset:?}");
            let from_source = json!({
                "value": expected[rule].value(),
                "violations": expected[rule].violations(),
            });
            let from_artifact = match actual.get(rule).unwrap().expect("declared member") {
                ResultValue::Value(value) => json!({"value": value, "violations": []}),
                ResultValue::Violation(violations) => {
                    json!({"value": null, "violations": violations})
                }
            };
            assert_eq!(from_artifact, from_source, "{context}");
        }
    }
}
