#![cfg(feature = "compiler")]

//! Every declared tag must occur in a schema-valid fixture under its own field.
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::path::PathBuf;

fn load_schema() -> Value {
    serde_json::from_str(include_str!("../schemas/api.v1.json")).unwrap()
}

fn fixtures_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/api")
}

type Tags = BTreeSet<(String, String)>;

fn tags(root: &Value, schema: bool) -> Tags {
    let mut result = Tags::new();
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        match node {
            Value::Object(object) => {
                for (field, entry) in object {
                    if schema {
                        if let Some(value) = entry.get("const").and_then(Value::as_str) {
                            result.insert((field.clone(), value.to_owned()));
                        }
                        if let Some(values) = entry.get("enum").and_then(Value::as_array) {
                            for value in values.iter().filter_map(Value::as_str) {
                                result.insert((field.clone(), value.to_owned()));
                            }
                        }
                    } else if let Some(value) = entry.as_str() {
                        result.insert((field.clone(), value.to_owned()));
                    }
                    pending.push(entry);
                }
            }
            Value::Array(values) => pending.extend(values),
            _ => {}
        }
    }
    result
}

fn fixture_tags() -> Tags {
    let schema = load_schema();
    let mut result = Tags::new();
    let mut files = std::fs::read_dir(fixtures_dir())
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect::<Vec<_>>();
    files.sort();
    for file in files {
        let name = file.file_name().unwrap().to_str().unwrap();
        let (def, many) = match name {
            "README.md" => continue,
            "show_list.json" | "show_minimal.json" => ("Show", false),
            "explanation_list.json" => ("ExplanationGraph", false),
            "response_list.json" => ("Answer", false),
            "error_kind_variants.json" => ("Error", true),
            "literal_value_variants.json" => ("Value", true),
            "show_expressions.json" => ("ShowExpression", true),
            "show_property_type_kinds.json" => ("ShowType", true),
            "violations.json" => ("Violation", true),
            "specs.json" => ("Spec", true),
            _ => panic!("unclassified API fixture: {name}"),
        };
        let fixture: Value = serde_json::from_slice(&std::fs::read(&file).unwrap()).unwrap();
        let item = json!({"$ref":format!("#/$defs/{def}")});
        let mut rooted = if many {
            json!({"type":"array","minItems":1,"items":item})
        } else {
            item
        };
        rooted["$schema"] = schema["$schema"].clone();
        rooted["$defs"] = schema["$defs"].clone();
        let validator = jsonschema::validator_for(&rooted).unwrap();
        validator
            .validate(&fixture)
            .unwrap_or_else(|e| panic!("{name} at {}: {e}", e.instance_path()));
        result.extend(tags(&fixture, false));
    }
    result
}

#[test]
fn every_schema_enumerated_variant_appears_in_a_fixture() {
    let required = tags(&load_schema(), true);
    assert!(!required.is_empty());
    let present = fixture_tags();
    let missing = required.difference(&present).collect::<Vec<_>>();
    assert!(missing.is_empty(), "missing fixture tags: {missing:?}");
}

#[test]
fn coverage_check_fails_when_a_variant_has_no_fixture() {
    let required = tags(
        &json!({"properties":{"kind":{"enum":["registry","validation"]}}}),
        true,
    );
    let observed = tags(&json!([{"kind":"registry","message":"validation"}]), false);
    assert_eq!(
        required.difference(&observed).cloned().collect::<Tags>(),
        Tags::from([("kind".into(), "validation".into())])
    );
}
#[test]
fn show_minimal_fixture_validates_as_show() {
    let path = fixtures_dir().join("show_minimal.json");
    let text = std::fs::read_to_string(&path).expect("read show_minimal.json");
    let show: serde_json::Value = serde_json::from_str(&text).expect("show_minimal.json JSON");
    let schema = load_schema();
    let rooted = serde_json::json!({
        "$schema": schema["$schema"],
        "$defs": schema["$defs"],
        "$ref": "#/$defs/Show",
    });
    let validator = jsonschema::validator_for(&rooted).expect("api.v1.json compiles");
    let errors: Vec<String> = validator
        .iter_errors(&show)
        .map(|error| format!("{}: {error}", error.instance_path()))
        .collect();
    assert!(
        errors.is_empty(),
        "show_minimal.json:\n{}",
        errors.join("\n")
    );
    assert_eq!(show["title"], "sample");
}
#[test]
fn lemma_d_ts_effective_from_types_agree_on_show_and_spec_version() {
    let text = include_str!("../schemas/api.v1.d.ts");
    let schema = load_schema();
    for (name, field) in [
        ("Show", "x-lemma-effective-from"),
        ("Spec", "effective_from"),
    ] {
        let record = &schema["$defs"][name];
        assert_eq!(
            record["properties"][field]["type"],
            json!(["string", "null"])
        );
        assert!(record["required"]
            .as_array()
            .unwrap()
            .iter()
            .any(|key| key == field));
        assert_eq!(
            interface_field_type(text, name, &format!("\"{field}\"")),
            Some("string | null")
        );
    }
}
fn interface_field_type<'a>(source: &'a str, interface: &str, field: &str) -> Option<&'a str> {
    let marker = format!("export interface {interface} ");
    let start = source.find(&marker)?;
    let after = &source[start..];
    let body_start = after.find('{')?;
    let rest = &after[body_start + 1..];
    let body_end = rest.find("\n}")?;
    let body = &rest[..body_end];
    for line in body.lines() {
        let trimmed = line.trim();
        if !trimmed.starts_with(field) {
            continue;
        }
        // `effective_from?: string | null;`
        let after_name = trimmed.strip_prefix(field)?;
        let after_name = after_name.trim_start();
        let after_name = after_name
            .strip_prefix('?')
            .unwrap_or(after_name)
            .trim_start();
        let after_name = after_name.strip_prefix(':')?.trim_start();
        let ty = after_name.trim_end_matches(';').trim();
        return Some(ty);
    }
    None
}
