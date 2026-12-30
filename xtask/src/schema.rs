//! Wire contract for the engine's public serializers and plan input schema.
//! Regenerate with `cargo run -p xtask -- schema`. The check never writes files.
use serde_json::{json, Value};
use std::path::{Path, PathBuf};

const SCHEMA_REL_PATH: &str = "engine/schemas/api.v1.json";
const DRAFT: &str = "https://json-schema.org/draft/2020-12/schema";

fn reference(name: &str) -> Value {
    json!({"$ref": format!("#/$defs/{name}")})
}

fn array(item: Value) -> Value {
    json!({"type":"array","items":item})
}

fn pair(left: Value, right: Value) -> Value {
    json!({"type":"array","prefixItems":[left,right],"minItems":2,"maxItems":2})
}

fn map(item: Value) -> Value {
    json!({"type":"object","additionalProperties":item})
}

/// Fields are required unless the serializer actually omits them.
fn record(fields: Value, optional: &[&str]) -> Value {
    let required = fields
        .as_object()
        .expect("BUG: record fields")
        .keys()
        .filter(|name| !optional.contains(&name.as_str()))
        .collect::<Vec<_>>();
    json!({"type":"object","properties":fields,"required":required,"additionalProperties":false})
}

fn object(fields: Value) -> Value {
    record(fields, &[])
}

fn string() -> Value {
    json!({"type":"string"})
}
fn nullable_string() -> Value {
    json!({"type":["string","null"]})
}
fn index() -> Value {
    json!({"type":"integer","minimum":0})
}

fn api_v1_schema() -> Value {
    let declarations = array(reference("Declaration"));
    let mut defs = json!({
        "SourcePosition": object(json!({
            "line":{"type":"integer","minimum":1},"column":{"type":"integer","minimum":1}
        })),
        "SpecSource": object(json!({
            "label":string(),"start":reference("SourcePosition"),"end":reference("SourcePosition")
        })),
        "Span": object(json!({"file":string(),"start":index(),"end":index()})),
        "Declaration":object(json!({"name":string(),"source":string(),"location":reference("Span")})),
        "Spec": object(json!({
            "name":string(),"book":nullable_string(),"dependency":nullable_string(),
            "effective_from":nullable_string(),"location":reference("Span"),
            "source":reference("SpecSource"),
            "commentary":nullable_string(),"metadata":declarations,"data":declarations,"rules":declarations
        })),
        "Specs": array(reference("Spec")),
        "Error": errors(),
        "Errors":array(reference("Error"))
    });
    answer(&mut defs);
    show(&mut defs);
    let documents = [
        "Show",
        "Answer",
        "ExplanationGraph",
        "Spec",
        "Specs",
        "Error",
        "Errors",
    ]
    .map(reference);
    json!({
        "$schema":DRAFT,
        "$id":"https://github.com/lemma/lemma/blob/main/engine/schemas/api.v1.json",
        "$defs":defs,
        "anyOf":documents
    })
}

fn answer(defs: &mut Value) {
    defs["Rational"] = object(json!({
        "negative":{"type":"boolean"},
        "numerator":{"type":"string","format":"lemma-decimal","pattern":"^(0|[1-9][0-9]*)$"},
        "denominator":{"type":"string","format":"lemma-decimal","pattern":"^[1-9][0-9]*$"}
    }));
    let value = |tag: &str, payload: Value| object(json!({"type":{"const":tag},"value":payload}));
    let len = object(json!({"len":index()}));
    let dimension = pair(reference("Span"), json!({"type":"integer"}));
    defs["Value"] = json!({"oneOf":[
        value("boolean",json!({"type":"boolean"})),value("text",string()),
        value("number",reference("Rational")),value("ratio",reference("Rational")),
        value("amount",pair(reference("Rational"),array(dimension))),
        value("range",pair(reference("Value"),reference("Value"))),
        value("list",len.clone()),value("keyed",len),
        object(json!({"type":{"const":"instance"}}))
    ]});
    defs["Violation"] = object(json!({
        "path":string(),"positions":array(index()),"message":nullable_string(),
        "requirement":{"enum":["Present","Shape","DivisorNotZero","StepPositive","InsideDomain",
            "WithinExactLimit","PrecisionEnough","ScalePositive","ListNotEmpty","EmptyAverage",
            "CountWhole","Match","KeyContainsValue","KeysDistinct","Lower","Upper","Minimum",
            "Maximum","Length","Options","Stated"]}
    }));
    defs["Outcome"] = json!({"oneOf":[
        object(json!({"value":reference("Value"),"violations":{"type":"array","maxItems":0}})),
        object(json!({"value":{"type":"null"},"violations":{"type":"array","items":reference("Violation"),"minItems":1}}))
    ]});
    defs["Answer"] = map(reference("Outcome"));
    let command = object(json!({"op":string(),"stage":string()}));
    let pipeline = object(json!({"input":string(),"commands":array(command)}));
    let step = json!({
        "pipeline":{"anyOf":[pipeline,{"type":"null"}]},"body":nullable_string(),
        "path":string(),"synthetic":{"type":"boolean"},"member":nullable_string(),"op":string(),
        "expression":string(),"value":{"anyOf":[reference("Value"),{"type":"null"}]},
        "formatted":nullable_string(),"violations":array(reference("Violation")),"book":nullable_string(),
        "spec":string(),"effective_from":{"type":["integer","null"],"minimum":0},
        "instance":string(),"positions":array(index()),"origins":array(pair(string(),reference("Span"))),
        "reads":array(index()),"more":{"const":true}
    });
    defs["Explanation"] = record(step, &["more"]);
    defs["ExplanationGraph"] = object(
        json!({"body":string(),"steps":array(reference("Explanation")),"row_keys":map(array(index()))}),
    );
}

fn errors() -> Value {
    let span = reference("Span");
    // Close the object only after combining the common fields and the selected variant.
    let fields = |properties: Value| {
        let mut schema = object(properties);
        schema
            .as_object_mut()
            .expect("BUG: record schema")
            .remove("additionalProperties");
        schema
    };
    let common = fields(json!({
        "message":string(),"source":{"anyOf":[span,{"type":"null"}]},
        "label":nullable_string(),"help":nullable_string(),
        "related":array(object(json!({"source":span,"label":string()}))),
        "suggestions":array(object(json!({"source":span,"message":string(),"replacement":string()})))
    }));
    let variant = |code: &str, details: Value| {
        let mut properties = json!({"code":{"const":code}});
        if !details.is_null() {
            properties["details"] = object(details);
        }
        fields(properties)
    };
    let variants = [
        variant("parsing", Value::Null),
        variant(
            "resource_limit",
            json!({"limit_name":string(),"limit_value":string(),"actual_value":string()}),
        ),
        variant(
            "registry",
            json!({"book":string(),"registry_kind":{"enum":["not_found","unauthorized","network_error","server_error","other"]}}),
        ),
        variant("missing_book", json!({"book":string(),"spec":string()})),
        variant(
            "unknown_spec",
            json!({"book":nullable_string(),"spec":string()}),
        ),
        variant(
            "unknown_rule",
            json!({"path":string(),"suggestion":nullable_string()}),
        ),
        variant(
            "unknown_input",
            json!({"path":string(),"suggestion":nullable_string()}),
        ),
        variant("duplicate_document", json!({"path":string()})),
        variant("invalid_input_value", json!({"path":string()})),
        variant("invalid_argument", json!({"path":nullable_string()})),
        variant(
            "invalid_request",
            json!({"request_kind":{"enum":["selection","index_overflow","layout_overflow","allocation_refused","intake"]},"path":{"type":"null"},"index":{"type":"null"}}),
        ),
        variant(
            "invalid_request",
            json!({"request_kind":{"enum":["invalid_path","invalid_value","duplicate_key"]},"path":{"type":"null"},"index":index()}),
        ),
        variant(
            "invalid_request",
            json!({"request_kind":{"const":"missing_row"},"path":string(),"index":{"type":"null"}}),
        ),
        variant("duplicate_spec", json!({"spec":string()})),
        variant(
            "unknown_property",
            json!({"spec":string(),"property":string()}),
        ),
        variant(
            "duplicate_property",
            json!({"spec":string(),"property":string()}),
        ),
        variant("unknown_data_type", json!({"name":string()})),
        variant(
            "incompatible_operands",
            json!({"operator":string(),"left":string(),"right":string()}),
        ),
        fields(json!({"code":{"enum":[
            "ambiguous_input",
            "ambiguous_property",
            "ambiguous_unit",
            "circular_data_extension",
            "conflicting_book",
            "conflicting_declaration",
            "conflicting_keys",
            "constant_division_by_zero",
            "constant_domain",
            "constraint_violation",
            "duplicate_binding",
            "duplicate_option",
            "duplicate_unit",
            "duplicate_version",
            "exact_limit",
            "incompatible_branches",
            "incompatible_data_types",
            "incompatible_units",
            "incompatible_versions",
            "insufficient_precision",
            "invalid_binding",
            "invalid_book_input",
            "invalid_condition",
            "invalid_constant",
            "invalid_constraint",
            "invalid_conversion",
            "invalid_data_extension",
            "invalid_fallback",
            "invalid_history",
            "invalid_import",
            "invalid_list",
            "invalid_list_key",
            "invalid_measure",
            "invalid_precision",
            "invalid_range",
            "invalid_rounding",
            "invalid_row",
            "invalid_selection",
            "invalid_suggestion",
            "invalid_test",
            "invalid_unit",
            "invalid_unit_size",
            "missing_document",
            "missing_unit",
            "no_effective_version",
            "planning_limit",
            "reserved_book",
            "unknown_document",
            "unknown_list_element",
            "unknown_row_field",
            "unknown_unit",
            "unresolved_data_type"
        ]}})),
        variant("missing_dependency_version", Value::Null),
        variant(
            "circular_dependency",
            json!({"rules":array(string()),"data":array(string())}),
        ),
        variant("admission", Value::Null),
        variant(
            "missing_list_fallback",
            json!({"definition":index(),"label":index()}),
        ),
        variant("rejected_program", json!({"secondary":{"type":"boolean"}})),
    ];
    json!({"type":"object","allOf":[common,{"oneOf":variants}],"unevaluatedProperties":false})
}

fn show(defs: &mut Value) {
    let powers = map(json!({"type":"integer"}));
    let unit = object(json!({"name":string(),"decomposition":powers}));
    let key = object(json!({"fields":array(string())}));
    defs["ShowType"] = record(
        json!({
            "kind":{"enum":["violation","list","instance","boolean","text","number","measure","ratio","date","time","number range","measure range","ratio range","date range","time range"]},"decomposition":powers,"units":array(unit),
            "key":key,"element":reference("ShowType")
        }),
        &["decomposition", "units", "key", "element"],
    );
    let path = array(object(json!({"uses":string(),"spec":string()})));
    let item = json!({"oneOf":[object(json!({"type":{"enum":["string","boolean"]}})),object(json!({"$ref":string()}))]});
    let pattern = object(json!({"pattern":string()}));
    let scalar = json!({"type":["string","boolean"]});
    let bound = object(json!({"command":string(),"value":string(),"exclusive":{"type":"boolean"}}));
    let values = json!({"anyOf":[scalar,array(scalar.clone()),array(map(scalar.clone()))]});
    defs["ShowProperty"] = record(
        json!({
            "type":{"enum":["array","string","boolean"]},"items":item,
            "maxItems":index(),"description":string(),"examples":array(values.clone()),"default":values,
            "x-lemma-path":path,"x-lemma-type":reference("ShowType"),
            "x-lemma-bounds":array(bound),
            "x-lemma-needed-by-rules":array(string()),"pattern":string(),"enum":array(string()),
            "allOf":array(object(json!({"items":pattern})))
        }),
        &[
            "items",
            "maxItems",
            "description",
            "examples",
            "default",
            "x-lemma-bounds",
            "pattern",
            "enum",
            "allOf",
        ],
    );
    let properties = map(reference("ShowProperty"));
    let single_row = record(
        json!({
            "title":string(),"description":string(),"type":{"const":"object"},"additionalProperties":{"const":true},
            "properties":properties,"required":array(string()),"propertyNames":object(json!({"enum":array(string())}))
        }),
        &["description", "propertyNames"],
    );
    let selected_row = object(json!({
        "type":{"const":"object"},
        "properties":{"type":"object","properties":{"spec":object(json!({"const":string()}))},
            "required":["spec"],"additionalProperties":reference("ShowProperty")},
        "required":{"const":["spec"]},"additionalProperties":{"const":false}
    }));
    defs["ShowRow"] = json!({"oneOf":[single_row, object(json!({"oneOf":array(selected_row)}))]});
    expressions(defs);
    let expr = reference("ShowExpression");
    let branch = object(json!({"condition":expr,"result":expr}));
    let default = object(json!({"result":expr}));
    defs["ShowRule"] = object(json!({
        "path":path,"type":reference("ShowType"),"depends_on_rules":array(string()),
        "branches":{"type":"array","minItems":1,"prefixItems":[default],"items":branch}
    }));
    defs["Show"] = record(
        json!({
            "$schema":{"const":DRAFT},"title":string(),"description":string(),"type":{"const":"object"},
            "additionalProperties":{"const":false},"required":array(string()),"properties":properties,
            "$defs":map(reference("ShowRow")),"x-lemma-rules":map(reference("ShowRule")),
            "x-lemma-row-field-needed-by-rules":map(map(array(string()))),
            "x-lemma-effective-from":nullable_string()
        }),
        &["description", "x-lemma-row-field-needed-by-rules"],
    );
}

fn expressions(defs: &mut Value) {
    let expr = reference("ShowExpression");
    let tagged = |tag: &str, mut fields: Value, optional: &[&str]| {
        fields["type"] = json!({"const":tag});
        record(fields, optional)
    };
    let decimal =
        json!({"type":"string","format":"lemma-decimal","pattern":"^-?[0-9]+([.][0-9]+)?$"});
    let mut literals = Vec::new();
    for (name, value) in [
        ("number", decimal.clone()),
        ("boolean", json!({"type":"boolean"})),
        ("text", string()),
        ("date", string()),
        ("time", string()),
        ("measure", map(decimal.clone())),
        ("ratio", map(decimal)),
    ] {
        let mut fields = json!({"result":string(),(name):value});
        if matches!(name, "measure" | "ratio") {
            fields["unit"] = string();
        }
        literals.push(fields);
    }
    defs["Scalar"] = json!({"oneOf":literals.iter().cloned().map(object).collect::<Vec<_>>()});
    literals.push(json!({"result":string(),"list":{"type":"array","maxItems":0}}));
    literals.push(json!({"result":string(),"range":object(json!({"from":reference("Scalar"),"to":reference("Scalar")}))}));
    defs["Literal"] = json!({"oneOf":literals.into_iter().map(|fields|tagged("literal",fields,&[])).collect::<Vec<_>>()});
    let target = json!({"oneOf":[object(json!({"type":{"enum":["number","boolean","measure","ratio","date","time"]}})),object(json!({"unit":object(json!({"unit_name":string()}))}))]});
    let step = object(
        json!({"op":{"enum":["add","subtract","multiply","divide","modulo","power"]},"operand":expr}),
    );
    let comparison = json!({"enum":["is","is_not","greater_than","less_than","greater_than_or_equal","less_than_or_equal"]});
    let commands = json!({"enum":["key","add","first","last","find","sum","avg","product","min","max","count","any","all","where","top"]});
    defs["ShowExpression"] = json!({"oneOf":[
        reference("Literal"),
        object(json!({"type":{"enum":["rule","data"]},"name":string()})),
        tagged("spec_member",json!({"base":string(),"member":string()}),&[]),
        tagged("row_field",json!({"field":string(),"qualifier":array(string())}),&["qualifier"]),
        tagged("row_field_value",json!({"field":string(),"value":expr}),&[]),
        tagged("row_value",json!({}),&[]),
        tagged("veto",json!({"message":string()}),&["message"]),
        tagged("list_command",json!({"list":expr,"args":array(expr.clone()),"command":commands}),&[]),
        tagged("list_command",json!({"list":expr,"args":array(expr.clone()),"command":{"const":"sort"},"direction":{"enum":["asc","desc"]}}),&[]),
        object(json!({"type":{"enum":["and","or"]},"operands":array(expr.clone())})),
        tagged("arithmetic",json!({"first":expr,"steps":array(step)}),&[]),
        tagged("comparison",json!({"left":expr,"op":comparison,"right":expr}),&[]),
        tagged("unit_conversion",json!({"operand":expr,"targets":array(target)}),&[]),
        tagged("range_literal",json!({"from":expr,"to":expr}),&[]),
        tagged("range_containment",json!({"value":expr,"range":expr}),&[]),
        tagged("member",json!({"member":string(),"base":expr}),&[]),
        tagged("step_rounding",json!({"mode":{"enum":["round","floor","ceil"]},"operand":expr,"step":expr}),&["step"]),
        object(json!({"type":{"enum":["date_relative","past_future_range"]},"kind":{"enum":["in_past","in_future"]},"operand":expr})),
        tagged("date_calendar",json!({"kind":{"enum":["current","past","future","not_in"]},"unit":{"enum":["week","month","year"]},"operand":expr}),&[]),
        tagged("range_bound",json!({"bound":{"enum":["lower","upper"]},"operand":expr}),&[]),
        object(json!({"type":{"enum":["not","is_veto"]},"operand":expr})),
        tagged("math",json!({"op":{"enum":["abs","sqrt","sin","cos","tan","asin","acos","atan","log","exp"]},"operand":expr}),&[])
    ]});
}

/// Emit the subset of Draft 2020-12 used above. References remain named,
/// including recursive references in values, diagnostics and expressions.
fn declaration(root: &Value) -> String {
    enum Fragment<'a> {
        Schema(&'a Value),
        Text(String),
    }
    use Fragment::{Schema, Text};
    let mut pending = vec![Schema(root)];
    let mut output = String::new();
    while let Some(fragment) = pending.pop() {
        let node = match fragment {
            Text(text) => {
                output.push_str(&text);
                continue;
            }
            Schema(schema) => schema,
        };
        if let Some(name) = node["$ref"].as_str() {
            output.push_str(
                name.strip_prefix("#/$defs/")
                    .expect("BUG: local definition"),
            );
        } else if let Some(value) = node.get("const") {
            output.push_str(&value.to_string());
        } else if let Some(values) = node["enum"].as_array() {
            output.push_str(
                &values
                    .iter()
                    .map(Value::to_string)
                    .collect::<Vec<_>>()
                    .join(" | "),
            );
        } else if let Some(parts) = node["allOf"].as_array() {
            for (i, part) in parts.iter().enumerate().rev() {
                pending.push(Text(")".into()));
                pending.push(Schema(part));
                pending.push(Text(if i == 0 { "(" } else { " & (" }.into()));
            }
        } else if let Some(variants) = node["oneOf"]
            .as_array()
            .or_else(|| node["anyOf"].as_array())
        {
            for (i, item) in variants.iter().enumerate().rev() {
                pending.push(Schema(item));
                if i > 0 {
                    pending.push(Text(
                        if std::ptr::eq(node, root) {
                            "\n  | "
                        } else {
                            " | "
                        }
                        .to_owned(),
                    ));
                }
            }
        } else if let Some(types) = node["type"].as_array() {
            for (i, ty) in types.iter().enumerate() {
                if i > 0 {
                    output.push_str(" | ");
                }
                output.push_str(primitive(ty));
            }
        } else if let Some(fields) = node["properties"].as_object() {
            let sep = if std::ptr::eq(node, root) { "\n" } else { " " };
            output.push('{');
            pending.push(Text(format!("{sep}}}")));
            // A string index signature must also accept the named properties.
            if node["additionalProperties"].is_object() {
                pending.push(Text(";".into()));
                for value in fields.values().rev() {
                    pending.push(Schema(value));
                    pending.push(Text(" | ".into()));
                }
                pending.push(Schema(&node["additionalProperties"]));
                pending.push(Text(format!("{sep}  [key: string]: ")));
            }
            let required = node["required"]
                .as_array()
                .expect("BUG: record requirements");
            for (key, value) in fields.iter().rev() {
                let optional = if required.iter().any(|k| k == key) {
                    ""
                } else {
                    "?"
                };
                pending.push(Text(";".into()));
                pending.push(Schema(value));
                pending.push(Text(format!("{sep}  {key:?}{optional}: ")));
            }
        } else if node["type"] == "object" {
            output.push_str("Record<string, ");
            pending.push(Text(">".into()));
            pending.push(Schema(&node["additionalProperties"]));
        } else if node["type"] == "array" {
            if node["maxItems"] == 0 {
                output.push_str("[]");
            } else if let Some(tuple) = node["prefixItems"].as_array() {
                output.push('[');
                pending.push(Text("]".into()));
                if let Some(rest) = node.get("items") {
                    pending.push(Text(">".into()));
                    pending.push(Schema(rest));
                    pending.push(Text(", ...Array<".into()));
                }
                for (i, item) in tuple.iter().enumerate().rev() {
                    pending.push(Schema(item));
                    if i > 0 {
                        pending.push(Text(", ".into()));
                    }
                }
            } else if node["minItems"] == 1 {
                output.push('[');
                pending.push(Text(">]".into()));
                pending.push(Schema(&node["items"]));
                pending.push(Text(", ...Array<".into()));
                pending.push(Schema(&node["items"]));
            } else {
                output.push_str("Array<");
                pending.push(Text(">".into()));
                pending.push(Schema(&node["items"]));
            }
        } else {
            output.push_str(primitive(&node["type"]));
        }
    }
    output
}

fn primitive(ty: &Value) -> &str {
    match ty.as_str().expect("BUG: primitive type") {
        "integer" => "number",
        name @ ("string" | "boolean" | "null") => name,
        name => unreachable!("BUG: unhandled wire type {name}"),
    }
}

fn render(root: &Path) -> Result<[(PathBuf, String); 2], String> {
    let schema = api_v1_schema();
    let mut text = serde_json::to_string_pretty(&schema).map_err(|e| e.to_string())?;
    text.push('\n');
    let mut types = String::from("// Generated by cargo run -p xtask -- schema.\n");
    for (name, node) in schema["$defs"].as_object().expect("BUG: definitions") {
        let body = declaration(node);
        if node.get("properties").is_some() {
            types.push_str(&format!("\nexport interface {name} {body}\n"));
        } else {
            types.push_str(&format!("\nexport type {name} = {body};\n"));
        }
    }
    let path = root.join(SCHEMA_REL_PATH);
    Ok([(path.with_extension("d.ts"), types), (path, text)])
}

/// Never rewrite fixtures while concurrent tests read them.
pub fn check(root: &Path) -> Result<(), String> {
    for (path, text) in render(root)? {
        let checked_in =
            std::fs::read_to_string(&path).map_err(|e| format!("read {}: {e}", path.display()))?;
        if checked_in != text {
            return Err(format!(
                "{} is stale; run `cargo run -p xtask -- schema`",
                path.display()
            ));
        }
    }
    Ok(())
}

pub fn run(root: &Path) -> Result<(), String> {
    for (path, text) in render(root)? {
        std::fs::create_dir_all(path.parent().expect("BUG: schema directory"))
            .map_err(|e| e.to_string())?;
        std::fs::write(&path, text).map_err(|e| format!("write {}: {e}", path.display()))?;
        eprintln!("xtask: wrote {}", path.display());
    }
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn schema_is_valid_json_and_self_consistent() {
        let schema = api_v1_schema();
        assert!(schema.get("$defs").is_some());
        assert!(schema.get("anyOf").is_some());
        assert_eq!(
            schema["$id"],
            "https://github.com/lemma/lemma/blob/main/engine/schemas/api.v1.json"
        );
    }
}
