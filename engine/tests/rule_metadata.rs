#![cfg(feature = "compiler")]

//! Structured rule inspection preserves authored expressions and planned bindings.
use lemma_engine::Engine;
use serde_json::{json, Value};

fn rules(source: &str, spec: &str) -> Value {
    let mut engine = Engine::new();
    engine.load(source).unwrap();
    let plan = engine.plan(spec).unwrap();
    plan.input_schema("2026").unwrap()["x-lemma-rules"].take()
}

#[test]
fn branches_keep_source_order_and_their_dependencies() {
    let rules = rules(
        r#"spec invoice
data quantity: number
data cancelled: boolean
rule subtotal: quantity * 3
rule total: subtotal + 2 - 1
  unless quantity is 0 then 0
  unless cancelled then veto "order cancelled""#,
        "invoice",
    );
    let total = &rules["total"];
    assert_eq!(total["path"], json!([]));
    assert_eq!(total["depends_on_rules"], json!(["subtotal"]));
    assert_eq!(total["type"]["kind"], "number");
    assert_eq!(
        total["branches"],
        json!([
            {"result":{"type":"arithmetic","first":{"type":"rule","name":"subtotal"},"steps":[
                {"op":"add","operand":{"type":"literal","result":"2","number":"2"}},
                {"op":"subtract","operand":{"type":"literal","result":"1","number":"1"}}
            ]}},
            {"condition":{"type":"comparison","op":"is","left":{"type":"data","name":"quantity"},"right":{"type":"literal","result":"0","number":"0"}},
             "result":{"type":"literal","result":"0","number":"0"}},
            {"condition":{"type":"data","name":"cancelled"},"result":{"type":"veto","message":"order cancelled"}}
        ])
    );
}

#[test]
fn list_commands_distinguish_implicit_values_from_qualified_fields() {
    let rules = rules(
        r#"spec order
data amount: number

spec ledger
uses order
data amounts: number list -> add 1, 2, 3
data orders: order list -> add amount: 3
rule high: amounts -> where >= 2
rule largest: orders -> sort orders.amount desc -> top 1
rule extended: orders -> add amount: 9"#,
        "ledger",
    );
    assert_eq!(
        rules["high"]["branches"][0]["result"],
        json!({
            "type":"list_command","command":"where","list":{"type":"data","name":"amounts"},
            "args":[{"type":"comparison","op":"greater_than_or_equal","left":{"type":"row_value"},
                "right":{"type":"literal","result":"2","number":"2"}}]
        })
    );
    assert_eq!(
        rules["largest"]["branches"][0]["result"],
        json!({
            "type":"list_command","command":"top","args":[{"type":"literal","result":"1","number":"1"}],
            "list":{"type":"list_command","command":"sort","direction":"desc","list":{"type":"data","name":"orders"},
                "args":[{"type":"row_field","field":"amount","qualifier":["orders"]}]}
        })
    );
    assert_eq!(
        rules["extended"]["branches"][0]["result"]["args"],
        json!([
            {"type":"row_field_value","field":"amount","value":{"type":"literal","result":"9","number":"9"}}
        ])
    );
}

#[test]
fn conversions_keep_targets_in_application_order() {
    let rules = rules(
        r#"spec delivery
uses lemma units
data weight: 1500 gram
rule kilos: (weight as kilogram as number) -> round 0.1"#,
        "delivery",
    );
    assert_eq!(
        rules["kilos"]["branches"][0]["result"],
        json!({
            "type":"step_rounding","mode":"round",
            "operand":{"type":"unit_conversion","operand":{"type":"data","name":"weight"},
                "targets":[{"unit":{"unit_name":"kilogram"}},{"type":"number"}]},
            "step":{"type":"literal","result":"0.1","number":"0.1"}
        })
    );
}

#[test]
fn imported_rules_and_data_keep_their_alias() {
    let rules = rules(
        r#"spec catalog_item
data price: number
rule pair: price * 2

spec order
uses item: catalog_item
rule total: item.pair + item.price"#,
        "order",
    );
    assert_eq!(
        rules["total"]["branches"][0]["result"],
        json!({
            "type":"arithmetic","first":{"type":"rule","name":"item.pair"},
            "steps":[{"op":"add","operand":{"type":"data","name":"item.price"}}]
        })
    );
    assert_eq!(rules["total"]["depends_on_rules"], json!([]));
}

#[test]
fn literal_units_and_calendar_conditions_remain_structured() {
    let rules = rules(
        r#"spec pricing
uses lemma units
data order_date: date
rule discount: 5%
    unless order_date in calendar year then 12.5%
rule minimum: 1.25 kilogram
rule first_day: 2026-01-01"#,
        "pricing",
    );
    let branches = &rules["discount"]["branches"];
    assert_eq!(
        branches[1]["condition"],
        json!({
            "type":"date_calendar","kind":"current","unit":"year",
            "operand":{"type":"data","name":"order_date"}
        })
    );
    assert_eq!(
        branches[1]["result"],
        json!({
            "type":"literal","result":"12.5%","ratio":{"percent":"12.5"},"unit":"percent"
        })
    );
    assert_eq!(
        rules["minimum"]["branches"][0]["result"],
        json!({
            "type":"literal","result":"1.25 kilogram","measure":{"kilogram":"1.25"},"unit":"kilogram"
        })
    );
    assert_eq!(
        rules["first_day"]["branches"][0]["result"],
        json!({
            "type":"literal","result":"2026-01-01","date":"2026-01-01"
        })
    );
}

#[test]
fn long_arithmetic_chain_is_one_ordered_fold() {
    let increments = 512;
    let expression = (1..=increments)
        .map(|i| format!(" + {i}"))
        .collect::<String>();
    let rules = rules(
        &format!("spec total\ndata initial: number\nrule tally: initial{expression}"),
        "total",
    );
    let result = &rules["tally"]["branches"][0]["result"];
    assert_eq!(result["type"], "arithmetic");
    assert_eq!(result["first"], json!({"type":"data","name":"initial"}));
    let steps = result["steps"].as_array().unwrap();
    assert_eq!(steps.len(), increments);
    for (i, step) in steps.iter().enumerate() {
        let n = (i + 1).to_string();
        assert_eq!(
            step,
            &json!({"op":"add","operand":{"type":"literal","result":n,"number":n}})
        );
    }
}

#[test]
fn violation_only_rule_has_no_boolean_value_type() {
    let rules = rules(
        r#"spec application
rule rejected: veto "application closed""#,
        "application",
    );
    assert_eq!(
        rules["rejected"],
        json!({
            "type":{"kind":"violation"},
            "path":[],
            "depends_on_rules":[],
            "branches":[{"result":{"type":"veto","message":"application closed"}}]
        })
    );
}

#[test]
fn imported_ratio_literal_uses_the_declared_family() {
    let rules = rules(
        r#"spec rates
data share: ratio -> unit basis_points: 10000

spec margin
uses rates
rule adjustment: 25 rates.share.basis_points"#,
        "margin",
    );
    let literal = &rules["adjustment"]["branches"][0]["result"];
    assert_eq!(
        literal,
        &json!({
            "type":"literal", "result":"25 rates.share.basis_points",
            "unit":"rates.share.basis_points", "ratio":{"rates.share.basis_points":"25"}
        })
    );
}

#[test]
fn versioned_rule_types_follow_the_effective_declaration() {
    let mut source = String::from("spec catalog\nuses lemma units\nrule weight: 2 kilogram\n");
    for (version, multiplier, reference) in [
        ("", 2, "quantity"),
        (" 2098", 3, "order_date"),
        (" 2099", 4, "available"),
    ] {
        source.push_str(&format!(
            r#"
spec price{version}
uses lemma units
uses item: catalog
data quantity: number
data order_date: date
data amounts: number list
rule amount: quantity * {multiplier}
rule shipment: item.weight * quantity
rule discount: 12.5%
rule available: quantity > 0
rule placed: order_date
rule positive: amounts -> where > 0
rule rejected: veto "order closed"
rule reference: {reference}
"#
        ));
    }
    let mut engine = Engine::new();
    engine.load(&source).unwrap();
    let plan = engine.plan("price").unwrap();
    let baseline = plan.input_schema("2097").unwrap();
    for (year, kind) in [("2099", "boolean"), ("2097", "number"), ("2098", "date")] {
        let schema = plan.input_schema(year).unwrap();
        let rules = &schema["x-lemma-rules"];
        assert_eq!(rules["reference"]["type"]["kind"], kind, "{year}");
        for (name, expected) in [
            ("amount", "number"),
            ("shipment", "measure"),
            ("discount", "ratio"),
            ("available", "boolean"),
            ("placed", "date"),
            ("positive", "list"),
            ("rejected", "violation"),
        ] {
            let ty = &rules[name]["type"];
            assert_eq!(ty["kind"], expected, "{year} {name}");
            assert_eq!(
                ty, &baseline["x-lemma-rules"][name]["type"],
                "{year} {name}"
            );
        }
        assert_eq!(rules["positive"]["type"]["element"]["kind"], "number");
    }
}
