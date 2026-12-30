#![cfg(feature = "compiler")]

//! The Show document is a Draft 2020-12 JSON Schema for the spec's run-data inputs.

#[path = "support/input_json.rs"]
mod input_json;
use lemma_engine::Engine;
use serde_json::{json, Value};
use std::path::PathBuf;

const SOURCE: &str = r#"
spec article
data price: number

spec line
data qty: number -> suggest 1
uses article: article
rule cost: qty * article.price

spec part
data own_cost: number
data components: part list
rule unit_cost:
  own_cost + (components -> sum components.unit_cost)
  unless components -> count is 0 then own_cost

spec item
data name: text
data price: number

spec catalog
uses item
data items: item list
  -> key name
  -> add name: "a", price: 1
rule total: items -> sum price

spec order
data money: measure -> unit eur: 1 -> unit cent: 0.01
data shipping: money
data express: boolean
data discounts: number list
  -> add 5, 10
uses line
data lines: line list
  -> add qty: 2, article.price: 5
uses part
data parts: part list
uses supplier: article
rule total: lines -> sum cost
rule fee: shipping
rule fast: express
rule discount_total: discounts -> sum
rule supplier_price: supplier.price
rule part_cost: parts -> sum unit_cost
"#;

fn engine() -> Engine {
    let mut engine = Engine::new();
    engine.load(("show_document.lemma", SOURCE)).expect("load");
    engine
}

fn document(engine: &Engine, spec: &str) -> Value {
    engine
        .plan(spec)
        .expect("plan")
        .input_schema("2026")
        .unwrap()
}

fn payload() -> Value {
    json!({
        "shipping": "4.50 eur",
        "express": true,
        "discounts": ["1", "2"],
        "lines": [{ "qty": "3", "article.price": "2" }],
        "parts": [{ "own_cost": "1", "components": [{ "own_cost": "2" }] }],
        "supplier.price": "7"
    })
}

fn schema_errors(schema: &Value, instance: &Value) -> Vec<String> {
    let validator = jsonschema::validator_for(schema).expect("Show document compiles");
    validator
        .iter_errors(instance)
        .map(|error| format!("{}: {error}", error.instance_path()))
        .collect()
}

fn api_show_def() -> Value {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("schemas/api.v1.json");
    let schema: Value =
        serde_json::from_str(&std::fs::read_to_string(path).expect("read api.v1.json"))
            .expect("api.v1.json JSON");
    json!({
        "$schema": schema["$schema"],
        "$defs": schema["$defs"],
        "$ref": "#/$defs/Show",
    })
}

#[test]
fn real_payload_validates_and_run_accepts_it() {
    let engine = engine();
    let document = document(&engine, "order");
    let payload = payload();
    let errors = schema_errors(&document, &payload);
    assert!(errors.is_empty(), "{}", errors.join("\n"));

    let data = input_json::input_data(&document, payload).expect("evaluation data");
    let plan = engine.plan("order").unwrap();
    let response = plan
        .evaluate("2026", "2026", data)
        .expect("evaluate accepts the payload");
    for rule in &plan.show("2026").unwrap().declaration.rules {
        let name = rule.name.as_str();
        assert_eq!(response[name].violations().len(), 0, "{name}");
    }
    assert_eq!(response["total"], 6);
    assert_eq!(response["fee"].format(), Some("4.5 eur"));
    assert_eq!(response["fast"].format(), Some("true"));
    assert_eq!(response["discount_total"], 3);
    assert_eq!(response["supplier_price"], 7);
    assert_eq!(response["part_cost"], 3);
}

#[test]
fn invalid_payloads_are_rejected_by_the_document() {
    let engine = engine();
    let document = document(&engine, "order");
    for (label, payload) in [
        ("unknown key", json!({ "shiping": "4 eur" })),
        ("unit glued", json!({ "shipping": "4eur" })),
        ("unknown unit", json!({ "shipping": "4 usd" })),
        ("grouped number", json!({ "discounts": ["1,000"] })),
        (
            "unknown row field",
            json!({ "lines": [{ "qty": "1", "price": "2" }] }),
        ),
        ("json number", json!({ "supplier.price": 7 })),
    ] {
        assert!(
            !schema_errors(&document, &payload).is_empty(),
            "{label} must be rejected: {payload}"
        );
    }
}

#[test]
fn uses_alias_is_not_a_property_but_its_fields_are() {
    let engine = engine();
    let document = document(&engine, "order");
    let properties = document["properties"].as_object().expect("properties");
    assert!(!properties.contains_key("supplier"));
    assert!(!properties.contains_key("lines.qty"));
    assert_eq!(properties["supplier.price"]["type"], "string");
    assert_eq!(
        properties["supplier.price"]["x-lemma-path"],
        json!([{ "uses": "supplier", "spec": "article" }])
    );
    assert!(document["required"]
        .as_array()
        .expect("required")
        .contains(&json!("supplier.price")));
}

#[test]
fn value_list_is_array_of_element_literals() {
    let engine = engine();
    let discounts = &document(&engine, "order")["properties"]["discounts"];
    assert_eq!(discounts["type"], "array");
    assert_eq!(discounts["items"], json!({ "type": "string" }));
    assert_eq!(discounts["default"], json!(["5", "10"]));
}

#[test]
fn instance_list_rows_are_defs_objects_and_lists_are_never_required() {
    let engine = engine();
    let document = document(&engine, "order");
    let lines = &document["properties"]["lines"];
    assert_eq!(lines["type"], "array");
    assert_eq!(lines["items"], json!({ "$ref": "#/$defs/LemmaRow_line" }));
    assert_eq!(
        lines["default"],
        json!([{ "qty": "2", "article.price": "5" }])
    );
    let required = document["required"].as_array().expect("required");
    assert!(!required.contains(&json!("lines")));
    assert!(!required.contains(&json!("discounts")));

    let row = &document["$defs"]["LemmaRow_line"];
    assert_eq!(row["title"], "line row");
    assert_eq!(row["type"], "object");
    assert_eq!(row["additionalProperties"], true);
    assert_eq!(row["properties"]["qty"]["examples"], json!(["1"]));
    assert_eq!(row["properties"]["article.price"]["type"], "string");
    assert_eq!(row["required"], json!(["article.price", "qty"]));
    let defs: Vec<&String> = document["$defs"]
        .as_object()
        .expect("$defs")
        .keys()
        .collect();
    assert_eq!(defs, ["LemmaRow_line", "LemmaRow_part"]);
}

#[test]
fn instance_list_without_source_rows_has_no_default_and_is_not_required() {
    let engine = engine();
    let document = document(&engine, "order");
    let parts = &document["properties"]["parts"];
    assert!(parts.get("default").is_none(), "{parts}");
    assert!(parts.get("x-lemma-value").is_none(), "{parts}");
    assert!(!document["required"]
        .as_array()
        .expect("required")
        .contains(&json!("parts")));
}

#[test]
fn self_list_row_schema_refers_to_itself() {
    let engine = engine();
    let document = document(&engine, "part");
    assert_eq!(
        document["properties"]["components"]["items"],
        json!({ "$ref": "#/$defs/LemmaRow_part" })
    );
    assert_eq!(
        document["$defs"]["LemmaRow_part"]["properties"]["components"]["items"],
        json!({ "$ref": "#/$defs/LemmaRow_part" })
    );
}

#[test]
fn keyed_instance_list_keeps_key_in_x_lemma_type() {
    let engine = engine();
    let document = document(&engine, "catalog");
    let items = &document["properties"]["items"];
    assert_eq!(items["x-lemma-type"]["key"], json!({ "fields": ["name"] }));
    assert_eq!(items["default"], json!([{ "name": "a", "price": "1" }]));
    let row = &document["$defs"]["LemmaRow_item"];
    assert_eq!(row["properties"]["name"]["type"], "string");
    assert_eq!(row["properties"]["price"]["type"], "string");
}

#[test]
fn max_items_is_max_list_rows() {
    let plan = engine().plan("order").unwrap();
    let document = plan.input_schema_with_max_items("2026", 7).unwrap();
    let mut input = payload();
    input["discounts"] = json!(["1", "2", "3", "4", "5", "6", "7"]);
    assert_eq!(schema_errors(&document, &input), Vec::<String>::new());
    input["discounts"].as_array_mut().unwrap().push(json!("8"));
    assert_eq!(schema_errors(&document, &input).len(), 1);
    let unrestricted = plan.input_schema("2026").unwrap();
    assert_eq!(schema_errors(&unrestricted, &input), Vec::<String>::new());
    let data = input_json::input_data(&unrestricted, input).unwrap();
    assert_eq!(
        plan.evaluate("2026", "2026", data).unwrap()["discount_total"],
        36
    );
    assert_eq!(document["properties"]["discounts"]["maxItems"], 7);
    assert_eq!(document["properties"]["lines"]["maxItems"], 7);
    assert_eq!(
        document["$defs"]["LemmaRow_part"]["properties"]["components"]["maxItems"],
        7
    );
}

#[test]
fn output_is_byte_identical_across_engines() {
    let first = serde_json::to_string(&document(&engine(), "order")).expect("serialize");
    for _ in 0..3 {
        let again = serde_json::to_string(&document(&engine(), "order")).expect("serialize");
        assert_eq!(first, again);
    }
}

#[test]
fn documents_validate_against_api_show_def_and_metaschema() {
    let engine = engine();
    let show_def = api_show_def();
    for spec in ["order", "part", "catalog", "line"] {
        let document = document(&engine, spec);
        let errors = schema_errors(&show_def, &document);
        assert!(errors.is_empty(), "{spec}:\n{}", errors.join("\n"));
        jsonschema::draft202012::meta::validate(&document)
            .unwrap_or_else(|e| panic!("{spec} must be a 2020-12 schema: {e}"));
    }
}

#[test]
fn measure_decomposition_is_keyed_by_declaring_spec() {
    let engine = engine();
    let document = document(&engine, "order");
    let shipping = &document["properties"]["shipping"];
    assert_eq!(
        shipping["x-lemma-type"]["decomposition"],
        json!({ "order.money": 1 })
    );
    assert_eq!(
        shipping["x-lemma-type"]["units"][0]["decomposition"],
        json!({ "order.money": 1 })
    );
}

#[test]
fn compound_measure_and_instance_list_serialize() {
    let mut engine = Engine::new();
    engine
        .load((
            "compound.lemma",
            r#"
spec line
uses lemma units
data money: measure -> unit eur: 1
data weight: units.mass
data price: measure -> unit eur_per_kg: eur/kilogram
rule cost: price * weight

spec order
uses lemma units
uses line
data items: line list
  -> add weight: 2 kilogram, price: 3 eur_per_kg
rule total: items -> sum cost
"#,
        ))
        .expect("load");
    let document = document(&engine, "order");
    let items = &document["properties"]["items"];
    assert_eq!(items["type"], "array");
    let row_price = &document["$defs"]["LemmaRow_line"]["properties"]["price"]["x-lemma-type"];
    assert_eq!(
        row_price["decomposition"],
        json!({ "line.money": 1, "lemma units.mass": -1 })
    );
}

#[test]
fn same_named_families_from_two_specs_keep_separate_decomposition_keys() {
    let mut engine = Engine::new();
    engine
        .load((
            "two_money.lemma",
            r#"
spec a
data money: measure -> unit eur: 1

spec b
data money: measure -> unit usd: 1

spec t
uses a
uses b
data fx: measure -> unit eur_per_usd: eur/usd
data rate: fx
rule r: rate
"#,
        ))
        .expect("load");
    let document = document(&engine, "t");
    let rate = &document["properties"]["rate"]["x-lemma-type"];
    assert_eq!(
        rate["decomposition"],
        json!({ "a.money": 1, "b.money": -1 })
    );
    assert_eq!(
        rate["units"][0]["decomposition"],
        json!({ "a.money": 1, "b.money": -1 })
    );
}

#[test]
fn local_and_imported_money_keep_separate_decomposition_keys() {
    let mut engine = Engine::new();
    engine
        .load((
            "local_imported_money.lemma",
            r#"
spec pricing
data money: measure -> unit usd: 1

spec shop
uses pricing
data money: measure -> unit eur: 1
data rate: measure -> unit usd_per_eur: pricing.money.usd / eur
rule r: rate
"#,
        ))
        .expect("load");
    let document = document(&engine, "shop");
    assert_eq!(
        document["properties"]["rate"]["x-lemma-type"]["decomposition"],
        json!({ "pricing.money": 1, "shop.money": -1 })
    );
}

#[test]
fn dependency_row_spec_is_titled_and_keyed_with_book_then_spec() {
    let mut engine = Engine::new();
    engine
        .load_in(
            "@acme/catalog",
            (
                "catalog.lemma",
                r#"
spec item
data money: measure -> unit eur: 1
data price: money
"#,
            ),
        )
        .expect("dependency loads");
    engine
        .load((
            "basket.lemma",
            r#"
spec basket
uses @acme/catalog item
data items: item list
rule total: items -> sum price
"#,
        ))
        .expect("workspace loads");
    let document = document(&engine, "basket");
    let row_ref = document["properties"]["items"]["items"]["$ref"]
        .as_str()
        .expect("items row $ref");
    let row_name = row_ref
        .strip_prefix("#/$defs/")
        .expect("row $ref points into $defs");
    let row = &document["$defs"][row_name];
    assert_eq!(row["title"], "@acme/catalog item row");
    assert_eq!(
        row["properties"]["price"]["x-lemma-type"]["decomposition"],
        json!({ "@acme/catalog item.money": 1 })
    );
}

#[test]
fn api_show_def_rejects_malformed_documents() {
    let engine = engine();
    let show_def = api_show_def();
    let document = document(&engine, "order");

    let mut extra_property_keyword = document.clone();
    extra_property_keyword["properties"]["shipping"]["x-lemma-unknown"] = json!(true);
    let mut missing_rules = document.clone();
    missing_rules
        .as_object_mut()
        .expect("document")
        .remove("x-lemma-rules");
    let mut help_in_type = document.clone();
    help_in_type["properties"]["shipping"]["x-lemma-type"]["help"] = json!("dup");
    let mut not_a_schema = document;
    not_a_schema["properties"]["shipping"]["type"] = json!("money");

    for (label, malformed) in [
        ("extra property keyword", extra_property_keyword),
        ("missing x-lemma-rules", missing_rules),
        ("help in x-lemma-type", help_in_type),
        ("invalid type keyword", not_a_schema),
    ] {
        assert!(
            !schema_errors(&show_def, &malformed).is_empty(),
            "{label} must be rejected"
        );
    }
}

#[test]
fn separate_imports_only_expose_their_unbound_fields() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec tax
data income: number
rule net: income * 80%

spec annual_return
uses local_tax: tax
uses federal_tax: tax -> with income: local_tax.net
rule result: federal_tax.net
"#,
        )
        .unwrap();
    let plan = engine.plan("annual_return").unwrap();
    let schema = plan.input_schema("2026").unwrap();
    assert_eq!(schema["required"], json!(["local_tax.income"]));
    assert_eq!(
        schema["properties"]
            .as_object()
            .unwrap()
            .keys()
            .collect::<Vec<_>>(),
        ["local_tax.income"]
    );
    let valid = json!({"local_tax.income":"100"});
    assert_eq!(schema_errors(&schema, &valid), Vec::<String>::new());
    let answer = plan
        .evaluate(
            "2026",
            "2026",
            input_json::input_data(&schema, valid).unwrap(),
        )
        .unwrap();
    assert_eq!(answer["result"], 64);
    let invalid = json!({"local_tax.income":"100","federal_tax.income":"200"});
    assert_eq!(schema_errors(&schema, &invalid).len(), 1);
}

#[test]
fn malformed_inputs_are_rejected_even_when_all_other_fields_are_present() {
    let doc = document(&engine(), "order");
    for (field, invalid) in [
        ("shipping", json!("4eur")),
        ("shipping", json!("4 usd")),
        ("discounts", json!(["1,000"])),
        ("supplier.price", json!(7)),
        (
            "lines",
            json!([{"article.price":"5","qty":"2","price":"1"}]),
        ),
    ] {
        let mut input = payload();
        input[field] = invalid;
        assert_eq!(schema_errors(&doc, &input).len(), 1, "{field}: {input}");
    }
}

#[test]
fn calendar_trait_has_one_family_in_inputs_and_rule_results() {
    for source in [
        "spec membership\nuses lemma units\ndata length: units.calendar\nrule term: length",
        "spec membership\ndata length: measure\n  -> unit month: 1\n  -> trait calendar\nrule term: length",
    ] {
        let mut engine = Engine::new();
        engine.load(source).unwrap();
        let schema = document(&engine, "membership");
        let family = json!({"lemma units.calendar": 1});
        assert_eq!(schema["properties"]["length"]["x-lemma-type"]["decomposition"], family);
        assert_eq!(schema["x-lemma-rules"]["term"]["type"]["decomposition"], family);
    }
}

#[test]
fn input_kinds_follow_writable_members_through_rows_and_applications() {
    use lemma_engine::{parsing::PrimitiveKind::*, InputKind::*};
    let plan = engine().plan("order").unwrap();
    assert_eq!(plan.input_kind("2026", "discounts").unwrap(), List(Number));
    assert_eq!(plan.input_kind("2026", "lines").unwrap(), Rows);
    assert_eq!(
        plan.input_kind("2026", "lines.1.article.price").unwrap(),
        Scalar(Number)
    );
    assert_eq!(
        plan.input_kind_in_rows("2026", "lines.1.article.price", &[1])
            .unwrap(),
        Scalar(Number)
    );
    assert_eq!(
        plan.input_kind("2026", "parts.1.components.2.own_cost")
            .unwrap(),
        Scalar(Number)
    );
    assert_eq!(
        plan.input_kind("2026", "shipping").unwrap(),
        Scalar(Measure)
    );
    assert!(plan.input_kind("2026", "lines.0.qty").is_err());
    assert!(plan.input_kind("2026", "total").is_err());
    assert!(plan.input_kind("2026", "unknown").is_err());
}

#[test]
fn written_lists_and_supplied_lists_can_be_nested_in_either_order() {
    use lemma_engine::{data, parsing::PrimitiveKind::Number, InputKind::Scalar};
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec stock_item
data name: text
data price: number

spec aisle
uses stock_item
data name: text
data products: stock_item list
  -> add name: "tea", price: 2
  -> add name: "milk"
data extras: stock_item list
rule total: (products -> sum price) + (extras -> sum price)

spec warehouse
uses aisle
data aisles: aisle list
  -> add name: "south"
data overflow: aisle list
rule total: (aisles -> sum total) + (overflow -> sum total)
"#,
        )
        .unwrap();
    let plan = engine.plan("warehouse").unwrap();
    let price = "aisles.1.products.3.price";
    assert_eq!(
        plan.input_kind_in_rows("2026", price, &[1, 3]).unwrap(),
        Scalar(Number)
    );
    // Replacing only the outer array leaves the two written products in place.
    assert!(plan.input_kind_in_rows("2026", price, &[1]).is_err());
    for invalid in [&[3, 1][..], &[1, 1], &[2], &[5]] {
        assert!(plan.input_kind_in_rows("2026", price, invalid).is_err());
    }
    for path in ["aisles.1.extras.2.price", "overflow.2.products.2.price"] {
        assert_eq!(
            plan.input_kind("2026", path).unwrap(),
            Scalar(Number),
            "{path}"
        );
    }
    assert_eq!(
        plan.input_kind("2026", "aisles.1.name").unwrap(),
        Scalar(lemma_engine::parsing::PrimitiveKind::Text)
    );
    assert_eq!(
        plan.input_kind("2026", "overflow.1.products.1.price")
            .unwrap(),
        Scalar(Number)
    );
    for path in ["aisles.2.name", "overflow.1.products.3.price"] {
        assert!(plan.input_kind("2026", path).is_err(), "{path}");
    }
    let supplied = plan
        .evaluate(
            "2026",
            "2026",
            data! {
                "aisles.1.products.2.price":3,
                "aisles.1.extras":[{"price":4},{"price":5}],
                "overflow":[{"products.2.price":6}]
            },
        )
        .unwrap();
    assert_eq!(supplied["total"], 22);
    assert!(plan
        .evaluate("2026", "2026", data! {"aisles.1.products.3.price":7})
        .is_err());
    let patched = plan
        .evaluate(
            "2026",
            "2026",
            data! {
                "aisles.1.name":"north","aisles.1.products.2.price":3,
                "overflow":[{"products.1.price":10,"products.2.price":6}]
            },
        )
        .unwrap();
    assert_eq!(patched["total"], 21);
    let replaced = plan
        .evaluate(
            "2026",
            "2026",
            data! {
                "aisles":[{"products":[{"price":7},{"price":8},{"price":9}]}]
            },
        )
        .unwrap();
    assert_eq!(replaced["total"], 24);
}

#[test]
fn recursive_rows_keep_their_parent_binding_in_the_input_schema() {
    use lemma_engine::{parsing::PrimitiveKind::Number, InputKind::Scalar};
    let mut engine = Engine::new();
    engine
        .load(
            "spec folder
uses folder -> with depth: next_depth
data depth: number
data size: number
data folders: folder list
rule next_depth: depth + 1
rule total: size + (folders -> sum folders.total)",
        )
        .unwrap();
    let plan = engine.plan("folder").unwrap();
    assert_eq!(plan.input_kind("2026", "depth").unwrap(), Scalar(Number));
    assert_eq!(
        plan.input_kind("2026", "folders.1.size").unwrap(),
        Scalar(Number)
    );
    assert!(plan.input_kind("2026", "folders.1.depth").is_err());
    let schema = plan.input_schema("2026").unwrap();
    assert!(schema["properties"].get("depth").is_some());
    let row = &schema["$defs"]["LemmaRow_folder"];
    assert!(row["properties"].get("size").is_some(), "{schema}");
    assert!(row["properties"].get("depth").is_none(), "{schema}");
    let mut supplied = json!({"depth":"1","size":"2","folders":[{"size":"3"}]});
    assert_eq!(schema_errors(&schema, &supplied), Vec::<String>::new());
    supplied["folders"][0]["depth"] = json!("2");
    assert!(!schema_errors(&schema, &supplied).is_empty());
}

#[test]
fn numbered_rows_inside_an_open_list_keep_only_their_unbound_fields() {
    use lemma_engine::{data, parsing::PrimitiveKind::Number, InputKind::Scalar};
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fee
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

spec shipment
data destination: text -> default "Leiden"
uses c: cart -> with items.2.price: 7, items.2.fee.extra: 1
rule total: c.total

spec deliveries
uses shipment
data reserved: shipment list
  -> add destination: "Utrecht"
data shipments: shipment list
rule total: shipments -> sum total
rule reserved_total: reserved -> sum reserved.total
"#,
        )
        .unwrap();
    let plan = engine.plan("deliveries").unwrap();
    assert_eq!(
        plan.input_kind("2026", "shipments.1.c.items.1.price")
            .unwrap(),
        Scalar(Number)
    );
    assert_eq!(
        plan.input_kind("2026", "shipments.1.c.items.1.fee.extra")
            .unwrap(),
        Scalar(Number)
    );
    for path in [
        "reserved.1.destination",
        "shipments.1.c.items.1.name",
        "shipments.1.c.items.2.name",
    ] {
        assert_eq!(
            plan.input_kind("2026", path).unwrap(),
            Scalar(lemma_engine::parsing::PrimitiveKind::Text)
        );
    }
    for path in [
        "shipments.1.c.items.2.fee.extra",
        "reserved.2.c.items.1.price",
        "shipments.1.c.items.2.price",
        "shipments.1.c.items.3.price",
        "shipments.1.c.items",
    ] {
        assert!(plan.input_kind("2026", path).is_err(), "{path}");
    }
    let supplied = plan
        .evaluate("2026", "2026", data! {"shipments":[{"c.items.1.price":5}]})
        .unwrap();
    assert_eq!(supplied["total"], 13);
    let replaced = plan
        .evaluate(
            "2026",
            "2026",
            data! {
                "reserved": [{"destination":"Delft","c.items.1.price": 6}]
            },
        )
        .unwrap();
    assert_eq!(replaced["reserved_total"], 14);
    assert!(plan
        .evaluate("2026", "2026", data! {"shipments":[{"c.items.2.price":5}]})
        .is_err());
    assert!(plan
        .evaluate(
            "2026",
            "2026",
            data! {"shipments":[{"c.items.2.fee.extra":5}]}
        )
        .is_err());
    let schema = plan.input_schema("2026").unwrap();
    let row = &schema["$defs"]["LemmaRow_shipment"];
    assert_eq!(
        schema["properties"]["reserved"]["items"],
        schema["properties"]["shipments"]["items"]
    );
    assert!(row["properties"].get("destination").is_some());
    assert_eq!(
        row["properties"]["c.items.1.price"]["type"], "string",
        "{schema}"
    );
    assert_eq!(row["properties"]["c.items.1.fee.extra"]["type"], "string");
    assert_eq!(
        row["properties"]
            .as_object()
            .unwrap()
            .keys()
            .map(String::as_str)
            .collect::<std::collections::BTreeSet<_>>(),
        std::collections::BTreeSet::from([
            "c.items.1.fee.extra",
            "c.items.1.name",
            "c.items.1.price",
            "c.items.2.name",
            "c.line.fee.extra",
            "c.line.name",
            "c.line.price",
            "destination"
        ])
    );
    assert!(plan
        .evaluate(
            "2026",
            "2026",
            data! {"shipments":[{"c.items":[{"price":9}]}]}
        )
        .is_err());
    let mut supplied = json!({"shipments":[{"c.items.1.price":"5"}]});
    assert_eq!(schema_errors(&schema, &supplied), Vec::<String>::new());
    supplied["shipments"][0]["c.items.2.price"] = json!("6");
    assert!(!schema_errors(&schema, &supplied).is_empty());
}

#[test]
fn fully_bound_rows_accept_only_empty_objects() {
    use lemma_engine::data;
    let mut engine = Engine::new();
    engine
        .load(
            "spec ticket
data price: number
spec booking
uses prepaid: ticket -> with price: 7
data tickets: prepaid list
rule total: tickets -> sum price",
        )
        .unwrap();
    let plan = engine.plan("booking").unwrap();
    assert!(plan.input_kind("2026", "tickets.1.price").is_err());
    let schema = plan.input_schema("2026").unwrap();
    assert_eq!(
        schema_errors(&api_show_def(), &schema),
        Vec::<String>::new()
    );
    jsonschema::draft202012::meta::validate(&schema).unwrap();
    assert_eq!(
        plan.evaluate("2026", "2026", data! {"tickets":[{}]})
            .unwrap()["total"],
        7
    );
    assert!(plan
        .evaluate("2026", "2026", data! {"tickets":[{"price":8}]})
        .is_err());
    assert_eq!(
        schema_errors(&schema, &json!({"tickets":[{}]})),
        Vec::<String>::new()
    );
    assert!(
        !schema_errors(&schema, &json!({"tickets":[{"price":"8"}]})).is_empty(),
        "{schema}"
    );
}

#[test]
fn every_input_tells_its_help_and_limits() {
    let mut engine = Engine::new();
    engine
        .load((
            "help.lemma",
            r#"
spec person
"""
Someone who works here
"""
data age: number -> minimum 18 -> help "Age in years"
rule adult: age >= 21

spec team
uses person
uses lead: person
data staff: person list
data money: measure -> unit eur: 1
data budget: money -> above 5 eur -> maximum 10 eur
rule ok: lead.adult and (staff -> all adult) and budget > 6 eur
"#,
        ))
        .expect("load");
    let show = document(&engine, "team");
    let row = &show["$defs"]["LemmaRow_person"];
    assert_eq!(row["description"], "Someone who works here", "{show}");
    assert_eq!(show.get("description"), None);
    let minimum = json!([{"command": "minimum", "value": "18", "exclusive": false}]);
    for age in [&show["properties"]["lead.age"], &row["properties"]["age"]] {
        assert_eq!(age["description"], "Age in years", "{show}");
        assert_eq!(age["x-lemma-bounds"], minimum, "{show}");
    }
    assert_eq!(
        show["properties"]["budget"]["x-lemma-bounds"],
        json!([
            {"command": "above", "value": "5 eur", "exclusive": true},
            {"command": "maximum", "value": "10 eur", "exclusive": false}
        ])
    );
    assert_eq!(
        document(&engine, "person")["description"],
        "Someone who works here"
    );
}

#[test]
fn spec_list_schema_checks_the_selected_import_and_its_fields() {
    let mut engine = Engine::new();
    engine
        .load(
            "spec van
data days: number
spec bicycle
data electric: boolean
spec fleet
uses van
uses courier: bicycle
data vehicles: spec list -> options van, courier",
        )
        .unwrap();
    let schema = document(&engine, "fleet");
    assert_eq!(
        schema_errors(&api_show_def(), &schema),
        Vec::<String>::new()
    );
    jsonschema::draft202012::meta::validate(&schema).unwrap();
    let rows = json!({"vehicles":[{"spec":"van","days":"2"},{"spec":"courier","electric":true}]});
    assert_eq!(schema_errors(&schema, &rows), Vec::<String>::new());
    for row in [
        json!({"days":"2"}),
        json!({"spec":"bicycle"}),
        json!({"spec":"van","electric":true}),
    ] {
        assert!(!schema_errors(&schema, &json!({"vehicles":[row]})).is_empty());
    }
}
