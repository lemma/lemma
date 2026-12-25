#![cfg(feature = "compiler")]

//! Regression: temporal inheritance chains with large unless lookup tables (alpha2.lemma shape).

fn alpha2_analog_source(branch_count: usize, layer_count: usize) -> String {
    let mut src = String::from(
        "spec lookup 1974-01-01\n\
         data code: text\n",
    );
    for i in 0..branch_count {
        src.push_str(&format!("  -> option \"C{i:03}\"\n"));
    }
    src.push_str("rule name: veto \"invalid\"\n");
    for i in 0..branch_count {
        src.push_str(&format!(
            "  unless code is \"C{i:03}\" then \"Name {i:03}\"\n"
        ));
    }
    src.push('\n');

    let mut prev_alias = "from1974".to_string();
    let mut prev_spec = "lookup 1974-01-01".to_string();
    for layer in 1..layer_count {
        let year = 1974 + layer * 3;
        src.push_str(&format!(
            "spec lookup {year}-01-01\n\nuses {prev_alias}: {prev_spec}\n  -> with code: code\n\n"
        ));
        src.push_str(&format!(
            "data code: {prev_alias}.code\n  -> option \"L{layer:02}\"\n\n"
        ));
        src.push_str(&format!("rule name: {prev_alias}.name\n"));
        src.push_str(&format!(
            "  unless code is \"L{layer:02}\" then \"Layer {layer}\"\n\n"
        ));
        prev_alias = format!("from{year}");
        prev_spec = format!("lookup {year}-01-01");
    }
    src
}

#[test]
fn alpha2_analog_199_branches_compiles_and_evaluates() {
    let src = alpha2_analog_source(199, 18);
    let mut engine = lemma_engine::Engine::new();
    engine
        .load(("alpha2_analog.lemma", src.as_str()))
        .expect("load alpha2");
    let plan = engine.plan("lookup").expect("latest lookup");
    assert_eq!(plan.show("2025-01-01").unwrap().declaration.name, "lookup");
    for (code, expected) in [("C042", "Name 042"), ("L17", "Layer 17")] {
        let response = plan
            .evaluate(
                "2025-01-01",
                "2025-01-01",
                lemma_engine::data! {"code": code},
            )
            .expect("evaluate code");
        assert_eq!(response["name"].format(), Some(expected));
    }
}

#[test]
fn alpha2_analog_explanation_states_evaluated_conditions() {
    let src = alpha2_analog_source(199, 18);
    let mut engine = lemma_engine::Engine::new();
    engine
        .load(("alpha2_analog.lemma", src.as_str()))
        .expect("load alpha2");
    let plan = engine.plan("lookup").expect("latest lookup");
    let layer = plan
        .evaluate(
            "2025-01-01",
            "2025-01-01",
            lemma_engine::data! {"code": "L17"},
        )
        .expect("evaluate layer code");
    let graph = layer["name"].explain();
    assert_eq!(layer["name"].format(), Some("Layer 17"));
    let [condition, selected] = graph.root().expect("layer choice").reads.as_slice() else {
        panic!("one condition and one result expected");
    };
    assert_eq!(graph[*condition].expression(), "code is \"L17\"");
    assert_eq!(graph[*condition].format(), Some("true"));
    assert_eq!(graph[*selected].format(), Some("Layer 17"));

    let base = plan
        .evaluate(
            "2025-01-01",
            "2025-01-01",
            lemma_engine::data! {"code": "C042"},
        )
        .expect("evaluate base code");
    let graph = base["name"].explain();
    let root = graph.root().expect("outer choice");
    assert_eq!(root.format(), Some("Name 042"));
    let [condition, selected] = root.reads.as_slice() else {
        panic!("one outer condition and one result expected");
    };
    assert_eq!(graph[*condition].format(), Some("false"));
    let code = &graph[graph[*condition].reads[0]];
    assert_eq!(code.expression(), "code");
    assert_eq!(code.format(), Some("C042"));
    assert_eq!(graph[*selected].format(), Some("Name 042"));
    assert_eq!(graph.to_string().matches("code is not").count(), 0);
}
