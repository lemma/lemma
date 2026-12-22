#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn show_rule_default_only_has_one_branch_without_condition() {
    let plan = document::load_ok(
        r#"
        spec g
        rule r: 1
        "#,
    )
    .plan("g")
    .unwrap();
    let rules = &plan.show("2026").unwrap().declaration.rules;
    assert_eq!(
        rules.iter().map(|r| r.name.as_str()).collect::<Vec<_>>(),
        ["r"]
    );
    assert_eq!(plan.depends_on("2026", "r"), Some(vec![]));
    assert!(rules[0].unless_clauses.is_empty());
    assert!(matches!(
        rules[0].expression.root_kind(),
        lemma_engine::parsing::ExpressionKind::Literal(_)
    ));
    assert_eq!(rules[0].expression.to_string(), "1");
}

#[test]
fn show_rule_unless_order_and_rule_leaf_in_depends_on_rules() {
    let plan = document::load_ok(
        r#"
        spec g
        data is_vip: boolean
        data quantity: number
        rule vip_rate: 20%
        rule bulk_rate: 10%
        rule discount: 0%
          unless is_vip then vip_rate
          unless quantity >= 50 then bulk_rate
        "#,
    )
    .plan("g")
    .unwrap();
    let rules = &plan.show("2026").unwrap().declaration.rules;
    assert_eq!(
        rules.iter().map(|r| r.name.as_str()).collect::<Vec<_>>(),
        ["vip_rate", "bulk_rate", "discount"]
    );
    assert_eq!(
        plan.depends_on("2026", "discount"),
        Some(vec!["bulk_rate", "vip_rate"])
    );
    let discount = &rules[2];
    assert_eq!(discount.expression.to_string(), "0%");
    assert_eq!(
        discount
            .unless_clauses
            .iter()
            .map(|branch| (branch.condition.to_string(), branch.result.to_string()))
            .collect::<Vec<_>>(),
        [
            ("is_vip".to_string(), "vip_rate".to_string()),
            ("quantity >= 50".to_string(), "bulk_rate".to_string())
        ]
    );
}

#[test]
fn show_local_rule_target_via_with_binding_in_depends_on_rules() {
    let plan = document::load_ok(
        r#"
        spec inner
        data slot: number

        spec outer
        uses i: inner
          -> with slot: computed
        rule computed: 1
        rule r: i.slot
        "#,
    )
    .plan("outer")
    .unwrap();
    let rules = &plan.show("2026").unwrap().declaration.rules;
    assert_eq!(
        rules.iter().map(|r| r.name.as_str()).collect::<Vec<_>>(),
        ["computed", "r"]
    );
    assert_eq!(plan.depends_on("2026", "r"), Some(vec!["computed"]));
    assert_eq!(rules[1].expression.to_string(), "i.slot");
    for name in ["computed", "r"] {
        assert_eq!(
            plan.primitive("2026", name),
            Some(lemma_engine::parsing::PrimitiveKind::Number)
        );
    }
}

#[test]
fn identity_elim_plus_zero_then_bare_rule_passthrough_plans() {
    let plan = document::load_ok(
        r#"
        spec s
        data money: number
        rule helper: money + 0
        rule out: helper
        "#,
    )
    .plan("s")
    .unwrap();
    let rules = &plan.show("2026").unwrap().declaration.rules;
    assert_eq!(
        rules.iter().map(|r| r.name.as_str()).collect::<Vec<_>>(),
        ["helper", "out"]
    );
    assert_eq!(plan.depends_on("2026", "out"), Some(vec!["helper"]));
    for name in ["helper", "out"] {
        assert_eq!(
            plan.primitive("2026", name),
            Some(lemma_engine::parsing::PrimitiveKind::Number)
        );
    }
}

#[test]
fn show_catalog_omits_imported_rules_keeps_branch_leaf() {
    let plan = document::load_ok(
        r#"
        spec inner
        rule helper: 1
        rule other: 2

        spec outer
        uses i: inner
        rule r: i.helper
        "#,
    )
    .plan("outer")
    .unwrap();
    let rules = &plan.show("2026").unwrap().declaration.rules;
    assert_eq!(
        rules.iter().map(|r| r.name.as_str()).collect::<Vec<_>>(),
        ["r"]
    );
    assert_eq!(plan.depends_on("2026", "r"), Some(vec![]));
    assert_eq!(rules[0].expression.to_string(), "i.helper");
}

#[test]
fn show_two_level_import_not_in_parent_catalog() {
    let plan = document::load_ok(
        r#"
        spec leaf
        rule target: 1
        rule other: 2

        spec mid
        uses b: leaf
        rule pass: b.target

        spec outer
        uses a: mid
        rule r: a.pass
        "#,
    )
    .plan("outer")
    .unwrap();
    let rules = &plan.show("2026").unwrap().declaration.rules;
    assert_eq!(
        rules.iter().map(|r| r.name.as_str()).collect::<Vec<_>>(),
        ["r"]
    );
    assert_eq!(plan.depends_on("2026", "r"), Some(vec![]));
    assert_eq!(rules[0].expression.to_string(), "a.pass");
}

#[test]
fn show_two_aliases_not_catalog_keys() {
    let plan = document::load_ok(
        r#"
        spec shared
        rule x: 1

        spec outer
        uses a: shared
        uses b: shared
        rule left: a.x
        rule right: b.x
        "#,
    )
    .plan("outer")
    .unwrap();
    let rules = &plan.show("2026").unwrap().declaration.rules;
    assert_eq!(
        rules.iter().map(|r| r.name.as_str()).collect::<Vec<_>>(),
        ["left", "right"]
    );
    assert_eq!(plan.depends_on("2026", "right"), Some(vec![]));
    assert_eq!(plan.depends_on("2026", "left"), Some(vec![]));
}

#[test]
fn show_with_binding_to_imported_rule_omits_import_from_catalog() {
    let plan = document::load_ok(
        r#"
        spec inner
        data slot: number

        spec source_spec
        data x0: number
        rule computed: x0 * 2
        rule unused: 0

        spec outer
        uses i: inner
          -> with slot: src.computed
        uses src: source_spec
        rule r: i.slot
        "#,
    )
    .plan("outer")
    .unwrap();
    let rules = &plan.show("2026").unwrap().declaration.rules;
    assert_eq!(
        rules.iter().map(|r| r.name.as_str()).collect::<Vec<_>>(),
        ["r"]
    );
    assert_eq!(plan.depends_on("2026", "r"), Some(vec![]));
    assert_eq!(rules[0].expression.to_string(), "i.slot");
}

#[test]
fn public_depends_on_rules_are_show_keys_rule_leaves_may_name_imports() {
    let plan = document::load_ok(
        r#"
        spec inner
        rule helper: 1

        spec outer
        uses i: inner
        rule vip: 2
        rule r: vip
          unless true then i.helper
        "#,
    )
    .plan("outer")
    .unwrap();
    let rules = &plan.show("2026").unwrap().declaration.rules;
    assert_eq!(
        rules.iter().map(|r| r.name.as_str()).collect::<Vec<_>>(),
        ["vip", "r"]
    );
    assert_eq!(plan.depends_on("2026", "r"), Some(vec![]));
    assert_eq!(rules[1].expression.to_string(), "vip");
    assert_eq!(rules[1].unless_clauses[0].result.to_string(), "i.helper");
}

#[test]
fn imported_rules_are_not_selectable_as_root_rules() {
    let plan = document::load_ok(
        r#"
        spec inner
        rule helper: 7
        rule unused: 9

        spec outer
        uses i: inner
        rule r: i.helper
        "#,
    )
    .plan("outer")
    .unwrap();
    let rules = &plan.show("2026").unwrap().declaration.rules;
    assert_eq!(
        rules.iter().map(|r| r.name.as_str()).collect::<Vec<_>>(),
        ["r"]
    );
    assert_eq!(plan.depends_on("2026", "r"), Some(vec![]));
    assert_eq!(rules[0].expression.to_string(), "i.helper");
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(a["r"], 7);
    assert_eq!(
        a.iter()
            .filter(|(name, _)| plan.depends_on("2026", name).is_some())
            .map(|(name, _)| name)
            .collect::<Vec<_>>(),
        ["r"]
    );
    for imported in ["i.helper", "i.unused"] {
        assert!(plan.depends_on("2026", imported).is_none());
    }
}

#[test]
fn default_run_returns_only_local_outputs() {
    let plan = document::load_ok(
        r#"
        spec inner
        rule helper: 1

        spec outer
        uses i: inner
        rule r: i.helper
        "#,
    )
    .plan("outer")
    .unwrap();
    let rules = &plan.show("2026").unwrap().declaration.rules;
    assert_eq!(
        rules.iter().map(|r| r.name.as_str()).collect::<Vec<_>>(),
        ["r"]
    );
    assert_eq!(plan.depends_on("2026", "r"), Some(vec![]));
    assert_eq!(rules[0].expression.to_string(), "i.helper");
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(a["r"], 1);
    assert_eq!(
        a.iter()
            .filter(|(name, _)| plan.depends_on("2026", name).is_some())
            .map(|(name, _)| name)
            .collect::<Vec<_>>(),
        ["r"]
    );
    for imported in ["i.helper", "i.unused"] {
        assert!(plan.depends_on("2026", imported).is_none());
    }
}

#[test]
fn parent_pass_through_catalog_and_selection_contract() {
    let plan = document::load_ok(
        r#"
        spec child
        rule y: 1
        rule hidden: 2

        spec parent
        uses child
        rule x: child.y
        "#,
    )
    .plan("parent")
    .unwrap();
    let rules = &plan.show("2026").unwrap().declaration.rules;
    assert_eq!(
        rules.iter().map(|r| r.name.as_str()).collect::<Vec<_>>(),
        ["x"]
    );
    assert_eq!(plan.depends_on("2026", "x"), Some(vec![]));
    assert_eq!(rules[0].expression.to_string(), "child.y");
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(a["x"], 1);
    assert_eq!(
        a.iter()
            .filter(|(name, _)| plan.depends_on("2026", name).is_some())
            .map(|(name, _)| name)
            .collect::<Vec<_>>(),
        ["x"]
    );
    for imported in ["child.y", "child.hidden"] {
        assert!(plan.depends_on("2026", imported).is_none());
    }
}

#[test]
fn explain_imported_rule_name_is_input_key() {
    let mut engine = lemma_engine::Engine::new();
    engine
        .load((
            "show_graph.lemma",
            r#"
        spec inner
        rule helper: 3

        spec outer
        uses i: inner
        rule r: i.helper
        "#,
        ))
        .expect("load");
    let answer = engine
        .evaluate("outer", "2026", "2026", lemma_engine::data! {})
        .expect("evaluate");
    let graph = answer["r"].explain();
    let json = serde_json::to_value(graph).expect("explanation JSON");
    let steps = json["steps"].as_array().unwrap();
    let root = steps.last().unwrap();
    assert_eq!(root["member"], "r");
    assert_eq!(root["op"], "project");
    let target = root["reads"]
        .as_array()
        .unwrap()
        .last()
        .unwrap()
        .as_u64()
        .unwrap() as usize;
    assert_eq!(steps[target]["path"], "i.helper");
    assert_eq!(steps[target]["body"], "3");
    assert_eq!(graph.to_string(), "r: 3\n└─ i.helper: 3");
}
