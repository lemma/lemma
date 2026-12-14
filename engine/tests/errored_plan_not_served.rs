use lemma_engine::Engine;

#[test]
fn missing_dependency_load_errors_and_get_plan_not_found() {
    let mut engine = Engine::new();
    let code = r#"
spec consumer
uses @missing/dep some_spec
data x: number
rule y: x + some_spec.value
    "#;
    let load_result = engine.load(code);
    assert!(
        load_result.is_err(),
        "load must fail for missing dependency"
    );

    let show_result = engine
        .plan("consumer", "2026")
        .map(|plan| plan.show().location.clone());
    assert!(
        show_result.is_err(),
        "show must not serve a plan for a spec whose load failed"
    );
}
