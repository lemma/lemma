#![cfg(feature = "compiler")]

//! Named dependency types resolve during planning with or without a subsequent dangling import.
use chrono::SubsecRound;
use lemma_engine::Engine;

#[test]
fn wasm_repro_dep_then_workspace_with_dangling_uses() {
    let mut engine = Engine::new();
    engine
        .load_in(
            "@benrogmans/test",
            r#"spec constants

data pi: 3.14
"#,
        )
        .unwrap();
    let source = r#"spec x

data x: 5


spec d23d23

data x: 6
data y: number
  -> minimum 5

uses b: @benrogmans/test constants

uses f
"#;
    engine.load(("workspace.lemma", source)).unwrap();
    let result = engine.plan("d23d23", chrono::Utc::now().trunc_subsecs(6));
    let err = result.err().expect("dangling uses must fail");
    let lemma_engine::Error::Source { at, message } = err else {
        panic!("{err:?}")
    };
    assert_eq!(at.file, "workspace.lemma");
    assert_eq!(&source[at.start..at.end], "uses f");
    assert_eq!(message, "unknown spec f required by d23d23");
}

#[test]
fn wasm_repro_dep_then_workspace_without_dangling_uses() {
    let mut engine = Engine::new();
    engine
        .load_in(
            "@benrogmans/test",
            r#"spec constants

data pi: 3.14
"#,
        )
        .unwrap();
    let source = r#"spec x

data x: 5


spec d23d23

data x: 6
data y: number
  -> minimum 5

uses b: @benrogmans/test constants
"#;
    engine.load(("workspace.lemma", source)).unwrap();
    let result = engine.plan("d23d23", chrono::Utc::now().trunc_subsecs(6));
    let plan = result.unwrap();
    assert_eq!(plan.show().declaration.name, "d23d23");
    let answer = plan.evaluate(lemma_engine::data! {}).unwrap();
    assert_eq!(answer.get("b.pi").unwrap().format(), Some("3.14"));
}
