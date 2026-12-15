//! Load an admitted program without linking the source language.
use lemma_engine::core::{
    eval::{query::machine::MustKeys, request::ReqVal},
    math::rationals::from_i64,
    plan::reports::Limits,
};
use lemma_engine::runtime::{segments, ExecutionPlan, Input, Requirement, ResultValue, Value};

fn main() {
    let bytes = std::fs::read(std::env::args_os().nth(1).expect("artifact path")).unwrap();
    let plan = ExecutionPlan::from_bytes(
        &bytes,
        1 << 20,
        Limits {
            steps: 5000,
            rows: 0,
        },
    )
    .unwrap();
    let income_path = segments("income").unwrap();
    let income_key = plan.key(&income_path).unwrap();
    let net = plan.label("net").unwrap();
    let mut open = plan.evaluate(Input::default()).unwrap();
    let Some(ResultValue::Violation(sources)) = open.get("net") else {
        panic!("missing income")
    };
    assert_eq!(sources.len(), 1);
    assert_eq!(sources[0].path, "income");
    assert!(matches!(sources[0].requirement, Requirement::Present));
    let (needed, known) = open.query(net).unwrap();
    assert!(needed.spells(&income_key));
    assert!(!known.spells(&income_key));
    assert!(matches!(open.must(net),Some(MustKeys::Keys(keys)) if keys.len()==1));
    for (income, expected) in [(100, 80), (50, 40), (100, 80)] {
        let mut input = Input::default();
        input
            .set(&plan, "income", ReqVal::Num(from_i64(income)))
            .unwrap();
        let mut answer = plan.evaluate(input).unwrap();
        let Some(ResultValue::Value(Value::Number(parts))) = answer.get("net") else {
            panic!("net income")
        };
        assert!(!parts.is_negative());
        assert_eq!(parts.numerator().limbs, [expected]);
        assert_eq!(parts.denominator().limbs, [1]);
        assert!(!answer.explain(net).unwrap().is_empty());
        println!("{}", parts.numerator().limbs[0]);
    }
}
