#![cfg(feature = "compiler")]

//! Reject deep invalid request data without overflowing the native stack.
use lemma_engine::{data, Data, Engine, Error, InputValue};
const ONE_MIB: usize = 1024 * 1024;
const DEPTH: usize = 1_000_000;

fn pricing_engine() -> Engine {
    let mut engine = Engine::new();
    engine
        .load("spec pricing\ndata amount: number\nrule doubled: amount * 2\n")
        .unwrap();
    engine
}

fn deep_list(depth: usize) -> InputValue {
    let mut value = InputValue::Integer(1);
    for _ in 0..depth {
        value = InputValue::List(vec![value]);
    }
    value
}

fn deep_map(depth: usize) -> InputValue {
    let mut value = InputValue::Integer(1);
    for _ in 0..depth {
        let mut row = Data::new();
        row.insert("n", value);
        value = InputValue::Rows(vec![row]);
    }
    value
}

fn evaluate_amount_on_small_stack(engine: Engine, build: fn(usize) -> InputValue) -> Error {
    let handle = std::thread::Builder::new()
        .stack_size(ONE_MIB)
        .spawn(move || {
            match engine.evaluate("pricing", "2026", "2026", data! {"amount":build(DEPTH)}) {
                Err(error) => error,
                Ok(_) => panic!("deep amount must be a request error"),
            }
        })
        .unwrap_or_else(|e| panic!("spawn with stack_size={ONE_MIB} failed: {e}"));
    handle
        .join()
        .expect("eval thread panicked or aborted (stack overflow)")
}

#[test]
fn deep_list_amount_is_request_error_on_small_stack() {
    let error = evaluate_amount_on_small_stack(pricing_engine(), deep_list);
    let Error::InvalidValue { path, message } = error else {
        panic!("{error:?}")
    };
    assert_eq!(path, "amount");
    assert_eq!(message, "expected a scalar value");
}

#[test]
fn deep_map_amount_is_request_error_on_small_stack() {
    let error = evaluate_amount_on_small_stack(pricing_engine(), deep_map);
    let Error::UnknownInput {
        path,
        suggestion: None,
    } = error
    else {
        panic!("{error:?}")
    };
    assert_eq!(path, "amount.1.n");
}
