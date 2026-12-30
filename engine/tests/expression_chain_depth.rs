#![cfg(feature = "compiler")]

use lemma_engine::{data, Engine, Error, Outcome, Value};

const CHAIN_TERMS: usize = 20_000;
const SMALL_STACK: usize = 256 * 1024;

fn on_small_stack<F>(body: F)
where
    F: FnOnce() + Send + 'static,
{
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(body)
        .expect("spawn small-stack thread")
        .join()
        .expect("test body must not panic");
}

fn load_rule(rule_body: &str) -> Engine {
    load_source(&format!("spec chain\nrule r: {rule_body}\n"))
}

fn load_source(code: &str) -> Engine {
    let mut engine = Engine::new();
    engine.load(code).expect("chain spec must load");
    engine
}

fn terms(operator: &str, first: &str, rest: &str, count: usize) -> String {
    let mut out = String::from(first);
    for _ in 1..count {
        out.push_str(operator);
        out.push_str(rest);
    }
    out
}

fn rule_value(engine: &Engine) -> Outcome {
    engine
        .evaluate("chain", "2026", "2026", data! {})
        .expect("evaluate")
        .get("r")
        .expect("rule r")
}

fn assert_same_amount(left: &Engine, right: &Engine) {
    let (Some(Value::Amount(a, ad)), Some(Value::Amount(b, bd))) =
        (rule_value(left).value(), rule_value(right).value())
    else {
        panic!("expected two amounts");
    };
    assert_eq!(a.is_negative(), b.is_negative());
    assert_eq!(a.numerator().limbs, b.numerator().limbs);
    assert_eq!(a.denominator().limbs, b.denominator().limbs);
    assert_eq!(ad, bd);
}

#[test]
fn plus_chain_of_many_terms_plans_and_evaluates() {
    on_small_stack(|| {
        let engine = load_rule(&terms(" + ", "1", "1", CHAIN_TERMS));
        assert_eq!(rule_value(&engine), CHAIN_TERMS as i64);
    });
}

#[test]
fn minus_chain_is_left_fold() {
    on_small_stack(|| {
        let body = format!("1 - {}", terms(" - ", "1", "1", CHAIN_TERMS - 1));
        let engine = load_rule(&body);
        let expected = 1 - (CHAIN_TERMS as i64 - 1);
        assert_eq!(rule_value(&engine), expected);
    });
}

#[test]
fn divide_chain_is_left_fold() {
    on_small_stack(|| {
        let body = format!("1000000{}", " / 1".repeat(CHAIN_TERMS - 1));
        let engine = load_rule(&body);
        assert_eq!(rule_value(&engine), 1000000);
    });
}

#[test]
fn multiply_chain_of_many_terms_plans_and_evaluates() {
    on_small_stack(|| {
        let engine = load_rule(&terms(" * ", "1", "1", CHAIN_TERMS));
        assert_eq!(rule_value(&engine), 1);
    });
}

#[test]
fn modulo_chain_is_left_fold() {
    on_small_stack(|| {
        let code = format!(
            "spec chain\ndata x: 3\ndata seven: 7\nrule r: x{}\n",
            " mod seven".repeat(CHAIN_TERMS - 1)
        );
        let engine = load_source(&code);
        assert_eq!(rule_value(&engine), 3);
    });
}

#[test]
fn mixed_precedence_chain_plans_and_evaluates() {
    on_small_stack(|| {
        let groups = CHAIN_TERMS / 4;
        let body = format!("1{}", " + 2 * 1 - 1 / 1".repeat(groups));
        let engine = load_rule(&body);
        assert_eq!(rule_value(&engine), (1 + groups) as i64);
    });
}

#[test]
fn and_chain_of_many_terms_plans_and_evaluates() {
    on_small_stack(|| {
        let engine = load_rule(&terms(" and ", "true", "true", CHAIN_TERMS));
        assert!(matches!(
            rule_value(&engine).value(),
            Some(Value::Boolean(true))
        ));
    });
}

#[test]
fn as_chain_of_many_steps_plans_and_evaluates() {
    on_small_stack(|| {
        let prelude = "spec chain\ndata money: measure\n  -> unit eur: 1.0\n  -> unit usd: 1.1\n";
        let chained = load_source(&format!(
            "{prelude}rule r: 1 eur{}\n",
            " as eur".repeat(CHAIN_TERMS)
        ));
        let single = load_source(&format!("{prelude}rule r: 1 eur\n"));
        assert_same_amount(&chained, &single);
    });
}

#[test]
fn range_bound_chain_of_many_terms_plans_and_evaluates() {
    on_small_stack(|| {
        let lower = terms(" + ", "0", "0", CHAIN_TERMS);
        let engine = load_rule(&format!("5 in {lower}...10"));
        assert!(matches!(
            rule_value(&engine).value(),
            Some(Value::Boolean(true))
        ));
    });
}

#[test]
fn mixed_unit_chain_matches_parenthesized_left_fold() {
    let prelude = "spec chain\ndata money: measure\n  -> unit eur: 1.0\n  -> unit usd: 1.1\n";
    let chain = load_source(&format!("{prelude}rule r: 1 eur + 2 usd + 3 eur\n"));
    let folded = load_source(&format!("{prelude}rule r: ((1 eur + 2 usd) + 3 eur)\n"));
    assert_same_amount(&chain, &folded);
}

#[test]
fn chain_type_error_location_spans_from_chain_start_to_failing_operand() {
    let code = "spec chain\nrule r: 1 + 1 + 1 + true\n";
    let mut engine = Engine::new();
    let Err(Error::Source(issue)) = engine.load(code).and_then(|()| engine.plan("chain")) else {
        panic!("expected a type error with a source location")
    };
    let source = issue.source.unwrap();
    let chain_start = code.find("1 + 1").expect("chain start");
    let operand_end = code.find("true").expect("operand") + "true".len();
    assert_eq!(source.start, chain_start);
    assert_eq!(source.end, operand_end);
}

#[test]
fn trivial_rule_fits_small_stack() {
    on_small_stack(|| {
        let engine = load_rule("1");
        assert_eq!(rule_value(&engine), 1);
    });
}

#[test]
fn nesting_at_depth_limit_evaluates_on_small_stack() {
    on_small_stack(|| {
        let body = format!("{}1{}", "(".repeat(6), ")".repeat(6));
        let engine = load_rule(&body);
        assert_eq!(rule_value(&engine), 1);
    });
}

#[test]
fn not_nesting_at_depth_limit_evaluates_on_small_stack() {
    on_small_stack(|| {
        let body = format!("{}true{}", "not(".repeat(6), ")".repeat(6));
        let engine = load_rule(&body);
        assert!(matches!(
            rule_value(&engine).value(),
            Some(Value::Boolean(true))
        ));
    });
}

#[test]
fn parenthesis_nesting_beyond_limit_is_error_on_small_stack() {
    on_small_stack(|| {
        let depth = 20_000;
        let code = format!(
            "spec chain\nrule r: {}1{}\n",
            "(".repeat(depth),
            ")".repeat(depth)
        );
        assert_depth_policy(&code);
        let engine = load_source(&code);
        assert_eq!(rule_value(&engine), 1);
    });
}

#[test]
fn not_nesting_beyond_limit_is_error_on_small_stack() {
    on_small_stack(|| {
        let code = format!(
            "spec chain\nrule r: {}true{}\n",
            "not(".repeat(20_000),
            ")".repeat(20_000)
        );
        assert_depth_policy(&code);
        let engine = load_source(&code);
        assert!(matches!(
            rule_value(&engine).value(),
            Some(Value::Boolean(true))
        ));
    });
}

fn assert_depth_policy(code: &str) {
    use lemma_engine::{
        parsing::{parse, source::SourceType},
        ParseError, ResourceLimits,
    };
    let limits = ResourceLimits {
        max_expression_depth: 7,
        ..ResourceLimits::representation()
    };
    assert!(
        matches!(parse(code, SourceType::Volatile, &limits), Err(ParseError::ResourceLimitExceeded {limit_name, ..}) if limit_name == "max_expression_depth")
    );
}
