use lemma_engine::{data, Answer, Engine};

pub fn date(year: i32, month: u32, day: u32) -> String {
    format!("{year:04}-{month:02}-{day:02}")
}

pub fn eval(engine: &Engine, name: &str, effective: &str) -> Answer {
    engine
        .evaluate(name, effective, data! {})
        .expect("evaluate")
}

pub fn assert_rule_value(answer: &Answer, rule: &str, expected: &str) {
    assert_eq!(
        answer[rule],
        expected.parse::<i64>().expect("integer result")
    );
}
