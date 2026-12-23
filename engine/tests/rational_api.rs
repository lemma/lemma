#![cfg(feature = "compiler")]

use lemma_engine::{data, Engine, Error, InputValue, Plan, Rational, RationalError, Value};

fn plan() -> Plan {
    let mut engine = Engine::new();
    engine
        .load((
            "shipment.lemma",
            r#"spec shipment
data mass: measure -> unit kg: 1
data quantity: number
data weight: mass
data tax: ratio -> unit basis_points: 10000
data reference: text
data weights: mass list
data band: mass range
rule pieces: quantity
rule net: weight
rule rate: tax
rule label: reference
rule total: weights -> sum
rule limits: band
"#,
        ))
        .unwrap();
    engine.plan("shipment").unwrap()
}

#[test]
fn exact_inputs_and_reusable_results() {
    let plan = plan();
    let one_and_a_half = Rational::fraction(3, 2).unwrap();
    assert_eq!("1.5".parse::<Rational>().unwrap(), one_and_a_half);
    assert_eq!("3/2".parse::<Rational>().unwrap(), one_and_a_half);
    for (number, weight, tax) in [
        ("1.5", "1.5 kg", "1.5%"),
        ("3/2", "3/2 kg", "3/2%"),
        ("3/2", "3/2kg", "3/2%"),
    ] {
        let answer = plan
            .evaluate(
                "2026",
                "2026",
                data! {"quantity":number,"weight":weight,"tax":tax,"reference":"3/2"},
            )
            .unwrap();
        let Some(Value::Number(q)) = answer["pieces"].value() else {
            panic!("expected number")
        };
        assert_eq!(q, one_and_a_half);
        assert!(matches!(answer["net"].value(), Some(Value::Amount(x,_)) if x == one_and_a_half));
        assert!(
            matches!(answer["rate"].value(), Some(Value::Ratio(x)) if x == Rational::fraction(3,200).unwrap())
        );
        assert!(matches!(answer["label"].value(), Some(Value::Text(s)) if s == "3/2"));
        let mass = answer["net"].amount_in("kg").unwrap();
        let rate = answer["rate"].ratio_in("percent").unwrap();
        let again = plan.evaluate("2026","2026",data!{"quantity":q,"weight":InputValue::Amount(mass,"kg".into()),"tax":InputValue::Ratio(rate,"percent".into())}).unwrap();
        assert_eq!(again["net"].amount_in("kg").unwrap(), one_and_a_half);
        assert_eq!(again["rate"].ratio_in("percent").unwrap(), one_and_a_half);
        assert!(matches!(again["pieces"].value(),Some(Value::Number(x)) if x == one_and_a_half));
    }
}

#[test]
fn thirds_in_lists_ranges_and_named_units() {
    let plan = plan();
    let answer=plan.evaluate("2026","2026",data!{"weights":["1/3 kg","2/3 kg"],"band":"1/3 kg".."2/3 kg","tax":"1/3 basis_points"}).unwrap();
    assert!(matches!(answer["total"].value(), Some(Value::Amount(x,_)) if x == Rational::from(1)));
    assert!(
        matches!(answer["rate"].value(),Some(Value::Ratio(x)) if x == Rational::fraction(1,30000).unwrap())
    );
    let Some(Value::Range(pair)) = answer["limits"].value() else {
        panic!("expected interval")
    };
    assert!(
        matches!(pair.into_pair(),(Value::Amount(a,_),Value::Amount(b,_)) if a == Rational::fraction(1,3).unwrap() && b == Rational::fraction(2,3).unwrap())
    );
}

#[test]
fn rejects_invalid_fractions_and_oversized_terms() {
    assert_eq!(
        Rational::fraction(1, 0),
        Err(RationalError::ZeroDenominator)
    );
    assert_eq!(
        format!("1/1{}", "0".repeat(10000)).parse::<Rational>(),
        Err(RationalError::OutOfRange)
    );
    assert_eq!("-6/4".parse(), Ok(Rational::fraction(-3, 2).unwrap()));
    let plan = plan();
    for (key, value) in [
        ("weight", "1/0 kg"),
        ("tax", "1/0%"),
        ("quantity", "3/0"),
        ("quantity", "1/2/3"),
        ("weight", "1/2.5 kg"),
    ] {
        let mut data = lemma_engine::Data::new();
        data.insert(key, value);
        assert!(
            matches!(plan.evaluate("2026","2026",data),Err(Error::InvalidValue{path,..}) if path == key)
        );
    }
}
