#![cfg(feature = "compiler")]

use lemma_engine::{data, Engine, Error, InputValue, Requirement};

#[test]
fn shared_dependencies_are_demand_driven() -> Result<(), Error> {
    let mut e = Engine::new();
    let source = "spec fees
data charge: number
data rush: boolean
data surcharge: number
rule net: charge * 2
rule total: net + net unless rush then surcharge";
    e.load(source)?;
    let a = e.evaluate("fees", "2026", "2026", data! {"charge":12,"rush":false})?;
    let g = a["total"].explain();
    assert_eq!(a["total"], 48);
    assert!(std::ptr::eq(g, a["total"].explain()));
    assert_eq!(g.root().unwrap().format(), Some("48"));
    assert_eq!(
        g.iter()
            .filter(|s| s.member.as_deref() == Some("net"))
            .count(),
        1
    );
    assert!(g.iter().all(|s| s.member.as_deref() != Some("surcharge")));
    let sum = g.iter().find(|step| step.op == "add").expect("sum");
    let [first, second] = sum.reads[..] else {
        panic!("two occurrences of net")
    };
    assert_eq!(first, second);
    let sites = g[first]
        .origins
        .iter()
        .map(|(_, span)| &source[span.start..span.end])
        .collect::<Vec<_>>();
    assert_eq!(sites, ["net", "net"]);
    assert!(a["total"].needed().is_empty());
    assert_eq!(
        serde_json::to_string(g).unwrap(),
        serde_json::to_string(a["total"].explain()).unwrap()
    );
    Ok(())
}

#[test]
fn amounts_keep_their_own_units() -> Result<(), Error> {
    let mut e = Engine::new();
    e.load(
        "spec item_bag
data weight: measure -> unit kg: 1 -> unit gram: 0.001
spec calc
uses bag: item_bag
rule in_grams: bag.weight as gram",
    )?;
    let a = e.evaluate(
        "calc",
        "2026",
        "2026",
        data! {"bag.weight":InputValue::Amount(12.into(),"kg".into())},
    )?;
    let g = a["in_grams"].explain();
    let root = g.root().unwrap();
    assert_eq!(root.format(), Some("12000 gram"));
    assert_eq!(root.op, "conversion");
    assert_eq!(g[root.reads[0]].format(), Some("12 kg"));
    Ok(())
}

#[test]
fn exact_values_survive_presentation_and_serialization() -> Result<(), Error> {
    let mut e = Engine::new();
    e.load(
        "spec shares
data participants: number
rule share: -1 / participants",
    )?;
    let plan = e.plan("shares")?;
    let responses = [3, 0, 3].map(|n| {
        plan.evaluate("2026", "2026", data! {"participants":n})
            .unwrap()
    });
    let graph = responses[0]["share"].explain();
    let json = serde_json::to_value(graph.root().unwrap()).unwrap();
    assert_eq!(
        json["value"],
        serde_json::json!({"type":"number","value":{"negative":true,"numerator":"1","denominator":"3"}})
    );
    assert_eq!(json["formatted"], "-0.3333333333333333333333333333");
    let failure = responses[1]["share"].explain().root().unwrap();
    let [cause] = failure.violations() else {
        panic!("one failed division")
    };
    assert_eq!(cause.requirement, Requirement::DivisorNotZero);
    assert_eq!(cause.path, "share");
    assert_eq!(
        serde_json::to_vec(graph).unwrap(),
        serde_json::to_vec(responses[2]["share"].explain()).unwrap()
    );
    Ok(())
}
