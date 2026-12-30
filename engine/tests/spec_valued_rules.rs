#![cfg(feature = "compiler")]

//! A rule may return a spec instance (`uses` alias), and dot reads that instance.

#[path = "support/document.rs"]
pub mod document;
const BRACKETS: &str = r#"
spec finance

data money: measure
  -> unit eur: 1.00

spec tax_bracket

uses finance

data income: finance.money
data band:   finance.money range
data rate:   ratio
data extra:  number


rule taxable:
  band as eur
  unless income < upper band then income - lower band
  unless income <= lower band then 0 eur

rule tax:
  taxable * rate

rule surcharge:
  extra * 1 eur


spec income_tax

uses finance

data income: finance.money

uses basic: tax_bracket
  -> with band: 0 eur...38000 eur
  -> with rate: 36%
  -> with income: income
  -> with extra: 0

uses higher: tax_bracket
  -> with band: 38000 eur...76000 eur
  -> with rate: 37%
  -> with income: income


rule top_bracket:
  basic
  unless income >= 38000 eur then higher

rule marginal_rate:
  top_bracket.rate

rule top_bracket_tax:
  top_bracket.tax

rule top_bracket_surcharge:
  top_bracket.surcharge

rule b2:
  top_bracket

rule b2_tax:
  b2.tax
"#;
const TWO_HOP_RETURNED_SPEC: &str = r#"
spec table
data code: text
rule lookup: code

spec header
uses message_type_table: table
rule lookup: message_type_table.lookup

spec message
uses h: header
rule via: h.lookup
rule out: h
"#;
fn tax(income: i64) -> lemma_engine::Answer {
    document::load_ok(BRACKETS).evaluate("income_tax","2026","2026", lemma_engine::data!{"income":lemma_engine::InputValue::Amount(income.into(),"eur".into())}).unwrap()
}
#[test]
fn bare_alias_returns_the_basic_instance() {
    let a = tax(30000);
    assert_eq!(
        a["top_bracket"].instance(),
        Some(("tax_bracket".into(), "basic".into()))
    );
    for (name, value) in [
        ("income", "30000 eur"),
        ("rate", "36%"),
        ("tax", "10800 eur"),
    ] {
        assert_eq!(
            a.get(&format!("basic.{name}")).unwrap().format(),
            Some(value)
        );
    }
}

#[test]
fn dot_reads_the_chosen_instances_rule_and_data() {
    let a = tax(30000);
    assert_eq!(
        a["top_bracket_tax"].format(),
        Some("10800 finance.money.eur")
    );
    let a = tax(50000);
    assert_eq!(
        a["top_bracket_tax"].format(),
        Some("4440 finance.money.eur")
    );
    assert_eq!(a["marginal_rate"].format(), Some("37%"));
}

#[test]
fn chained_spec_rule_reads_the_same_field() {
    let a = tax(30000);
    assert_eq!(
        a["top_bracket_tax"].format(),
        Some("10800 finance.money.eur")
    );
    assert_eq!(a["b2_tax"].format(), Some("10800 finance.money.eur"));
}

#[test]
fn dot_reads_a_spec_returned_by_a_rule_field() {
    let engine = document::load_ok(
        r#"
spec priced

data label: text

rule name:
  label


spec shelf

data pick_high: boolean

uses low: priced
  -> with label: "latte"

uses high: priced
  -> with label: "mocha"

rule item:
  low
  unless pick_high then high


spec order

data pick_high: boolean

uses rack: shelf
  -> with pick_high: pick_high

rule shelf_rule:
  rack

rule chosen:
  shelf_rule.item

rule label:
  chosen.name
"#,
    );
    for (pick, path, label) in [(false, "rack.low", "latte"), (true, "rack.high", "mocha")] {
        let a = engine
            .evaluate(
                "order",
                "2026",
                "2026",
                lemma_engine::data! {"pick_high":pick},
            )
            .unwrap();
        assert_eq!(a["label"].format(), Some(label));
        assert_eq!(
            a["shelf_rule"].instance(),
            Some(("shelf".into(), "rack".into()))
        );
        let (spec, instance) = a["chosen"].instance().unwrap();
        assert_eq!(spec, "priced");
        assert_eq!(instance, path);
        assert_eq!(
            a.get(&format!("{instance}.name")).unwrap().format(),
            Some(label)
        );
    }
    let a = engine
        .evaluate("order", "2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(document::present_paths(&a, "label"), ["pick_high"]);
}

#[test]
fn dot_walks_the_instances_own_uses_alias() {
    let a = document::load_ok(
        r#"
spec priced

data label: text

rule name:
  label


spec wrap

uses item: priced
  -> with label: "latte"


spec order

uses box: wrap

rule picked:
  box

rule label:
  picked.item.name
"#,
    )
    .evaluate("order", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    assert_eq!(a["label"].format(), Some("latte"));
}

#[test]
fn missing_income_vetoes_the_spec_and_the_field() {
    let a = document::evaluate(BRACKETS, "income_tax");
    for key in ["top_bracket", "top_bracket_tax"] {
        assert_eq!(document::present_paths(&a, key), ["income"]);
    }
}

#[test]
fn unchosen_instance_missing_data_is_not_reported() {
    let a = tax(30000);
    assert_eq!(
        a["top_bracket_surcharge"].format(),
        Some("0 finance.money.eur")
    );
    let a = tax(50000);
    assert_eq!(
        document::present_paths(&a, "top_bracket_surcharge"),
        ["higher.extra"]
    );
}

#[test]
fn spec_value_is_veto_when_the_rule_vetoes() {
    let a = document::evaluate(BRACKETS, "income_tax");
    assert_eq!(document::present_paths(&a, "top_bracket"), ["income"]);
    let code = format!("{BRACKETS}\nrule bracket_vetoed:\n  top_bracket is veto\n");
    let missing = document::evaluate(&code, "income_tax");
    assert_eq!(
        missing["bracket_vetoed"].violations(),
        a["top_bracket"].violations()
    );
    let resolved = document::load_ok(code).evaluate("income_tax","2026","2026",lemma_engine::data!{"income":lemma_engine::InputValue::Amount(30000.into(),"eur".into())}).unwrap();
    assert_eq!(resolved["bracket_vetoed"].format(), Some("false"));
}

#[test]
fn round_trip_runs_the_spec_with_emitted_data() {
    let engine = document::load_ok(BRACKETS);
    let plan = engine.plan("tax_bracket").unwrap();
    for amount in [30000, 50000] {
        let a = tax(amount);
        let (spec, path) = a["top_bracket"].instance().unwrap();
        assert_eq!(spec, plan.show("2026").unwrap().declaration.name);
        let mut data = lemma_engine::Data::new();
        for name in ["income", "band", "rate", "extra"] {
            let item = a.get(&format!("{path}.{name}")).unwrap();
            if item.value().is_none() {
                assert_eq!(name, "extra");
                assert_eq!(item.violations()[0].path, "higher.extra");
                continue;
            }
            let text = item.format().unwrap();
            assert_eq!(item.format(), Some(text));
            match name {
                "band" => {
                    let (lo, hi) = item.amount_range_in("eur").unwrap();
                    let endpoint = |q: lemma_engine::Rational| {
                        assert!(!q.is_negative());
                        assert_eq!(q.denominator().limbs, [1]);
                        let n = match q.numerator().limbs.as_slice() {
                            [] => 0,
                            [n] => *n,
                            _ => panic!("band exceeds one limb"),
                        };
                        lemma_engine::InputValue::Amount(n.into(), "eur".into())
                    };
                    data.insert(name, endpoint(lo)..endpoint(hi));
                }
                "extra" => data.insert(name, text.parse::<i64>().unwrap()),
                _ => data.insert(name, text),
            }
        }
        let again = plan.evaluate("2026", "2026", data).unwrap();
        for rule in &plan.show("2026").unwrap().declaration.rules {
            let name = rule.name.as_str();
            let original = a.get(&format!("{path}.{name}")).unwrap();
            assert_eq!(again[name].format(), original.format());
            assert_eq!(again[name].value().is_none(), original.value().is_none());
        }
    }
}

#[test]
fn vetoed_data_appears_as_a_veto_entry() {
    let a = document::load_ok(
        r#"
spec finance

data money: measure
  -> unit eur: 1.00

spec item

uses finance

data price: finance.money -> minimum 1 eur

rule cost:
  price * 2


spec cart

uses finance

data budget: finance.money -> minimum 1 eur

uses deal: item
  -> with price: budget

rule chosen:
  deal

rule total:
  deal.cost
"#,
    )
    .evaluate(
        "cart",
        "2026",
        "2026",
        lemma_engine::data! {"budget":"0 eur"},
    )
    .unwrap();
    assert_eq!(a["chosen"].instance(), Some(("item".into(), "deal".into())));
    for key in ["deal.price", "deal.cost"] {
        let v = a.get(key).unwrap().violations();
        assert_eq!(v.len(), 1);
        assert_eq!(v[0].requirement, lemma_engine::Requirement::Minimum);
        assert_eq!(v[0].path, "budget");
    }
}

#[test]
fn branches_can_return_different_versions_of_a_spec() {
    let engine = document::load_ok(
        r#"
spec item 2025-01-01
data n: number
rule fee: n

spec item 2025-06-01
data label: text
data n: number
rule fee: n * 2

spec pick
data flag: boolean
uses early: item 2025-01-01
  -> with n: 3
uses late: item 2025-06-01
  -> with n: 5
rule chosen:
  early
  unless flag then late
rule fee: chosen.fee
"#,
    );
    for (flag, fee) in [(false, 3), (true, 10)] {
        let answer = engine
            .evaluate("pick", "2026", "2026", lemma_engine::data! {"flag": flag})
            .expect("evaluate");
        assert_eq!(answer["fee"], fee, "{flag}");
    }
}

#[test]
fn branches_can_return_different_specs() {
    let engine = document::load_ok(
        r#"
spec left
data n: number

spec right
data note: text
data n: number

spec pick
data flag: boolean
uses a: left
  -> with n: 1
uses b: right
  -> with n: 2
rule chosen:
  a
  unless flag then b
rule same: chosen
rule n: same.n
"#,
    );
    for (flag, n) in [(false, 1), (true, 2)] {
        let answer = engine
            .evaluate("pick", "2026", "2026", lemma_engine::data! {"flag": flag})
            .expect("evaluate");
        assert_eq!(answer["n"], n, "{flag}");
    }
}

#[test]
fn arithmetic_on_a_spec_is_a_planning_error() {
    let message = document::load_err(
        r#"
spec item
data n: number
spec holder
uses item
rule bad:
  item + 1
"#,
    );
    assert_eq!(
        message,
        "source-1.lemma:60..68: spec instance is not a value here (got item)"
    );
}

#[test]
fn comparing_specs_is_a_planning_error() {
    let message = document::load_err(
        r#"
spec item
data n: number
spec holder
uses a: item
uses b: item
rule bad:
  a is b
"#,
    );
    assert_eq!(
        message,
        "source-1.lemma:76..82: Cannot compare spec instance and spec instance."
    );
}

#[test]
fn spec_value_as_unless_condition_is_a_planning_error() {
    let message = document::load_err(
        r#"
spec item
data n: number
spec holder
uses item
data flag: boolean
rule bad:
  flag
  unless item then false
"#,
    );
    assert_eq!(
        message,
        "source-1.lemma:93..97: unless requires a boolean condition, got spec instance"
    );
}

#[test]
fn unknown_member_is_a_planning_error() {
    let message = document::load_err(format!(
        "{BRACKETS}\nrule missing_field:\n  top_bracket.nope\n"
    ));
    assert_eq!(
        message,
        "source-1.lemma:938..954: Spec 'tax_bracket' has no property 'nope' required by 'income_tax'."
    );
}

#[test]
fn spec_instance_as_with_value_is_a_planning_error() {
    let message = document::load_err(
        r#"
spec item
data n: number
spec holder
uses item
uses other: item
  -> with n: item
"#,
    );
    assert_eq!(
        message,
        "source-1.lemma:70..82: binding data type mismatch: expected a number"
    );
}

#[test]
fn explanation_names_the_chosen_instance_and_its_rule() {
    let engine = document::load_ok(BRACKETS);
    let response = engine
        .evaluate(
            "income_tax",
            "2026-01-01",
            "2026-01-01",
            lemma_engine::data! {
                "income":lemma_engine::InputValue::Amount(50000.into(),"eur".into())
            },
        )
        .expect("evaluate");
    let graph = response["top_bracket_tax"].explain();
    let root = graph.root().expect("tax rule");
    let [_, tax] = root.reads[..] else {
        panic!("tax bracket and its tax rule")
    };
    assert_eq!(graph[tax].instance(), "higher");
    assert_eq!(graph[tax].member.as_deref(), Some("tax"));
    assert_eq!(graph[tax].format(), Some("4440 eur"));
}

#[test]
fn decimal_tax_matches_exact_ratio_product() {
    let a = tax(30000);
    document::assert_amount(&a["top_bracket_tax"], "finance.money.eur", 10800, 1);
}

#[test]
fn dropped_rule_does_not_report_nonexistent_reference() {
    let errors = document::load_err(
        r#"
spec dep
data v: 1
rule r: v + nope

spec consumer
uses d: dep
rule out: d.r
"#,
    );
    assert_eq!(
        errors,
        "source-1.lemma:32..36: Spec 'dep' has no property 'nope'."
    );
}

#[test]
fn dropped_spec_valued_base_has_no_follow_on_field_errors() {
    let errors = document::load_err(
        r#"
spec inner
data n: number
rule r: n

spec outer
data n: number
uses i: inner
rule chosen: i + nope
rule out: chosen.r
"#,
    );
    assert_eq!(
        errors,
        "source-1.lemma:95..99: Spec 'outer' has no property 'nope'."
    );
}

#[test]
fn rule_target_data_reference_to_dropped_rule_is_error() {
    let mut engine = lemma_engine::Engine::new();
    engine
        .load(
            r#"
spec dep
data v: 1
rule r: v + nope

spec consumer
uses d: dep
data x: d.r
rule out: x
"#,
        )
        .unwrap();
    let errors = engine
        .validate()
        .unwrap_err()
        .into_iter()
        .map(|e| e.to_string())
        .collect::<Vec<_>>();
    assert_eq!(
        errors,
        [
            "source-1.lemma:64..75: 'r' is a rule. Only data can be extended here.",
            "source-1.lemma:32..36: Spec 'dep' has no property 'nope'."
        ]
    );
}

#[test]
fn dropped_rule_and_type_error_are_reported_together() {
    let mut engine = lemma_engine::Engine::new();
    engine
        .load(
            r#"
spec s
data n: number
rule a: n + nope
rule b: n + true
"#,
        )
        .unwrap();
    let errors = engine
        .validate()
        .unwrap_err()
        .into_iter()
        .map(|e| e.to_string())
        .collect::<Vec<_>>();
    assert_eq!(
        errors,
        [
            "source-1.lemma:35..39: Spec 's' has no property 'nope'.",
            "source-1.lemma:48..56: Cannot apply '+' to number and boolean."
        ]
    );
}

#[test]
fn returned_spec_with_nested_uses_and_missing_data_does_not_panic() {
    let a = document::evaluate(TWO_HOP_RETURNED_SPEC, "message");
    assert_eq!(a["out"].instance(), Some(("header".into(), "h".into())));
    let v = a.get("h.lookup").unwrap().violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Present);
    assert_eq!(v[0].path, "h.message_type_table.code");
}

#[test]
fn returned_row_with_nested_uses_and_missing_data_does_not_panic() {
    let a = document::load_ok(
        r#"
spec header
data code: text
rule lookup: code

spec item
uses h: header
rule via: h.lookup

spec cart
uses item
data items: item list
rule lead_via: (items -> first).via
rule lead: items -> first
"#,
    )
    .evaluate("cart", "2026", "2026", lemma_engine::data! {"items":[{}]})
    .unwrap();
    assert_eq!(document::present_paths(&a, "lead_via"), ["items.1.h.code"]);
    assert_eq!(
        a["lead"].instance(),
        Some(("item".into(), "items.1".into()))
    );
    let v = a.get("items.1.via").unwrap().violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Present);
    assert_eq!(v[0].path, "items.1.h.code");
}

/// A returned instance whose field is wired to data its owner leaves unset publishes
/// without that field, the same as an unset field.
#[test]
fn returned_instance_with_a_field_wired_to_unset_data_publishes() {
    let a = document::load_ok(
        r#"
spec measure_set

data weight: number

rule doubled:
  weight * 2


spec order

data base_weight: number

uses chosen_set: measure_set
  -> with weight: base_weight

rule chosen:
  chosen_set

rule chosen_weight:
  chosen.weight
"#,
    )
    .evaluate("order", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    assert_eq!(
        a["chosen"].instance(),
        Some(("measure_set".into(), "chosen_set".into()))
    );
    for name in ["weight", "doubled"] {
        let v = a.get(&format!("chosen_set.{name}")).unwrap().violations();
        assert_eq!(v.len(), 1);
        assert_eq!(v[0].requirement, lemma_engine::Requirement::Present);
        assert_eq!(v[0].path, "base_weight");
    }
    assert_eq!(
        document::present_paths(&a, "chosen_weight"),
        ["base_weight"]
    );
}
