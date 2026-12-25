#![cfg(feature = "compiler")]

//! Observable order of reads, violations, explanations and cycle diagnostics.
#[path = "support/document.rs"]
pub mod document;
use document::{load_ok, present_paths};
use lemma_engine::{data, Data, Engine, InputValue, Outcome, Requirement};

#[test]
fn or_asks_its_missing_operands_in_order() {
    let engine =
        load_ok("spec s\ndata a: boolean\ndata b: boolean\nrule r: a or b\nrule q: b or a\n");
    let answer = engine.evaluate("s", "2026", "2026", data! {}).unwrap();
    assert_eq!(present_paths(&answer, "r"), ["a", "b"]);
    assert_eq!(present_paths(&answer, "q"), ["b", "a"]);
    assert_eq!(
        answer["r"].violations()[0].to_string(),
        "Required data 'a' was not provided."
    );
}

#[test]
fn a_cell_shared_by_a_condition_and_a_guarded_body() {
    let engine = load_ok(
        r#"
spec s
data x: number
data y: number
data m: boolean
rule r: false
  unless x > 5 or y > 5 then true
  unless m then x > 5
"#,
    );
    for explain in [false, true] {
        let answer = engine
            .evaluate("s", "2026", "2026", data! {"x":10})
            .unwrap();
        if explain {
            assert!(answer["r"].explain().iter().all(|s| s.path() != "y"));
        }
        assert_eq!(present_paths(&answer, "r"), ["m"]);
        assert!(!answer["r"].open().contains("y"));
    }
    let answer = engine.evaluate("s", "2026", "2026", data! {"x":1}).unwrap();
    assert_eq!(present_paths(&answer, "r"), ["m"]);
    assert!(answer["r"].open().contains("y"));
}

#[test]
fn list_rows_ask_missing_fields_in_row_order() {
    let engine = load_ok(
        r#"
spec line
data price: number
data quantity: number
rule total: price * quantity

spec order
uses line
data lines: line list
rule order_total: lines -> sum lines.total
"#,
    );
    let answer = engine
        .evaluate(
            "order",
            "2026",
            "2026",
            data! {"lines":[{"quantity":1},{"price":2}]},
        )
        .unwrap();
    assert_eq!(
        present_paths(&answer, "order_total"),
        ["lines.1.price", "lines.2.quantity"]
    );
}

#[test]
fn a_key_scan_stops_at_a_missing_key() {
    let engine = document::load_ok(
        r#"
spec item
data code: text
data price: number

spec shop
uses item
data items: item list
rule found: (items -> key code -> find "c").price
"#,
    );
    for explain in [false, true] {
        let response = engine
            .evaluate(
                "shop",
                "2026",
                "2026",
                lemma_engine::data! {
                    "items":[{"code":"a","price":1},{"price":2},{"code":"c","price":3}]
                },
            )
            .expect("evaluate");
        let found = &response["found"];
        let violations = found.violations();
        let [source] = violations.as_slice() else {
            panic!("one missing key expected: {violations:?}")
        };
        assert_eq!(source.path, "items.2.code");
        assert_eq!(source.requirement, lemma_engine::Requirement::Present);
        if explain {
            let graph = found.explain();
            assert_eq!(
                graph.to_string().lines().next(),
                Some("found: Required field 'code' was not provided on row 2 of list 'items'.")
            );
        }
        assert!(found.open().contains("items.2.code"));
    }
}

#[test]
fn a_forced_deferred_target_asks_its_inputs_in_order() {
    let engine = load_ok(
        r#"
spec inner
data x: number
rule total: x

spec outer
data base: number
data extra: number
data mode: text
rule rate: base + extra
uses i: inner
  -> with x: rate
rule result: 0
  unless mode is "use" then i.total
"#,
    );
    let answer = engine.evaluate("outer", "2026", "2026", data! {}).unwrap();
    assert_eq!(present_paths(&answer, "result"), ["mode"]);
    for key in ["base", "extra"] {
        assert!(answer["result"].open().contains(key));
    }
    let answer = engine
        .evaluate("outer", "2026", "2026", data! {"mode":"use"})
        .unwrap();
    assert_eq!(present_paths(&answer, "result"), ["base", "extra"]);
}
// A dispatch over a scrutinee rule that vetoes reports that veto, and the explanation
// narrates the condition the reverse scan was evaluating.
#[test]
fn a_dispatch_over_a_vetoed_scrutinee_explains_its_condition() {
    let engine = document::load_ok(
        r#"
spec lookup
rule code: veto "no code"
rule name: "none"
  unless code is "NL" then "Netherlands"
  unless code is "BE" then "Belgium"
"#,
    );
    let response = engine
        .evaluate("lookup", "2026", "2026", lemma_engine::data! {})
        .expect("evaluate");
    let name = &response["name"];
    assert_eq!(name.violations()[0].message.as_deref(), Some("no code"));
    assert_eq!(name.explain().body(), "code is \"BE\"");
}

// A parent rule read by two children is one rule of each child's explanation, with
// the same body.
#[test]
fn a_parent_read_by_two_children_is_explained_once_in_each() {
    let engine = document::load_ok(
        "spec s\ndata x: number\nrule p: x * 2\nrule c1: p + 1\nrule c2: p + 2\n",
    );
    let response = engine
        .evaluate("s", "2026", "2026", lemma_engine::data! {"x":3})
        .expect("evaluate");
    for child in ["c1", "c2"] {
        let graph = response[child].explain();
        let rules = graph
            .iter()
            .filter_map(|step| {
                let name = step.member.as_deref()?;
                if name == child || step.op == "given" {
                    return None;
                }
                Some((name, step.body().expect("parent body")))
            })
            .collect::<Vec<_>>();
        assert_eq!(rules, [("p", "x * 2".to_owned())], "{child}");
    }
}

#[test]
fn a_rule_cycle_names_its_rules() {
    let code = "spec s\nrule a: b + 1\nrule b: a + 1\n";
    let cycle = document::planning_cycle(code);
    assert_eq!(cycle.rules, ["a", "b"]);
    assert_eq!(
        cycle
            .sites
            .iter()
            .map(|at| &code[at.start..at.end])
            .collect::<Vec<_>>(),
        ["b + 1", "b", "a + 1", "a"]
    );
}

#[test]
fn a_binding_reference_cycle_names_its_data() {
    let code = r#"
spec inner
data a: number
data b: number

spec outer
uses i: inner
  -> with a: i.b
  -> with b: i.a
"#;
    let cycle = document::planning_cycle(code);
    assert_eq!(cycle.data, ["i.a", "i.b"]);
    assert_eq!(
        cycle
            .sites
            .iter()
            .map(|at| &code[at.start..at.end])
            .collect::<Vec<_>>(),
        ["with a: i.b", "with b: i.a"]
    );
}

// --- The outcome of a rule does not depend on what was evaluated before it ---

/// The value of `outcome`, or its violations in order: `path?` for missing data, the
/// message of a veto and the requirement of any other violation.
fn described(outcome: &Outcome) -> String {
    let violations = outcome.violations();
    if violations.is_empty() {
        return outcome.format().expect("scalar value").to_owned();
    }
    violations
        .iter()
        .map(|source| match source.requirement {
            Requirement::Present => format!("{}?", source.path),
            Requirement::Stated => source.message.clone().expect("veto message"),
            _ => format!("{} {:?}", source.path, source.requirement),
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// Everything a caller can read of `outcome`.
fn everything(outcome: &Outcome) -> impl PartialEq + std::fmt::Debug {
    (
        outcome.format().map(str::to_owned),
        outcome.violations(),
        outcome.open().paths(),
        outcome.explain().to_string(),
    )
}

/// Every rule of `spec` gives the same outcome read alone, after the rules before it
/// and after the rules behind it.
fn assert_order_independent(engine: &mut Engine, spec: &str, data: &Data) -> usize {
    let plan = engine
        .plan(spec)
        .unwrap_or_else(|error| panic!("{spec}: {error}"));
    let answer = || {
        plan.evaluate("2026", "2026", data.clone())
            .unwrap_or_else(|error| panic!("{spec}: {error}"))
    };
    let rules = plan.show("2026").expect("show").declaration.rules.clone();
    let forward = answer();
    let backward = answer();
    for rule in rules.iter().rev() {
        everything(&backward[rule.name.as_str()]);
    }
    for rule in &rules {
        let name = rule.name.as_str();
        let alone = everything(&answer()[name]);
        assert_eq!(everything(&forward[name]), alone, "{spec}.{name} {data:?}");
        assert_eq!(everything(&backward[name]), alone, "{spec}.{name} {data:?}");
    }
    rules.len()
}

/// The rules of `spec` have the outcomes `expected`, in any order of reading.
fn assert_outcomes(code: &str, spec: &str, data: Data, expected: &[(&str, &str)]) {
    let mut engine = load_ok(code);
    assert_order_independent(&mut engine, spec, &data);
    for (rule, outcome) in expected {
        let answer = engine
            .evaluate(spec, "2026", "2026", data.clone())
            .unwrap_or_else(|error| panic!("{spec} {data:?}: {error}"));
        assert_eq!(
            described(&answer[*rule]),
            *outcome,
            "{spec}.{rule} {data:?}"
        );
    }
}

/// Every spec of the repository's example workspaces, with no data.
#[test]
fn evaluation_order_does_not_change_the_examples() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut checked = 0;
    for dir in [
        "../cli/tests/integrations/examples",
        "../cli/documentation/mcp/examples",
        "benches/specs",
        "tests/fixtures/explain",
    ] {
        let mut files = std::fs::read_dir(root.join(dir))
            .expect("example directory")
            .map(|entry| entry.expect("directory entry").path())
            .filter(|path| path.extension().is_some_and(|ext| ext == "lemma"))
            .filter(|path| !path.ends_with("12_registry_references.lemma"))
            .collect::<Vec<_>>();
        files.sort();
        for path in files {
            let code = std::fs::read_to_string(&path).expect("example source");
            let mut engine = Engine::new();
            engine
                .load(code.as_str())
                .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
            let specs = engine
                .specs()
                .filter(|spec| spec.repository.is_none())
                .map(|spec| spec.declaration.name.clone())
                .collect::<std::collections::BTreeSet<_>>();
            for spec in specs {
                checked += assert_order_independent(&mut engine, &spec, &data! {});
            }
        }
    }
    assert!(checked > 0);
}

/// Cross-instance shapes: deferred bindings into imports and rows, nested imports,
/// spec-written rows and a bound global.
#[test]
fn evaluation_order_does_not_change_outcomes_across_instances() {
    let code = r#"
spec inner
data x: number
rule total: x * 2

spec middle
uses j: inner
data y: number
rule combined: j.total + y

spec outer
data base: number
data extra: number
data mode: text
rule rate: base + extra
uses i: inner
  -> with x: rate
uses m: middle
  -> with j.x: base
  -> with y: extra
rule result: 0
  unless mode is "use" then i.total
rule direct: i.total
rule nested: m.combined
rule deep: m.j.total

spec item
data bonus: number
rule doubled: bonus * 2

spec lists
uses item
data base: number
rule extra: base + 1
data items: item list
  -> with bonus: extra
  -> with bonus: 3
rule first_bonus: (items -> first).bonus
rule last_doubled: (items -> last).doubled
rule total: items -> sum items.doubled
rule many: items -> count

global spec scales
data factor: number

spec reader
uses scales
data amount: number
rule scaled: amount * scales.factor

spec provider
uses r: reader
  -> with amount: 2
  -> with scales.factor: 3
rule result: r.scaled
"#;
    for (spec, data, expected) in [
        (
            "outer",
            data! {},
            &[
                ("rate", "base?, extra?"),
                ("result", "mode?"),
                ("direct", "base?, extra?"),
                ("nested", "base?, extra?"),
                ("deep", "base?"),
            ][..],
        ),
        (
            "outer",
            data! {"base": 2},
            &[
                ("rate", "extra?"),
                ("result", "mode?"),
                ("direct", "extra?"),
                ("nested", "extra?"),
                ("deep", "4"),
            ],
        ),
        (
            "outer",
            data! {"base": 2, "extra": 3},
            &[
                ("rate", "5"),
                ("result", "mode?"),
                ("direct", "10"),
                ("nested", "7"),
                ("deep", "4"),
            ],
        ),
        (
            "outer",
            data! {"base": 2, "extra": 3, "mode": "use"},
            &[
                ("result", "10"),
                ("direct", "10"),
                ("nested", "7"),
                ("deep", "4"),
            ],
        ),
        (
            "outer",
            data! {"mode": "skip"},
            &[("result", "0"), ("direct", "base?, extra?")],
        ),
        (
            "lists",
            data! {},
            &[
                ("first_bonus", "base?"),
                ("last_doubled", "6"),
                ("total", "base?"),
                ("many", "2"),
            ],
        ),
        (
            "lists",
            data! {"base": 4},
            &[
                ("first_bonus", "5"),
                ("last_doubled", "6"),
                ("total", "16"),
                ("many", "2"),
            ],
        ),
        ("provider", data! {}, &[("result", "6")]),
    ] {
        assert_outcomes(code, spec, data, expected);
    }
}

/// Key scans and row-returning commands over spec-written rows whose key or field is a
/// deferred binding to a rule.
#[test]
fn evaluation_order_does_not_change_outcomes_over_keyed_rows() {
    let code = r#"
spec item
data code: text
data price: number
rule doubled: price * 2

spec shop
uses item
data base: number
rule first_code: "a"
rule second_price: base + 1
data items: item list
  -> with code: first_code, price: 1
  -> with code: "b", price: second_price
rule by_key: (items -> key code -> find "b").price
rule keyed: items -> key code -> count
rule head: (items -> first).doubled
rule tail: (items -> last).price
rule many: items -> count
rule cheap: items -> where items.price < 5 -> count
"#;
    for (data, by_key, cheap) in [(data! {}, "base?", "base?"), (data! {"base": 4}, "5", "1")] {
        assert_outcomes(
            code,
            "shop",
            data,
            &[
                ("by_key", by_key),
                ("keyed", "2"),
                ("head", "2"),
                ("tail", by_key),
                ("many", "2"),
                ("cheap", cheap),
            ],
        );
    }
}

/// Key scans over run-data rows: a missing key ends the scan; a keyed list's own index
/// serves a `find` without a scan.
#[test]
fn evaluation_order_does_not_change_outcomes_over_run_data_rows() {
    let code = r#"
spec item
data code: text
data price: number

spec shop
uses item
data items: item list
data stock: item list
  -> key code
rule by_key: (items -> key code -> find "c").price
rule indexed: (stock -> find "c").price
rule cheapest: items -> min items.price
"#;
    let complete = data! {
        "items": [{"code": "a", "price": 1}, {"code": "c", "price": 3}],
        "stock": [{"code": "a", "price": 1}, {"code": "c", "price": 3}],
    };
    let gap = data! {
        "items": [{"code": "a", "price": 1}, {"price": 2}, {"code": "c", "price": 3}],
        "stock": [{"code": "a", "price": 1}, {"code": "c", "price": 3}],
    };
    for (data, by_key) in [(complete, "3"), (gap, "items.2.code?")] {
        assert_outcomes(
            code,
            "shop",
            data,
            &[("by_key", by_key), ("indexed", "3"), ("cheapest", "1")],
        );
    }
}

/// A nested instance's field bound to a rule of the evaluated spec, read through two hops
/// and through a rule of the middle instance.
#[test]
fn evaluation_order_does_not_change_outcomes_through_nested_bindings() {
    let code = r#"
spec inner
data x: number
rule total: x * 2

spec middle
uses j: inner
data y: number
rule combined: j.total + y

spec outer
data base: number
rule rate: base + 1
uses m: middle
  -> with j.x: rate
  -> with y: 4
rule deep: m.j.total
rule nested: m.combined
rule direct: m.j.x
"#;
    assert_outcomes(
        code,
        "outer",
        data! {},
        &[("deep", "base?"), ("nested", "base?"), ("direct", "base?")],
    );
    assert_outcomes(
        code,
        "outer",
        data! {"base": 2},
        &[("deep", "6"), ("nested", "10"), ("direct", "3")],
    );
}

/// An `and` after a false operand, a sum after a veto, and the scale a rule reads.
#[test]
fn evaluation_order_does_not_change_outcomes_where_guards_skip_work() {
    let code = r#"
spec s
data off: boolean
data unused_flag: boolean
data spare: number
data per_usd: number
rule blocked: veto "no"
rule cut: blocked - spare
rule gate: off and unused_flag
rule rate: per_usd * 2
data money: measure
  -> unit eur: 1
  -> unit usd: rate
rule total: 10 usd as eur
"#;
    for (data, rule, expected) in [
        (data! {}, "cut", "no, spare?"),
        (data! {"spare": 3}, "cut", "no"),
        (data! {"off": false}, "gate", "false"),
        (data! {"off": true}, "gate", "unused_flag?"),
        (data! {"per_usd": 4}, "total", "80 eur"),
        (data! {}, "total", "per_usd?"),
    ] {
        assert_outcomes(code, "s", data, &[(rule, expected)]);
    }
}

/// `-> effective` pins: a data pin and a rule pin, in the evaluated spec and inside a used
/// spec, and a pin checked against an options rule.
#[test]
fn evaluation_order_does_not_change_outcomes_through_pins() {
    let code = r#"
spec rate 2020-01-01
data base: number
rule amount: base * 2

spec rate 2023-01-01
data base: number
rule amount: base * 3

spec holder
data when: date
rule chosen: when
uses by_data: rate
  -> effective when
  -> with base: 5
uses by_rule: rate
  -> effective chosen
  -> with base: 7
rule from_data: by_data.amount
rule from_rule: by_rule.amount

spec outer
uses h: holder
rule nested: h.from_rule + h.from_data

spec checked
data dates: date list
rule offered: dates
data when: date
  -> options offered
uses by_data: rate
  -> effective when
  -> with base: 5
rule from_data: by_data.amount
"#;
    let day = |date: &str| InputValue::Date(date.into());
    for (spec, data, expected) in [
        (
            "holder",
            data! {"when": day("2021-06-01")},
            &[("from_data", "10"), ("from_rule", "14")][..],
        ),
        (
            "holder",
            data! {"when": day("2024-06-01")},
            &[("from_data", "15"), ("from_rule", "21")],
        ),
        (
            "holder",
            data! {},
            &[("from_data", "when?"), ("from_rule", "when?")],
        ),
        (
            "outer",
            data! {"h.when": day("2021-06-01")},
            &[("nested", "24")],
        ),
        ("outer", data! {}, &[("nested", "h.when?")]),
        (
            "checked",
            data! {"dates": [day("2021-06-01"), day("2024-06-01")], "when": day("2021-06-01")},
            &[("from_data", "10")],
        ),
        (
            "checked",
            data! {"dates": [day("2021-06-01"), day("2024-06-01")], "when": day("2022-06-01")},
            &[("from_data", "when Options")],
        ),
        (
            "checked",
            data! {"dates": [day("2021-06-01"), day("2024-06-01")]},
            &[("from_data", "when?")],
        ),
    ] {
        assert_outcomes(code, spec, data, expected);
    }
}

/// An undecided condition of a row's rule keeps both arms live.
#[test]
fn evaluation_order_does_not_change_outcomes_of_rows_that_miss_data() {
    let code = r#"
spec item
data a: number
data b: number
data flag: boolean
rule chosen: a * 2
  unless flag then b + 1

spec order
uses item
data items: item list
rule first_chosen: (items -> first).chosen
rule total: items -> sum items.chosen
"#;
    for (data, first, total, open) in [
        (
            data! {"items": [{}]},
            "items.1.flag?",
            "items.1.flag?",
            &["items.1.a", "items.1.b", "items.1.flag"][..],
        ),
        (
            data! {"items": [{"a": 1}, {"flag": true}]},
            "items.1.flag?",
            "items.1.flag?, items.2.b?",
            &["items.1.b", "items.1.flag", "items.2.b"],
        ),
        (
            data! {"items": [{"flag": false, "a": 2}, {"b": 3}]},
            "4",
            "items.2.flag?",
            &["items.2.a", "items.2.flag"],
        ),
    ] {
        let answer = load_ok(code)
            .evaluate("order", "2026", "2026", data.clone())
            .unwrap();
        let mut paths = answer["total"].open().paths();
        paths.sort();
        assert_eq!(paths, open, "{data:?}");
        assert_outcomes(
            code,
            "order",
            data,
            &[("first_chosen", first), ("total", total)],
        );
    }
}

#[test]
fn evaluation_order_does_not_change_outcomes_of_logic_and_arithmetic() {
    let code = r#"
spec s
data x: number
data y: number
data m: boolean
data n: boolean
data code: text
rule shared: false
  unless x > 5 or y > 5 then true
  unless m then x > 5
rule both: m and n
rule either: m or n
rule fold: x + y * 2 - x / y
rule quotient: x / y
rule guarded: veto "no"
rule after_veto: guarded + x
rule chosen: "none"
  unless code is "NL" then "Netherlands"
  unless code is "BE" then "Belgium"
rule from_rules: fold + quotient
rule negated: not m
"#;
    const RULES: [&str; 10] = [
        "shared",
        "both",
        "either",
        "fold",
        "quotient",
        "guarded",
        "after_veto",
        "chosen",
        "from_rules",
        "negated",
    ];
    let cases = [
        (
            data! {},
            [
                "m?", "m?, n?", "m?, n?", "x?, y?", "x?, y?", "no", "no, x?", "code?", "x?, y?",
                "m?",
            ],
        ),
        (
            data! {"x": 10},
            [
                "m?", "m?, n?", "m?, n?", "y?", "y?", "no", "no", "code?", "y?", "m?",
            ],
        ),
        (
            data! {"x": 1},
            [
                "m?", "m?, n?", "m?, n?", "y?", "y?", "no", "no", "code?", "y?", "m?",
            ],
        ),
        (
            data! {"x": 1, "y": 0},
            [
                "m?",
                "m?, n?",
                "m?, n?",
                "fold DivisorNotZero",
                "quotient DivisorNotZero",
                "no",
                "no",
                "code?",
                "fold DivisorNotZero, quotient DivisorNotZero",
                "m?",
            ],
        ),
        (
            data! {"x": 3, "y": 4, "m": true, "n": false, "code": "BE"},
            [
                "false", "false", "true", "10.25", "0.75", "no", "no", "Belgium", "11", "false",
            ],
        ),
        (
            data! {"x": 3, "y": 4, "m": false, "n": true, "code": "DE"},
            [
                "false", "false", "true", "10.25", "0.75", "no", "no", "none", "11", "true",
            ],
        ),
        (
            data! {"m": true},
            [
                "x?", "n?", "true", "x?, y?", "x?, y?", "no", "no, x?", "code?", "x?, y?", "false",
            ],
        ),
        (
            data! {"n": false},
            [
                "m?", "false", "m?", "x?, y?", "x?, y?", "no", "no, x?", "code?", "x?, y?", "m?",
            ],
        ),
        (
            data! {"code": "NL"},
            [
                "m?",
                "m?, n?",
                "m?, n?",
                "x?, y?",
                "x?, y?",
                "no",
                "no, x?",
                "Netherlands",
                "x?, y?",
                "m?",
            ],
        ),
    ];
    for (data, outcomes) in cases {
        let expected = RULES.into_iter().zip(outcomes).collect::<Vec<_>>();
        assert_outcomes(code, "s", data, &expected);
    }
}
