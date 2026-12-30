use super::*;
use crate::runtime::{
    eval::{
        cells::{frame_instance, instance_path, num_of, path_segments},
        heap::{Cell, Req},
        outcome::Outcome,
        query::machine::RequiredKeys,
        request::ReqVal,
    },
    math::rationals::{from_i64, small_integer},
};
use crate::runtime::{ExecutionPlan, Input, LoadError, RequestError, Segment};

const RETURN: &str = "spec tax
data income: number
rule net: income * 80%

spec annual_return
uses local_tax: tax
uses federal_tax: tax -> with income: local_tax.net
rule intermediate: local_tax.net
rule result: federal_tax.net";

fn artifact(text: &str) -> Result<Artifact, Error> {
    compile(
        "return.lemma",
        text,
        Selection {
            book: None,
            name: "annual_return",
            instant: 0,
        },
        &ResourceLimits::representation(),
    )
}
fn load(a: Artifact) -> ExecutionPlan {
    match a.load() {
        Ok(p) => p,
        Err(LoadError::Rejected(rs)) => panic!(
            "Core rejection: {:?}",
            rs.iter()
                .map(|r| (&r.span, std::mem::discriminant(&r.report.reason)))
                .collect::<Vec<_>>()
        ),
        Err(e) => panic!("{e:?}"),
    }
}

fn label(plan: &ExecutionPlan, name: &str) -> usize {
    let key = plan.key(&[Segment::Member(name.into())]).expect("rule");
    let [crate::runtime::eval::heap::Seg::Label(l)] = key.as_slice() else {
        panic!("expected a rule label")
    };
    *l
}

fn income(alias: &str) -> [Segment; 2] {
    [
        Segment::Application(alias.into()),
        Segment::Member("income".into()),
    ]
}

#[test]
fn result_paths_follow_each_tax_instance_and_propagate_missing_income() {
    let plan = load(artifact(RETURN).expect("tax rules"));
    let mut input = Input::default();
    input.supply(
        plan.key(&income("local_tax")).expect("income"),
        ReqVal::Num(from_i64(100)),
    );
    let mut answer = plan.evaluate(input).expect("tax calculation");
    for (path, want) in [
        (vec![Segment::Member("result".into())], 64),
        (income("local_tax").to_vec(), 100),
        (income("federal_tax").to_vec(), 80),
        (
            vec![
                Segment::Member("federal_tax".into()),
                Segment::Member("net".into()),
            ],
            64,
        ),
    ] {
        let Some(Outcome::Val(id)) = answer.outcome_at(&path).unwrap() else {
            panic!("expected tax value at {path:?}")
        };
        assert_eq!(
            small_integer(&num_of(answer.heap(), id).expect("number")),
            Some(want)
        );
    }
    let mut open = plan.evaluate(Input::default()).expect("missing income");
    let Some(Outcome::Violation(missing)) = open.outcome_at(&income("local_tax")).unwrap() else {
        panic!("missing local income")
    };
    assert!(
        matches!(open.outcome_at(&income("federal_tax")).unwrap(), Some(Outcome::Violation(id)) if id == missing)
    );
}

#[test]
fn successive_tax_uses() {
    check_return(load(artifact(RETURN).expect("compile tax rules")));
}

fn check_return(plan: ExecutionPlan) {
    let intermediate = label(&plan, "intermediate");
    let result = label(&plan, "result");
    let key = || plan.key(&income("local_tax")).expect("open income");
    for (n, first, second) in [(100, 80, 64), (50, 40, 32), (100, 80, 64)] {
        let mut input = Input::default();
        input.supply(key(), ReqVal::Num(from_i64(n)));
        let mut answer = plan.evaluate(input).expect("income");
        for (rule, want) in [(intermediate, first), (result, second)] {
            let Some(Outcome::Val(v)) = answer.outcome(rule) else {
                panic!("net amount")
            };
            assert_eq!(
                small_integer(&num_of(answer.heap(), v).expect("number")),
                Some(want)
            );
        }
        let trace = answer.trace(result).unwrap().expect("named trace");
        for name in ["local_tax", "federal_tax"] {
            assert!(trace.iter().any(|entry| entry.identity.name == "tax"
                && trace.instance(entry) == [Segment::Application(name.into())]
                && entry
                    .origins
                    .iter()
                    .any(|o| o.declaration == "net" && o.span.file == "return.lemma")));
        }
        let steps = answer.explain(result).unwrap().expect("explain result");
        for name in ["local_tax", "federal_tax"] {
            assert!(steps.iter().any(|e| {
                let h = answer.heap();
                let path = instance_path(h, frame_instance(h, e.place.frame));
                plan.caller_path(&path_segments(h, path))
                    == Some(vec![Segment::Application(name.into())])
            }));
        }
    }
    let mut open = plan.evaluate(Input::default()).expect("no data");
    let Some(Outcome::Violation(v)) = open.outcome(result) else {
        panic!("required income")
    };
    let heap = open.heap();
    let &[source] = heap.sources_of(v) else {
        panic!("one source")
    };
    let Cell::Source(subject, Req::Present) = heap.cells[source] else {
        panic!("missing income")
    };
    let Cell::Subject(path, Some(l), _) = heap.cells[subject] else {
        panic!("missing subject")
    };
    let mut segments = path_segments(heap, path);
    segments.push(crate::runtime::eval::heap::Seg::Label(l));
    assert_eq!(
        plan.caller_path(&segments).expect("named input"),
        income("local_tax")
    );
    let (needed, known) = open.query(result).unwrap().expect("query");
    assert!(needed.spells(&key()));
    assert!(!known.spells(&key()));
    let Some(RequiredKeys::Keys(keys)) = open.required(result).unwrap() else {
        panic!("finite inputs")
    };
    assert_eq!(keys.len(), 1);
    assert_eq!(
        plan.caller_path(&path_segments(open.heap(), keys[0]))
            .expect("income"),
        income("local_tax")
    );
    let mut sealed = Input::default();
    sealed.supply(
        plan.key(&income("federal_tax")).expect("bound income"),
        ReqVal::Num(from_i64(100)),
    );
    assert!(matches!(plan.evaluate(sealed), Err(RequestError::Intake)));
}

fn integer(answer: &crate::runtime::Answer, label: usize) -> i128 {
    let Some(Outcome::Val(id)) = answer.outcome(label) else {
        panic!("expected a number")
    };
    small_integer(&num_of(answer.heap(), id).expect("numeric result")).expect("whole amount")
}

#[test]
fn rejects_dependency_and_import_cycles() {
    for source in [
        "spec annual_return\nrule subtotal: result + 1\nrule result: subtotal * 2",
        "spec annual_return\nuses recursive_tax: annual_return",
        &RETURN.replace("income: local_tax.net", "income: federal_tax.net"),
    ] {
        match artifact(source) {
            Err(Error::Cycle(spans)) => assert!(spans
                .iter()
                .all(|s| s.start < s.end && s.end <= source.len())),
            Err(e) => panic!("unexpected error {e:?}"),
            Ok(_) => panic!("accepted a cycle"),
        }
    }
}

#[test]
fn rejects_unknown_names_duplicate_bindings_and_invalid_arithmetic() {
    for text in [
        RETURN.replace("local_tax.net", "local_tax.gross"),
        RETURN.replace("income: local_tax.net", "income: 3 -> with income: 5"),
        RETURN.replace("income * 80%", "income + 80%"),
        RETURN.replace("income: local_tax.net", "net: 13"),
    ] {
        match artifact(&text) {
            Err(Error::Source(issue)) => {
                let at = issue.source.unwrap();
                assert!(at.start < at.end && at.end <= text.len())
            }
            Err(e) => panic!("unexpected error {e:?}"),
            Ok(_) => panic!("accepted invalid calculation"),
        }
    }
}

#[test]
fn siblings_keep_independent_data_and_fallbacks() {
    let source = RETURN
        .replace("income: number", "income: 12.5")
        .replace(" -> with income: local_tax.net", "");
    let plan = load(artifact(&source).expect("separate incomes"));
    let mut input = Input::default();
    input.supply(
        plan.key(&income("local_tax")).expect("local"),
        ReqVal::Num(from_i64(100)),
    );
    let answer = plan.evaluate(input).expect("local income");
    assert_eq!(integer(&answer, label(&plan, "intermediate")), 80);
    assert_eq!(integer(&answer, label(&plan, "result")), 10);
}

#[test]
fn pin_selects_the_subtree_only() {
    let source = "spec rate
rule percent_due: 20%
spec rate 2022-01-01
rule percent_due: 25%
spec tax
uses tariff: rate
rule due: 100 * tariff.percent_due
spec annual_return
uses prior: tax 2021
uses current_tax: tax
rule previous_due: prior.due
rule current_due: current_tax.due";
    let p = load(
        compile(
            "rates.lemma",
            source,
            Selection {
                book: None,
                name: "annual_return",
                instant: 63_839_664_000_000_000,
            },
            &ResourceLimits::representation(),
        )
        .expect("selected versions"),
    );
    let answer = p.evaluate(Input::default()).expect("taxes");
    assert_eq!(integer(&answer, label(&p, "previous_due")), 20);
    assert_eq!(integer(&answer, label(&p, "current_due")), 25);
}

#[test]
fn qualified_import_resolves_the_selected_book() {
    let text="book national\nspec tax\nrule due: 15\nbook regional\nspec tax\nrule due: 12\nspec annual_return\nuses base_tax: national tax\nuses extra_tax: tax\nrule result: base_tax.due + extra_tax.due";
    let plan = load(
        compile(
            "tax.lemma",
            text,
            Selection {
                book: Some("regional"),
                name: "annual_return",
                instant: 0,
            },
            &ResourceLimits::representation(),
        )
        .expect("qualified tax"),
    );
    assert_eq!(
        integer(
            &plan.evaluate(Input::default()).expect("tax"),
            label(&plan, "result")
        ),
        27
    );
}

const READER: &str = "LEMMA_ARTIFACT_READER";

fn read_plan() -> Option<ExecutionPlan> {
    use std::io::Read;
    std::env::var_os(READER)?;
    let mut bytes = Vec::new();
    std::io::stdin()
        .read_to_end(&mut bytes)
        .expect("artifact input");
    Some(load_saved(&bytes))
}

fn check_in_child(test: &str, bytes: &[u8]) {
    use std::{
        io::Write,
        process::{Command, Stdio},
    };
    let mut child = Command::new(std::env::current_exe().expect("test executable"))
        .args(["--exact", test, "--nocapture"])
        .env(READER, "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("start reader");
    child
        .stdin
        .take()
        .expect("pipe")
        .write_all(bytes)
        .expect("send artifact");
    let result = child.wait_with_output().expect("wait for reader");
    assert!(result.status.success());
    assert!(String::from_utf8_lossy(&result.stdout).contains("checked loaded artifact"));
}

#[test]
fn saved_return_runs_in_fresh_process() {
    if let Some(plan) = read_plan() {
        assert_eq!(plan.sources().definitions[0].identity.name, "annual_return");
        assert_eq!(plan.sources().program.file, "return.lemma");
        check_return(plan);
        println!("checked loaded artifact");
        return;
    }
    let encode = || {
        artifact(RETURN)
            .expect("taxes")
            .into_bytes()
            .expect("encode")
    };
    let bytes = encode();
    assert_eq!(bytes, encode());
    check_in_child(
        "compiler::tests::saved_return_runs_in_fresh_process",
        &bytes,
    );
}

#[test]
fn nested_inputs_are_requested_only_from_the_consumed_applicant() {
    const PARENTS: &str = "
spec applicant
uses earnings: income
rule available: earnings.net
spec annual_return
uses lead: applicant
uses partner: applicant
rule result: lead.available";
    for (fields, expr) in [
        (vec!["salary"], "salary"),
        (vec!["salary", "bonus"], "salary + bonus"),
    ] {
        let mut text = "spec income\n".to_owned();
        for field in &fields {
            text.push_str(&format!("data {field}: number\n"));
        }
        text.push_str(&format!("rule net: {expr}{PARENTS}"));
        let bytes = artifact(&text)
            .expect("nested uses")
            .into_bytes()
            .expect("encode");
        let p = ExecutionPlan::from_bytes(&bytes, bytes.len()).expect("admit nested uses");
        let result = label(&p, "result");
        let path = |alias: &str, name: &str| {
            vec![
                Segment::Application(alias.into()),
                Segment::Application("earnings".into()),
                Segment::Member(name.into()),
            ]
        };
        let mut empty = p.evaluate(Input::default()).expect("empty request");
        let (needed, known) = empty.query(result).unwrap().expect("dependency query");
        let Some(Outcome::Violation(v)) = empty.outcome(result) else {
            panic!("missing income")
        };
        let h = empty.heap();
        let actual: Vec<_> = h
            .sources_of(v)
            .iter()
            .map(|&id| {
                let Cell::Source(subject, Req::Present) = h.cells[id] else {
                    panic!("required input")
                };
                let Cell::Subject(k, Some(l), _) = h.cells[subject] else {
                    panic!("income subject")
                };
                let mut raw = path_segments(h, k);
                raw.push(crate::runtime::eval::heap::Seg::Label(l));
                p.caller_path(&raw).expect("full use chain")
            })
            .collect();
        assert_eq!(
            actual,
            fields
                .iter()
                .map(|name| path("lead", name))
                .collect::<Vec<_>>()
        );
        let mut input = Input::default();
        for field in &fields {
            let key = p.key(&path("lead", field)).expect("lead input");
            assert!(needed.spells(&key));
            assert!(!known.spells(&key));
            assert!(!needed.spells(&p.key(&path("partner", field)).expect("partner input")));
            input.supply(key, ReqVal::Num(from_i64(50)));
        }
        let answer = p.evaluate(input).expect("lead income");
        assert_eq!(integer(&answer, result), 50 * fields.len() as i128);
    }
}

#[test]
fn nested_row_inputs_keep_their_positions() {
    let source = "spec address
data postcode: number
spec employee
data salary: number
uses address
rule contribution: salary + address.postcode
spec annual_return
uses employee
data staff: employee list
rule result: staff -> sum contribution";
    let compiled = artifact(source).expect("staff calculation");
    let bytes = compiled.into_bytes().expect("save staff");
    let p = load_saved(&bytes);
    let result = label(&p, "result");
    let field = |i, address: bool| {
        let mut path = vec![Segment::Member("staff".into()), Segment::Position(i)];
        if address {
            path.push(Segment::Application("address".into()))
        }
        path.push(Segment::Member(
            if address { "postcode" } else { "salary" }.into(),
        ));
        path
    };
    for (salary, postcode) in [(false, false), (true, false), (false, true), (true, true)] {
        let mut input = Input::default();
        input.supply(
            p.key(&[Segment::Member("staff".into())]).expect("staff"),
            ReqVal::Rows(2),
        );
        for (i, address, n) in [
            (1, false, 100),
            (1, true, 1011),
            (2, false, 200),
            (2, true, 3011),
        ] {
            if (i == 1 && !address && !salary) || (i == 2 && address && !postcode) {
                continue;
            }
            input.supply(
                p.key(&field(i, address)).expect("row path"),
                ReqVal::Num(from_i64(n)),
            );
        }
        let mut answer = p.evaluate(input).expect("row input");
        for (i, address, expected) in [
            (1, true, Some(1011)),
            (2, true, postcode.then_some(3011)),
            (1, false, salary.then_some(100)),
            (2, false, Some(200)),
        ] {
            match (answer.outcome_at(&field(i, address)).unwrap(), expected) {
                (Some(Outcome::Val(id)), Some(n)) => assert_eq!(
                    small_integer(&num_of(answer.heap(), id).expect("number")),
                    Some(n)
                ),
                (Some(Outcome::Violation(_)), None) => {}
                _ => panic!("unexpected field for row {i}"),
            }
        }
        if salary && postcode {
            assert_eq!(integer(&answer, result), 4322);
            continue;
        }
        let Some(Outcome::Violation(v)) = answer.outcome(result) else {
            panic!("missing fields")
        };
        let h = answer.heap();
        let actual: Vec<_> = h
            .sources_of(v)
            .iter()
            .map(|&id| {
                let Cell::Source(subject, Req::Present) = h.cells[id] else {
                    panic!("required field")
                };
                let Cell::Subject(k, Some(l), _) = h.cells[subject] else {
                    panic!("row member")
                };
                let mut raw = path_segments(h, k);
                raw.push(crate::runtime::eval::heap::Seg::Label(l));
                p.caller_path(&raw).expect("row key")
            })
            .collect();
        let expected: Vec<_> = [(!salary, field(1, false)), (!postcode, field(2, true))]
            .into_iter()
            .filter_map(|(missing, key)| missing.then_some(key))
            .collect();
        assert_eq!(actual, expected);
        let mapped: Vec<_> = answer
            .violations(result)
            .unwrap()
            .expect("ordered sources")
            .into_iter()
            .map(|s| s.path)
            .collect();
        assert_eq!(mapped, expected);
        let (needed, _) = answer.query(result).unwrap().expect("needed row inputs");
        for key in expected {
            assert!(needed.spells(&p.key(&key).expect("row input")))
        }
    }
}

fn load_saved(bytes: &[u8]) -> ExecutionPlan {
    match ExecutionPlan::from_bytes(bytes, bytes.len()) {
        Ok(plan) => plan,
        Err(crate::runtime::CodecError::Admission(LoadError::Rejected(rs))) => panic!(
            "row admission: {:?}",
            rs.iter()
                .map(|r| (&r.span, std::mem::discriminant(&r.report.reason)))
                .collect::<Vec<_>>()
        ),
        Err(e) => panic!("{e:?}"),
    }
}

#[test]
fn configured_rows_inherit_the_binding_and_own_their_descendant() {
    let source = "spec address
data allowance: number
spec employee
data salary: number
data employer_rate: ratio
uses address
rule contribution: salary * employer_rate + address.allowance
spec annual_return
data rate: ratio
uses template: employee -> with employer_rate: rate
data staff: template list -> add template, template
rule result: staff -> sum contribution
rule original: template.contribution
rule repeated: result + result";
    let compiled = artifact(source).expect("configured staff");
    let bytes = compiled.into_bytes().expect("save configured rows");
    let p = load_saved(&bytes);
    let result = label(&p, "result");
    let staff = || Segment::Member("staff".into());
    let path = |i| {
        if i == 0 {
            vec![Segment::Application("template".into())]
        } else {
            vec![staff(), Segment::Position(i)]
        }
    };
    let mut empty = Input::default();
    empty.supply(p.key(&[staff()]).expect("staff"), ReqVal::Rows(0));
    let mut empty = p.evaluate(empty).expect("empty replacement");
    assert_eq!(integer(&empty, result), 0);
    let (needed, _) = empty.query(result).unwrap().expect("empty staff query");
    assert!(!needed.spells(&p.key(&[Segment::Member("rate".into())]).expect("rate")));
    let request = |replacement: bool| {
        let mut input = Input::default();

        for (i, salary, allowance) in [(0, 500, 40), (1, 100, 10), (2, 200, 20)] {
            let mut pay = path(i);
            pay.push(Segment::Member("salary".into()));
            input.supply(p.key(&pay).expect("salary"), ReqVal::Num(from_i64(salary)));
            let mut address = path(i);
            address.extend([
                Segment::Application("address".into()),
                Segment::Member("allowance".into()),
            ]);
            input.supply(
                p.key(&address).expect("local address"),
                ReqVal::Num(from_i64(allowance)),
            );
        }
        if replacement {
            input.supply(p.key(&[staff()]).expect("staff"), ReqVal::Rows(2));
        }
        input
    };
    for replace in [true, false] {
        let mut partial = request(replace);
        let mut address = path(2);
        address.extend([
            Segment::Application("address".into()),
            Segment::Member("allowance".into()),
        ]);
        let mut salary = path(1);
        salary.push(Segment::Member("salary".into()));
        let missing = [salary, address];
        partial.entries.retain(|&(k, _)| {
            !missing.contains(&p.caller_path(&partial.paths[k]).expect("row path"))
        });
        partial.supply(
            p.key(&[Segment::Member("rate".into())]).expect("rate"),
            ReqVal::Ratio(
                from_i64(20),
                crate::runtime::eval::request::RatioUnit::Percent,
            ),
        );
        let mut answer = p.evaluate(partial).expect("partial rows");
        assert_eq!(integer(&answer, label(&p, "original")), 140);
        assert_eq!(
            answer
                .violations(result)
                .unwrap()
                .expect("missing fields")
                .into_iter()
                .map(|s| s.path)
                .collect::<Vec<_>>(),
            missing
        );
        let (needed, _) = answer
            .query(result)
            .unwrap()
            .expect("configured row dependencies");
        for key in missing {
            assert!(needed.spells(&answer.key(&key).expect("delivered key")));
        }
        let mut input = request(replace);
        input.supply(
            p.key(&[Segment::Member("rate".into())]).expect("rate"),
            ReqVal::Ratio(
                from_i64(20),
                crate::runtime::eval::request::RatioUnit::Percent,
            ),
        );
        let filled = p.evaluate(input).expect("configured rows");
        assert_eq!(integer(&filled, result), 90);
        assert_eq!(integer(&filled, label(&p, "original")), 140);
        assert_eq!(integer(&filled, label(&p, "repeated")), 180);
        let named = [
            staff(),
            Segment::Position(1),
            Segment::Member("salary".into()),
        ];
        let actual = filled.key(&named).expect("delivered row");
        assert_eq!(p.caller_path(&actual).expect("caller key"), named);
        assert_eq!(actual.len(), if replace { 3 } else { 2 });
        let input = request(replace);
        let mut answer = p.evaluate(input).expect("shared rate is missing");
        let (needed, _) = answer.query(result).unwrap().expect("shared input");
        assert!(needed.spells(&p.key(&[Segment::Member("rate".into())]).expect("rate")));
        assert!(p
            .key(&[
                staff(),
                Segment::Position(1),
                Segment::Member("employer_rate".into())
            ])
            .is_none());
    }
}

#[test]
fn arithmetic_and_forward_references_survive_storage() {
    let source = "spec annual_return
rule result: (gross - credit) / 2 + surcharge
rule surcharge: gross * 25%
data credit: 12.50
data gross: 75";
    let p = load_saved(
        &artifact(source)
            .expect("arithmetic")
            .into_bytes()
            .expect("save"),
    );
    let answer = p.evaluate(Input::default()).expect("fallback amounts");
    assert_eq!(integer(&answer, label(&p, "result")), 50);
}

#[test]
fn selected_version_is_inclusive_and_missing_versions_are_errors() {
    let source="spec annual_return 2024-01-01\nrule amount: 40\nspec annual_return 2025-01-01\nrule amount: 50";
    let select = |instant| {
        compile(
            "annual.lemma",
            source,
            Selection {
                book: None,
                name: "annual_return",
                instant,
            },
            &ResourceLimits::representation(),
        )
    };
    assert!(matches!(select(0), Err(Error::Source(_))));
    let boundary = date(2025, 1);
    for (instant, want) in [(boundary - 1, 40), (boundary, 50)] {
        let p = load_saved(
            &select(instant)
                .expect("version")
                .into_bytes()
                .expect("save"),
        );
        assert_eq!(
            integer(
                &p.evaluate(Input::default()).expect("amount"),
                p.label("amount").expect("selected root member")
            ),
            want
        );
    }
}

#[test]
fn consultation_depends_on_the_requested_rule_even_for_equal_results() {
    let source = "spec schedule
rule rate: 0

spec annual_return
data eligible: boolean
uses schedule
rule direct: schedule.rate
rule deduction: 0
  unless eligible then direct";
    let p = load_saved(
        &artifact(source)
            .expect("conditional")
            .into_bytes()
            .expect("save"),
    );
    let deduction = label(&p, "deduction");
    let direct = label(&p, "direct");
    for eligibility in [None, Some(false), Some(true)] {
        let mut input = Input::default();
        if let Some(value) = eligibility {
            input.supply(
                p.key(&[Segment::Member("eligible".into())]).expect("input"),
                ReqVal::Bool(value),
            );
        }
        let mut answer = p.evaluate(input).expect("return");
        assert_eq!(integer(&answer, direct), 0);
        if eligibility.is_some() {
            assert_eq!(integer(&answer, deduction), 0);
        } else {
            assert!(matches!(
                answer.outcome(deduction),
                Some(Outcome::Violation(_))
            ));
        }
        for (rule, expected) in [(direct, true), (deduction, eligibility == Some(true))] {
            let steps = answer.explain(rule).unwrap().expect("reads");
            let h = answer.heap();
            assert_eq!(
                steps.iter().any(|e| {
                    let path = instance_path(h, frame_instance(h, e.place.frame));
                    p.caller_path(&path_segments(h, path))
                        == Some(vec![Segment::Application("schedule".into())])
                }),
                expected
            );
        }
    }
}

#[test]
fn last_matching_clause_wins_and_skips_missing_amount() {
    let source = r#"spec annual_return
data residence: "Nederland"
data income: number
rule deduction: 0
  unless income > 100 then 10
  unless residence is "Nederland" and 4 >= 3 then 20"#;
    let p = load_saved(
        &artifact(source)
            .expect("clauses")
            .into_bytes()
            .expect("save"),
    );
    let answer = p.evaluate(Input::default()).expect("return");
    assert_eq!(integer(&answer, label(&p, "deduction")), 20);
}

#[test]
fn invalid_conditional_types_are_located() {
    for clause in ["unless 5 then 2", "unless true then \"exempt\""] {
        let source = format!("spec annual_return\nrule amount: 0\n  {clause}");
        assert!(matches!(artifact(&source), Err(Error::Source(_))));
    }
}

const NESTED: &str = "spec tariff
data rate: number
rule charge: rate * 2

spec pricing
uses tariff
rule amount: tariff.charge

spec subscription
uses pricing
rule total: pricing.amount

spec annual_return
data agreed_rate: number
uses retail: subscription -> with pricing.tariff.rate: agreed_rate
uses wholesale: subscription
rule total: retail.total + wholesale.total";

#[test]
fn nested_binding_is_lazy_sealed_and_local_to_the_instance() {
    let p = load_saved(
        &artifact(NESTED)
            .expect("nested binding")
            .into_bytes()
            .expect("save"),
    );
    let path = |alias: &str| {
        p.key(&[
            Segment::Application(alias.into()),
            Segment::Application("pricing".into()),
            Segment::Application("tariff".into()),
            Segment::Member("rate".into()),
        ])
        .expect("nested input")
    };
    let rate = p
        .key(&[Segment::Member("agreed_rate".into())])
        .expect("rate");
    let total = label(&p, "total");
    let mut missing = p.evaluate(Input::default()).expect("no data");
    let (needed, known) = missing.query(total).unwrap().expect("query");
    assert!(needed.spells(&rate));
    assert!(needed.spells(&path("wholesale")));
    assert!(!needed.spells(&path("retail")));
    assert!(!known.spells(&path("retail")));
    let mut input = Input::default();
    input.supply(rate, ReqVal::Num(from_i64(30)));
    input.supply(path("wholesale"), ReqVal::Num(from_i64(15)));
    let answer = p.evaluate(input).expect("two inputs");
    assert_eq!(integer(&answer, total), 90);
    let mut sealed = Input::default();
    sealed.supply(path("retail"), ReqVal::Num(from_i64(60)));
    assert!(matches!(p.evaluate(sealed), Err(RequestError::Intake)));
}

#[test]
fn invalid_nested_bindings_point_to_the_source() {
    for source in [
        NESTED.replace("uses tariff\n", "uses tariff -> with rate: 10\n"),
        NESTED.replace(
            "pricing.tariff.rate: agreed_rate",
            "pricing.tariff.rate: true",
        ),
        NESTED.replace("pricing.tariff.rate: agreed_rate", "pricing.amount.rate: 3"),
    ] {
        assert!(matches!(artifact(&source), Err(Error::Source(_))));
    }
}

fn date(year: i32, month: u32) -> u64 {
    let start = jiff::civil::Date::new(year.try_into().unwrap(), month.try_into().unwrap(), 1)
        .expect("first day");
    start
        .at(0, 0, 0, 0)
        .duration_since(jiff::civil::date(1, 1, 1).at(0, 0, 0, 0))
        .as_micros() as u64
}

const TAX_YEAR: &str = "spec allowance
rule amount: 10
spec allowance 2026-03-01
rule amount: 20

spec interest
rule amount: 30
spec interest 2026-07-01
rule amount: 40

spec annual_return
data children: boolean
data mortgage: boolean
uses allowance
uses interest
rule family: 0
  unless children then allowance.amount
rule housing: 0
  unless mortgage then interest.amount
rule tax: family + housing
rule fee: 5";

fn history_plan(text: &str, rule: &str) -> ExecutionPlan {
    let artifact = compile_history(
        "tax.lemma",
        text,
        History {
            selection: Selection {
                book: None,
                name: "annual_return",
                instant: date(2026, 1),
            },
            end: date(2027, 1),
            rule,
            shared: &["children", "mortgage"],
            consumer: None,
        },
        &ResourceLimits::representation(),
    )
    .expect("history");
    load_saved(&artifact.into_bytes().expect("save history"))
}

fn eligibility(plan: &ExecutionPlan, children: Option<bool>, mortgage: bool) -> Input {
    let mut input = Input::default();
    for (name, value) in [("children", children), ("mortgage", Some(mortgage))] {
        if let Some(b) = value {
            input.supply(
                plan.key(&[Segment::Member(name.into())])
                    .expect("shared input"),
                ReqVal::Bool(b),
            );
        }
    }
    input
}

#[test]
fn history_follows_the_consumer_inside_core() {
    for (rule, c, m, n, want) in [
        ("tax", false, true, 2, 70),
        ("tax", true, true, 3, 150),
        ("tax", false, false, 1, 0),
        ("fee", true, true, 1, 5),
    ] {
        let plan = history_plan(TAX_YEAR, rule);
        let answer = plan
            .evaluate(eligibility(&plan, Some(c), m))
            .expect("return");
        let Some(Outcome::Val(id)) = answer.outcome(label(&plan, "periods")) else {
            panic!("periods")
        };
        assert_eq!(
            crate::runtime::eval::cells::list_len(answer.heap(), id),
            Some(n)
        );
        assert_eq!(integer(&answer, label(&plan, "total")), want);
    }
}

fn period_path(position: usize, name: &str) -> [Segment; 3] {
    [
        Segment::Member("periods".into()),
        Segment::Position(position),
        Segment::Member(name.into()),
    ]
}

fn periods(plan: &ExecutionPlan, answer: &mut crate::runtime::Answer) -> Vec<(u64, u64, i128)> {
    let l = label(plan, "periods");
    let Some(Outcome::Val(id)) = answer.outcome(l) else {
        panic!("periods")
    };
    let n = crate::runtime::eval::cells::list_len(answer.heap(), id).expect("list");
    let mut read = |pos, name| {
        let Some(Outcome::Val(id)) = answer.outcome_at(&period_path(pos, name)).unwrap() else {
            panic!("missing {name} in period {pos}")
        };
        small_integer(&num_of(answer.heap(), id).expect("number")).expect("integer")
    };
    (1..=n)
        .map(|pos| {
            (
                read(pos, "start").try_into().expect("start"),
                read(pos, "end").try_into().expect("end"),
                read(pos, "amount"),
            )
        })
        .collect()
}

#[test]
fn period_payment_follows_july_across_an_inserted_march_boundary() {
    let source = TAX_YEAR.replace(
        "rule tax: family + housing",
        "data payment: 0\nrule tax: family + housing + payment",
    );
    let plan = history_plan(&source, "tax");
    let jan = date(2026, 1);
    let mar = date(2026, 3);
    let jul = date(2026, 7);
    let end = date(2027, 1);
    for children in [false, true] {
        let mut input = eligibility(&plan, Some(children), true);
        let key = plan
            .key(&[
                Segment::Application(format!("annual_return@{jul}")),
                Segment::Member("payment".into()),
            ])
            .expect("July");
        input.supply(key, ReqVal::Num(from_i64(7)));
        let mut answer = plan.evaluate(input).expect("payment");
        assert_eq!(
            periods(&plan, &mut answer),
            if children {
                vec![(jan, mar, 40), (mar, jul, 50), (jul, end, 67)]
            } else {
                vec![(jan, jul, 30), (jul, end, 47)]
            }
        );
        let steps = answer
            .explain(label(&plan, "total"))
            .unwrap()
            .expect("total reads");
        let heap = answer.heap();
        let paths: Vec<_> = steps
            .iter()
            .map(|e| {
                plan.caller_path(&path_segments(
                    heap,
                    instance_path(heap, frame_instance(heap, e.place.frame)),
                ))
                .expect("source")
            })
            .collect();
        assert_eq!(
            paths
                .iter()
                .any(|p| p.contains(&Segment::Application("allowance".into()))),
            children
        );
        assert_eq!(
            paths
                .iter()
                .any(|p| p.contains(&Segment::Application(format!("annual_return@{mar}")))),
            children
        );
    }
}

#[test]
fn missing_eligibility_keeps_the_period_unresolved() {
    let plan = history_plan(TAX_YEAR, "tax");
    let mut answer = plan
        .evaluate(eligibility(&plan, None, true))
        .expect("partial return");
    for name in ["periods", "total"] {
        let l = label(&plan, name);
        assert!(matches!(answer.outcome(l), Some(Outcome::Violation(_))));
        let (needed, _) = answer.query(l).unwrap().expect("missing input");
        assert!(needed.spells(
            &plan
                .key(&[Segment::Member("children".into())])
                .expect("eligibility")
        ));
    }
}

#[test]
fn a_new_nested_schedule_only_contributes_after_activation() {
    let source = "spec credit
rule amount: 1
spec credit 2026-03-01
rule amount: 2
spec credit 2026-09-01
rule amount: 3
spec schedule
rule charge: 2
spec schedule 2026-07-01
uses credit
rule charge: credit.amount
spec annual_return
data children: boolean
data mortgage: boolean
uses schedule
rule tax: schedule.charge";
    let p = history_plan(source, "tax");
    let mut answer = p.evaluate(Input::default()).expect("no inputs read");
    let jan = date(2026, 1);
    let jul = date(2026, 7);
    let sep = date(2026, 9);
    let end = date(2027, 1);
    assert_eq!(
        periods(&p, &mut answer),
        vec![(jan, jul, 2), (jul, sep, 2), (sep, end, 3)]
    );
    let pinned = history_plan(
        &source.replace("uses schedule", "uses schedule 2026-07-01"),
        "tax",
    );
    let mut answer = pinned.evaluate(Input::default()).expect("fixed selection");
    assert_eq!(periods(&pinned, &mut answer), vec![(jan, end, 2)]);
}

#[test]
fn an_authored_consumer_sums_clipped_periods() {
    let source=format!("{TAX_YEAR}\n\nspec settlement\nrule weighted: periods -> sum (amount * ((upper(period) - lower(period)) / 1 day))\nrule days: periods -> sum ((periods.end - start) / 86400000000)");
    let selection = Selection {
        book: None,
        name: "annual_return",
        instant: date(2026, 2),
    };
    let h = History {
        selection,
        end: date(2026, 8),
        rule: "tax",
        shared: &["children", "mortgage"],
        consumer: Some(Selection {
            name: "settlement",
            ..selection
        }),
    };
    let a = compile_history("year.lemma", &source, h, &ResourceLimits::representation())
        .expect("consumer");
    let p = load_saved(&a.into_bytes().expect("save"));
    let mut answer = p
        .evaluate(eligibility(&p, Some(true), true))
        .expect("return");
    assert_eq!(integer(&answer, label(&p, "days")), 181);
    assert_eq!(
        integer(&answer, label(&p, "weighted")),
        28 * 40 + 122 * 50 + 31 * 60
    );
    assert!(matches!(
        answer.outcome_at(&period_path(1, "version")).unwrap(),
        Some(Outcome::Val(_))
    ));
    assert!(matches!(
        answer.outcome_at(&period_path(1, "period")).unwrap(),
        Some(Outcome::Val(_))
    ));
}

#[test]
fn selectors_use_fixed_offsets_and_reject_the_obsolete_clock_path() {
    let source = "spec tariff 2027+02:00
rule amount: 25
spec tariff 2027
rule amount: 50
spec annual_return
uses first_rate: tariff 2026-12-31T23:00Z
uses next_rate: tariff 2027
rule total: first_rate.amount + next_rate.amount
rule year_number: 2027 + 2";
    let p = load(artifact(source).expect("fixed offsets"));
    let answer = p.evaluate(Input::default()).expect("selected tariffs");
    assert_eq!(integer(&answer, label(&p, "total")), 75);
    assert_eq!(integer(&answer, label(&p, "year_number")), 2029);
    assert!(matches!(
        artifact(&source.replace(
            "tariff 2027\nrule amount: 50",
            "tariff 2026-12-31T22:00Z\nrule amount: 50"
        )),
        Err(Error::Source(_))
    ));
    assert!(matches!(
        artifact("spec annual_return\nrule instant: std.now"),
        Err(Error::Source(_))
    ));
}

#[test]
fn dates_use_explicit_offsets_and_elapsed_seconds() {
    let text = "spec annual_return
rule began: 2026-03-29T01:00+01:00
rule finished: 2026-03-29T05:00+02:00
rule hours: (finished - began) / 1 hour
rule offset: (began - 2026-03-29) / 1 second";
    let p = load_saved(&artifact(text).expect("dates").into_bytes().expect("save"));
    let answer = p.evaluate(Input::default()).expect("elapsed");
    assert_eq!(
        answer
            .date(label(&p, "began"))
            .expect("UTC start")
            .to_string(),
        "2026-03-29T00:00:00Z"
    );
    assert_eq!(
        answer
            .date(label(&p, "finished"))
            .expect("UTC end")
            .to_string(),
        "2026-03-29T03:00:00Z"
    );
    assert_eq!(
        answer.date(label(&p, "hours")),
        Err(crate::runtime::DateError::ExpectedDate)
    );
    assert_eq!(integer(&answer, label(&p, "hours")), 3);
    assert_eq!(integer(&answer, label(&p, "offset")), 0);
    for expr in ["began + finished", "began * 2", "began is 1 day"] {
        assert!(matches!(
            artifact(&format!("{text}\nrule invalid: {expr}")),
            Err(Error::Source(_))
        ));
    }
}

#[test]
fn each_business_date_is_local_and_never_selects_a_version() {
    let text = "spec tariff 2023
data as_of: date
rule rate: 10
rule days: (as_of - 2023-06-01) / 1 day

spec tariff 2025
data as_of: date
rule rate: 20
rule days: (as_of - 2023-06-01) / 1 day

spec annual_return 2023
uses prior: tariff 2023-06-01
uses current_tax: tariff -> with as_of: 2023-06-01
rule elapsed: prior.days
rule fixed_days: current_tax.days
rule rates: prior.rate + current_tax.rate";
    let a = compile(
        "time.lemma",
        text,
        Selection {
            book: None,
            name: "annual_return",
            instant: date(2026, 7),
        },
        &ResourceLimits::representation(),
    )
    .expect("local as_of");
    let p = load_saved(&a.into_bytes().expect("save"));
    let mut answer = p.evaluate(Input::default()).expect("partial");
    assert_eq!(integer(&answer, label(&p, "fixed_days")), 0);
    assert_eq!(integer(&answer, label(&p, "rates")), 30);
    let elapsed = label(&p, "elapsed");
    let key = p
        .key(&[
            Segment::Application("prior".into()),
            Segment::Member("as_of".into()),
        ])
        .expect("prior.as_of");
    assert!(matches!(
        answer.outcome(elapsed),
        Some(Outcome::Violation(_))
    ));
    assert!(answer
        .query(elapsed)
        .unwrap()
        .expect("missing prior.as_of")
        .0
        .spells(&key));
    let mut input = Input::default();
    input.paths.push(vec![]);
    input.supply(
        key,
        ReqVal::Amount(
            from_i64((date(2023, 6) / 1_000_000 + 86400) as i64),
            vec![crate::runtime::eval::request::ReqFactor {
                path: 0,
                measure: 0,
                unit: 0,
                exponent: 1,
            }],
        ),
    );
    let answer = p.evaluate(input).expect("time");
    assert_eq!(integer(&answer, elapsed), 1);
}

const DYNAMIC: &str = "spec adjustment
rule base_rate: 1
spec adjustment 2023-04-01
rule base_rate: 2

spec tariff 2023
data as_of: date
uses adjustment
rule due: 10 + adjustment.base_rate
rule elapsed: (as_of - 2023-06-01) / 1 day

spec tariff 2025
uses adjustment
data as_of: date
rule due: 20 + adjustment.base_rate
rule elapsed: (as_of - 2023-06-01) / 1 day

spec annual_return
data filed: date
uses tariff -> effective filed
rule rate: tariff.due
rule days: tariff.elapsed";

#[test]
fn dynamic_selection_inherits_the_exact_date_into_the_subtree() {
    let p = load_saved(
        &artifact(DYNAMIC)
            .expect("dynamic")
            .into_bytes()
            .expect("save"),
    );
    let rate = label(&p, "rate");
    for (year, month, want) in [(2023, 1, 11), (2023, 6, 12), (2026, 7, 22)] {
        let mut input = Input::default();
        input.supply_instant(
            p.key(&[Segment::Member("filed".into())])
                .expect("filing date"),
            date(year, month),
        );
        let answer = p.evaluate(input).expect("selected tariff");
        assert_eq!(integer(&answer, rate), want);
    }
    let mut input = Input::default();
    input.supply_instant(
        p.key(&[Segment::Member("filed".into())])
            .expect("filing date"),
        date(2022, 1),
    );
    let answer = p.evaluate(input).expect("before first tariff");
    assert!(matches!(answer.outcome(rate), Some(Outcome::Violation(_))));
}

/// Two paths of one length have the same parts.
fn same_path(a: &[crate::runtime::eval::heap::Seg], b: &[crate::runtime::eval::heap::Seg]) -> bool {
    a.len() == b.len()
        && a.iter()
            .zip(b)
            .all(|(&x, &y)| crate::runtime::eval::heap::same_seg(x, y))
}

#[test]
fn dynamic_versions_share_a_caller_key_but_keep_their_own_input_labels() {
    let plan = load_saved(
        &artifact(DYNAMIC)
            .expect("tariff")
            .into_bytes()
            .expect("save"),
    );
    let path = [
        Segment::Application("tariff".into()),
        Segment::Member("as_of".into()),
    ];
    let keys = plan.keys(&path);
    assert_eq!(keys.len(), 3);
    let first = plan.key(&path).expect("first tariff");
    assert_eq!(first.len(), keys[0].len());
    assert!(same_path(&first, &keys[0]));
    for key in &keys {
        assert_eq!(plan.caller_path(key).expect("tariff.as_of"), path);
    }
    for year in [2023, 2026] {
        let mut input = Input::default();
        input.supply_instant(
            plan.key(&[Segment::Member("filed".into())]).expect("filed"),
            date(year, 6),
        );
        let days = label(&plan, "days");
        let mut missing = plan.evaluate(input).expect("missing as_of");
        let first = missing.key(&path).expect("first delivered tariff");
        let all = missing.keys(&path);
        assert_eq!(first.len(), all[0].len());
        assert!(same_path(&first, &all[0]));
        let (needed, _) = missing.query(days).unwrap().expect("missing");
        assert_eq!(keys.iter().filter(|k| needed.spells(k)).count(), 1);
        let mut complete = Input::default();
        complete.supply_instant(
            plan.key(&[Segment::Member("filed".into())]).expect("filed"),
            date(year, 6),
        );
        complete.supply_instant(plan.key(&path).expect("as_of"), date(2023, 7));
        let answer = plan.evaluate(complete).expect("supplied as_of");
        assert_eq!(integer(&answer, days), 30);
    }
}

#[test]
fn history_follows_the_rule_selecting_a_pin() {
    let source = "spec selection
rule filed: 2023-06-01
spec selection 2026-07-01
rule filed: 2025-06-01
spec tariff 2023
rule amount: 10
spec tariff 2025
rule amount: 20
spec tariff 2026-03-01
rule amount: 30
spec annual_return
uses selection
uses tariff -> effective selection.filed
rule tax: tariff.amount";
    let h = History {
        selection: Selection {
            book: None,
            name: "annual_return",
            instant: date(2026, 1),
        },
        end: date(2027, 1),
        rule: "tax",
        shared: &[],
        consumer: None,
    };
    let a = compile_history("return.lemma", source, h, &ResourceLimits::representation())
        .expect("dynamic pin");
    let p = load_saved(&a.into_bytes().expect("save"));
    let mut answer = p.evaluate(Input::default()).expect("history");
    assert_eq!(
        periods(&p, &mut answer),
        vec![
            (date(2026, 1), date(2026, 7), 10),
            (date(2026, 7), date(2027, 1), 20)
        ]
    );
}

#[test]
fn constraints_keep_the_request_subject_and_first_failure() {
    let source = "spec annual_return
data rating: number
  -> minimum 1
  -> maximum 5
  -> options 1, 3, 5
rule score: rating * 2";
    let p = load_saved(
        &artifact(source)
            .expect("rating scale")
            .into_bytes()
            .expect("save"),
    );
    let rating = label(&p, "rating");
    for (n, goal) in [(0, 3), (6, 4), (2, 5)] {
        let mut input = Input::default();
        input.supply(
            p.key(&[Segment::Member("rating".into())]).expect("rating"),
            ReqVal::Num(from_i64(n)),
        );
        let answer = p.evaluate(input).expect("accepted request");
        for l in [rating, label(&p, "score")] {
            let Some(Outcome::Violation(v)) = answer.outcome(l) else {
                panic!("expected a rejected rating {n}")
            };
            let &[source] = answer.heap().sources_of(v) else {
                panic!("one failure")
            };
            let Cell::Source(subject, Req::Stated(id, _)) = answer.heap().cells[source] else {
                panic!("constraint failure")
            };
            assert_eq!(id, goal);
            assert!(matches!(answer.heap().cells[subject],Cell::Subject(_,Some(x),_) if x==rating));
        }
    }
}

#[test]
fn request_instants_keep_the_last_microsecond_and_reject_the_upper_endpoint() {
    let p = load(
        artifact(
            "spec annual_return\ndata as_of: date\nrule elapsed: (as_of - 2026-01-01) / 1 microsecond",
        )
        .expect("date difference"),
    );
    let as_of = label(&p, "as_of");
    for instant in [date(2026, 1) + 1, resolve::END - 1, resolve::END] {
        let mut input = Input::default();
        input.supply_instant(
            p.key(&[Segment::Member("as_of".into())]).expect("date"),
            instant,
        );
        let answer = p.evaluate(input).expect("request");
        if instant == resolve::END {
            assert!(matches!(answer.outcome(as_of), Some(Outcome::Violation(_))));
        } else {
            let Some(Outcome::Val(v)) = answer.outcome(label(&p, "elapsed")) else {
                panic!("elapsed microseconds")
            };
            assert_eq!(
                small_integer(&num_of(answer.heap(), v).expect("number")),
                Some((instant - date(2026, 1)).into())
            );
        }
    }
}

#[test]
fn ranking_and_filtering_read_the_original_rows() {
    let source = "spec employee
data salary: number
data bonus: number
spec annual_return
uses employee
data staff: employee list
rule highest: (staff -> sort salary desc -> first).bonus
rule lowest: (staff -> sort salary desc -> last).bonus
rule payable: staff -> where salary > 10 -> sum bonus
rule biggest: staff -> sort salary desc -> top 2 -> sum salary
rule positive: staff -> all salary > 0
rule premium: staff -> any salary > 25
rule eligible: staff -> where salary > 10 -> count
rule multiplier: staff -> product bonus";
    let p = load_saved(
        &artifact(source)
            .expect("payroll")
            .into_bytes()
            .expect("save"),
    );
    let staff = || Segment::Member("staff".into());
    let mut input = Input::default();
    input.supply(p.key(&[staff()]).expect("staff"), ReqVal::Rows(3));
    for (i, salary, bonus) in [(1, 20, 2), (2, 30, 3), (3, 10, 5)] {
        for (name, value) in [("salary", salary), ("bonus", bonus)] {
            input.supply(
                p.key(&[staff(), Segment::Position(i), Segment::Member(name.into())])
                    .expect("row"),
                ReqVal::Num(from_i64(value)),
            );
        }
    }
    let a = p.evaluate(input).expect("payroll");
    for (name, want) in [
        ("highest", 3),
        ("lowest", 5),
        ("payable", 5),
        ("biggest", 50),
        ("eligible", 2),
        ("multiplier", 30),
    ] {
        assert_eq!(integer(&a, label(&p, name)), want, "{name}");
    }
    for name in ["positive", "premium"] {
        let Some(Outcome::Val(v)) = a.outcome(label(&p, name)) else {
            panic!("expected a boolean")
        };
        assert!(crate::runtime::eval::cells::is_bool_value(
            a.heap(),
            v,
            true
        ));
    }
    let empty = p.evaluate(Input::default()).expect("empty");
    assert_eq!(integer(&empty, label(&p, "eligible")), 0);
    assert!(matches!(
        empty.outcome(label(&p, "highest")),
        Some(Outcome::Violation(_))
    ));
}

#[test]
fn written_row_dates_are_independent_unless_bound() {
    for shared in [false, true] {
        let binding = if shared { " -> with as_of: filing" } else { "" };
        let source = format!(
            "spec employee
data as_of: date
rule days: (as_of - 2026-01-01) / 1 day
spec annual_return
data filing: date
uses template: employee{binding}
data staff: template list -> add template, template
rule result: staff -> sum days"
        );
        let p = load_saved(
            &artifact(&source)
                .expect("employee dates")
                .into_bytes()
                .expect("save"),
        );
        let row = |i| {
            [
                Segment::Member("staff".into()),
                Segment::Position(i),
                Segment::Member("as_of".into()),
            ]
        };
        let filing = [Segment::Member("filing".into())];
        let result = label(&p, "result");
        let mut input = Input::default();
        if !shared {
            input.supply_instant(p.key(&row(1)).expect("first date"), date(2026, 2));
        }
        let mut a = p.evaluate(input).expect("missing date");
        let (needed, _) = a.query(result).unwrap().expect("requested dates");
        assert_eq!(needed.spells(&a.key(&filing).expect("filing date")), shared);
        if !shared {
            assert!(!needed.spells(&a.key(&row(1)).expect("first date")));
            assert!(needed.spells(&a.key(&row(2)).expect("second date")));
        }
        let mut input = Input::default();
        if shared {
            input.supply_instant(p.key(&filing).expect("shared date"), date(2026, 2));
        } else {
            input.supply_instant(p.key(&row(1)).expect("first date"), date(2026, 2));
            input.supply_instant(p.key(&row(2)).expect("second date"), date(2026, 3));
        }
        let a = p.evaluate(input).expect("dates");
        assert_eq!(integer(&a, result), if shared { 62 } else { 90 });
    }
}

#[test]
fn dynamic_pins_require_a_date_even_for_a_single_undated_version() {
    let source = "spec tariff
rule amount: 25
spec annual_return
data filed: number
uses tariff -> effective filed
rule total: tariff.amount";
    assert!(matches!(artifact(source), Err(Error::Source(_))));
}

#[test]
fn datetime_literals_cannot_silently_discard_a_fraction() {
    let source = "spec annual_return\nrule filed: 2026-03-29T01:00:00.1234567+01:00";
    assert!(artifact(source).is_err());
    let p = load(artifact(&source.replace("1234567", "123456")).expect("whole microseconds"));
    let answer = p.evaluate(Input::default()).expect("instant");
    assert_eq!(
        answer.date(label(&p, "filed")).expect("date").to_string(),
        "2026-03-29T00:00:00.123456Z"
    );
}

#[test]
fn the_root_and_two_imports_fit_exactly_three_scopes() {
    let compile_return = |max_dag_specs| {
        compile(
            "income.lemma",
            RETURN,
            Selection {
                book: None,
                name: "annual_return",
                instant: 0,
            },
            &ResourceLimits {
                max_dag_specs,
                ..ResourceLimits::representation()
            },
        )
    };
    compile_return(3).expect("one scope per tax instance and the root");
    let Err(Error::Source(issue)) = compile_return(2) else {
        panic!("expected the second tax instance to exceed the limit");
    };
    let at = issue.source.unwrap();
    let message = issue.message;
    assert_eq!(
        message,
        "expanded calculation exceeds configured size limits"
    );
    assert!(RETURN[at.start..at.end].contains("federal_tax"));
}

#[test]
fn a_sealed_row_error_precedes_a_dictated_row_cycle() {
    let source = "spec line
data rate: number
data price: number
rule gross: price * rate

spec annual_return
uses line
  -> with rate: total
data lines: line list
rule total: lines -> sum price
uses charge: line
rule fees: charge list -> add price: 5 -> sum gross";
    let Err(Error::Source(issue)) = artifact(source) else {
        panic!("expected an open field on the added row");
    };
    let at = issue.source.unwrap();
    let message = issue.message;
    assert_eq!(message, "fees row 1 leaves rate open");
    assert!(source[at.start..at.end].contains("add price: 5"));
    assert!(matches!(
        artifact(&source.replace("add price: 5", "add price: 5, rate: 2")),
        Err(Error::Cycle(_))
    ));
}

#[test]
fn specialization_respects_the_hosts_expansion_limits() {
    for limits in [
        ResourceLimits {
            max_dag_specs: 2,
            ..ResourceLimits::representation()
        },
        ResourceLimits {
            max_normalized_expression_nodes: 1,
            ..ResourceLimits::representation()
        },
    ] {
        let result = compile(
            "income.lemma",
            RETURN,
            Selection {
                book: None,
                name: "annual_return",
                instant: 0,
            },
            &limits,
        );
        assert!(matches!(result, Err(Error::Source(_))));
    }
}

#[test]
fn simultaneous_schedule_changes_create_one_period_and_no_calendar_input() {
    let source = TAX_YEAR.replace("2026-03-01", "2026-07-01");
    let p = history_plan(&source, "tax");
    let mut both = p
        .evaluate(eligibility(&p, Some(true), true))
        .expect("both schedules");
    assert_eq!(
        periods(&p, &mut both),
        vec![
            (date(2026, 1), date(2026, 7), 40),
            (date(2026, 7), date(2027, 1), 60)
        ]
    );
    let source = source.replace(
        "rule tax: family + housing",
        "data as_of: date\nrule tax: family + housing + ((as_of - 2026-01-01) / 1 day)",
    );
    let p = history_plan(&source, "tax");
    let mut partial = p
        .evaluate(eligibility(&p, Some(true), true))
        .expect("missing dates");
    let needed = partial
        .query(label(&p, "total"))
        .unwrap()
        .expect("demand")
        .0;
    for start in [date(2026, 1), date(2026, 7)] {
        let path = [
            Segment::Application(format!("annual_return@{start}")),
            Segment::Member("as_of".into()),
        ];
        assert!(needed.spells(&partial.key(&path).expect("period date")));
    }
}

#[test]
fn sealed_constraints_are_checked_at_the_declaring_instance() {
    let source = "spec pension
data age: number -> minimum 18
rule eligible: age
spec annual_return
data years: number
uses pension -> with age: years
rule result: pension.eligible";
    let p = load_saved(
        &artifact(source)
            .expect("pension")
            .into_bytes()
            .expect("save"),
    );
    let mut input = Input::default();
    input.supply(
        p.key(&[Segment::Member("years".into())]).expect("years"),
        ReqVal::Num(from_i64(17)),
    );
    let a = p.evaluate(input).expect("request");
    let Some(Outcome::Violation(v)) = a.outcome(label(&p, "result")) else {
        panic!("age requirement")
    };
    let &[src] = a.heap().sources_of(v) else {
        panic!("one failure")
    };
    let Cell::Source(subject, Req::Stated(crate::runtime::goal::MINIMUM, _)) = a.heap().cells[src]
    else {
        panic!("minimum")
    };
    let Cell::Subject(path, Some(age), _) = a.heap().cells[subject] else {
        panic!("age subject")
    };
    let mut segments = path_segments(a.heap(), path);
    segments.push(crate::runtime::eval::heap::Seg::Label(age));
    assert_eq!(
        p.caller_path(&segments).expect("subject"),
        [
            Segment::Application("pension".into()),
            Segment::Member("age".into())
        ]
    );
}

#[test]
fn typed_fallbacks_obey_constraints_and_date_positions() {
    let source = "spec annual_return
data start: date -> default 2027+02:00
data end: date -> default 2027
data amount: number -> minimum 10 -> default 10
data year: number -> default 2027
rule elapsed: (end - start) / 1 hour";
    let p = load_saved(
        &artifact(source)
            .expect("fallbacks")
            .into_bytes()
            .expect("save"),
    );
    let a = p.evaluate(Input::default()).expect("defaults");
    assert_eq!(integer(&a, label(&p, "elapsed")), 2);
    assert_eq!(integer(&a, label(&p, "year")), 2027);
    assert_eq!(integer(&a, label(&p, "amount")), 10);
    let invalid = source.replace("default 10", "default 9");
    assert!(
        matches!(artifact(&invalid),Err(Error::Source(issue)) if issue.source.as_ref().is_some_and(|at| invalid[at.start..at.end].contains("amount")) && issue.message.contains("fallback"))
    );
    let mut below = Input::default();
    below.supply(
        p.key(&[Segment::Member("amount".into())]).expect("amount"),
        ReqVal::Num(from_i64(9)),
    );
    assert!(matches!(
        p.evaluate(below)
            .expect("supplied amount")
            .outcome(label(&p, "amount")),
        Some(Outcome::Violation(_))
    ));
    let mut input = Input::default();
    input.supply(
        p.key(&[Segment::Member("amount".into())]).expect("amount"),
        ReqVal::Num(from_i64(12)),
    );
    assert_eq!(
        integer(&p.evaluate(input).expect("override"), label(&p, "amount")),
        12
    );
    assert!(artifact("spec annual_return\ndata amount: number -> default 2 -> default 3").is_err());
}

#[test]
fn each_request_row_selects_its_own_version_and_requests_its_own_amount() {
    let source = "spec tariff 2023
data income: number
rule tax: income * 20%
spec tariff 2025
data income: number
rule tax: income * 30%
spec employee
data filed: date
uses tariff -> effective filed
rule contribution: tariff.tax
spec annual_return
uses employee
data staff: employee list
rule total: staff -> sum contribution";
    let p = load_saved(
        &artifact(source)
            .expect("tax by row")
            .into_bytes()
            .expect("save"),
    );
    let staff = || Segment::Member("staff".into());
    let path = |i| {
        [
            staff(),
            Segment::Position(i),
            Segment::Application("tariff".into()),
            Segment::Member("income".into()),
        ]
    };
    let total = label(&p, "total");
    for complete in [false, true] {
        let mut input = Input::default();
        for (i, year) in [(1, 2024), (2, 2026)] {
            input.supply_instant(
                p.key(&[
                    staff(),
                    Segment::Position(i),
                    Segment::Member("filed".into()),
                ])
                .expect("filing date"),
                date(year, 1),
            );
            if i == 1 || complete {
                input.supply(
                    p.key(&path(i)).expect("income"),
                    ReqVal::Num(from_i64(100 * i as i64)),
                );
            }
        }
        input.supply(p.key(&[staff()]).expect("staff"), ReqVal::Rows(2));
        let mut a = p.evaluate(input).expect("rows");
        if complete {
            assert_eq!(integer(&a, total), 80);
        } else {
            let needed = a.query(total).unwrap().expect("missing income").0;
            assert!(a.keys(&path(1)).iter().all(|k| !needed.spells(k)));
            assert_eq!(
                a.keys(&path(2)).iter().filter(|k| needed.spells(k)).count(),
                1
            );
        }
    }
}

#[test]
fn explicit_rounding_and_constraints_preserve_exact_results() {
    let source = "spec annual_return
data code: text -> length 2
data rate: number -> precision 0.01
rule exact: sqrt(81)
rule charge: (1.25 -> round 0.1) * 10
rule days: 2.7 -> floor
rule batches: 2.1 -> ceil";
    let p = load_saved(
        &artifact(source)
            .expect("rounding")
            .into_bytes()
            .expect("save"),
    );
    for (code, den, valid) in [("Åø", 100, true), ("Åøk", 1000, false)] {
        let mut input = Input::default();
        input.supply(
            p.key(&[Segment::Member("code".into())]).expect("code"),
            ReqVal::Text(code.chars().map(u32::from).collect()),
        );
        use crate::runtime::math::{naturals::from_u128, rationals::ratio};
        input.supply(
            p.key(&[Segment::Member("rate".into())]).expect("rate"),
            ReqVal::Num(ratio(false, from_u128(1), from_u128(den))),
        );
        let a = p.evaluate(input).expect("request");
        assert_eq!(
            matches!(a.outcome(label(&p, "code")), Some(Outcome::Val(_))),
            valid
        );
        // A rate between two steps is rounded, never rejected.
        assert!(matches!(
            a.outcome(label(&p, "rate")),
            Some(Outcome::Val(_))
        ));
        for (name, want) in [("exact", 9), ("charge", 13), ("days", 2), ("batches", 3)] {
            assert_eq!(integer(&a, label(&p, name)), want);
        }
    }
    for invalid in [
        "data rate: ratio -> precision 0.01",
        "rule rate: 10 -> round 0",
        "data rate: number -> precision 0",
    ] {
        assert!(artifact(&format!("spec annual_return\n{invalid}")).is_err());
    }
}

#[test]
fn saved_plan_routes_queries_and_inputs_to_the_selected_version() {
    let source = "spec tariff
data salary: number
rule tax: salary * 10%
spec tariff 2026
data income: number
rule tax: income * 20%
spec annual_return
uses tariff
data credit: number
rule result: tariff.tax - credit";
    let p = load_saved(&artifact(source).unwrap().into_bytes().unwrap());
    let result = label(&p, "result");
    let credit = [Segment::Member("credit".into())];
    for (year, member, absent, expected) in [
        (2025, "salary", "income", 10),
        (2026, "income", "salary", 20),
        (2025, "salary", "income", 10),
    ] {
        let instant = date(year, 1);
        let path = [
            Segment::Application("tariff".into()),
            Segment::Member(member.into()),
        ];
        let key = p.key_at(instant, &path).expect("selected input");
        let mut open = p.evaluate_at(instant, Input::default()).unwrap();
        let (needed, known) = open.query(result).unwrap().unwrap();
        assert!(needed.spells(&key));
        assert!(!known.spells(&key));
        let other = [
            Segment::Application("tariff".into()),
            Segment::Member(absent.into()),
        ];
        let inactive = p
            .key_at(date(if year == 2025 { 2026 } else { 2025 }, 1), &other)
            .unwrap();
        assert!(!needed.spells(&inactive));
        assert!(needed.spells(&p.key(&credit).unwrap()));
        // `required` ranges over every accepted request, including both selection dates.

        let Some(RequiredKeys::Keys(keys)) = open.required(result).unwrap() else {
            panic!("finite mandatory inputs")
        };
        assert_eq!(keys.len(), 1);
        assert_eq!(
            p.caller_path(&path_segments(open.heap(), keys[0])).unwrap(),
            credit
        );
        let mut input = Input::default();
        input.set(&p, "credit", ReqVal::Num(from_i64(2))).unwrap();
        assert!(matches!(
            input.set_at(
                &p,
                instant,
                &format!("tariff.{absent}"),
                ReqVal::Num(from_i64(100))
            ),
            Err(RequestError::InvalidPath(_))
        ));
        input
            .set_at(
                &p,
                instant,
                &format!("tariff.{member}"),
                ReqVal::Num(from_i64(100)),
            )
            .unwrap();
        let answer = p.evaluate_at(instant, input).unwrap();
        assert_eq!(integer(&answer, result), expected - 2);
    }
}

#[test]
fn saved_root_queries_use_the_selected_definition_and_input_path() {
    let source = "spec annual_return
data salary: number
rule tax: salary / 10
spec annual_return 2026
data income: number
rule tax: income / 5";
    let p = load_saved(&artifact(source).unwrap().into_bytes().unwrap());
    for (year, member) in [(2026, "income"), (2025, "salary"), (2026, "income")] {
        let instant = date(year, 1);
        let path = [Segment::Member(member.into())];
        let key = p.key_at(instant, &path).unwrap();
        let tax = p.label_at(instant, "tax").unwrap();
        let mut answer = p.evaluate_at(instant, Input::default()).unwrap();
        let (needed, known) = answer.query(tax).unwrap().unwrap();
        assert!(needed.spells(&key));
        assert!(!known.spells(&key));
        let Some(RequiredKeys::Keys(keys)) = answer.required(tax).unwrap() else {
            panic!("finite mandatory inputs")
        };
        assert_eq!(keys.len(), 1);
        assert_eq!(
            p.caller_path(&path_segments(answer.heap(), keys[0]))
                .unwrap(),
            path
        );
    }
}

#[test]
fn saved_plan_selects_root_and_dependency_versions() {
    let source = "spec tariff
rule rate: 10
spec tariff 2026-03-01
rule rate: 20
spec annual_return 2025
uses tariff
rule tax: tariff.rate
spec annual_return 2027
rule tax: 30";
    let selection = Selection {
        book: None,
        name: "annual_return",
        instant: date(2026, 1),
    };
    let a = compile(
        "tariffs.lemma",
        source,
        selection,
        &ResourceLimits::representation(),
    )
    .expect("January");
    let saved = a.into_bytes().expect("save");
    let p = load_saved(&saved);
    let mut doc: serde_json::Value = serde_json::from_slice(&saved).unwrap();
    let sites = doc["inherited"].as_array_mut().unwrap();
    assert_eq!(sites.len(), 2);
    sites.push(sites[0].clone());
    let duplicate = serde_json::to_vec(&doc).unwrap();
    assert!(matches!(
        ExecutionPlan::from_bytes(&duplicate, duplicate.len()),
        Err(crate::runtime::CodecError::DuplicateLabel)
    ));
    doc["inherited"] = serde_json::json!([]);
    let missing = serde_json::to_vec(&doc).unwrap();
    assert!(matches!(
        ExecutionPlan::from_bytes(&missing, missing.len()),
        Err(crate::runtime::CodecError::Admission(_))
    ));
    assert_eq!(p.sources().selection, selection.instant);
    assert_eq!(
        p.sources().definitions[0].identity.effective_from,
        Some(date(2025, 1))
    );
    assert_eq!(
        integer(
            &p.evaluate_at(selection.instant, Input::default())
                .expect("January"),
            p.label("tax").unwrap()
        ),
        10
    );
    assert_eq!(p.label("#effective"), None);
    let mut forged = Input::default();
    let selector = p.sources().definitions[0]
        .label("#effective")
        .expect("private selection");
    forged.supply_instant(
        vec![crate::runtime::eval::heap::Seg::Label(selector)],
        date(2026, 3),
    );
    assert!(matches!(
        p.evaluate(forged),
        Err(RequestError::InvalidPath(_))
    ));
    for (instant, expected) in [
        (date(2026, 3) - 1, 10),
        (date(2026, 3), 20),
        (date(2027, 1), 30),
        (date(2025, 1), 10),
    ] {
        let answer = p
            .evaluate_at(instant, Input::default())
            .expect("covered selection");
        assert_eq!(
            integer(&answer, p.label_at(instant, "tax").unwrap()),
            expected
        );
    }
    {
        let instant = date(2025, 1) - 1;
        assert!(matches!(
            p.evaluate_at(instant, Input::default()),
            Err(RequestError::Selection)
        ));
    }
}

#[test]
fn response_sources_keep_the_order_and_identity_of_nested_inputs() {
    let source = "spec income
data salary: number
spec applicant
uses income
spec annual_return
uses resident: applicant
uses partner: applicant
rule total: partner.income.salary + resident.income.salary + partner.income.salary";
    let p = load_saved(
        &artifact(source)
            .expect("joint return")
            .into_bytes()
            .expect("save"),
    );
    let result = label(&p, "total");
    let a = p.evaluate(Input::default()).expect("missing salaries");
    let errors = a.violations(result).unwrap().expect("total");
    assert_eq!(errors.len(), 2);
    for (item, name) in errors.iter().zip(["partner", "resident"]) {
        assert_eq!(
            item.path,
            [
                Segment::Application(name.into()),
                Segment::Application("income".into()),
                Segment::Member("salary".into())
            ]
        );
        assert!(item.enclosing.is_empty());
        assert!(matches!(item.requirement, Req::Present));
    }
    let mut input = Input::default();
    for item in errors {
        input.supply(
            p.key(&item.path).expect("caller key"),
            ReqVal::Num(from_i64(100)),
        );
    }
    let complete = p.evaluate(input).expect("complete return");
    assert_eq!(integer(&complete, result), 300);
    assert!(complete
        .violations(result)
        .unwrap()
        .expect("total")
        .is_empty());
}

#[test]
fn one_plan_computes_independent_histories_for_each_requested_rule() {
    if let Some(plan) = read_plan() {
        check_histories(plan);
        println!("checked loaded artifact");
        return;
    }
    let source=format!("{TAX_YEAR}\n\nspec settlement\nrule payable: (periods -> sum amount) + (fees -> sum amount)");
    let selection = Selection {
        book: None,
        name: "annual_return",
        instant: date(2026, 1),
    };
    let history = History {
        selection,
        end: date(2027, 1),
        rule: "tax",
        shared: &["children", "mortgage"],
        consumer: Some(Selection {
            name: "settlement",
            ..selection
        }),
    };
    let additional = [HistoryOutput {
        rule: "fee",
        periods: "fees",
        total: "fee_total",
    }];
    let a = compile_histories(
        "settlement.lemma",
        &source,
        history,
        &additional,
        &ResourceLimits::representation(),
    )
    .expect("two histories");
    let bytes = a.into_bytes().expect("save");
    check_histories(load_saved(&bytes));
    check_in_child(
        "compiler::tests::one_plan_computes_independent_histories_for_each_requested_rule",
        &bytes,
    );
}

fn check_histories(p: ExecutionPlan) {
    let fee = label(&p, "fee_total");
    let mut partial = p.evaluate(Input::default()).expect("partial return");
    assert_eq!(integer(&partial, fee), 5);
    let needed = partial.query(fee).unwrap().expect("flat fee").0;
    for name in ["children", "mortgage"] {
        assert!(!needed.spells(&p.key(&[Segment::Member(name.into())]).expect("eligibility")));
    }
    for (children, tax_rows, total) in [(true, 3, 155), (false, 2, 75)] {
        let mut a = p
            .evaluate(eligibility(&p, Some(children), true))
            .expect("return");
        assert_eq!(periods(&p, &mut a).len(), tax_rows);
        let Some(Outcome::Val(list)) = a.outcome(label(&p, "fees")) else {
            panic!("fee periods")
        };
        assert_eq!(
            crate::runtime::eval::cells::list_len(a.heap(), list),
            Some(1)
        );
        assert_eq!(integer(&a, label(&p, "payable")), total);
    }
}

const TARIFFS: &str = "spec tariff
data code: number
data price: number

spec annual_return
uses tariff
data rates: tariff list
  -> key code
  -> add code: 10, price: 37
  -> add code: 20, price: 52
rule result: (rates -> find 20).price";

#[test]
fn keyed_written_rows_and_request_replacements() {
    let a = artifact(TARIFFS).expect("keyed tariffs");
    let p = load_saved(&a.into_bytes().expect("save tariff index"));
    let result = label(&p, "result");
    assert_eq!(
        integer(
            &p.evaluate(Input::default()).expect("written tariffs"),
            result
        ),
        52
    );
    for code in [10, 20] {
        let mut input = Input::default();
        let rates = Segment::Member("rates".into());
        input.supply(
            p.key(std::slice::from_ref(&rates)).expect("rates"),
            ReqVal::Rows(2),
        );
        for (i, key, price) in [(1, code, 87), (2, 20, 98)] {
            for (field, value) in [("code", key), ("price", price)] {
                input.supply(
                    p.key(&[
                        rates.clone(),
                        Segment::Position(i),
                        Segment::Member(field.into()),
                    ])
                    .expect("row field"),
                    ReqVal::Num(from_i64(value)),
                );
            }
        }
        let a = p.evaluate(input).expect("tariff rows");
        if code == 10 {
            assert_eq!(integer(&a, result), 98);
        } else {
            let Some(Outcome::Violation(v)) = a.outcome(result) else {
                panic!("duplicate code")
            };
            let &[src] = a.heap().sources_of(v) else {
                panic!("one failure")
            };
            assert!(matches!(
                a.heap().cells[src],
                Cell::Source(_, Req::Stated(crate::runtime::goal::DUPLICATE_KEY, _))
            ));
        }
    }
}

#[test]
fn keyed_invalid_declarations_and_arguments() {
    for src in [
        TARIFFS.replace("key code", "key missing"),
        TARIFFS.replace("key code", "key code, code"),
        TARIFFS.replace("code: 10", "code: 20"),
        TARIFFS.replace("key code", "key code, price"),
        TARIFFS.replace("price: 37", "price: true"),
    ] {
        assert!(artifact(&src).is_err(), "{src}");
    }
}

#[test]
fn scalar_list_filters_and_aggregates() {
    let src = "spec annual_return
data payments: number list
  -> add 10, 20, 30
rule paid: payments -> where >= 20 -> sum
rule mean: payments -> avg
rule smallest: payments -> min
rule largest: payments -> max
rule multiplied: payments -> product";
    let p = load_saved(&artifact(src).expect("payments").into_bytes().expect("save"));
    let a = p.evaluate(Input::default()).expect("written payments");
    for (name, value) in [
        ("paid", 50),
        ("mean", 20),
        ("smallest", 10),
        ("largest", 30),
        ("multiplied", 6000),
    ] {
        assert_eq!(integer(&a, label(&p, name)), value);
    }
    let mut input = Input::default();
    input
        .values
        .extend([ReqVal::Num(from_i64(12)), ReqVal::Num(from_i64(60))]);
    input.supply(
        p.key(&[Segment::Member("payments".into())])
            .expect("payments"),
        ReqVal::List(vec![0, 1]),
    );
    let a = p.evaluate(input).expect("supplied payments");
    assert_eq!(integer(&a, label(&p, "paid")), 60);
    assert_eq!(integer(&a, label(&p, "mean")), 36);
    let mut empty = Input::default();
    empty.supply(
        p.key(&[Segment::Member("payments".into())])
            .expect("payments"),
        ReqVal::List(vec![]),
    );
    let a = p.evaluate(empty).expect("empty payments");
    assert_eq!(integer(&a, label(&p, "paid")), 0);
    let Some(Outcome::Violation(v)) = a.outcome(label(&p, "mean")) else {
        panic!("empty mean")
    };
    let &[src] = a.heap().sources_of(v) else {
        panic!("one failure")
    };
    assert!(matches!(
        a.heap().cells[src],
        Cell::Source(_, Req::Stated(crate::runtime::goal::LIST_EMPTY, _))
    ));
}

#[test]
fn keyed_range_lookup_accepts_a_leading_range_and_shares_an_index() {
    let src = r#"spec tariff
data band: number range
data area: text
data price: number

spec annual_return
uses tariff
data rates: tariff list
  -> key band, area
  -> add band: 0...10, area: "city", price: 37
  -> add band: 10...25, area: "city", price: 52
rule local: (rates -> find 9, "city").price
rule result: (rates -> find 10, "city").price"#;
    let a = artifact(src).expect("range keys");
    assert_eq!(
        a.program.definitions[a.program.root]
            .members
            .iter()
            .filter(|m| matches!(
                a.program.exprs.nodes[m.expr],
                crate::runtime::ir::program::Node::Index(_)
            ))
            .count(),
        1
    );
    let p = load_saved(&a.into_bytes().expect("save range keys"));
    let a = p.evaluate(Input::default()).expect("joint rate");
    assert_eq!(integer(&a, label(&p, "local")), 37);
    assert_eq!(integer(&a, label(&p, "result")), 52);
    assert!(artifact(&src.replace("10...25", "9...25")).is_err());
    assert!(artifact(&src.replace("find 10", "find true")).is_err());
}

#[test]
fn scalar_list_options_are_checked_even_after_replacement() {
    let src = r#"spec annual_return
data colours: text list
  -> options "blue", "red"
  -> add "blue", "red"
rule result: colours -> count"#;
    let p = load_saved(
        &artifact(src)
            .expect("colours")
            .into_bytes()
            .expect("save options"),
    );
    assert_eq!(
        integer(
            &p.evaluate(Input::default()).expect("fallback"),
            label(&p, "result")
        ),
        2
    );
    let mut input = Input::default();
    input
        .values
        .push(ReqVal::Text("green".chars().map(u32::from).collect()));
    input.supply(
        p.key(&[Segment::Member("colours".into())])
            .expect("colours"),
        ReqVal::List(vec![0]),
    );
    let a = p.evaluate(input).expect("request");
    let Some(Outcome::Violation(v)) = a.outcome(label(&p, "result")) else {
        panic!("invalid colour")
    };
    let &[src] = a.heap().sources_of(v) else {
        panic!("one failure")
    };
    assert!(matches!(
        a.heap().cells[src],
        Cell::Source(_, Req::Stated(crate::runtime::goal::OPTIONS, _))
    ));
}

#[test]
fn authored_units_read_an_exchange_rate_only_for_conversion() {
    let src = "spec annual_return
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data fee: money
  -> default 12 eur
rule euro: fee as eur as number
rule result: fee as gbp as number
rule sterling: (3 as gbp) as eur as number";
    let p = load_saved(
        &artifact(src)
            .expect("currency")
            .into_bytes()
            .expect("currency plan"),
    );
    let a = p.evaluate(Input::default()).expect("no exchange rate");
    assert_eq!(integer(&a, label(&p, "euro")), 12);
    assert!(matches!(
        a.outcome(label(&p, "result")),
        Some(Outcome::Violation(_))
    ));
    let mut input = Input::default();
    input.supply(
        p.key(&[Segment::Member("rate".into())]).expect("rate"),
        ReqVal::Num(from_i64(2)),
    );
    let mut a = p.evaluate(input).expect("converted");
    let trace = a
        .trace(label(&p, "result"))
        .unwrap()
        .expect("conversion trace");
    assert!(trace
        .iter()
        .flat_map(|step| &step.origins)
        .any(|origin| origin.declaration == "gbp"));
    assert_eq!(integer(&a, label(&p, "result")), 6);
    assert_eq!(integer(&a, label(&p, "sterling")), 6);
    assert!(artifact(&src.replace("eur: 1", "eur: 0")).is_err());
    assert!(artifact(&src.replace("gbp: rate", "eur: rate")).is_err());
}

#[test]
fn authored_units_keep_sizes_local_and_require_unambiguous_conversions() {
    let src = "spec invoice
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data charges: money list
  -> add 1 gbp, 2 gbp
rule amount: charges -> sum

spec annual_return
uses first_bill: invoice -> with rate: 3
uses second_bill: invoice -> with rate: 6
rule first_amount: first_bill.amount as eur as number
rule second_amount: second_bill.amount as eur as number
rule result: (first_bill.amount + second_bill.amount) as first_bill.money.gbp as number";
    let p = load_saved(
        &artifact(src)
            .expect("bills")
            .into_bytes()
            .expect("measures"),
    );
    let a = p
        .evaluate(Input::default())
        .expect("independent local rates");
    assert_eq!(integer(&a, label(&p, "first_amount")), 9);
    assert_eq!(integer(&a, label(&p, "second_amount")), 18);
    assert_eq!(integer(&a, label(&p, "result")), 9);
    assert!(artifact(&src.replace("first_bill.money.gbp", "gbp")).is_err());
}

#[test]
fn date_shifts_validate_the_result_and_use_the_calculation_clock() {
    let src = "spec annual_return
rule later: now + 24 hour
rule earlier: later - 2 day
rule elapsed: (later - earlier) / 1 hour
rule timely: now in past 1 day
rule after: later in future
rule result: 0 unless timely and after then 1";
    let p = load_saved(
        &artifact(src)
            .expect("dates")
            .into_bytes()
            .expect("save dates"),
    );
    let run = |instant| {
        let mut input = Input::default();
        input.supply_instant(
            p.key(&[Segment::Member("now".into())]).expect("now"),
            instant,
        );
        p.evaluate(input).expect("valid input")
    };
    let a = run(date(2024, 3));
    assert_eq!(
        a.date(label(&p, "earlier")).expect("leap day").to_string(),
        "2024-02-29T00:00:00Z"
    );
    assert_eq!(integer(&a, label(&p, "elapsed")), 48);
    assert_eq!(integer(&a, label(&p, "result")), 1);
    assert!(matches!(
        run(0).outcome(label(&p, "earlier")),
        Some(Outcome::Violation(_))
    ));
    assert!(matches!(
        run(crate::runtime::END_OF_DATES - 1).outcome(label(&p, "later")),
        Some(Outcome::Violation(_))
    ));
    assert!(artifact("spec annual_return\nrule result: 2026-04-01 in past").is_ok());
}

#[test]
fn saved_plan_retains_calendar_subjects_and_builtin_messages() {
    use crate::runtime::{Requirement, ResultValue, Violation};
    let text = "spec account
data expense: number -> maximum 100
spec annual_return
uses account -> with expense: 150
data posted: 2024-01-01
rule deadline: posted + 2147483647 month
rule claim: account.expense";
    let compiled = artifact(text).expect("compile expense limits and deadline");
    let plan = load_saved(&compiled.into_bytes().expect("save plan"));
    let mut answer = plan
        .evaluate(Input::default())
        .expect("evaluate saved plan");
    for (name, path, requirement, message) in [
        ("deadline", "deadline", Requirement::Stated, None),
        (
            "claim",
            "account.expense",
            Requirement::Maximum,
            Some("The value is above the maximum"),
        ),
    ] {
        let Some(ResultValue::Violation(violations)) = answer.get(name).expect("read result")
        else {
            panic!("expected a violation for {name}");
        };
        assert_eq!(
            violations,
            [Violation {
                path: path.into(),
                positions: vec![],
                requirement,
                message: message.map(str::to_owned),
            }]
        );
    }
}

#[test]
fn calendar_source_map_requires_a_real_application_and_caller() {
    let text = "spec annual_return
data posted: 2024-01-01
rule deadline: posted + 1 month";
    for corrupt_owner in [false, true] {
        let mut compiled = artifact(text).expect("compile deadline");
        let (owner, subject) = compiled
            .sources
            .calendar_subjects
            .values_mut()
            .next()
            .expect("calendar owner");
        if corrupt_owner {
            *owner = compiled.sources.definitions.len();
        } else {
            *subject = "undeclared_date".into();
        }
        assert!(matches!(
            compiled.load(),
            Err(LoadError::Representation("invalid source map"))
        ));
    }
}

#[test]
fn calendar_shift_clamps_at_the_end_of_the_target_month() {
    let src = "spec annual_return
rule shifted: now + 1 month
rule previous: now - 1 month
rule next_year: now + 1 year
rule fraction: now + 1.5 month";
    let p = load_saved(
        &artifact(src)
            .expect("calendar")
            .into_bytes()
            .expect("save calendar"),
    );
    for (year, month, day, expected) in [
        (2024, 1, 31, "2024-02-29"),
        (1900, 1, 31, "1900-02-28"),
        (2000, 1, 31, "2000-02-29"),
        (2024, 12, 31, "2025-01-31"),
        (2024, 2, 29, "2024-03-29"),
    ] {
        let mut input = Input::default();
        input.supply_instant(
            p.key(&[Segment::Member("now".into())]).expect("now"),
            date(year, month) + (day - 1) * 86_400_000_000 + 1,
        );
        let a = p.evaluate(input).expect("date");
        assert_eq!(
            a.date(label(&p, "shifted"))
                .expect("next month")
                .to_string(),
            format!("{expected}T00:00:00.000001Z")
        );
        if day == 29 {
            assert_eq!(
                a.date(label(&p, "next_year"))
                    .expect("next year")
                    .to_zoned_datetime(jiff::tz::TimeZone::UTC)
                    .date()
                    .to_string(),
                "2025-02-28"
            );
        }
        assert!(matches!(
            a.outcome(label(&p, "fraction")),
            Some(Outcome::Violation(_))
        ));
    }
}

#[test]
fn calendar_period_membership_and_completed_months() {
    let src = "spec annual_return
rule prior: 2024-02-29 in past calendar month
rule week_match: 2024-02-29 in calendar week
rule year_match: 2024-01-31 in calendar year
rule result: 0 unless prior and week_match and year_match then 1
rule whole: (2024-01-31...2024-02-29) as month as number
rule pending: (2024-01-31...2024-02-28) as month as number
rule days: (2024-01-31...2024-02-29) as day as number";
    let p = load_saved(
        &artifact(src)
            .expect("calendar periods")
            .into_bytes()
            .expect("save periods"),
    );
    let mut input = Input::default();
    input.supply_instant(
        p.key(&[Segment::Member("now".into())]).expect("clock"),
        date(2024, 3),
    );
    let a = p.evaluate(input).expect("calendar inputs");
    for (name, value) in [("result", 1), ("whole", 1), ("pending", 0), ("days", 29)] {
        assert_eq!(integer(&a, label(&p, name)), value, "{name}");
    }
}

#[test]
fn parent_constraints_precede_child_constraints_and_check_list_items() {
    let src = "spec codes
data code: number -> minimum 10

spec annual_return
uses codes
data primary: codes.code -> minimum 20
data codes_used: codes.code list -> add 10, 11
rule result: codes_used -> sum";
    let p = load_saved(
        &artifact(src)
            .expect("type inheritance")
            .into_bytes()
            .expect("save"),
    );
    let mut input = Input::default();
    input.supply(
        p.key(&[Segment::Member("primary".into())]).expect("code"),
        ReqVal::Num(from_i64(5)),
    );
    let a = p.evaluate(input).expect("primary");
    let Some(Outcome::Violation(v)) = a.outcome(label(&p, "primary")) else {
        panic!("parent requirement")
    };
    let &[src] = a.heap().sources_of(v) else {
        panic!("one failure")
    };
    let Cell::Source(_, Req::Stated(crate::runtime::goal::MINIMUM, args)) = a.heap().cells[src]
    else {
        panic!("minimum")
    };
    assert_eq!(integer(&a, label(&p, "result")), 21);
    assert_eq!(args.len, 1);
    assert_eq!(
        small_integer(&num_of(a.heap(), a.heap().ids_of(args)[0]).expect("parent minimum")),
        Some(10)
    );
    let mut input = Input::default();
    input.values.push(ReqVal::Num(from_i64(5)));
    input.supply(
        p.key(&[Segment::Member("codes_used".into())])
            .expect("codes"),
        ReqVal::List(vec![0]),
    );
    let a = p.evaluate(input).expect("list");
    assert!(matches!(
        a.outcome(label(&p, "result")),
        Some(Outcome::Violation(_))
    ));
}

#[test]
fn numeric_range_constraints_check_endpoints_and_span() {
    let src = "spec annual_return
data band: number range
  -> lower 5
  -> upper 25
  -> minimum 10
  -> default 10...22
rule result: band as number";
    let p = load_saved(&artifact(src).expect("band").into_bytes().expect("save"));
    assert_eq!(
        integer(
            &p.evaluate(Input::default()).expect("band"),
            label(&p, "result")
        ),
        12
    );
    for (lo, hi, goal) in [
        (1, 16, crate::runtime::goal::LOWER),
        (7, 26, crate::runtime::goal::UPPER),
        (7, 15, crate::runtime::goal::MINIMUM),
    ] {
        let mut input = Input::default();
        input
            .values
            .extend([ReqVal::Num(from_i64(lo)), ReqVal::Num(from_i64(hi))]);
        input.supply(
            p.key(&[Segment::Member("band".into())]).expect("band"),
            ReqVal::Range(0, 1),
        );
        let a = p.evaluate(input).expect("supplied band");
        let Some(Outcome::Violation(v)) = a.outcome(label(&p, "result")) else {
            panic!("refused band")
        };
        let &[src] = a.heap().sources_of(v) else {
            panic!("one failure")
        };
        assert!(matches!(a.heap().cells[src],Cell::Source(_,Req::Stated(g,_)) if g==goal));
    }
}

#[test]
fn derived_units_keep_the_written_conversion_scale() {
    let src = "spec annual_return
data force: measure
  -> unit kilonewton: 1000 newton
  -> unit newton: kilogram * meter / second^2
data mass: measure
  -> unit kilogram: 1
data distance: measure
  -> unit meter: 1
data duration: measure
  -> unit second: 1
data load: force -> default 3 kilonewton
rule result: load as newton as number";
    let p = load_saved(&artifact(src).expect("force").into_bytes().expect("save"));
    let a = p.evaluate(Input::default()).expect("conversion");
    assert_eq!(integer(&a, label(&p, "result")), 3000);
    for invalid in [
        src.replace("1000 newton", "1000 kilogram / second"),
        src.replace("meter / second^2", "meter / mystery^2"),
        src.replace("kilogram * meter / second^2", "kilonewton * meter"),
    ] {
        assert!(artifact(&invalid).is_err());
    }
}

#[test]
fn compound_units_resolve_the_instance_of_each_factor() {
    let source = "spec exchange
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate

spec annual_return
uses purchase: exchange -> with rate: 3
uses sale: exchange -> with rate: 6
data distance: measure
  -> unit meter: 1
data price: measure
  -> unit bought: purchase.money.gbp / meter
  -> unit sold: sale.money.gbp / meter
rule result: 8 bought as sold as number";
    let p = load_saved(&artifact(source).expect("price").into_bytes().expect("save"));
    let a = p.evaluate(Input::default()).expect("priced");
    assert_eq!(integer(&a, label(&p, "result")), 4);
}

#[test]
fn units_report_the_cycle_and_reject_ambiguous_forward_references() {
    let source = "spec annual_return
data length: measure
  -> unit meter: 1
  -> unit foot: 12 inch
  -> unit inch: 0.083 foot
rule result: 1 meter";
    let Err(Error::Cycle(spans)) = artifact(source) else {
        panic!("expected a cycle between foot and inch")
    };
    assert_eq!(spans.len(), 2);
    for (site, unit) in spans.iter().zip(["foot", "inch"]) {
        assert!(source[site.start..site.end].contains(unit));
    }
    let source = "spec annual_return
data mass: measure
  -> unit kilo: 1
data distance: measure
  -> unit meter: 1
data density: measure
  -> unit per_meter: kilo / meter
data weight: measure
  -> unit gram: 1
  -> unit kilo: 1000 gram
rule result: 1 per_meter";
    assert!(
        matches!(artifact(source),Err(Error::Source(issue)) if issue.message.contains("ambiguous factor kilo"))
    );
    let qualified = source.replace("kilo / meter", "mass.kilo / meter");
    let p = load_saved(
        &artifact(&qualified)
            .expect("qualified factor")
            .into_bytes()
            .expect("save density"),
    );
    let a = p.evaluate(Input::default()).expect("density");
    assert!(matches!(
        a.outcome(label(&p, "result")),
        Some(Outcome::Val(_))
    ));
}

#[test]
fn nested_template_binding_shares_only_the_named_field() {
    let source = "spec employer
data rate: number
data bonus: number
rule premium: rate + bonus

spec employee
uses employer
rule contribution: employer.premium

spec annual_return
data rate: number
uses template: employee -> with employer.rate: rate
data staff: template list -> add template, template
rule total: staff -> sum contribution
rule original: template.contribution";
    let p = load_saved(
        &artifact(source)
            .expect("employee plan")
            .into_bytes()
            .expect("save"),
    );
    let staff = Segment::Member("staff".into());
    let path = |i, name: &str| {
        let mut v = if i == 0 {
            vec![Segment::Application("template".into())]
        } else {
            vec![staff.clone(), Segment::Position(i)]
        };
        v.extend([
            Segment::Application("employer".into()),
            Segment::Member(name.into()),
        ]);
        v
    };
    for replace in [false, true] {
        for complete in [false, true] {
            let mut input = Input::default();
            if replace {
                input.supply(
                    p.key(std::slice::from_ref(&staff)).expect("rows"),
                    ReqVal::Rows(2),
                );
            }
            input.supply(
                p.key(&[Segment::Member("rate".into())])
                    .expect("shared rate"),
                ReqVal::Num(from_i64(10)),
            );
            for (i, n) in [(0, 40), (1, 3), (2, 7)] {
                if i == 2 && !complete {
                    continue;
                }
                input.supply(
                    p.key(&path(i, "bonus")).expect("individual bonus"),
                    ReqVal::Num(from_i64(n)),
                );
            }
            let mut a = p.evaluate(input).expect("rows");
            assert_eq!(integer(&a, label(&p, "original")), 50);
            let total = label(&p, "total");
            if complete {
                assert_eq!(integer(&a, total), 30);
            } else {
                let missing = path(2, "bonus");
                let violations = a.violations(total).unwrap().expect("missing bonus");
                assert_eq!(violations.len(), 1);
                assert_eq!(violations[0].path, missing);
                assert!(a
                    .query(total)
                    .unwrap()
                    .expect("needed")
                    .0
                    .spells(&a.key(&missing).expect("row bonus")));
            }
            assert!(p.key(&path(1, "rate")).is_none());
        }
    }
}

#[test]
fn configured_rows_keep_their_own_request_lists() {
    let source = "spec payment
data amount: number

spec employee
uses payment
data rate: number
data payments: payment list
rule charge: (payments -> sum amount) * rate

spec annual_return
uses template: employee -> with rate: 3
data staff: template list -> add template, template
rule total: staff -> sum charge";
    let p = load_saved(&artifact(source).expect("staff").into_bytes().expect("save"));
    let staff = Segment::Member("staff".into());
    for replace in [true, false] {
        let mut input = Input::default();
        if replace {
            input.supply(
                p.key(std::slice::from_ref(&staff)).expect("staff"),
                ReqVal::Rows(2),
            );
        }
        for i in [1, 2] {
            let path = [
                staff.clone(),
                Segment::Position(i),
                Segment::Member("payments".into()),
            ];
            input.supply(p.key(&path).expect("payments"), ReqVal::Rows(i));
            for j in 1..=i {
                let mut key = path.to_vec();
                key.extend([Segment::Position(j), Segment::Member("amount".into())]);
                input.supply(
                    p.key(&key).expect("payment amount"),
                    ReqVal::Num(from_i64((10 * i + j) as i64)),
                );
            }
        }
        let a = p.evaluate(input).expect("independent payments");
        assert_eq!(integer(&a, label(&p, "total")), 162);
    }
}

#[test]
fn interest_follows_the_rate_of_each_selected_version() {
    let source="spec loan
rule annual_rate: 10%
spec loan 2026-07-01
rule principal: 36500
rule annual_rate: 20%

spec settlement
rule interest: periods -> sum (36500 * version.annual_rate * ((upper(period) - lower(period)) / 1 day) / 365)";
    let selection = Selection {
        book: None,
        name: "loan",
        instant: date(2026, 1),
    };
    let build = |src: &str| {
        compile_history(
            "loan.lemma",
            src,
            History {
                selection,
                end: date(2027, 1),
                rule: "annual_rate",
                shared: &[],
                consumer: Some(Selection {
                    name: "settlement",
                    ..selection
                }),
            },
            &ResourceLimits::representation(),
        )
    };
    let p = load_saved(&build(source).expect("loan").into_bytes().expect("save"));
    let a = p.evaluate(Input::default()).expect("loan interest");
    assert_eq!(integer(&a, label(&p, "interest")), 181 * 10 + 184 * 20);
    assert!(build(&source.replace("20%", "20")).is_err());
    assert!(build(&source.replace("version.annual_rate", "version.principal")).is_err());
}

#[test]
fn history_uses_only_the_selected_versions_argument_and_guard() {
    let source = "spec schedule
rule discount: 10
spec schedule 2026-07-01
rule discount: 20

spec tariff 2023
data discount: number
data eligible: boolean
rule due: 50 unless eligible then 50 - discount
spec tariff 2025
data discount: number
data eligible: boolean
rule due: 50

spec annual_return
data filed: date
data eligible: boolean
uses schedule
uses tariff
  -> effective filed
  -> with discount: schedule.discount
  -> with eligible: eligible
rule tax: tariff.due";
    let p = load_saved(
        &compile_history(
            "return.lemma",
            source,
            History {
                selection: Selection {
                    book: None,
                    name: "annual_return",
                    instant: date(2026, 1),
                },
                end: date(2027, 1),
                rule: "tax",
                shared: &["filed", "eligible"],
                consumer: None,
            },
            &ResourceLimits::representation(),
        )
        .expect("history")
        .into_bytes()
        .expect("save"),
    );
    for (year, eligible) in [(2024, Some(true)), (2024, Some(false)), (2026, None)] {
        let mut input = Input::default();
        input.supply_instant(
            p.key(&[Segment::Member("filed".into())])
                .expect("filing date"),
            date(year, 1),
        );
        if let Some(flag) = eligible {
            input.supply(
                p.key(&[Segment::Member("eligible".into())])
                    .expect("eligibility"),
                ReqVal::Bool(flag),
            );
        }
        let mut a = p.evaluate(input).expect("return");
        let expected = if eligible == Some(true) {
            vec![
                (date(2026, 1), date(2026, 7), 40),
                (date(2026, 7), date(2027, 1), 30),
            ]
        } else {
            vec![(date(2026, 1), date(2027, 1), 50)]
        };
        assert_eq!(periods(&p, &mut a), expected);
    }
}

#[test]
fn rates_and_fixed_payments_have_independent_history_types() {
    let source = "spec annual_return
rule fee: 40
rule discount: 10%
spec settlement
rule net: fee_total - fee_total * total";
    let selection = Selection {
        book: None,
        name: "annual_return",
        instant: date(2026, 1),
    };
    let artifact = compile_histories(
        "settlement.lemma",
        source,
        History {
            selection,
            end: date(2027, 1),
            rule: "discount",
            shared: &[],
            consumer: Some(Selection {
                name: "settlement",
                ..selection
            }),
        },
        &[HistoryOutput {
            rule: "fee",
            periods: "fees",
            total: "fee_total",
        }],
        &ResourceLimits::representation(),
    )
    .expect("histories");
    let p = load_saved(&artifact.into_bytes().expect("save"));
    let a = p.evaluate(Input::default()).expect("settlement");
    assert_eq!(integer(&a, label(&p, "net")), 36);
}

#[test]
fn history_follows_boolean_operands_only_until_the_deciding_read() {
    let source = "spec allowance
rule available: true
spec allowance 2026-03-01
rule available: false
spec annual_return
data children: boolean
data mortgage: boolean
uses allowance
rule tax: 40 unless children and allowance.available then 30
rule relief: 0 unless mortgage or allowance.available then 5";
    for (rule, flag, amounts) in [
        ("tax", false, vec![40]),
        ("tax", true, vec![30, 40]),
        ("relief", true, vec![5]),
        ("relief", false, vec![5, 0]),
    ] {
        let p = history_plan(source, rule);
        let mut a = p
            .evaluate(eligibility(&p, Some(flag), flag))
            .expect("return");
        let rows = periods(&p, &mut a);
        assert_eq!(rows.iter().map(|r| r.2).collect::<Vec<_>>(), amounts);
        assert_eq!(rows[0].0, date(2026, 1));
        assert_eq!(
            rows[0].1,
            if amounts.len() == 1 {
                date(2027, 1)
            } else {
                date(2026, 3)
            }
        );
    }
    let p = history_plan(source, "tax");
    let mut missing = p
        .evaluate(eligibility(&p, None, false))
        .expect("partial return");
    let total = label(&p, "total");
    let key = p
        .key(&[Segment::Member("children".into())])
        .expect("children");
    assert!(matches!(
        missing.outcome(total),
        Some(Outcome::Violation(_))
    ));
    assert!(missing
        .query(total)
        .unwrap()
        .expect("needed")
        .0
        .spells(&key));
}

#[test]
fn empty_payroll_skips_changes_to_the_employee_calculation() {
    let source = "spec employee
data salary: number
rule premium: salary * 20%
spec employee 2026-07-01
data salary: number
rule premium: salary * 30%
spec annual_return
uses employee
data staff: employee list
rule payroll: staff -> sum premium";
    let p = load_saved(
        &compile_history(
            "payroll.lemma",
            source,
            History {
                selection: Selection {
                    book: None,
                    name: "annual_return",
                    instant: date(2026, 1),
                },
                end: date(2027, 1),
                rule: "payroll",
                shared: &[],
                consumer: None,
            },
            &ResourceLimits::representation(),
        )
        .expect("history")
        .into_bytes()
        .expect("save"),
    );
    for active in [false, true] {
        let mut input = Input::default();
        for month in [1, 7] {
            let mut path = vec![
                Segment::Application(format!("annual_return@{}", date(2026, month))),
                Segment::Member("staff".into()),
            ];
            let has_salary = active || month == 7;
            input.supply(
                p.key(&path).expect("staff"),
                ReqVal::Rows(usize::from(has_salary)),
            );
            if has_salary {
                path.extend([Segment::Position(1), Segment::Member("salary".into())]);
                input.supply(p.key(&path).expect("salary"), ReqVal::Num(from_i64(100)));
            }
        }
        let mut a = p.evaluate(input).expect("payroll");
        assert_eq!(
            periods(&p, &mut a),
            if active {
                vec![
                    (date(2026, 1), date(2026, 7), 20),
                    (date(2026, 7), date(2027, 1), 30),
                ]
            } else {
                vec![(date(2026, 1), date(2027, 1), 0)]
            }
        );
    }
}

#[test]
fn one_filing_date_selects_the_template_for_each_independent_row() {
    let source = "spec tariff 2023
data income: number
data deduction: number
rule tax: (income - deduction) * 20%
spec tariff 2025
data deduction: number
data income: number
rule tax: (income - deduction) * 30%
spec annual_return
data filed: date
uses band: tariff
  -> effective filed
  -> with deduction: 10
data staff: band list -> add band, band
rule total: staff -> sum tax";
    let p = load_saved(&artifact(source).expect("staff").into_bytes().expect("save"));
    let staff = Segment::Member("staff".into());
    let path = |i, n: &str| {
        [
            staff.clone(),
            Segment::Position(i),
            Segment::Member(n.into()),
        ]
    };
    for (year, total) in [(2024, 60), (2026, 90)] {
        for replace in [true, false] {
            let mut input = Input::default();
            input.supply_instant(
                p.key(&[Segment::Member("filed".into())])
                    .expect("filing date"),
                date(year, 1),
            );
            if replace {
                input.supply(
                    p.key(std::slice::from_ref(&staff)).expect("staff"),
                    ReqVal::Rows(2),
                );
            }
            for (i, n) in [(1, 110), (2, 210)] {
                input.supply(
                    p.key(&path(i, "income")).expect("income"),
                    ReqVal::Num(from_i64(n)),
                );
                assert!(p.key(&path(i, "deduction")).is_none());
            }
            let a = p.evaluate(input).expect("employees");
            assert_eq!(integer(&a, label(&p, "total")), total);
        }
    }
}

#[test]
fn authored_requirements_preserve_the_message_and_skip_the_unused_value() {
    let source = r#"spec annual_return
data eligible: boolean
data allowance: number
rule tax: veto "No allowance for this filing"
  unless eligible then allowance
rule refund: allowance unless eligible then veto"#;
    let mut broken = artifact(source).expect("tax");
    broken.sources.messages.clear();
    assert!(matches!(
        broken.load(),
        Err(LoadError::Representation("invalid source map"))
    ));
    let mut extra = artifact(source).expect("tax");
    extra
        .sources
        .messages
        .push("No allowance for this filing".to_owned());
    let bytes = extra.into_bytes().expect("save");
    assert!(matches!(
        ExecutionPlan::from_bytes(&bytes, bytes.len()),
        Err(crate::runtime::CodecError::Admission(
            LoadError::Representation("invalid source map")
        ))
    ));
    let p = load_saved(&artifact(source).expect("tax").into_bytes().expect("save"));
    let tax = label(&p, "tax");
    let refund = label(&p, "refund");
    for flag in [true, false] {
        let mut input = Input::default();
        input.supply(
            p.key(&[Segment::Member("eligible".into())])
                .expect("eligibility"),
            ReqVal::Bool(flag),
        );
        let mut a = p.evaluate(input).expect("decision");
        let (stated, needed) = if flag { (refund, tax) } else { (tax, refund) };
        let sources = a.violations(stated).unwrap().expect("stated");
        assert_eq!(sources.len(), 1);
        assert!(matches!(sources[0].requirement, Req::Stated(..)));
        assert_eq!(
            sources[0].message,
            (!flag).then_some("No allowance for this filing")
        );
        assert!(matches!(
            a.violations(needed).unwrap().expect("needed")[0].requirement,
            Req::Present
        ));
        let key = p
            .key(&[Segment::Member("allowance".into())])
            .expect("allowance");
        assert!(!a
            .query(stated)
            .unwrap()
            .expect("stated query")
            .0
            .spells(&key));
    }
}

#[test]
fn list_expressions_append_calculated_values_and_retain_order() {
    let source = "spec annual_return
data payment: number
rule unpaid: number list
rule instalments: number list -> add 10, payment -> add 30
rule paid: instalments -> sum
rule first_payment: instalments -> first
rule last_payment: instalments -> last
rule outstanding: unpaid -> count";
    let p = load_saved(
        &artifact(source)
            .expect("instalments")
            .into_bytes()
            .expect("save"),
    );
    let empty = p.evaluate(Input::default()).expect("optional payment");
    assert_eq!(integer(&empty, label(&p, "outstanding")), 0);
    assert_eq!(integer(&empty, label(&p, "first_payment")), 10);
    assert_eq!(integer(&empty, label(&p, "last_payment")), 30);
    assert!(matches!(
        empty.outcome(label(&p, "paid")),
        Some(Outcome::Violation(_))
    ));
    let mut input = Input::default();
    input.supply(
        p.key(&[Segment::Member("payment".into())])
            .expect("payment"),
        ReqVal::Num(from_i64(20)),
    );
    let a = p.evaluate(input).expect("paid");
    assert_eq!(integer(&a, label(&p, "paid")), 60);
    assert!(artifact(&source.replace("10, payment", "10, true")).is_err());
}

#[test]
fn ratio_bands_and_numeric_range_lists_round_trip() {
    let source = "spec annual_return
data band: ratio range -> default 10%...20%
rule qualifies: 15% in band
rule excluded: 20% in band
rule bands: number range list -> add 1...4, 4...9
rule ceiling: upper(bands -> last)";
    let p = load_saved(&artifact(source).expect("bands").into_bytes().expect("save"));
    let a = p.evaluate(Input::default()).expect("discount");
    for (name, expected) in [("qualifies", true), ("excluded", false)] {
        let Some(Outcome::Val(id)) = a.outcome(label(&p, name)) else {
            panic!("expected a decision")
        };
        assert!(matches!(a.heap().cells[id],Cell::Bool(b) if b==expected));
    }
    assert_eq!(integer(&a, label(&p, "ceiling")), 9);
}

#[test]
fn supplied_calendar_endpoints_and_items_are_checked_when_read() {
    let source = "spec annual_return
data term: date range
data deadlines: date list
rule expires: upper(term)
rule due: deadlines -> last";
    let p = load_saved(
        &artifact(source)
            .expect("calendar")
            .into_bytes()
            .expect("save"),
    );
    for end in [resolve::END - 1, resolve::END] {
        let mut input = Input::default();
        for instant in [date(2026, 1), end] {
            let item = input.instant(instant);
            input.values.push(item);
        }
        input.supply(
            p.key(&[Segment::Member("term".into())]).expect("term"),
            ReqVal::Range(0, 1),
        );
        input.supply(
            p.key(&[Segment::Member("deadlines".into())])
                .expect("dates"),
            ReqVal::List(vec![0, 1]),
        );
        let a = p.evaluate(input).expect("calendar inputs");
        for name in ["expires", "due"] {
            let l = label(&p, name);
            if end == resolve::END {
                assert!(matches!(a.outcome(l), Some(Outcome::Violation(_))));
            } else {
                assert_eq!(
                    a.date(l).expect("last instant").to_string(),
                    "9999-12-30T22:00:00.999999Z"
                );
            }
        }
    }
}

#[test]
fn work_units_expand_constant_force_and_preserve_conversion_scales() {
    let source = "spec annual_return
data energy: measure
  -> unit kilojoule: kilonewton * meter
  -> unit joule: kilogram * meter^2 / second^2
data force: measure
  -> unit kilonewton: 1000 kilogram * meter / second^2
data mass: measure
  -> unit kilogram: 1
data distance: measure
  -> unit meter: 1
data duration: measure
  -> unit second: 1
data work: energy -> default 3 kilojoule
rule result: work as joule as number";
    let p = load_saved(
        &artifact(source)
            .expect("work units")
            .into_bytes()
            .expect("save"),
    );
    let a = p.evaluate(Input::default()).expect("conversion");
    assert_eq!(integer(&a, label(&p, "result")), 3000);
    assert!(artifact(&source.replace("meter^2", "meter^3")).is_err());
    let dynamic = source.replace(
        "kilogram: 1",
        "gram: 1\n  -> unit kilogram: rate\ndata rate: number",
    );
    let plan = load(artifact(&dynamic).expect("data-dependent unit of force"));
    let path = [Segment::Member("rate".into())];
    let result = label(&plan, "result");
    let open = plan.evaluate(Input::default()).expect("open rate");
    let sources = open.violations(result).unwrap().expect("work");
    assert_eq!(sources.len(), 1);
    assert_eq!(sources[0].path, path);
    assert!(matches!(sources[0].requirement, Req::Present));
    for n in [0, -1, 5] {
        let mut input = Input::default();
        input.supply(plan.key(&path).expect("rate"), ReqVal::Num(from_i64(n)));
        let answer = plan.evaluate(input).expect("mass scale");
        if n > 0 {
            assert_eq!(integer(&answer, result), 3000);
        } else {
            let sources = answer.violations(result).unwrap().expect("work");
            assert_eq!(sources.len(), 1);
            let Req::ScalePositive(m, u, _) = sources[0].requirement else {
                panic!("nonpositive unit")
            };
            assert_eq!(
                plan.sources().definitions[0].sizes[&(*m, *u)].name,
                "kilogram"
            );
        }
    }
}

#[test]
fn filing_date_selects_an_entire_schedule_with_request_rows() {
    let source = "spec employee
data salary: number
spec schedule 2023
uses employee
data staff: employee list
rule tax: (staff -> sum salary) * 20%
spec schedule 2025
uses employee
data staff: employee list
rule tax: (staff -> sum salary) * 30%
spec annual_return
data filed: date
uses schedule -> effective filed
rule result: schedule.tax";
    let p = load_saved(
        &artifact(source)
            .expect("schedule")
            .into_bytes()
            .expect("save"),
    );
    let staff = [
        Segment::Application("schedule".into()),
        Segment::Member("staff".into()),
    ];
    let path = |i| {
        [
            staff[0].clone(),
            staff[1].clone(),
            Segment::Position(i),
            Segment::Member("salary".into()),
        ]
    };
    let mut malformed = Input::default();
    malformed.supply(p.key(&staff).expect("staff"), ReqVal::Rows(1));
    let amount = malformed.instant(date(2026, 1));
    malformed.supply(
        p.key(&[Segment::Member("filed".into())])
            .expect("filing date"),
        amount,
    );
    // The first generated version key must not satisfy a caller's invalid reference.
    if let ReqVal::Amount(_, factors) = &mut malformed.values[1] {
        factors[0].path = malformed.paths.len();
    }
    assert!(matches!(
        p.evaluate(malformed),
        Err(RequestError::InvalidValue(1))
    ));
    let result = label(&p, "result");
    for (year, tax) in [(2024, 60), (2026, 90)] {
        for complete in [false, true] {
            let mut input = Input::default();
            input.supply_instant(
                p.key(&[Segment::Member("filed".into())])
                    .expect("filing date"),
                date(year, 1),
            );
            for i in 1..=if complete { 2 } else { 1 } {
                input.supply(
                    p.key(&path(i)).expect("salary"),
                    ReqVal::Num(from_i64(i as i64 * 100)),
                );
            }
            input.supply(p.key(&staff).expect("staff"), ReqVal::Rows(2));
            let mut answer = p.evaluate(input).expect("request rows");
            if complete {
                assert_eq!(integer(&answer, result), tax);
            } else {
                let keys = answer.keys(&path(2));
                assert_eq!(keys.len(), 2);
                let (needed, _) = answer.query(result).unwrap().expect("salary demand");
                assert_eq!(keys.iter().filter(|k| needed.spells(k)).count(), 1);
            }
        }
    }
}

#[test]
fn keyed_selectable_rows_resolve_fields_by_name_and_reject_duplicates() {
    let source = "spec tariff 2023
data code: number
data price: number
rule tax: price * 20%
spec tariff 2025
data price: number
data code: number
rule tax: price * 30%
spec annual_return
data filed: date
uses band: tariff -> effective filed
data rates: band list -> key code -> add band, band
rule result: (rates -> find 20).tax";
    let p = load_saved(
        &artifact(source)
            .expect("keyed version")
            .into_bytes()
            .expect("save"),
    );
    let result = label(&p, "result");
    let rates = Segment::Member("rates".into());
    for (year, tax) in [(2024, 40), (2026, 60)] {
        for replace in [true, false] {
            for duplicate in [true, false] {
                let mut input = Input::default();
                input.supply_instant(
                    p.key(&[Segment::Member("filed".into())])
                        .expect("filing date"),
                    date(year, 1),
                );
                if replace {
                    input.supply(
                        p.key(std::slice::from_ref(&rates)).expect("rates"),
                        ReqVal::Rows(2),
                    );
                }
                for i in [1, 2] {
                    for (field, n) in [
                        ("code", if duplicate { 20 } else { 10 * i }),
                        ("price", 100 * i),
                    ] {
                        input.supply(
                            p.key(&[
                                rates.clone(),
                                Segment::Position(i),
                                Segment::Member(field.into()),
                            ])
                            .expect("tariff"),
                            ReqVal::Num(from_i64(n as i64)),
                        );
                    }
                }
                let a = p.evaluate(input).expect("intake");
                if duplicate {
                    assert!(matches!(a.outcome(result), Some(Outcome::Violation(_))));
                } else {
                    assert_eq!(integer(&a, result), tax);
                }
            }
        }
    }
}

#[test]
fn nested_configured_payments_keep_independent_open_inputs() {
    let source = "spec payment
data amount: number
data levy: number
rule net: amount - levy
spec employee
data rate: number
uses wage: payment -> with levy: 2
data payments: wage list -> add wage
rule charge: (payments -> sum net) * rate
spec annual_return
uses template: employee -> with rate: 3
data staff: template list -> add template, template
rule total: staff -> sum charge";
    let p = load_saved(
        &artifact(source)
            .expect("nested staff")
            .into_bytes()
            .expect("save"),
    );
    let staff = Segment::Member("staff".into());
    for outer in [true, false] {
        for inner in [true, false] {
            let mut input = Input::default();
            if outer {
                input.supply(
                    p.key(std::slice::from_ref(&staff)).expect("staff"),
                    ReqVal::Rows(2),
                );
            }
            for i in [1, 2] {
                let mut path = vec![
                    staff.clone(),
                    Segment::Position(i),
                    Segment::Member("payments".into()),
                ];
                if inner {
                    input.supply(p.key(&path).expect("payments"), ReqVal::Rows(1));
                }
                path.extend([Segment::Position(1), Segment::Member("amount".into())]);
                input.supply(
                    p.key(&path).expect("amount"),
                    ReqVal::Num(from_i64((10 * i) as i64)),
                );
                path[4] = Segment::Member("levy".into());
                assert!(p.key(&path).is_none());
            }
            assert_eq!(
                integer(&p.evaluate(input).expect("intake"), label(&p, "total")),
                78
            );
        }
    }
}

#[test]
fn payroll_history_consults_a_schedule_only_for_eligible_employees() {
    let source = "spec allowance
rule amount: 10
spec allowance 2026-07-01
rule amount: 20
spec employee
data eligible: boolean
uses allowance
rule premium: 0 unless eligible then allowance.amount
spec annual_return
uses employee
data staff: employee list
rule payroll: staff -> sum premium";
    let p = load_saved(
        &compile_history(
            "payroll.lemma",
            source,
            History {
                selection: Selection {
                    book: None,
                    name: "annual_return",
                    instant: date(2026, 1),
                },
                end: date(2027, 1),
                rule: "payroll",
                shared: &[],
                consumer: None,
            },
            &ResourceLimits::representation(),
        )
        .expect("row history")
        .into_bytes()
        .expect("save"),
    );
    for flags in [[false, false], [false, true], [true, false]] {
        let mut input = Input::default();
        for month in [1, 7] {
            let path = [
                Segment::Application(format!("annual_return@{}", date(2026, month))),
                Segment::Member("staff".into()),
            ];
            input.supply(p.key(&path).expect("staff"), ReqVal::Rows(2));
            for (i, flag) in flags.iter().enumerate() {
                let mut key = path.to_vec();
                key.extend([Segment::Position(i + 1), Segment::Member("eligible".into())]);
                input.supply(p.key(&key).expect("eligible"), ReqVal::Bool(*flag));
            }
        }
        let mut a = p.evaluate(input).expect("staff request");
        let expected = if flags.contains(&true) {
            vec![
                (date(2026, 1), date(2026, 7), 10),
                (date(2026, 7), date(2027, 1), 20),
            ]
        } else {
            vec![(date(2026, 1), date(2027, 1), 0)]
        };
        let trace = a.trace(label(&p, "total")).unwrap().expect("payroll trace");
        for (i, flag) in flags.iter().enumerate() {
            let path = [
                Segment::Application(format!("annual_return@{}", date(2026, 1))),
                Segment::Member("staff".into()),
                Segment::Position(i + 1),
                Segment::Application("allowance".into()),
            ];
            assert_eq!(
                trace.iter().any(|step| trace.instance(step) == path
                    && step.origins.iter().any(|o| o.declaration == "amount")),
                *flag
            );
        }
        assert_eq!(periods(&p, &mut a), expected);
    }
}

#[test]
fn time_standings_keep_offsets_without_wrapping_and_validate_requests() {
    let source = "spec annual_return
data clock: time
rule opening: 14:00+02:00
rule closing: 23:00-02:00
rule early: 01:00+02:00
rule elapsed: (closing - opening) / 1 hour
rule deadline: clock + 1 hour
rule local: 2026-02-01T22:15+02:00 as time";
    let p = load_saved(
        &artifact(source)
            .expect("working times")
            .into_bytes()
            .expect("save"),
    );
    let hour = 3_600_000_000;
    for h in [-24, -23, 10, 47, 48] {
        let mut input = Input::default();
        let value = input.time(h * hour);
        input.supply(
            p.key(&[Segment::Member("clock".into())]).expect("clock"),
            value,
        );
        let a = p.evaluate(input).expect("clock input");
        assert_eq!(a.time(label(&p, "opening")), Ok(12 * hour));
        assert_eq!(a.time(label(&p, "closing")), Ok(25 * hour));
        assert_eq!(a.time(label(&p, "early")), Ok(-hour));
        assert_eq!(a.time(label(&p, "local")), Ok(20 * hour + hour / 4));
        assert_eq!(integer(&a, label(&p, "elapsed")), 13);
        assert!(matches!(
            a.date(label(&p, "early")),
            Err(crate::runtime::DateError::ExpectedDate)
        ));
        assert_eq!(a.time(label(&p, "clock")).is_ok(), (-23..48).contains(&h));
        if (-23..47).contains(&h) {
            assert_eq!(a.time(label(&p, "deadline")), Ok((h + 1) * hour));
        } else {
            assert!(matches!(
                a.time(label(&p, "deadline")),
                Err(crate::runtime::DateError::Violation(_))
            ));
        }
    }
    for expression in [
        "12:00:00.0000001",
        "clock + clock",
        "clock - 2027-01-01",
        "clock + 1 month",
        "clock * 2",
    ] {
        assert!(artifact(&format!(
            "spec annual_return\ndata clock: time\nrule result: {expression}"
        ))
        .is_err());
    }
}

#[test]
fn office_hours_preserve_time_types_in_ranges_and_lists() {
    let source = "spec annual_return
data hours: time range -> default 08:00...17:00
data appointments: time list -> add 08:30, 12:45
rule start: lower(hours)
rule finish: upper(hours)
rule available: (appointments -> last) in hours
rule earlier: appointments -> first";
    let p = load_saved(
        &artifact(source)
            .expect("working times")
            .into_bytes()
            .expect("save"),
    );
    let a = p.evaluate(Input::default()).expect("office hours");
    let minute = 60_000_000;
    for (name, minutes) in [("start", 480), ("finish", 1020), ("earlier", 510)] {
        assert_eq!(a.time(label(&p, name)), Ok(minutes * minute));
    }
    let Some(Outcome::Val(id)) = a.outcome(label(&p, "available")) else {
        panic!("appointment check")
    };
    assert!(matches!(a.heap().cells[id], Cell::Bool(true)));
}

mod composition;
mod constraints;
mod history;
mod units;

#[test]
fn saved_trace_preserves_each_use_of_an_interned_operand() {
    let source = "spec annual_return\ndata income: number\nrule amount: income + income";
    let p = load_saved(
        &artifact(source)
            .expect("income")
            .into_bytes()
            .expect("save"),
    );
    let mut input = Input::default();
    input.supply(
        p.key(&[Segment::Member("income".into())]).expect("income"),
        ReqVal::Num(from_i64(40)),
    );
    let mut answer = p.evaluate(input).expect("request");
    let trace = answer.trace(label(&p, "amount")).unwrap().expect("explain");
    let starts = trace
        .iter()
        .flat_map(|s| &s.origins)
        .filter(|o| o.declaration == "amount" && &source[o.span.start..o.span.end] == "income")
        .map(|o| o.span.start)
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(starts.len(), 2);
}

#[test]
fn month_selector_with_negative_offset_changes_at_the_exact_instant() {
    let source = "spec tariff
rule rate: 10
spec tariff 2027-03-02:00
rule rate: 15
spec annual_return
uses before: tariff 2027-03-01T01:59:59Z
uses after: tariff 2027-03-01T02:00Z
rule first_rate: before.rate
rule second_rate: after.rate";
    let p = load_saved(
        &artifact(source)
            .expect("month offset")
            .into_bytes()
            .expect("save"),
    );
    let a = p.evaluate(Input::default()).expect("selected tariffs");
    assert_eq!(integer(&a, label(&p, "first_rate")), 10);
    assert_eq!(integer(&a, label(&p, "second_rate")), 15);
}

#[test]
fn closed_primitive_failures_are_reported_before_requests() {
    let division = "constant expression divides by zero";
    for (expr, offending, expected) in [
        ("1 / (2 - 2)", "1 / (2 - 2)", division),
        (
            "sqrt(-1)",
            "sqrt(-1)",
            "constant operand is outside the operation's domain",
        ),
        ("income + (3 / 0)", "3 / 0", division),
    ] {
        let source = format!("spec annual_return\ndata income: number\nrule net: {expr}");
        let Err(Error::Source(issue)) = artifact(&source) else {
            panic!("expected a planning error for {expr}")
        };
        let at = issue.source.unwrap();
        let message = issue.message;
        assert_eq!(message, expected, "{expr}");
        assert_eq!(&source[at.start..at.end], offending);
    }
    let p = load(
        artifact("spec annual_return\ndata income: number\nrule net: 3 / income")
            .expect("variable divisor"),
    );
    let mut input = Input::default();
    input.supply(
        p.key(&[Segment::Member("income".into())]).expect("income"),
        ReqVal::Num(from_i64(0)),
    );
    assert!(matches!(
        p.evaluate(input)
            .expect("variable")
            .outcome(label(&p, "net")),
        Some(Outcome::Violation(_))
    ));
}

#[test]
fn numbered_find_returns_the_requested_row_or_a_position_requirement() {
    for position in ["2", "0", "3", "1.5", "0.5"] {
        let src = TARIFFS
            .replace("  -> key code\n", "")
            .replace("find 20", &format!("find {position}"));
        let p = load_saved(
            &artifact(&src)
                .expect("numbered rates")
                .into_bytes()
                .expect("save"),
        );
        let a = p.evaluate(Input::default()).expect("read rates");
        let result = label(&p, "result");
        if position == "2" {
            assert_eq!(integer(&a, result), 52);
        } else {
            let Some(Outcome::Violation(v)) = a.outcome(result) else {
                panic!("missing rate at {position}")
            };
            let &[source] = a.heap().sources_of(v) else {
                panic!("one position")
            };
            let Cell::Source(_, req) = &a.heap().cells[source] else {
                panic!("position source")
            };
            if position.contains('.') {
                assert!(matches!(req, Req::CountWhole(_)));
            } else {
                assert!(matches!(req, Req::Stated(crate::runtime::goal::NO_ROW, _)));
            }
        }
    }
}

#[test]
fn written_catalog_rows_are_sealed_and_keyed() {
    let src = TARIFFS.replace("data rates", "rule rates");
    let p = load_saved(&artifact(&src).expect("catalog").into_bytes().expect("save"));
    let a = p.evaluate(Input::default()).expect("read rates");
    assert_eq!(integer(&a, label(&p, "result")), 52);
    for invalid in [
        src.replace(", price: 37", ""),
        src.replace("code: 10", "code: 20"),
    ] {
        assert!(artifact(&invalid).is_err());
    }
}

#[test]
fn appended_rows_keep_the_list_key_and_validate_read_descendants() {
    let src = TARIFFS.replace(
        "rule result: (rates -> find 20).price",
        "rule extra: rates -> add code: 30, price: 64
rule large: extra -> where price > 40
rule result: (large -> find 30).price",
    );
    let p = load_saved(
        &artifact(&src)
            .expect("extended tariff")
            .into_bytes()
            .expect("save"),
    );
    let a = p.evaluate(Input::default()).expect("read rates");
    assert_eq!(integer(&a, label(&p, "result")), 64);
    let nested = format!(
        "spec district\ndata zone: number\n\n{}",
        src.replace("spec tariff", "spec tariff\nuses district")
    );
    let p = load(artifact(&nested).expect("unused district input"));
    assert_eq!(
        integer(&p.evaluate(Input::default()).unwrap(), label(&p, "result")),
        64
    );
    let read = nested.replace("price > 40", "price > district.zone");
    assert!(matches!(artifact(&read),Err(Error::Source(issue)) if issue.message.contains("zone")));
}

#[test]
fn list_binding_passes_the_source_list_to_the_consumer() {
    let src = "spec payment
data amount: number
spec ledger
uses payment
data lines: payment list
rule total: lines -> sum amount
spec annual_return
uses payment
data payments: payment list -> add amount: 40 -> add amount: 60
uses report: ledger -> with lines: payments
rule result: report.total";
    let p = load_saved(
        &artifact(src)
            .expect("bound rows")
            .into_bytes()
            .expect("save"),
    );
    let a = p.evaluate(Input::default()).expect("payments");
    assert_eq!(integer(&a, label(&p, "result")), 100);
}

#[test]
fn named_uses_make_new_rows_with_independent_open_inputs() {
    let src = "spec payment
data amount: number
data rate: number
rule tax: amount * rate
spec ledger
uses payment
data lines: payment list
rule total: lines -> sum tax
spec annual_return
uses local: payment -> with rate: 2
uses overseas: payment -> with rate: 3
uses report: ledger -> with lines: local, overseas
rule result: report.total";
    let p = load_saved(
        &artifact(src)
            .expect("copied rows")
            .into_bytes()
            .expect("save"),
    );
    let mut input = Input::default();
    for (pos, value) in [(1, 10), (2, 20)] {
        let path = vec![
            Segment::Application("report".into()),
            Segment::Member("lines".into()),
            Segment::Position(pos),
            Segment::Member("amount".into()),
        ];
        let key = p.key(&path).expect("copied payment");
        assert_eq!(p.caller_path(&key), Some(path));
        input.supply(key, ReqVal::Num(from_i64(value)));
    }
    let a = p.evaluate(input).expect("payments");
    assert_eq!(integer(&a, label(&p, "result")), 80);
}

#[test]
fn written_use_rows_inherit_only_explicit_bindings() {
    let src = "spec payment
data amount: number
data rate: number
rule tax: amount * rate
spec annual_return
uses payment
uses local: payment -> with rate: 2
uses overseas: payment -> with rate: 3
data lines: payment list -> add local, overseas, local
rule result: lines -> sum tax";
    let p = load_saved(
        &artifact(src)
            .expect("named payments")
            .into_bytes()
            .expect("save"),
    );
    let mut input = Input::default();
    for (pos, value) in [(1, 10), (2, 20), (3, 30)] {
        let path = vec![
            Segment::Member("lines".into()),
            Segment::Position(pos),
            Segment::Member("amount".into()),
        ];
        input.supply(p.key(&path).expect("payment"), ReqVal::Num(from_i64(value)));
    }
    let a = p.evaluate(input).expect("payments");
    assert_eq!(integer(&a, label(&p, "result")), 140);
}

#[test]
fn bound_self_list_uses_fresh_instances_of_the_component_definition() {
    let src = "spec component
data price: number
data parts: component list
rule subtotal: parts -> sum parts.price
spec inventory
uses component
data pieces: component list
rule amount: pieces -> sum pieces.price
spec annual_return
uses bracket: component
uses panel: component
uses kit: component -> with parts: bracket, panel
uses invoice: inventory -> with pieces: kit.parts
rule via_invoice: invoice.amount
rule result: kit.subtotal";
    let p = load_saved(
        &artifact(src)
            .expect("component assemblies")
            .into_bytes()
            .expect("save"),
    );
    let mut input = Input::default();
    for (pos, value) in [(1, 10), (2, 20)] {
        let path = vec![
            Segment::Application("kit".into()),
            Segment::Member("parts".into()),
            Segment::Position(pos),
            Segment::Member("price".into()),
        ];
        input.supply(
            p.key(&path).expect("part price"),
            ReqVal::Num(from_i64(value)),
        );
    }
    let a = p.evaluate(input).expect("assembly");
    assert_eq!(integer(&a, label(&p, "result")), 30);
    assert_eq!(integer(&a, label(&p, "via_invoice")), 30);
}

#[test]
fn circular_row_copies_and_scalar_list_substitutions_are_source_errors() {
    let src = "spec component
data price: number
data parts: component list
spec annual_return
uses bracket: component -> with parts: panel
uses panel: component -> with parts: bracket
rule result: bracket.price";
    assert!(matches!(artifact(src),Err(Error::Cycle(sites)) if sites.len()==2));
    assert!(matches!(
        artifact(&src.replace("parts: bracket", "parts: 12")),
        Err(Error::Source(_))
    ));
}

#[test]
fn a_keyed_view_preserves_numbered_lookup_on_the_original_list() {
    let src = TARIFFS.replace("  -> key code\n", "").replace(
        "rule result: (rates -> find 20).price",
        "rule tariffs: rates -> key code
rule result: (tariffs -> find 20).price
rule numbered: (rates -> find 1).price",
    );
    let p = load_saved(
        &artifact(&src)
            .expect("keyed view")
            .into_bytes()
            .expect("save"),
    );
    let a = p.evaluate(Input::default()).expect("read rates");
    assert_eq!(integer(&a, label(&p, "result")), 52);
    assert_eq!(integer(&a, label(&p, "numbered")), 37);
}

#[test]
fn dynamic_selection_follows_direct_row_spec_changes() {
    let src = "spec payment 2023
data amount: number
rule tax: amount * 2
spec payment 2025
data amount: number
rule tax: amount * 3
spec ledger 2023
uses payment
data lines: payment list -> add amount: 40
rule total: lines -> sum tax
spec annual_return
data filed: date
uses report: ledger -> effective filed
rule result: report.total";
    let p = load_saved(
        &artifact(src)
            .expect("dated payments")
            .into_bytes()
            .expect("save"),
    );
    for (year, total) in [(2024, 80), (2025, 120)] {
        let mut input = Input::default();
        input.supply_instant(
            p.key(&[Segment::Member("filed".into())])
                .expect("filing date"),
            date(year, 1),
        );
        let a = p.evaluate(input).expect("payments");
        assert_eq!(integer(&a, label(&p, "result")), total);
    }
}

#[test]
fn copied_rows_retain_their_own_nested_row_replacements() {
    let source = "spec expense
data cost: number
spec employee
uses expense
data expenses: expense list -> add cost: 20
rule total: expenses -> sum cost
spec department
uses employee
data staff: employee list
rule budget: staff -> sum total
spec annual_return
uses analyst: employee
uses finance: department -> with staff: analyst, analyst
rule result: finance.budget";
    let p = load_saved(
        &artifact(source)
            .expect("expenses")
            .into_bytes()
            .expect("save"),
    );
    let mut input = Input::default();
    let mut path = vec![
        Segment::Application("finance".into()),
        Segment::Member("staff".into()),
        Segment::Position(2),
        Segment::Member("expenses".into()),
    ];
    input.supply(p.key(&path).expect("expenses"), ReqVal::Rows(1));
    path.extend([Segment::Position(1), Segment::Member("cost".into())]);
    input.supply(p.key(&path).expect("cost"), ReqVal::Num(from_i64(70)));
    let a = p.evaluate(input).expect("finance");
    assert_eq!(integer(&a, label(&p, "result")), 90);
}

#[test]
fn dynamic_reforms_validate_only_concurrent_interfaces() {
    let source = "spec levy 2023
rule allowance: 30
spec levy 2026
rule credit: 60
spec payroll 2023
uses levy
rule benefit: levy.allowance
spec payroll 2026
uses levy
rule benefit: levy.credit
spec annual_return
data filed: date
uses year: payroll -> effective filed
rule result: year.benefit";
    let p = load_saved(
        &artifact(source)
            .expect("coincident reforms")
            .into_bytes()
            .expect("save"),
    );
    for (year, n) in [(2025, 30), (2026, 60)] {
        let mut input = Input::default();
        input.supply_instant(
            p.key(&[Segment::Member("filed".into())])
                .expect("filing date"),
            date(year, 1),
        );
        assert_eq!(
            integer(
                &p.evaluate(input).expect("selected payroll"),
                label(&p, "result")
            ),
            n
        );
    }
    let Err(Error::Source(issue)) = artifact(&source.replace("payroll 2026", "payroll 2026-07-01"))
    else {
        panic!("missing allowance")
    };
    let message = issue.message;
    for value in ["levy", "allowance", "payroll", "2026-01-01", "2026-07-01"] {
        assert!(message.contains(value), "{message}");
    }
}

#[test]
fn keyed_lookup_can_follow_a_filter_without_a_named_intermediate() {
    let source = TARIFFS.replace("  -> key code\n", "").replace(
        "rates -> find",
        "rates -> where price > 40 -> key code -> find",
    );
    let p = load_saved(
        &artifact(&source)
            .expect("filtered lookup")
            .into_bytes()
            .expect("save"),
    );
    let a = p.evaluate(Input::default()).expect("rates");
    assert_eq!(integer(&a, label(&p, "result")), 52);
}

#[test]
fn literal_key_ranges_use_ordered_half_open_endpoints() {
    let source = TARIFFS
        .replace("code: number", "code: number range")
        .replace("code: 10,", "code: 20...10,")
        .replace("code: 20,", "code: 20...30,");
    let plan = load_saved(
        &artifact(&source)
            .expect("adjacent intervals")
            .into_bytes()
            .expect("save"),
    );
    let answer = plan
        .evaluate(Input::default())
        .expect("key at interval boundary");
    assert_eq!(integer(&answer, label(&plan, "result")), 52);
    for invalid in ["19...30", "30...19", "20...20"] {
        assert!(
            artifact(&source.replace("20...30", invalid)).is_err(),
            "{invalid}"
        );
    }
}

#[test]
fn literal_keys_compare_instants_and_check_declared_options() {
    let source = TARIFFS
        .replace("code: number", "code: time")
        .replace("code: 10,", "code: 14:00+02:00,")
        .replace("code: 20,", "code: 13:00,")
        .replace("find 20", "find 13:00");
    artifact(&source).expect("distinct clock times");
    assert!(artifact(&source.replace("code: 13:00,", "code: 12:00,")).is_err());
    let restricted = TARIFFS.replace("code: number", "code: number -> options 10, 20");
    artifact(&restricted).expect("declared key options");
    assert!(artifact(&restricted.replace("options 10, 20", "options 10, 30")).is_err());
}

#[test]
fn literal_keys_share_the_declared_measure_scale() {
    let source = "spec tariff
data money: measure
  -> unit eur: 1
  -> unit cent: 0.01 eur
data code: money
data price: number

spec annual_return
uses tariff
data rates: tariff list
  -> key code
  -> add code: 10 eur, price: 37
  -> add code: 2000 cent, price: 52
rule result: rates -> count";
    artifact(source).expect("distinct amounts");
    assert!(
        matches!(artifact(&source.replace("2000 cent","1000 cent")), Err(Error::Source(issue)) if issue.message.contains("overlapping"))
    );
}

#[test]
fn ranking_depends_on_dependencies_and_not_declaration_order() {
    let source = "spec annual_return
data earnings: number
data expenses: number
rule gross: earnings + 5
rule costs: expenses + 5
rule net: gross - costs";
    let compiled = artifact(source).expect("balances");
    let levels = |name: &str| {
        let d = compiled.program.root;
        let label = compiled.sources.definitions[d].label(name).expect("member");
        let member = compiled
            .annotations
            .members
            .iter()
            .find(|m| m.definition == d && m.label == label)
            .expect("evidence");
        let ann = &compiled.annotations.nodes[member.root];
        (ann.rank, ann.layer)
    };
    assert_eq!(levels("earnings"), levels("expenses"));
    assert_eq!(levels("gross"), levels("costs"));
    assert_eq!(levels("net").0, levels("gross").0);
    assert!(levels("net") > levels("gross"));
}

#[test]
fn long_unless_chains_keep_priority_and_only_demand_visited_guards() {
    use std::fmt::Write;
    for (level, expected) in [(0, None), (1, Some(16)), (2, Some(33))] {
        let mut source = format!(
            "spec annual_return\ndata exempt: boolean\ndata level: number -> default {level}\nrule result: 0\n  unless exempt then 100\n"
        );
        for i in 2..=33 {
            let threshold = match i {
                2 | 16 => 1,
                17 | 33 => 2,
                _ => 3,
            };
            writeln!(source, "  unless level >= {threshold} then {i}").expect("write clause");
        }
        let plan = load(artifact(&source).expect("discount levels"));
        let result = label(&plan, "result");
        let mut answer = plan.evaluate(Input::default()).expect("discount");
        if let Some(value) = expected {
            assert_eq!(integer(&answer, result), value);
        } else {
            assert!(matches!(
                answer.outcome(result),
                Some(Outcome::Violation(_))
            ));
        }
        let exempt = plan
            .key(&[Segment::Member("exempt".into())])
            .expect("exemption");
        let (needed, _) = answer.query(result).unwrap().expect("discount inputs");
        assert_eq!(needed.spells(&exempt), expected.is_none());
    }
}

#[test]
fn written_keys_compare_normalized_numbers_across_rows() {
    let source = TARIFFS.replace("code: 20,", "code: 10.00,");
    let Err(Error::Source(issue)) = artifact(&source) else {
        panic!("equivalent tariff codes must conflict");
    };
    let message = issue.message;
    assert_eq!(message, "duplicate or overlapping literal key");
}

#[test]
fn direct_plan_checks_the_source_and_preserves_explanations() {
    let build = |text| {
        compile_plan(
            "return.lemma",
            text,
            Selection {
                book: None,
                name: "annual_return",
                instant: 0,
            },
            &ResourceLimits::representation(),
        )
    };
    let plan = build(RETURN).expect("direct plan");
    let mut input = Input::default();
    input.supply(
        plan.key(&income("local_tax")).expect("income"),
        ReqVal::Num(from_i64(100)),
    );
    let mut answer = plan.evaluate(input).expect("return");
    let result = label(&plan, "result");
    assert_eq!(integer(&answer, result), 64);
    assert!(!answer.explain(result).unwrap().expect("reads").is_empty());
    assert!(matches!(
        build("spec annual_return\nrule amount: 1 / 0"),
        Err(Error::Source(_))
    ));
}

#[test]
fn root_explanations_keep_the_same_ordered_reads_after_dependency_queries() {
    use crate::runtime::eval::outcome::same_place;

    for (source, rule) in [
        (RETURN, "result"),
        (TARIFFS, "result"),
        (NESTED, "total"),
        (DYNAMIC, "days"),
    ] {
        let plan = load(artifact(source).expect("calculation"));
        let target = label(&plan, rule);
        let mut answer = plan.evaluate(Input::default()).expect("root outcomes");
        let before = answer.trace(target).unwrap().expect("root trace");
        answer.query(target).unwrap().expect("dependencies");
        let after = answer
            .trace(target)
            .unwrap()
            .expect("trace after dependency query");
        assert_eq!(before.len(), after.len());
        for (a, b) in before.iter().zip(after.iter()) {
            assert!(same_place(a.step.place, b.step.place));
            assert_eq!(before.instance(a), after.instance(b));
            assert_eq!(a.positions, b.positions);
            assert!(std::ptr::eq(a.identity, b.identity));
            assert!(a
                .origins
                .iter()
                .map(|o| (o.declaration, o.span))
                .eq(b.origins.iter().map(|o| (o.declaration, o.span))));
            assert_eq!(a.step.reads.len(), b.step.reads.len());
            assert!(a
                .step
                .reads
                .iter()
                .zip(&b.step.reads)
                .all(|(&x, &y)| same_place(x, y)));
            match (a.step.outcome, b.step.outcome) {
                (Outcome::Val(x), Outcome::Val(y))
                | (Outcome::Violation(x), Outcome::Violation(y)) => assert_eq!(x, y),
                _ => panic!("outcome changed after dependency query"),
            }
        }
    }
}

#[test]
fn book_input_is_one_core_key() {
    let source = "spec settings
data rate: number
spec tax
uses global settings
rule due: settings.rate * 2
spec annual_return
uses local_tax: tax
uses federal_tax: tax
rule result: local_tax.due + federal_tax.due";
    let plan = load(artifact(source).expect("global rate"));
    let result = label(&plan, "result");
    let path = [
        Segment::Application("settings".into()),
        Segment::Member("rate".into()),
    ];
    let key = plan.key(&path).expect("shared key");
    let mixed = [
        Segment::Application("Settings".into()),
        Segment::Member("RATE".into()),
    ];
    let mixed_key = plan.key(&mixed).expect("mixed-case shared key");
    assert_eq!(plan.caller_path(&mixed_key).unwrap(), path);
    assert_eq!(plan.caller_path(&key).unwrap(), path);
    let mut open = plan.evaluate(Input::default()).unwrap();
    let Some(Outcome::Violation(v)) = open.outcome(result) else {
        panic!("missing rate")
    };
    assert_eq!(open.heap().sources_of(v).len(), 1);
    let (needed, known) = open.query(result).unwrap().unwrap();
    assert!(needed.spells(&key));
    assert!(!known.spells(&key));
    let Some(RequiredKeys::Keys(keys)) = open.required(result).unwrap() else {
        panic!("finite inputs")
    };
    assert_eq!(keys.len(), 1);
    assert_eq!(
        plan.caller_path(&path_segments(open.heap(), keys[0]))
            .unwrap(),
        path
    );
    let mut input = Input::default();
    input.supply(key.clone(), ReqVal::Num(from_i64(3)));
    let mut filled = plan.evaluate(input).unwrap();
    assert_eq!(integer(&filled, result), 12);
    let (needed, known) = filled.query(result).unwrap().unwrap();
    assert!(!needed.spells(&key));
    assert!(known.spells(&key));
}

#[test]
fn saved_list_cells_preserve_the_other_defaults() {
    let bytes = artifact(
        "spec annual_return
data fares: number list -> add 10, 20, 30
rule total: fares -> sum",
    )
    .unwrap()
    .into_bytes()
    .unwrap();
    let plan = load_saved(&bytes);
    let mut input = Input::default();
    let field = [Segment::Member("fares".into()), Segment::Position(2)];
    input.supply(plan.key(&field).unwrap(), ReqVal::Num(from_i64(5)));
    for (request, total) in [(input, 45), (Input::default(), 60)] {
        let answer = plan.evaluate(request).unwrap();
        let Some(Outcome::Val(id)) = answer.outcome(label(&plan, "total")) else {
            panic!("expected fare total")
        };
        assert_eq!(
            small_integer(&num_of(answer.heap(), id).unwrap()),
            Some(total)
        );
    }
}

#[test]
fn saved_clock_is_independent_of_a_dynamic_currency_selection() {
    let source = "spec fx
data money: measure -> unit eur: 1
rule edition: 1
spec fx 2025-01-01
data money: measure -> unit eur: 2
rule edition: 2
spec annual_return
data booking: date
uses fx -> effective booking
data mass: measure -> unit kg: 1
rule weight: 5 kg as kg as number
rule edition: fx.edition
rule recent: 0 unless 2024-01-02 in past then 1";
    let plan = load_saved(&artifact(source).unwrap().into_bytes().unwrap());
    for (year, edition) in [(2024, 1), (2026, 2)] {
        for (month, recent) in [(1, 0), (2, 1)] {
            let mut input = Input::default();
            input.supply_instant(
                plan.key(&[Segment::Member("booking".into())]).unwrap(),
                date(year, 1),
            );
            input.supply_instant(
                plan.key(&[Segment::Member("now".into())]).unwrap(),
                date(2024, month),
            );
            let answer = plan.evaluate(input).unwrap();
            assert_eq!(integer(&answer, label(&plan, "weight")), 5);
            assert_eq!(integer(&answer, label(&plan, "edition")), edition);
            assert_eq!(integer(&answer, label(&plan, "recent")), recent);
        }
    }
}

#[test]
fn calendar_artifact_shares_evidence_and_reserves_unit_nodes_for_preparation() {
    use crate::runtime::ir::program::Node;
    let a = artifact(
        "spec annual_return
uses lemma units
data filed: 2024-01-31
rule deadline: filed + 1 month",
    )
    .unwrap();
    assert!(a
        .program
        .definitions
        .iter()
        .flat_map(|d| &d.tables)
        .any(|t| !t.rows.is_empty()));
    assert!(!a
        .program
        .exprs
        .nodes
        .iter()
        .any(|n| matches!(n, Node::SizeOf(..))));
    check_shared_evidence(a);
}

fn check_shared_evidence(a: Artifact) {
    let mut ids = std::collections::BTreeSet::new();
    assert!(a
        .annotations
        .nodes
        .iter()
        .flat_map(|n| &n.parts)
        .any(|id| !ids.insert(*id)));
    let bytes = a.into_bytes().unwrap();
    load_saved(&bytes);
}

#[test]
fn numeric_rule_table_shares_evidence_across_comparisons() {
    let mut source = String::from("spec annual_return\ndata code: number\nrule allowance: 0\n");
    for code in 1..=17 {
        source.push_str(&format!("  unless code is {code} then {code}00\n"));
    }
    check_shared_evidence(artifact(&source).unwrap());
}

#[test]
fn written_rows_share_evidence_for_bound_fields() {
    let source = "spec employee
data salary: number
spec annual_return
uses employee
data base: number
rule staff: employee list
  -> add salary: base
rule due: staff -> sum salary";
    check_shared_evidence(artifact(source).unwrap());
}

#[test]
fn repeated_template_rows_admit_independent_annotation_parts() {
    let source = "spec employee
data salary: number
data rate: ratio
rule contribution: salary * rate
spec annual_return
data levy: ratio
uses template: employee -> with rate: levy
data staff: template list -> add template, template
rule due: staff -> sum contribution";
    let compiled = artifact(source).unwrap();
    let mut ids = std::collections::BTreeSet::new();
    assert!(compiled
        .annotations
        .nodes
        .iter()
        .flat_map(|node| &node.parts)
        .all(|id| ids.insert(*id)));
    load_saved(&compiled.into_bytes().unwrap());
}

#[test]
fn saved_spec_list_selects_rows_in_the_runtime() {
    let Some(plan) = read_plan() else {
        let bytes = artifact(
            "spec van
data days: number
rule cost: days * 95
spec bicycle
data hours: number
rule cost: hours * 5
spec annual_return
uses van
uses courier: bicycle
data vehicles: spec list -> options van, courier
rule total: vehicles -> sum cost",
        )
        .unwrap()
        .into_bytes()
        .unwrap();
        check_in_child(
            "compiler::tests::saved_spec_list_selects_rows_in_the_runtime",
            &bytes,
        );
        return;
    };
    let total = label(&plan, "total");
    let mut input = Input::default();
    input.set(&plan, "vehicles", ReqVal::Rows(2)).unwrap();
    for (i, tag) in [(1, "van"), (2, "courier")] {
        input
            .set(
                &plan,
                &format!("vehicles.{i}.spec"),
                ReqVal::Text(tag.chars().map(u32::from).collect()),
            )
            .unwrap();
    }
    input
        .set(&plan, "vehicles.1.van.days", ReqVal::Num(from_i64(5)))
        .unwrap();
    let mut pending = plan.evaluate(input).unwrap();
    let path = crate::runtime::segments("vehicles.2.hours").unwrap();
    let key = pending.key(&path).unwrap();
    assert_eq!(plan.caller_path(&key).unwrap(), path);
    assert!(pending.query(total).unwrap().unwrap().0.spells(&key));
    println!("checked loaded artifact");
}
