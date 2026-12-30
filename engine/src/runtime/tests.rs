use super::*;
use crate::verified::eval::{
    cells::{frame_instance, instance_path, num_of, path_segments},
    heap::{Cell, Req, Seg},
    request::ReqVal,
};
use crate::verified::ir::{
    annotations::{AnnNode, MemberAnn},
    program::{Argument, Definition, Exprs, Member, Node},
    syntax::{Elem, Op, Ty},
};
use crate::verified::math::{
    naturals::small,
    rationals::{from_i64, ratio, same, small_integer},
};
use crate::verified::plan::reports::{Rejection, Spot};

#[test]
fn utc_range_ends_at_jiffs_last_whole_microsecond() {
    assert_eq!(date_at(0).unwrap().to_string(), "0001-01-01T00:00:00Z");
    let last = date_at(END_OF_DATES as i64 - 1).unwrap();
    assert_eq!(last.as_microsecond(), jiff::Timestamp::MAX.as_microsecond());
    assert_eq!(date_at(END_OF_DATES as i64), Err(DateError::InvalidInstant));
    assert_eq!(date_at(-1), Err(DateError::InvalidInstant));
}

const INCOME: usize = 10;
const NET: usize = 11;
pub(super) const FIRST: usize = 20;
const SECOND: usize = 21;
const FIRST_NET: usize = 30;
pub(super) const SECOND_NET: usize = 31;

fn money(label: usize, expr: usize) -> Member {
    Member {
        row_arguments: Vec::new(),
        label,
        about: label,
        ty: Ty::Elem(Elem::Number),
        expr,
    }
}
fn definition(members: Vec<Member>) -> Definition {
    Definition {
        members,
        key: vec![],
        tables: vec![],
    }
}
fn annotation(rank: usize, parts: &[usize]) -> AnnNode {
    AnnNode {
        rank,
        parts: parts.to_vec(),
        layer: 0,
    }
}

// Both applications share interned expressions. The higher rank of the
// second income lets its argument read the first application's result.
pub(super) fn taxes() -> Artifact {
    let mut exprs = Exprs::new();
    let given = exprs.intern(Node::Given(INCOME, None));
    let income = exprs.intern(Node::Name(INCOME));
    let rate = exprs.intern(Node::Number(ratio(false, small(4), small(5))));
    let net = exprs.intern(Node::Prim(Op::Mul, vec![income, rate]));
    let first = exprs.intern(Node::Apply(1, FIRST, vec![]));
    let first_net = exprs.intern(Node::Project(first, NET, vec![1], Ty::Elem(Elem::Number)));
    let source = exprs.intern(Node::Name(FIRST_NET));
    let second = exprs.intern(Node::Apply(
        2,
        SECOND,
        vec![Argument {
            label: INCOME,
            expr: source,
        }],
    ));
    let second_net = exprs.intern(Node::Project(second, NET, vec![2], Ty::Elem(Elem::Number)));
    let tax = || definition(vec![money(INCOME, given), money(NET, net)]);
    let root = definition(vec![
        money(FIRST_NET, first_net),
        money(SECOND_NET, second_net),
    ]);
    let program = Program {
        root: 0,
        definitions: vec![root, tax(), tax()],
        exprs,
        measures: vec![],
    };
    let nodes = vec![
        annotation(0, &[]),
        annotation(1, &[]),
        annotation(0, &[]),
        annotation(2, &[1, 2]),
        annotation(0, &[]),
        annotation(3, &[4]),
        annotation(4, &[]),
        annotation(5, &[6]),
        annotation(5, &[]),
        annotation(6, &[]),
        annotation(0, &[]),
        annotation(7, &[9, 10]),
        annotation(8, &[7]),
    ];
    let members = [
        (1, INCOME, 0),
        (1, NET, 3),
        (0, FIRST_NET, 5),
        (2, INCOME, 8),
        (2, NET, 11),
        (0, SECOND_NET, 12),
    ]
    .into_iter()
    .map(|(definition, label, root)| MemberAnn {
        definition,
        label,
        root,
    })
    .collect();
    Artifact {
        program,
        sources: tax_sources(),
        annotations: Annotations {
            nodes,
            members,
            sizes: vec![],
            unit_ranks: vec![],
        },
    }
}

pub(super) fn key(application: usize) -> Vec<Seg> {
    vec![Seg::Application(application), Seg::Label(INCOME)]
}
pub(super) fn earned(amount: i64) -> Input {
    let mut input = Input::default();
    input.supply(key(FIRST), ReqVal::Num(from_i64(amount)));
    input
}
fn amount(answer: &Answer, label: usize) -> crate::verified::math::rationals::Rational {
    let Some(Outcome::Val(id)) = answer.outcome(label) else {
        panic!("expected a value for {label}")
    };
    num_of(answer.heap(), id).expect("numeric result")
}

#[test]
fn one_plan_reuses_only_program_data() {
    let plan = taxes().load().expect("admitted tax program");
    for income in [100, 50, 100] {
        let mut answer = plan.evaluate(earned(income)).expect("accepted income");
        assert_eq!(
            small_integer(&amount(&answer, FIRST_NET)),
            Some(i128::from(income * 4 / 5))
        );
        assert_eq!(
            small_integer(&amount(&answer, SECOND_NET)),
            Some(i128::from(income * 16 / 25))
        );
        let steps = answer.explain(SECOND_NET).unwrap().expect("second rule");
        for application in ["first", "second"] {
            assert!(steps.iter().any(|e| {
                let h = answer.heap();
                let path = instance_path(h, frame_instance(h, e.place.frame));
                plan.caller_path(&path_segments(h, path))
                    == Some(vec![Segment::Application(application.into())])
            }));
        }
        let (needed, known) = answer.query(SECOND_NET).unwrap().expect("second rule");
        assert!(known.spells(&key(FIRST)));
        assert!(!needed.spells(&key(FIRST)));
    }
    let fractional = plan.evaluate(earned(1)).expect("accepted income");
    assert!(same(
        &amount(&fractional, SECOND_NET),
        &ratio(false, small(16), small(25))
    ));
}

#[test]
fn opening_and_filling_a_requirement_are_independent_requests() {
    let plan = taxes().load().expect("admitted tax program");
    let mut open = plan.evaluate(Input::default()).expect("empty request");
    let Some(Outcome::Violation(id)) = open.outcome(SECOND_NET) else {
        panic!("missing income")
    };
    let h = open.heap();
    let &[source] = h.sources_of(id) else {
        panic!("one missing input")
    };
    let Cell::Source(subject, Req::Present) = h.cells[source] else {
        panic!("expected present")
    };
    let Cell::Subject(path, Some(INCOME), _) = h.cells[subject] else {
        panic!("expected income")
    };
    assert!(matches!(
        path_segments(h, path).as_slice(),
        [Seg::Application(FIRST)]
    ));
    let (needed, known) = open.query(SECOND_NET).unwrap().expect("second rule");
    assert!(needed.spells(&key(FIRST)));
    assert!(!known.spells(&key(FIRST)));
    let Some(RequiredKeys::Keys(keys)) = open.required(SECOND_NET).unwrap() else {
        panic!("expected finite mandatory inputs")
    };
    assert_eq!(keys.len(), 1);
    assert_eq!(
        plan.caller_path(&path_segments(open.heap(), keys[0])),
        Some(vec![
            Segment::Application("first".into()),
            Segment::Member("income".into())
        ])
    );
    let filled = plan.evaluate(earned(100)).expect("income");
    assert_eq!(small_integer(&amount(&filled, SECOND_NET)), Some(64));
    assert!(matches!(
        open.outcome(SECOND_NET),
        Some(Outcome::Violation(_))
    ));
    assert!(open.outcome(999).is_none());
}

#[test]
fn rejects_broken_tables_before_planning() {
    let mut a = taxes();
    a.program.exprs.nodes[1] = Node::Append(1, 2);
    assert!(matches!(a.load(), Err(LoadError::Expression(1))));
    let mut a = taxes();
    a.program.definitions[1].members[0].expr = usize::MAX;
    assert!(matches!(a.load(), Err(LoadError::Expression(usize::MAX))));
    let mut a = taxes();
    a.annotations.nodes[3].parts[0] = 3;
    assert!(matches!(a.load(), Err(LoadError::Annotation(3))));
    let mut a = taxes();
    a.annotations.members[0].definition = 77;
    assert!(matches!(a.load(), Err(LoadError::Representation(_))));
}

#[test]
fn annotation_targets_are_scoped_sparse_and_unique() {
    use crate::verified::ir::annotations::{SizeAnn, UnitRank};
    let mut sparse = taxes();
    sparse.annotations.members.remove(0);
    sparse.annotations.members.reverse();
    sparse
        .load()
        .expect("an unannotated leaf has the default tree");

    let mut missing = taxes();
    missing.annotations.members.remove(1);
    assert!(matches!(missing.load(), Err(LoadError::Rejected(_))));

    let mut duplicate = taxes();
    duplicate.annotations.members[0].definition = 2;
    assert!(matches!(
        duplicate.load(),
        Err(LoadError::Representation("duplicate annotation target"))
    ));

    let mut invalid = taxes();
    invalid.annotations.members[0].root = invalid.annotations.nodes.len();
    assert!(matches!(
        invalid.load(),
        Err(LoadError::Representation("invalid annotation target"))
    ));

    let mut size = taxes();
    size.annotations.sizes.push(SizeAnn {
        definition: 1,
        measure: 0,
        unit: 0,
        root: 0,
    });
    assert!(matches!(
        size.load(),
        Err(LoadError::Representation("invalid annotation target"))
    ));

    let mut rank = taxes();
    rank.annotations.unit_ranks.push(UnitRank {
        definition: 1,
        measure: 0,
        unit: 0,
        rank: 1,
    });
    assert!(matches!(
        rank.load(),
        Err(LoadError::Representation("invalid annotation target"))
    ));
}

#[test]
fn core_admission_is_required() {
    let mut a = taxes();
    a.annotations.nodes[12].rank = 0;
    let Err(LoadError::Rejected(reports)) = a.load() else {
        panic!("expected a ranking report")
    };
    assert!(reports.iter().any(|r| matches!(
        (r.report.rejection, r.report.spot),
        (Rejection::Ranking, Spot::Member(0, SECOND_NET))
    )));
}

#[test]
fn exact_microseconds_cover_signed_endpoints_and_reject_fractional_ticks() {
    use crate::verified::eval::heap::Number;
    use crate::verified::math::rationals::Small;

    let convert = |numerator, denominator| {
        exact_micros(Number::Small(Small {
            numerator,
            denominator,
        }))
    };
    assert_eq!(convert(-1, 1_000_000), Ok(-1));
    assert_eq!(convert(7, 8), Ok(875_000));
    assert_eq!(convert(i128::from(i64::MAX), 1_000_000), Ok(i64::MAX));
    assert_eq!(convert(i128::from(i64::MIN) / 64, 15_625), Ok(i64::MIN));
    assert_eq!(convert(1, 3), Err(DateError::InvalidInstant));
    assert_eq!(convert(1, 2_000_000), Err(DateError::InvalidInstant));
    assert_eq!(convert(i128::MAX, 1), Err(DateError::InvalidInstant));
    assert_eq!(convert(1 << 58, 15_625), Err(DateError::InvalidInstant));
}

#[test]
fn admission_and_intake_require_canonical_number_storage() {
    use crate::verified::math::{
        naturals::from_u128,
        rationals::{parts, Rational, Small},
    };

    let last = (1_u128 << 127) - 1;
    let first = last + 1;
    let fraction = |n, d| ratio(false, from_u128(n), from_u128(d));
    for valid in [
        fraction(last, 1),
        fraction(1, last),
        fraction(first, 1),
        fraction(1, first),
    ] {
        let mut a = taxes();
        a.program.exprs.nodes[2] = Node::Number(valid.clone());
        a.admit().unwrap();
        let mut request = Input::default();
        request.supply(key(FIRST), ReqVal::Num(valid));
        request.finish().unwrap();
    }
    for invalid in [
        Rational::Large(parts(&fraction(last, 1))),
        Rational::Large(parts(&fraction(1, last))),
        Rational::Large(parts(&from_i64(0))),
        Rational::Small(Small {
            numerator: 2,
            denominator: 4,
        }),
        Rational::Small(Small {
            numerator: 1,
            denominator: 0,
        }),
    ] {
        let mut a = taxes();
        a.program.exprs.nodes[2] = Node::Number(invalid.clone());
        assert!(matches!(a.admit(), Err(LoadError::Expression(2))));
        let mut request = Input::default();
        request.supply(key(FIRST), ReqVal::Num(invalid));
        assert!(matches!(
            request.finish(),
            Err(RequestError::InvalidValue(0))
        ));
    }
}

#[test]
fn rejects_duplicate_sealed_and_unknown_inputs() {
    let plan = taxes().load().expect("tax plan");
    let mut input = earned(100);
    input.supply(key(FIRST), ReqVal::Num(from_i64(200)));
    assert!(matches!(
        plan.evaluate(input),
        Err(RequestError::DuplicateKey(1))
    ));
    for application in [SECOND, 999] {
        let mut input = Input::default();
        input.supply(key(application), ReqVal::Num(from_i64(200)));
        assert!(matches!(plan.evaluate(input), Err(RequestError::Intake)));
    }
}

#[test]
fn request_scratch_only_exposes_existing_paths_and_previous_values() {
    for count in [0, 1, 31, 32, 33] {
        let input = || {
            let mut input = Input::default();
            for label in 0..count {
                input.supply(vec![Seg::Label(label)], ReqVal::Bool(true));
            }
            input
        };
        let (_, request) = input().finish().expect("distinct keys");
        assert_eq!(request.entries.len(), count);
        let mut invalid = input();
        invalid.entries.push((count, 0));
        assert!(matches!(invalid.finish(), Err(RequestError::InvalidPath(i)) if i == count));
        let mut invalid = input();
        invalid.entries.clear();
        invalid.entries.push((0, count));
        if count == 0 {
            invalid.paths.push(key(FIRST));
        }
        assert!(matches!(invalid.finish(), Err(RequestError::InvalidValue(i)) if i == count));
        let mut cyclic = input();
        cyclic.values.push(ReqVal::List(vec![count]));
        assert!(matches!(cyclic.finish(), Err(RequestError::InvalidValue(i)) if i == count));
    }
}

#[test]
fn request_references_are_checked() {
    let plan = taxes().load().expect("tax plan");
    let mut input = Input::default();
    input.supply(key(FIRST), ReqVal::Range(0, 0));
    assert!(matches!(
        plan.evaluate(input),
        Err(RequestError::InvalidValue(0))
    ));
}

#[test]
fn intake_keeps_shape_violations() {
    let plan = taxes().load().expect("tax plan");
    let mut input = Input::default();
    input.supply(key(FIRST), ReqVal::Bool(true));
    let answer = plan.evaluate(input).expect("a shape mismatch is a result");
    let Some(Outcome::Violation(id)) = answer.outcome(SECOND_NET) else {
        panic!("expected shape violation")
    };
    let heap = answer.heap();
    assert!(matches!(
        heap.cells[heap.sources_of(id)[0]],
        Cell::Source(_, Req::Shape(_))
    ));
}

const TAX: &str = "spec tax\ndata income: number\nrule net: income * 80%";
const RETURN: &str = "spec annual_return\nrule first_net: first.net\nrule second_net: second.net\nuses first: tax\nuses second: tax -> with income: first_net";

fn location(file: &str, text: &str, part: &str) -> Span {
    let start = text.rfind(part).expect("fixture contains this source");
    Span {
        file: file.to_owned(),
        start,
        end: start + part.len(),
    }
}

fn tax_sources() -> Sources {
    let tax = |text| location("tax.lemma", TAX, text);
    let annual = |text| location("annual_return.lemma", RETURN, text);
    let identity = |name: &str| Identity {
        book: None,
        name: name.into(),
        effective_from: None,
    };
    let decl = |name: &str, occurrences| Declaration {
        response: None,
        temporal: crate::runtime::Temporal::Plain,
        name: name.into(),
        occurrences,
    };
    let applied = || DefinitionSource {
        identity: identity("tax"),
        span: tax(TAX),
        members: [
            (INCOME, decl("income", vec![tax("data income: number")])),
            (
                NET,
                decl("net", vec![tax("income * 80%"), tax("income"), tax("80%")]),
            ),
        ]
        .into(),
        applications: Default::default(),
        sizes: Default::default(),
    };
    let root = DefinitionSource {
        identity: identity("annual_return"),
        span: annual(RETURN),
        members: [
            (
                FIRST_NET,
                decl(
                    "first_net",
                    vec![annual("first.net"), annual("uses first: tax")],
                ),
            ),
            (
                SECOND_NET,
                decl(
                    "second_net",
                    vec![
                        annual("second.net"),
                        annual("uses second: tax -> with income: first_net"),
                        annual("first_net"),
                    ],
                ),
            ),
        ]
        .into(),
        applications: [(FIRST, "first".into()), (SECOND, "second".into())].into(),
        sizes: Default::default(),
    };
    Sources {
        program: annual(RETURN),
        messages: vec![],
        calendar_subjects: Default::default(),
        selection: 0,
        selection_window: None,
        inherited: Default::default(),
        definitions: vec![root, applied(), applied()],
        measures: vec![],
    }
}

#[test]
fn runtime_names_ignore_ascii_case_and_reject_collisions() {
    let plan = taxes().load().unwrap();
    let root = [Segment::Member("SeCoNd_NeT".into())];
    assert!(matches!(
        plan.key_at(0, &root).unwrap().as_slice(),
        [Seg::Label(SECOND_NET)]
    ));
    assert_eq!(
        plan.sources().definitions[0].label("SECOND_NET"),
        Some(SECOND_NET)
    );
    let path = [
        Segment::Application("FiRsT".into()),
        Segment::Member("INCOME".into()),
    ];
    let keys = plan.keys(&path);
    assert_eq!(keys.len(), 1);
    assert!(matches!(
        keys[0].as_slice(),
        [Seg::Application(FIRST), Seg::Label(INCOME)]
    ));

    let mut broken = taxes();
    broken.sources.definitions[0]
        .applications
        .insert(FIRST, "SECOND".into());
    assert!(matches!(broken.load(), Err(LoadError::Representation(_))));
}

#[test]
fn shared_tax_definitions_keep_distinct_caller_paths() {
    let plan = taxes().load().expect("tax plan");
    for (name, label) in [("first", FIRST), ("second", SECOND)] {
        let path = [
            Segment::Application(name.into()),
            Segment::Member("income".into()),
        ];
        let raw = plan.key(&path).expect("income key");
        assert!(matches!(raw.as_slice(),[Seg::Application(n),Seg::Label(INCOME)] if *n==label));
        assert_eq!(plan.caller_path(&raw).expect("named income"), path);
    }
    assert!(plan.key(&[Segment::Member("income".into())]).is_none());
    assert!(plan
        .caller_path(&[Seg::Label(FIRST_NET), Seg::Position(1)])
        .is_none());
    let mut broken = taxes();
    broken.sources.definitions[0]
        .applications
        .insert(FIRST, "second".into());
    assert!(matches!(broken.load(), Err(LoadError::Representation(_))));
    let mut broken = taxes();
    broken.sources.definitions[2]
        .members
        .get_mut(&NET)
        .expect("net")
        .occurrences
        .pop();
    assert!(matches!(broken.load(), Err(LoadError::Representation(_))));
}

#[test]
fn ranking_diagnostic_identifies_the_argument_occurrence() {
    let mut a = taxes();
    a.annotations.nodes[6].rank = 0;
    let Err(LoadError::Rejected(reports)) = a.load() else {
        panic!("expected a ranking report")
    };
    let argument = location("annual_return.lemma", RETURN, "first_net");
    assert!(
        reports
            .iter()
            .any(|r| matches!(r.report.rejection, Rejection::Ranking) && r.span == argument),
        "{:?}",
        reports.iter().map(|r| &r.span).collect::<Vec<_>>()
    );
}

pub(super) const STAFF: usize = 40;

pub(super) fn payroll(fallback: bool) -> Artifact {
    let mut artifact = taxes();
    let mut exprs = Exprs::new();
    let empty = fallback.then(|| exprs.intern(Node::List(Vec::new(), Elem::Inst(vec![1]))));
    let staff = exprs.intern(Node::Given(STAFF, empty));
    let income = exprs.intern(Node::Given(INCOME, None));
    artifact.program.exprs = exprs;
    artifact.program.definitions = vec![
        definition(vec![Member {
            row_arguments: Vec::new(),
            label: STAFF,
            about: STAFF,
            ty: Ty::List(Elem::Inst(vec![1])),
            expr: staff,
        }]),
        definition(vec![money(INCOME, income)]),
    ];
    artifact.annotations.nodes = vec![annotation(0, &[])];
    let parts = if fallback {
        artifact.annotations.nodes.push(annotation(0, &[]));
        vec![1]
    } else {
        vec![]
    };
    artifact.annotations.members = vec![
        MemberAnn {
            definition: 0,
            label: STAFF,
            root: artifact.annotations.nodes.len(),
        },
        MemberAnn {
            definition: 1,
            label: INCOME,
            root: 0,
        },
    ];
    artifact
        .annotations
        .nodes
        .push(annotation(usize::from(fallback), &parts));
    let text = "spec payroll\ndata staff: list of tax";
    let span = location("payroll.lemma", text, text);
    artifact.sources.program = span.clone();
    artifact.sources.definitions.truncate(2);
    let root = &mut artifact.sources.definitions[0];
    root.identity.name = "payroll".into();
    root.span = span;
    root.applications.clear();
    root.members = [(
        STAFF,
        Declaration {
            response: None,
            temporal: crate::runtime::Temporal::Plain,
            name: "staff".into(),
            occurrences: vec![
                location("payroll.lemma", text, "data staff: list of tax");
                1 + usize::from(fallback)
            ],
        },
    )]
    .into();
    artifact.sources.definitions[1].members.remove(&NET);
    artifact
}

#[test]
fn admission_locates_missing_list_fallback() {
    let artifact = payroll(false);
    let expected = artifact.sources.definitions[0].members[&STAFF].occurrences[0].clone();
    assert!(matches!(artifact.admit(),
        Err(LoadError::MissingListFallback { definition: 0, label: STAFF, span }) if span == expected));
}

#[test]
fn a_shared_definition_keeps_each_rows_income_separate() {
    let artifact = payroll(true);
    let plan = artifact.load().expect("two staff rows");
    let mut input = Input::default();
    input.supply(vec![Seg::Label(STAFF)], ReqVal::Rows(2));
    for position in [1, 2] {
        let path = [
            Segment::Member("staff".into()),
            Segment::Position(position),
            Segment::Member("income".into()),
        ];
        let raw = plan.key(&path).expect("staff income");
        assert!(
            matches!(raw.as_slice(),[Seg::Label(STAFF),Seg::Position(i),Seg::Label(INCOME)] if *i==position)
        );
        assert_eq!(plan.caller_path(&raw).expect("income name"), path);
        input.supply(
            raw,
            ReqVal::Num(from_i64(if position == 1 { 100 } else { 50 })),
        );
    }
    assert!(plan
        .caller_path(&[Seg::Label(STAFF), Seg::Position(0)])
        .is_none());
    let mut answer = plan.evaluate(input).expect("two independent incomes");
    for (position, income) in [(2, 50), (1, 100), (2, 50)] {
        let path = [
            Segment::Member("staff".into()),
            Segment::Position(position),
            Segment::Member("income".into()),
        ];
        let Some((Some(place), Outcome::Val(id))) = answer.resolve_outcome(&path).unwrap() else {
            panic!("expected income at position {position}");
        };
        assert_eq!(
            small_integer(&num_of(answer.heap(), id).unwrap()),
            Some(income)
        );
        let before = answer.heap.cells.len();
        let Some((Some(again), Outcome::Val(repeated))) = answer.resolve_outcome(&path).unwrap()
        else {
            panic!("expected the same income on a second read");
        };
        assert!(eval::outcome::same_place(place, again));
        assert_eq!(repeated, id);
        assert_eq!(answer.heap.cells.len(), before);
    }
}

#[test]
fn portable_artifacts_require_compatibility_and_fresh_admission() {
    use serde_json::{json, Value};
    let bytes = taxes().into_bytes().expect("encode");
    let decode = |b: &[u8]| ExecutionPlan::from_bytes(b, bytes.len() * 2);
    let fixed = decode(&bytes).expect("fixed-date artifact");
    assert!(matches!(
        fixed.evaluate_at(1, Input::default()),
        Err(RequestError::Selection)
    ));
    let mut doc: Value = serde_json::from_slice(&bytes).expect("encoded program");
    assert!(doc.get("selection_window").is_none());
    doc["selection_window"] = json!([1, 2]);
    assert!(matches!(
        decode(&serde_json::to_vec(&doc).expect("invalid interval")),
        Err(CodecError::Admission(LoadError::Representation(_)))
    ));
    assert!(matches!(
        ExecutionPlan::from_bytes(&bytes, bytes.len() - 1),
        Err(CodecError::TooLarge)
    ));
    assert!(matches!(
        decode(&bytes[..bytes.len() - 1]),
        Err(CodecError::Encoding(_))
    ));
    let change = |pointer: &str, new_value: Value| {
        let mut doc: Value = serde_json::from_slice(&bytes).expect("encoded program");
        *doc.pointer_mut(pointer).expect("encoded field") = new_value;
        decode(&serde_json::to_vec(&doc).expect("altered artifact"))
    };
    assert!(matches!(
        change("/format", json!(1)),
        Err(CodecError::Compatibility)
    ));
    assert!(matches!(
        change("/core", json!("0.0.1")),
        Err(CodecError::Compatibility)
    ));
    assert!(matches!(
        change("/expressions/2/Number/2", json!([])),
        Err(CodecError::InvalidRational)
    ));
    assert!(matches!(
        change("/expressions/3/Prim/1/0", json!(3)),
        Err(CodecError::Admission(LoadError::Expression(3)))
    ));
    assert!(matches!(
        change("/annotations/3/parts/0", json!(3)),
        Err(CodecError::Admission(LoadError::Annotation(3)))
    ));
    for (field, value) in [("/root", json!(99)), ("/selection", json!(END_OF_DATES))] {
        assert!(matches!(
            change(field, value),
            Err(CodecError::Admission(LoadError::Representation(
                "invalid source map"
            )))
        ));
    }
    for (field, value) in [
        ("response", json!(999)),
        ("temporal", json!("Date")),
        ("temporal", json!("Time")),
    ] {
        assert!(matches!(
            change(&format!("/definitions/0/declarations/0/1/{field}"), value),
            Err(CodecError::Admission(LoadError::Representation(
                "invalid source map"
            )))
        ));
    }
    let Err(CodecError::Admission(LoadError::Rejected(reports))) =
        change("/annotations/6/rank", json!(0))
    else {
        panic!("expected a ranking diagnostic")
    };
    assert!(reports
        .iter()
        .any(|r| r.span == location("annual_return.lemma", RETURN, "first_net")));
}

#[test]
fn generated_change_inputs_are_private_even_with_physical_labels() {
    let mut art = taxes();
    art.sources.definitions[1]
        .members
        .get_mut(&INCOME)
        .unwrap()
        .name = "#change10".into();
    let plan = art.load().expect("checked program");
    let path = vec![Seg::Application(FIRST), Seg::Label(INCOME)];
    let named = plan.caller_path(&path).expect("internal path");
    assert!(plan.key(&named).is_none());
    let mut input = Input::default();
    input.supply(path, ReqVal::Num(from_i64(100)));
    assert!(matches!(
        plan.evaluate(input),
        Err(RequestError::InvalidPath(0))
    ));
}

#[test]
fn a_history_marker_requires_a_boolean_default_and_a_replaceable_input() {
    for name in ["#supplied10", "#supplied11", "#supplied"] {
        let mut art = taxes();
        art.sources.definitions[1]
            .members
            .get_mut(&INCOME)
            .expect("income")
            .name = name.into();
        let bytes = art.into_bytes().expect("save");
        assert!(matches!(
            ExecutionPlan::from_bytes(&bytes, bytes.len()),
            Err(CodecError::Admission(LoadError::Representation(
                "invalid history supply marker"
            )))
        ));
    }
}

#[test]
fn written_row_selection_requires_a_matching_list_and_supply_marker() {
    for name in ["#complete10", "#complete"] {
        let mut art = taxes();
        art.sources.definitions[1]
            .members
            .get_mut(&INCOME)
            .expect("income")
            .name = name.into();
        let bytes = art.into_bytes().expect("save");
        assert!(matches!(
            ExecutionPlan::from_bytes(&bytes, bytes.len()),
            Err(CodecError::Admission(LoadError::Representation(
                "invalid written row selection"
            )))
        ));
    }
}

#[test]
fn root_lookup_follows_declaration_order_across_completion() {
    let mut artifact = taxes();
    artifact.program.definitions[0].members.reverse();
    let plan = artifact.load().expect("taxes with dependent rule first");
    let mut answer = plan.evaluate(earned(100)).expect("accepted income");
    let check = |response: &Answer<'_>| {
        assert_eq!(small_integer(&amount(response, FIRST_NET)), Some(80));
        assert_eq!(small_integer(&amount(response, SECOND_NET)), Some(64));
        assert!(response.outcome(INCOME).is_none());
    };
    check(&answer);
    assert!(!answer.total);
    let (needed, known) = answer.query(SECOND_NET).unwrap().expect("second rule");
    assert!(!needed.spells(&key(FIRST)));
    assert!(known.spells(&key(FIRST)));
    assert!(answer.total);
    check(&answer);
}

#[test]
fn inspecting_roots_extends_the_same_answer_once() {
    let plan = taxes().load().expect("taxes");
    for income in [None, Some(100)] {
        let input = || income.map_or_else(Input::default, earned);
        let mut answer = plan.evaluate(input()).expect("root evaluation");
        let mut queried = plan.evaluate(input()).expect("second evaluation");
        queried
            .query(SECOND_NET)
            .unwrap()
            .expect("dependencies before explanation");
        assert!(!answer.total);
        assert!(queried.total);
        let root_id = |answer: &Answer<'_>| match answer.outcome(SECOND_NET).expect("net") {
            Outcome::Val(id) => (true, id),
            Outcome::Violation(id) => (false, id),
        };
        let before = root_id(&answer);
        let roots = answer.memo.entries.as_ptr();
        let trace = answer.explain(SECOND_NET).unwrap().expect("net trace");
        assert!(!answer.total);
        assert_eq!(roots, answer.memo.entries.as_ptr());
        assert_eq!(before, root_id(&answer));
        let full = queried
            .explain(SECOND_NET)
            .unwrap()
            .expect("trace after query");
        assert_eq!(trace.len(), full.len());
        let (needed, known) = answer.query(SECOND_NET).unwrap().expect("net dependencies");
        assert!(answer.total);
        let memo = answer.memo.entries.as_ptr();
        let repeated = answer
            .explain(SECOND_NET)
            .unwrap()
            .expect("net trace after query");
        assert_eq!(trace.len(), repeated.len());
        for (a, b) in trace.iter().zip(&repeated) {
            use crate::verified::eval::outcome::same_place;
            assert!(same_place(a.place, b.place));
            assert_eq!(a.reads.len(), b.reads.len());
            assert!(a
                .reads
                .iter()
                .zip(&b.reads)
                .all(|(&x, &y)| same_place(x, y)));
        }
        assert_eq!(needed.spells(&key(FIRST)), income.is_none());
        assert_eq!(known.spells(&key(FIRST)), income.is_some());
        assert_eq!(memo, answer.memo.entries.as_ptr());
        assert_eq!(before, root_id(&answer));
    }
}

#[test]
fn deployed_plan_maps_names_to_exact_results_and_missing_sources() {
    let bytes = taxes().into_bytes().unwrap();
    let plan = ExecutionPlan::from_bytes(&bytes, bytes.len()).unwrap();
    assert_eq!(plan.label("second_net"), Some(SECOND_NET));
    let mut input = Input::default();
    assert_eq!(
        input.set(&plan, "first.unknown", ReqVal::Num(from_i64(1))),
        Err(RequestError::InvalidPath(0))
    );
    input
        .set(&plan, "first.income", ReqVal::Num(from_i64(1)))
        .unwrap();
    let mut answer = plan.evaluate(input).unwrap();
    assert!(answer.get("unknown").unwrap().is_none());
    let Some(ResultValue::Value(Value::Number(net))) = answer.get("second_net").unwrap() else {
        panic!("expected the second tax result")
    };
    assert!(!net.is_negative());
    assert_eq!(net.numerator().limbs, [16]);
    assert_eq!(net.denominator().limbs, [25]);
    let mut missing = plan.evaluate(Input::default()).unwrap();
    let Some(ResultValue::Violation(sources)) = missing.get("second_net").unwrap() else {
        panic!("expected missing income")
    };
    assert_eq!(sources.len(), 1);
    assert_eq!(sources[0].path, "first.income");
    assert!(matches!(sources[0].requirement, Requirement::Present));
}

pub(super) fn inspected_taxes() -> ExecutionPlan {
    const REJECTED: usize = 32;
    let mut art = taxes();
    let result = art.program.exprs.intern(Node::Name(SECOND_NET));
    let check = art.program.exprs.intern(Node::IsVeto(result));
    art.program.definitions[0].members.push(Member {
        row_arguments: Vec::new(),
        label: REJECTED,
        about: REJECTED,
        ty: Ty::Elem(Elem::Boolean),
        expr: check,
    });
    let read = art.annotations.nodes.len();
    art.annotations.nodes.push(annotation(9, &[]));
    art.annotations.nodes.push(annotation(10, &[read]));
    art.annotations.members.push(MemberAnn {
        definition: 0,
        label: REJECTED,
        root: read + 1,
    });
    let text = format!("{RETURN}\nrule rejected: second_net is veto");
    let source = |part| location("annual_return.lemma", &text, part);
    art.sources.program = source(&text);
    let definition = &mut art.sources.definitions[0];
    definition.span = art.sources.program.clone();
    definition.members.insert(
        REJECTED,
        Declaration {
            response: None,
            temporal: Temporal::Plain,
            name: "rejected".into(),
            occurrences: vec![source("second_net is veto"), source("second_net")],
        },
    );

    let bytes = art.into_bytes().unwrap();
    ExecutionPlan::from_bytes(&bytes, bytes.len()).unwrap()
}

pub(super) fn invalid_income() -> Input {
    let mut invalid = Input::default();
    invalid.supply(key(FIRST), ReqVal::Bool(false));
    invalid
}

#[test]
fn deployed_inspection_preserves_pending_income_and_decides_only_on_value_or_final_failure() {
    let plan = inspected_taxes();
    let mut missing = plan.evaluate(Input::default()).unwrap();
    let Some(ResultValue::Violation(sources)) = missing.get("rejected").unwrap() else {
        panic!("the missing income is still required")
    };
    assert_eq!(sources.len(), 1);
    assert_eq!(sources[0].path, "first.income");
    assert!(matches!(sources[0].requirement, Requirement::Present));
    for (input, expected) in [
        (earned(100), false),
        (invalid_income(), true),
        (earned(0), false),
    ] {
        let mut answer = plan.evaluate(input).unwrap();
        let Some(ResultValue::Value(Value::Boolean(rejected))) = answer.get("rejected").unwrap()
        else {
            panic!("expected a verdict on the second income")
        };
        assert_eq!(rejected, expected);
    }
}
