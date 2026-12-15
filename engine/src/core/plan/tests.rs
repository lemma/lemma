//! Tests of `plan`: a program that is planned, a program rejected for each kind of premise, and the
//! counts that the checks read.

use crate::ir::annotations::{AnnNode, Annotations, MemberAnn};
use crate::ir::program::{Argument, Definition, Exprs, MeasureDecl, Member, Node, Program};
use crate::ir::syntax::{Elem, Op, Ty};
use crate::math::rationals::from_i64;
use crate::plan::bound::{program_bound, sat_add, sat_mul, too_large, CAP, LONGEST};
use crate::plan::lengths::frames_of_all;
use crate::plan::occurrences::{applications, definition_occurrences};
use crate::plan::reports::{Limits, Reason, Rejection, Report, Root, Spot};
use crate::plan::scope::acyclic;
use crate::plan::{plan, reports};

fn node(rank: usize, length: usize, total: usize, parts: &[usize]) -> AnnNode {
    AnnNode {
        rank,
        layer: 0,
        length,
        total,
        parts: parts.to_vec(),
    }
}

fn number(label: usize, expr: usize) -> Member {
    Member {
        label,
        ty: Ty::Elem(Elem::Number),
        about: 0,
        expr,
    }
}

/// One definition with `x = given` (label 0) and `y = x + 1` (label 1), planned.
/// Expressions: 0 `given`, 1 `x`, 2 `1`, 3 `x + 1`. Annotations: 0 given, 1 name, 2 one, 3 sum.
pub(super) fn base() -> (Program, Annotations) {
    let mut exprs = Exprs::new();
    let given = exprs.intern(Node::Given(0, None));
    let name = exprs.intern(Node::Name(0));
    let one = exprs.intern(Node::Number(from_i64(1)));
    let sum = exprs.intern(Node::Prim(Op::Add, vec![name, one]));
    let members = vec![number(0, given), number(1, sum)];
    let definitions = vec![Definition {
        members,
        key: Vec::new(),
        tables: Vec::new(),
    }];
    let program = Program {
        exprs,
        definitions,
        measures: Vec::new(),
        root: 0,
    };
    let nodes = vec![
        node(0, 0, 0, &[]),
        node(1, 0, 0, &[]),
        node(0, 0, 0, &[]),
        node(2, 0, 0, &[1, 2]),
    ];
    let members = vec![
        MemberAnn {
            definition: 0,
            label: 0,
            root: 0,
        },
        MemberAnn {
            definition: 0,
            label: 1,
            root: 3,
        },
    ];
    let annotations = Annotations {
        nodes,
        members,
        sizes: Vec::new(),
        unit_ranks: Vec::new(),
    };
    (program, annotations)
}

pub(super) fn limits() -> Limits {
    Limits {
        steps: 100,
        rows: 10,
    }
}

fn same_spot(a: Spot, b: Spot) -> bool {
    match (a, b) {
        (Spot::Program, Spot::Program) => true,
        (Spot::Measure(x), Spot::Measure(y)) => x == y,
        (Spot::Definition(x), Spot::Definition(y)) => x == y,
        (Spot::Member(x, l), Spot::Member(y, m)) => x == y && l == m,
        (Spot::Size(x, m, u), Spot::Size(y, n, v)) => x == y && m == n && u == v,
        _ => false,
    }
}

fn same_rejection(a: Rejection, b: Rejection) -> bool {
    matches!(
        (a, b),
        (Rejection::Scope, Rejection::Scope)
            | (Rejection::Ranking, Rejection::Ranking)
            | (Rejection::Typing, Rejection::Typing)
            | (Rejection::Lengths, Rejection::Lengths)
            | (Rejection::Size, Rejection::Size)
            | (Rejection::Steps, Rejection::Steps)
    )
}

fn same_root(a: Root, b: Root) -> bool {
    match (a, b) {
        (Root::Member(x), Root::Member(y)) => x == y,
        (Root::Size(x, m), Root::Size(y, n)) => x == y && m == n,
        _ => false,
    }
}

fn same_reason(a: &Reason, b: &Reason) -> bool {
    match (a, b) {
        (Reason::Cycle, Reason::Cycle)
        | (Reason::DuplicateName, Reason::DuplicateName)
        | (Reason::UnitRank, Reason::UnitRank)
        | (Reason::RootOutOfRange, Reason::RootOutOfRange)
        | (Reason::DuplicateMemberLabel, Reason::DuplicateMemberLabel)
        | (Reason::DuplicateTableMeasure, Reason::DuplicateTableMeasure)
        | (Reason::DuplicateKeyLabel, Reason::DuplicateKeyLabel)
        | (Reason::KeyMemberMissing, Reason::KeyMemberMissing)
        | (Reason::KeyNotPart, Reason::KeyNotPart)
        | (Reason::KeyPartRange, Reason::KeyPartRange)
        | (Reason::FactorOutOfRange, Reason::FactorOutOfRange)
        | (Reason::FactorExponentZero, Reason::FactorExponentZero)
        | (Reason::MeasureCycle, Reason::MeasureCycle)
        | (Reason::DimensionEmpty, Reason::DimensionEmpty)
        | (Reason::DimensionTooLarge, Reason::DimensionTooLarge)
        | (Reason::OwnNotLinked, Reason::OwnNotLinked)
        | (Reason::DeclaredTypeNotWellFormed, Reason::DeclaredTypeNotWellFormed)
        | (Reason::RowMemberType, Reason::RowMemberType)
        | (Reason::RowFallbackNotEmpty, Reason::RowFallbackNotEmpty)
        | (Reason::DeclaredTypeMismatch, Reason::DeclaredTypeMismatch)
        | (Reason::GivenNotWhole, Reason::GivenNotWhole)
        | (Reason::GivenLabelMismatch, Reason::GivenLabelMismatch)
        | (Reason::InstanceNotBound, Reason::InstanceNotBound)
        | (Reason::RequestMakesInstance, Reason::RequestMakesInstance)
        | (Reason::AboutMissing, Reason::AboutMissing)
        | (Reason::GivenAboutOther, Reason::GivenAboutOther)
        | (Reason::SizeTypeMismatch, Reason::SizeTypeMismatch)
        | (Reason::SizeNotPositive, Reason::SizeNotPositive)
        | (Reason::SizeReadsGiven, Reason::SizeReadsGiven)
        | (Reason::SizeNotFactorForm, Reason::SizeNotFactorForm)
        | (Reason::Total, Reason::Total)
        | (Reason::TooManyDefinitions, Reason::TooManyDefinitions)
        | (Reason::TooManyMeasures, Reason::TooManyMeasures)
        | (Reason::TooManyOccurrences, Reason::TooManyOccurrences)
        | (Reason::TooManyBodyOccurrences, Reason::TooManyBodyOccurrences)
        | (Reason::BoundAboveSteps, Reason::BoundAboveSteps)
        | (Reason::BoundAboveLongest, Reason::BoundAboveLongest)
        | (Reason::RoomAboveLimit, Reason::RoomAboveLimit) => true,
        (Reason::AnnotationShape(x), Reason::AnnotationShape(y))
        | (Reason::UnresolvedName(x), Reason::UnresolvedName(y))
        | (Reason::UnknownDefinition(x), Reason::UnknownDefinition(y))
        | (Reason::DuplicateArgument(x), Reason::DuplicateArgument(y))
        | (Reason::ArgumentNotGiven(x), Reason::ArgumentNotGiven(y))
        | (Reason::ApplicationOpen(x), Reason::ApplicationOpen(y))
        | (Reason::Rank(x), Reason::Rank(y))
        | (Reason::NoType(x), Reason::NoType(y))
        | (Reason::SizeNoType(x), Reason::SizeNoType(y))
        | (Reason::Length(x), Reason::Length(y)) => x == y,
        (Reason::UnitSpanTooLarge(a, b), Reason::UnitSpanTooLarge(c, d)) => a == c && b == d,
        (Reason::TableMeasureOutOfRange(x), Reason::TableMeasureOutOfRange(y))
        | (Reason::DuplicateUnitName(x), Reason::DuplicateUnitName(y))
        | (Reason::TooManyMembers(x), Reason::TooManyMembers(y)) => x == y,
        (Reason::TooManyRows(x, m), Reason::TooManyRows(y, n)) => x == y && m == n,
        (Reason::TooManyOperands(x, r, p), Reason::TooManyOperands(y, s, q))
        | (Reason::LengthTooLong(x, r, p), Reason::LengthTooLong(y, s, q)) => {
            x == y && same_root(*r, *s) && p == q
        }
        _ => false,
    }
}

fn same_report(a: &Report, b: &Report) -> bool {
    same_spot(a.spot, b.spot)
        && same_rejection(a.rejection, b.rejection)
        && same_reason(&a.reason, &b.reason)
        && a.secondary == b.secondary
}

/// The reports are exactly these, in this order: spot, kind, reason, secondary.
fn assert_reports(found: &[Report], expected: Vec<Report>) {
    assert_eq!(found.len(), expected.len());
    let mut i = 0;
    while i < expected.len() {
        assert!(same_report(&found[i], &expected[i]), "report {i} differs");
        i += 1;
    }
}

fn want(spot: Spot, rejection: Rejection, reason: Reason, secondary: bool) -> Report {
    Report {
        spot,
        rejection,
        reason,
        secondary,
    }
}

fn has(found: &[Report], spot: Spot, kind: Rejection) -> bool {
    let mut i = 0;
    while i < found.len() {
        if same_spot(found[i].spot, spot) && same_rejection(found[i].rejection, kind) {
            return true;
        }
        i += 1;
    }
    false
}

#[test]
fn a_planned_program_has_no_reports() {
    let (program, annotations) = base();
    assert!(plan(&program, &annotations, &limits()).is_ok());
    assert!(reports(&program, &annotations, &limits()).is_empty());
}

#[test]
fn an_unresolved_name_is_a_scope_rejection() {
    let (mut program, annotations) = base();
    program.exprs.nodes[1] = Node::Name(7);
    let found = match plan(&program, &annotations, &limits()) {
        Ok(()) => panic!("the program is planned"),
        Err(found) => found,
    };
    assert_reports(
        &found,
        vec![
            want(
                Spot::Member(0, 1),
                Rejection::Scope,
                Reason::UnresolvedName(vec![0]),
                false,
            ),
            want(
                Spot::Member(0, 1),
                Rejection::Typing,
                Reason::NoType(vec![0]),
                true,
            ),
        ],
    );
}

#[test]
fn evidence_that_is_no_ranking_is_a_ranking_rejection() {
    let (program, mut annotations) = base();
    annotations.nodes[3].rank = 1;
    let found = reports(&program, &annotations, &limits());
    assert_reports(
        &found,
        vec![want(
            Spot::Member(0, 1),
            Rejection::Ranking,
            Reason::Rank(Vec::new()),
            false,
        )],
    );
}

#[test]
fn a_member_that_has_not_its_type_is_a_typing_rejection() {
    let (mut program, annotations) = base();
    program.definitions[0].members[1].ty = Ty::Elem(Elem::Boolean);
    let found = reports(&program, &annotations, &limits());
    assert_reports(
        &found,
        vec![want(
            Spot::Member(0, 1),
            Rejection::Typing,
            Reason::DeclaredTypeMismatch,
            false,
        )],
    );
}

#[test]
fn a_length_that_is_too_small_is_a_lengths_rejection() {
    let (mut program, mut annotations) = base();
    let one = 2;
    let list = program.exprs.intern(Node::List(vec![one], Elem::Number));
    program.definitions[0].members[1].expr = list;
    program.definitions[0].members[1].ty = Ty::List(Elem::Number);
    annotations.nodes[3] = node(2, 0, 0, &[2]);
    let found = reports(&program, &annotations, &limits());
    assert_reports(
        &found,
        vec![want(
            Spot::Member(0, 1),
            Rejection::Lengths,
            Reason::Length(Vec::new()),
            false,
        )],
    );
}

#[test]
fn a_length_above_longest_is_a_size_rejection() {
    let (program, mut annotations) = base();
    annotations.nodes[0].length = LONGEST + 1;
    annotations.nodes[0].total = LONGEST + 1;
    annotations.nodes[1].length = LONGEST + 1;
    annotations.nodes[1].total = LONGEST + 1;
    let found = reports(&program, &annotations, &limits());
    assert_reports(
        &found,
        vec![
            want(
                Spot::Program,
                Rejection::Size,
                Reason::LengthTooLong(0, Root::Member(0), Vec::new()),
                false,
            ),
            want(
                Spot::Program,
                Rejection::Size,
                Reason::LengthTooLong(0, Root::Member(1), vec![0]),
                false,
            ),
        ],
    );
}

#[test]
fn a_bound_above_the_steps_is_a_steps_rejection() {
    let (program, annotations) = base();
    let few = Limits { steps: 3, rows: 10 };
    let found = reports(&program, &annotations, &few);
    assert_reports(
        &found,
        vec![want(
            Spot::Program,
            Rejection::Steps,
            Reason::BoundAboveSteps,
            false,
        )],
    );
    let exact = Limits { steps: 4, rows: 10 };
    assert!(plan(&program, &annotations, &exact).is_ok());
}

#[test]
fn a_measure_made_of_itself_is_a_typing_rejection() {
    let (mut program, annotations) = base();
    program.measures.push(MeasureDecl::Derived(vec![(0, 1)]));
    let found = reports(&program, &annotations, &limits());
    assert_reports(
        &found,
        vec![
            want(
                Spot::Measure(0),
                Rejection::Typing,
                Reason::MeasureCycle,
                false,
            ),
            want(
                Spot::Measure(0),
                Rejection::Typing,
                Reason::DimensionEmpty,
                false,
            ),
        ],
    );
}

/// The base program with two applications of the definition itself, both named 5.
fn applying() -> (Program, Annotations) {
    let (mut program, mut annotations) = base();
    let one = 2;
    let two = program.exprs.intern(Node::Number(from_i64(2)));
    let first = vec![Argument {
        label: 0,
        expr: one,
    }];
    let second = vec![Argument {
        label: 0,
        expr: two,
    }];
    let a = program.exprs.intern(Node::Apply(0, 5, first));
    let b = program.exprs.intern(Node::Apply(0, 5, second));
    let mut m2 = number(2, a);
    m2.ty = Ty::Elem(Elem::Inst(vec![0]));
    let mut m3 = number(3, b);
    m3.ty = Ty::Elem(Elem::Inst(vec![0]));
    program.definitions[0].members.push(m2);
    program.definitions[0].members.push(m3);
    annotations.nodes.push(node(0, 0, 0, &[])); // 4: the argument 2
    annotations.nodes.push(node(1, 0, 0, &[2])); // 5: the first application
    annotations.nodes.push(node(1, 0, 0, &[4])); // 6: the second
    annotations.members.push(MemberAnn {
        definition: 0,
        label: 2,
        root: 5,
    });
    annotations.members.push(MemberAnn {
        definition: 0,
        label: 3,
        root: 6,
    });
    (program, annotations)
}

#[test]
fn frame_counts_keep_the_fuel_limit_for_unsettled_applications() {
    // Admission also counts invalid programs. With two self-applications the
    // root advances from zero to one to three before the fuel runs out.
    let (program, annotations) = applying();
    let sites = definition_occurrences(&program, &annotations, 0, 0);
    assert_eq!(frames_of_all(&program, &[sites], &[false], 0), [3]);

    let saturated = definition_occurrences(&program, &annotations, 0, CAP);
    assert_eq!(frames_of_all(&program, &[saturated], &[false], 0), [CAP]);
}

#[test]
fn a_definition_that_applies_itself_and_a_repeated_name_are_scope_rejections() {
    let (program, annotations) = applying();
    let found = reports(&program, &annotations, &limits());
    assert!(has(&found, Spot::Program, Rejection::Scope));
    assert!(has(&found, Spot::Definition(0), Rejection::Scope));
    assert!(!acyclic(&program, &applications(&program, &annotations)));
    let mut i = 0;
    while i < found.len() {
        let mut j = 0;
        while j < i {
            assert!(!same_report(&found[i], &found[j]), "a report is twice");
            j += 1;
        }
        i += 1;
    }
}

#[test]
fn counts_saturate_at_the_cap() {
    assert_eq!(sat_add(CAP, CAP), CAP);
    assert_eq!(sat_add(3, 4), 7);
    assert_eq!(sat_mul(CAP, 2), CAP);
    assert_eq!(sat_mul(CAP, 0), 0);
    assert_eq!(sat_mul(1 << 60, 1 << 60), CAP);
    assert_eq!(sat_mul(1 << 40, 1 << 40), 1 << 80);
}

/// Two definitions, the root applies the other: both have one frame, and the bound counts the
/// application and the number.
#[test]
fn frames_and_the_bound_follow_the_applications() {
    let mut exprs = Exprs::new();
    let apply = exprs.intern(Node::Apply(1, 0, Vec::new()));
    let one = exprs.intern(Node::Number(from_i64(1)));
    let first = vec![Member {
        label: 0,
        ty: Ty::Elem(Elem::Inst(vec![1])),
        about: 0,
        expr: apply,
    }];
    let second = vec![number(0, one)];
    let definitions = vec![
        Definition {
            members: first,
            key: Vec::new(),
            tables: Vec::new(),
        },
        Definition {
            members: second,
            key: Vec::new(),
            tables: Vec::new(),
        },
    ];
    let program = Program {
        exprs,
        definitions,
        measures: Vec::new(),
        root: 0,
    };
    let nodes = vec![node(1, 0, 0, &[]), node(0, 0, 0, &[])];
    let members = vec![
        MemberAnn {
            definition: 0,
            label: 0,
            root: 0,
        },
        MemberAnn {
            definition: 1,
            label: 0,
            root: 1,
        },
    ];
    let annotations = Annotations {
        nodes,
        members,
        sizes: Vec::new(),
        unit_ranks: Vec::new(),
    };
    let occs = vec![
        definition_occurrences(&program, &annotations, 0, 0),
        definition_occurrences(&program, &annotations, 1, 0),
    ];
    let request = [false, false];
    let frames = frames_of_all(&program, &occs, &request, 10);
    assert_eq!(frames, vec![1, 1]);
    assert_eq!(program_bound(&program, &occs, &frames), 2);
    assert!(acyclic(&program, &applications(&program, &annotations)));
    assert!(plan(&program, &annotations, &limits()).is_ok());
}

/// The base program with `z = map [1] with the element` (label 2). Annotations 4 to 7: the
/// number, the list, the element, the map.
pub(super) fn mapping(element_rank: usize) -> (Program, Annotations) {
    let (mut program, mut annotations) = base();
    let one = 2;
    let list = program.exprs.intern(Node::List(vec![one], Elem::Number));
    let element = program.exprs.intern(Node::Binder(0));
    let map = program.exprs.intern(Node::Map(list, element));
    let mut m = number(2, map);
    m.ty = Ty::List(Elem::Number);
    program.definitions[0].members.push(m);
    annotations.nodes.push(node(0, 0, 0, &[]));
    annotations.nodes.push(node(1, 1, 1, &[4]));
    annotations.nodes.push(node(element_rank, 0, 0, &[]));
    annotations.nodes.push(node(2, 1, 1, &[5, 6]));
    annotations.members.push(MemberAnn {
        definition: 0,
        label: 2,
        root: 7,
    });
    (program, annotations)
}

#[test]
fn the_element_of_a_list_operator_is_not_below_its_operand() {
    let (program, annotations) = mapping(1);
    assert!(plan(&program, &annotations, &limits()).is_ok());
    let (program, annotations) = mapping(0);
    let found = reports(&program, &annotations, &limits());
    assert_reports(
        &found,
        vec![want(
            Spot::Member(0, 2),
            Rejection::Ranking,
            Reason::Rank(vec![1]),
            false,
        )],
    );
}

/// The base program with a measure of its own and one unit of size 2 of it, whose evidence is node
/// 4 and whose rank is `unit_rank`.
fn sizing(unit_rank: usize) -> (Program, Annotations) {
    let (mut program, mut annotations) = base();
    let two = program.exprs.intern(Node::Number(from_i64(2)));
    program.measures.push(MeasureDecl::Own);
    let rows = vec![crate::ir::program::UnitRow { name: 0, size: two }];
    program.definitions[0]
        .tables
        .push(crate::ir::program::Table { measure: 0, rows });
    annotations.nodes.push(node(0, 0, 0, &[]));
    annotations.sizes.push(crate::ir::annotations::SizeAnn {
        definition: 0,
        measure: 0,
        unit: 0,
        root: 4,
    });
    annotations
        .unit_ranks
        .push(crate::ir::annotations::UnitRank {
            definition: 0,
            measure: 0,
            unit: 0,
            rank: unit_rank,
        });
    (program, annotations)
}

#[test]
fn the_size_of_a_unit_is_below_the_unit() {
    let (program, annotations) = sizing(1);
    assert!(plan(&program, &annotations, &limits()).is_ok());
    let (program, annotations) = sizing(0);
    let found = reports(&program, &annotations, &limits());
    assert_reports(
        &found,
        vec![want(
            Spot::Size(0, 0, 0),
            Rejection::Ranking,
            Reason::UnitRank,
            false,
        )],
    );
}

/// The base program with `z = given` of a list of numbers (label 2) that a request supplies: its
/// evidence is node 4 with this length and total.
fn supplied(length: usize, total: usize) -> (Program, Annotations) {
    let (mut program, mut annotations) = base();
    let given = program.exprs.intern(Node::Given(2, None));
    program.definitions[0].members.push(Member {
        label: 2,
        ty: Ty::List(Elem::Number),
        about: 2,
        expr: given,
    });
    annotations.nodes.push(node(0, length, total, &[]));
    annotations.members.push(MemberAnn {
        definition: 0,
        label: 2,
        root: 4,
    });
    (program, annotations)
}

#[test]
fn a_list_that_a_request_supplies_has_the_length_and_the_total_of_the_limit() {
    let (program, annotations) = supplied(10, 10);
    assert!(plan(&program, &annotations, &limits()).is_ok());
    let (program, annotations) = supplied(9, 10);
    let found = reports(&program, &annotations, &limits());
    assert_reports(
        &found,
        vec![want(
            Spot::Member(0, 2),
            Rejection::Lengths,
            Reason::Length(Vec::new()),
            false,
        )],
    );
    let (program, annotations) = supplied(10, 9);
    let found = reports(&program, &annotations, &limits());
    assert_reports(
        &found,
        vec![
            want(
                Spot::Member(0, 2),
                Rejection::Lengths,
                Reason::Length(Vec::new()),
                false,
            ),
            want(Spot::Member(0, 2), Rejection::Lengths, Reason::Total, false),
        ],
    );
}

/// `members` members, each `index [1]` (the same expression), whose list has the evidence length
/// `length` and total `total`. Annotations: 0 the number, 1 the list, 2 the index.
fn indexing(members: usize, length: usize, total: usize) -> (Program, Annotations) {
    let mut exprs = Exprs::new();
    let one = exprs.intern(Node::Number(from_i64(1)));
    let list = exprs.intern(Node::List(vec![one], Elem::Number));
    let index = exprs.intern(Node::Index(list));
    let mut ms = Vec::new();
    let mut anns = Vec::new();
    let mut i = 0;
    while i < members {
        ms.push(number(i, index));
        anns.push(MemberAnn {
            definition: 0,
            label: i,
            root: 2,
        });
        i += 1;
    }
    let program = Program {
        exprs,
        definitions: vec![Definition {
            members: ms,
            key: Vec::new(),
            tables: Vec::new(),
        }],
        measures: Vec::new(),
        root: 0,
    };
    let annotations = Annotations {
        nodes: vec![
            node(0, 0, 0, &[]),
            node(1, length, total, &[0]),
            node(2, 0, 0, &[1]),
        ],
        members: anns,
        sizes: Vec::new(),
        unit_ranks: Vec::new(),
    };
    (program, annotations)
}

fn too_large_of(program: &Program, annotations: &Annotations) -> bool {
    let occs = vec![definition_occurrences(program, annotations, 0, 0)];
    too_large(program, annotations, &occs)
}

#[test]
fn index_expressions_over_lists_within_longest_are_not_too_large() {
    let side = 1 << 20;
    let (program, annotations) = indexing(2, side, side);
    assert!(!too_large_of(&program, &annotations));
    assert!(!has(
        &reports(&program, &annotations, &limits()),
        Spot::Program,
        Rejection::Size
    ));
    let (program, annotations) = indexing(3, LONGEST, usize::MAX);
    assert!(!too_large_of(&program, &annotations));
    assert!(!has(
        &reports(&program, &annotations, &limits()),
        Spot::Program,
        Rejection::Size
    ));
}

/// The base program with a row member `r` (label 2) and `z = unit(first(r), 0, 0, 1)` (label 3),
/// whose factor has the least type `row(0)`, and a measure of its own; with a table of the measure
/// that has unit 0 in definition 0 when `table` holds. Expressions and evidence 4 to 7: the `given`
/// of `r`, the name `r`, `first(r)`, the unit.
fn row_factor(table: bool) -> (Program, Annotations) {
    let (mut program, mut annotations) = base();
    program.measures.push(MeasureDecl::Own);
    if table {
        let two = program.exprs.intern(Node::Number(from_i64(2)));
        let rows = vec![crate::ir::program::UnitRow { name: 0, size: two }];
        program.definitions[0]
            .tables
            .push(crate::ir::program::Table { measure: 0, rows });
    }
    let given = program.exprs.intern(Node::Given(2, None));
    let name = program.exprs.intern(Node::Name(2));
    let first = program.exprs.intern(Node::First(name));
    let unit = program
        .exprs
        .intern(Node::Unit(vec![crate::ir::program::Factor {
            instance: first,
            measure: 0,
            unit: 0,
            exponent: 1,
        }]));
    let mut r = number(2, given);
    r.ty = Ty::List(Elem::Row(0));
    program.definitions[0].members.push(r);
    program.definitions[0].members.push(number(3, unit));
    let base_nodes = annotations.nodes.len();
    annotations.nodes.push(node(0, 0, 0, &[]));
    annotations.nodes.push(node(1, 0, 0, &[]));
    annotations.nodes.push(node(2, 0, 0, &[base_nodes + 1]));
    annotations.nodes.push(node(3, 0, 0, &[base_nodes + 2]));
    annotations.members.push(MemberAnn {
        definition: 0,
        label: 2,
        root: base_nodes,
    });
    annotations.members.push(MemberAnn {
        definition: 0,
        label: 3,
        root: base_nodes + 3,
    });
    (program, annotations)
}

#[test]
fn a_unit_factor_of_a_row_needs_the_unit_in_its_definition() {
    let (program, annotations) = row_factor(false);
    let found = reports(&program, &annotations, &limits());
    assert!(has(&found, Spot::Member(0, 3), Rejection::Scope));
    let (program, annotations) = row_factor(true);
    let found = reports(&program, &annotations, &limits());
    assert!(!has(&found, Spot::Member(0, 3), Rejection::Scope));
}
