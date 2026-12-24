//! Tests of `plan`: a program that is planned, and a program rejected for each kind of premise.

pub(super) use crate::eval::storage::Reservations;
use crate::ir::annotations::{AnnNode, Annotations, MemberAnn};
use crate::ir::program::{Argument, Definition, Exprs, MeasureDecl, Member, Node, Program};
use crate::ir::syntax::{Elem, Op, RangeOf, Ty};
use crate::math::rationals::from_i64;
use crate::plan::occurrences::applications;
use crate::plan::reports::{Reason, Rejection, Report, Spot};
use crate::plan::scope::acyclic;
use crate::plan::{plan, reports};

fn node(rank: usize, parts: &[usize]) -> AnnNode {
    AnnNode {
        rank,
        layer: 0,
        parts: parts.to_vec(),
    }
}

fn number(label: usize, expr: usize) -> Member {
    Member {
        row_arguments: Vec::new(),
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
    let nodes = vec![node(0, &[]), node(1, &[]), node(0, &[]), node(2, &[1, 2])];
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
    )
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
        | (Reason::FactorOutOfRange, Reason::FactorOutOfRange)
        | (Reason::FactorExponentZero, Reason::FactorExponentZero)
        | (Reason::MeasureCycle, Reason::MeasureCycle)
        | (Reason::DimensionEmpty, Reason::DimensionEmpty)
        | (Reason::DimensionTooLarge, Reason::DimensionTooLarge)
        | (Reason::OwnNotLinked, Reason::OwnNotLinked)
        | (Reason::DeclaredTypeNotWellFormed, Reason::DeclaredTypeNotWellFormed)
        | (Reason::RowMemberType, Reason::RowMemberType)
        | (Reason::RowArguments, Reason::RowArguments)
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
        | (Reason::SizeNotFactorForm, Reason::SizeNotFactorForm) => true,
        (Reason::AnnotationShape(x), Reason::AnnotationShape(y))
        | (Reason::UnresolvedName(x), Reason::UnresolvedName(y))
        | (Reason::UnknownDefinition(x), Reason::UnknownDefinition(y))
        | (Reason::DuplicateArgument(x), Reason::DuplicateArgument(y))
        | (Reason::ArgumentNotGiven(x), Reason::ArgumentNotGiven(y))
        | (Reason::ApplicationOpen(x), Reason::ApplicationOpen(y))
        | (Reason::Rank(x), Reason::Rank(y))
        | (Reason::NoType(x), Reason::NoType(y))
        | (Reason::SizeNoType(x), Reason::SizeNoType(y)) => x == y,
        (Reason::TableMeasureOutOfRange(x), Reason::TableMeasureOutOfRange(y))
        | (Reason::DuplicateUnitName(x), Reason::DuplicateUnitName(y)) => x == y,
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
    assert!(matches!(plan(&program, &annotations), Ok(Ok(()))));
    assert!(reports(&program, &annotations).is_empty());
}

#[test]
fn scope_diagnostics_follow_the_common_prefix_of_operands_and_evidence() {
    for parts in [vec![1], vec![1, 2, 0]] {
        let (program, mut annotations) = base();
        annotations.nodes[3].parts = parts;
        let shape = |path| {
            want(
                Spot::Member(0, 1),
                Rejection::Scope,
                Reason::AnnotationShape(path),
                false,
            )
        };
        assert_reports(&reports(&program, &annotations), vec![shape(vec![])]);
        annotations.nodes[1].parts.push(0);
        assert_reports(&reports(&program, &annotations), vec![shape(vec![0])]);
    }
}

#[test]
fn an_unresolved_name_is_a_scope_rejection() {
    let (mut program, annotations) = base();
    program.exprs.nodes[1] = Node::Name(7);
    let found =
        match plan(&program, &annotations).expect("BUG: the machine has room for the program") {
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
fn rejection_stops_at_the_first_refusal_and_otherwise_keeps_report_order() {
    let (mut program, annotations) = base();
    program.exprs.nodes[1] = Node::Name(7);
    let mut granted = Reservations {
        sizes: Vec::new(),
        grants: usize::MAX,
    };
    let result = super::try_plan(&program, &annotations, &mut granted).unwrap();
    assert_reports(&result.unwrap_err(), reports(&program, &annotations));
    for grants in 0..granted.sizes.len() {
        let mut host = Reservations {
            sizes: Vec::new(),
            grants,
        };
        let stopped = super::try_plan(&program, &annotations, &mut host);
        assert!(matches!(stopped, Err(super::Stop::Refused)));
        assert_eq!(host.sizes, granted.sizes[..=grants]);
    }
}

#[test]
fn evidence_that_is_no_ranking_is_a_ranking_rejection() {
    let (program, mut annotations) = base();
    annotations.nodes[3].rank = 1;
    let found = reports(&program, &annotations);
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
fn key_diagnostics_distinguish_missing_and_unsuitable_members_in_composite_keys() {
    let (mut program, mut annotations) = base();
    let second = program.exprs.intern(Node::Given(1, None));
    annotations.members[1].root = 0;
    let def = &mut program.definitions[0];
    def.members[0].ty = Ty::Elem(Elem::Range(RangeOf::Number));
    def.members[1].expr = second;
    def.members[1].about = 1;
    def.members[1].ty = Ty::List(Elem::Number);
    def.key = vec![0, 1, 1, 2];
    let diagnostic = |reason| want(Spot::Definition(0), Rejection::Typing, reason, false);
    assert_reports(
        &reports(&program, &annotations),
        vec![
            diagnostic(Reason::DuplicateKeyLabel),
            diagnostic(Reason::KeyMemberMissing),
        ],
    );
    program.definitions[0].key.truncate(2);
    assert_reports(
        &reports(&program, &annotations),
        vec![diagnostic(Reason::KeyNotPart)],
    );
    program.definitions[0].members[1].ty = Ty::Elem(Elem::Number);
    assert_reports(&reports(&program, &annotations), vec![]);
    program.definitions[0].members[1].ty = Ty::Elem(Elem::Range(RangeOf::Number));
    assert_reports(&reports(&program, &annotations), vec![]);
    program.definitions[0].key.reverse();
    assert_reports(&reports(&program, &annotations), vec![]);
}

#[test]
fn a_member_that_has_not_its_type_is_a_typing_rejection() {
    let (mut program, annotations) = base();
    program.definitions[0].members[1].ty = Ty::Elem(Elem::Boolean);
    let found = reports(&program, &annotations);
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
fn a_measure_made_of_itself_is_a_typing_rejection() {
    let (mut program, annotations) = base();
    program.measures.push(MeasureDecl::Derived(vec![(0, 1)]));
    let found = reports(&program, &annotations);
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
    annotations.nodes.push(node(0, &[])); // 4: the argument 2
    annotations.nodes.push(node(1, &[2])); // 5: the first application
    annotations.nodes.push(node(1, &[4])); // 6: the second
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
fn a_definition_that_applies_itself_and_a_repeated_name_are_scope_rejections() {
    let (program, annotations) = applying();
    let found = reports(&program, &annotations);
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
fn an_application_of_another_definition_is_planned() {
    let mut exprs = Exprs::new();
    let apply = exprs.intern(Node::Apply(1, 0, Vec::new()));
    let one = exprs.intern(Node::Number(from_i64(1)));
    let first = vec![Member {
        row_arguments: Vec::new(),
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
    let nodes = vec![node(1, &[]), node(0, &[])];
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
    assert!(acyclic(&program, &applications(&program, &annotations)));
    assert!(matches!(plan(&program, &annotations), Ok(Ok(()))));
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
    annotations.nodes.push(node(0, &[]));
    annotations.nodes.push(node(1, &[4]));
    annotations.nodes.push(node(element_rank, &[]));
    annotations.nodes.push(node(2, &[5, 6]));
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
    assert!(matches!(plan(&program, &annotations), Ok(Ok(()))));
    let (program, annotations) = mapping(0);
    let found = reports(&program, &annotations);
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
    annotations.nodes.push(node(0, &[]));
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
    assert!(matches!(plan(&program, &annotations), Ok(Ok(()))));
    let (program, annotations) = sizing(0);
    let found = reports(&program, &annotations);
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

#[test]
fn one_mismatched_unit_row_preserves_the_independent_rank_diagnostic() {
    for index in [0, 1] {
        let (mut program, annotations) = sizing(0);
        let one = program.exprs.intern(Node::Number(from_i64(1)));
        let size = program.exprs.intern(Node::Prim(Op::Add, vec![one, one]));
        program.definitions[0].tables[0]
            .rows
            .insert(index, crate::ir::program::UnitRow { name: 0, size });
        let mut expected = Vec::new();
        // The first row of the unit determines whether the measure has a constant size.
        if index == 0 {
            expected.push(want(
                Spot::Measure(0),
                Rejection::Typing,
                Reason::OwnNotLinked,
                false,
            ));
        }
        expected.extend([
            want(
                Spot::Definition(0),
                Rejection::Typing,
                Reason::DuplicateUnitName(0),
                false,
            ),
            want(
                Spot::Size(0, 0, 0),
                Rejection::Scope,
                Reason::AnnotationShape(vec![]),
                false,
            ),
            want(
                Spot::Size(0, 0, 0),
                Rejection::Ranking,
                Reason::UnitRank,
                false,
            ),
        ]);
        assert_reports(&reports(&program, &annotations), expected);
    }
}

/// The base program with `z = given` of a list of numbers (label 2) that a request supplies: its
/// evidence is node 4.
fn supplied() -> (Program, Annotations) {
    let (mut program, mut annotations) = base();
    let given = program.exprs.intern(Node::Given(2, None));
    program.definitions[0].members.push(Member {
        row_arguments: Vec::new(),
        label: 2,
        ty: Ty::List(Elem::Number),
        about: 2,
        expr: given,
    });
    annotations.nodes.push(node(0, &[]));
    annotations.members.push(MemberAnn {
        definition: 0,
        label: 2,
        root: 4,
    });
    (program, annotations)
}

#[test]
fn a_list_that_a_request_supplies_is_planned() {
    let (program, annotations) = supplied();
    assert!(matches!(plan(&program, &annotations), Ok(Ok(()))));
}

#[test]
fn a_list_bound_by_the_incoming_row_does_not_need_a_fallback() {
    use crate::plan::{missing_list_fallback, try_missing_list_fallback};

    let (mut program, mut annotations) = supplied();
    let amounts = program.definitions[0].members.pop().unwrap();
    annotations.members[2].definition = 1;
    annotations.nodes[4] = node(1, &[]);
    program.definitions.push(Definition {
        members: vec![amounts],
        key: Vec::new(),
        tables: Vec::new(),
    });
    let empty = program.exprs.intern(Node::List(Vec::new(), Elem::Number));
    let rows = Elem::Inst(vec![1]);
    let no_rows = program
        .exprs
        .intern(Node::List(Vec::new(), Elem::Inst(vec![1])));
    let staff = program.exprs.intern(Node::Given(3, Some(no_rows)));
    program.definitions[0].members.extend([
        Member {
            label: 2,
            about: 2,
            ty: Ty::List(Elem::Number),
            expr: empty,
            row_arguments: Vec::new(),
        },
        Member {
            label: 3,
            about: 3,
            ty: Ty::List(rows),
            expr: staff,
            row_arguments: vec![(2, 2)],
        },
    ]);
    annotations
        .nodes
        .extend([node(0, &[]), node(0, &[]), node(1, &[6])]);
    annotations.members.extend([
        MemberAnn {
            definition: 0,
            label: 2,
            root: 5,
        },
        MemberAnn {
            definition: 0,
            label: 3,
            root: 7,
        },
    ]);
    for expected in [None, Some((1, 2))] {
        assert!(matches!(plan(&program, &annotations), Ok(Ok(()))));
        assert_eq!(
            missing_list_fallback(&program, &annotations).unwrap(),
            expected
        );
        assert_eq!(
            Reservations::check_prefixes(|host| {
                try_missing_list_fallback(&program, &annotations, host)
            }),
            expected
        );
        program.definitions[0].members[3].row_arguments.clear();
    }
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
    annotations.nodes.push(node(0, &[]));
    annotations.nodes.push(node(1, &[]));
    annotations.nodes.push(node(2, &[base_nodes + 1]));
    annotations.nodes.push(node(3, &[base_nodes + 2]));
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
    let found = reports(&program, &annotations);
    assert!(has(&found, Spot::Member(0, 3), Rejection::Scope));
    let (program, annotations) = row_factor(true);
    let found = reports(&program, &annotations);
    assert!(!has(&found, Spot::Member(0, 3), Rejection::Scope));
}

#[test]
fn copying_a_scope_stops_at_each_nested_buffer_in_binder_order() {
    use crate::eval::storage::Stop;
    use crate::ir::syntax::{same_ty, KeyPart, Meas, Part};
    use crate::plan::scope::try_scope;
    use crate::plan::typing::Scope;

    let source = Scope {
        definition: 2,
        binders: vec![
            Ty::Elem(Elem::Inst(vec![0, 1])),
            Ty::List(Elem::Range(RangeOf::Measure(Meas::Dimension(vec![(0, 1)])))),
            Ty::Keyed(
                vec![1],
                vec![
                    KeyPart::Plain(Part::Text),
                    KeyPart::Range(Part::Measure(Meas::Dimension(vec![(0, 1), (1, -1)]))),
                ],
            ),
        ],
    };
    let writes = [4, 2, 1, 1, 2, 2];
    for grants in 0..=writes.len() {
        let mut host = Reservations {
            sizes: Vec::new(),
            grants,
        };
        let head = Ty::Elem(Elem::Inst(vec![2]));
        let result = try_scope(&source, Some(head), &mut host);
        if grants < writes.len() {
            assert!(matches!(result, Err(Stop::Refused)));
            assert_eq!(host.sizes, writes[..=grants]);
        } else {
            let copy = result.unwrap();
            assert_eq!(host.sizes, writes);
            assert_eq!(copy.definition, source.definition);
            assert_eq!(copy.binders.len(), 4);
            assert!(same_ty(&copy.binders[0], &Ty::Elem(Elem::Inst(vec![2]))));
            for (a, b) in copy.binders[1..].iter().zip(&source.binders) {
                assert!(same_ty(a, b));
            }
        }
    }
}
