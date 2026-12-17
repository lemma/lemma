//! `query` and `must` of the crate (`eval::query`, `eval::must`) against the Lean definitions, on
//! planned programs and requests that the plan accepts (`Setup`).
//!
//! The evidence of each program is made by `Making`: ranks and layers, lengths and totals raised
//! until every premise of the plan holds, and the program is planned with it. `Needed`, `Known`
//! and `Must` (`Query.lean`) are then computed by brute force:
//!
//! * `Pending` and `Reaches` as the closures of the reads of the records of the world at concrete
//!   places (`machine::tests::brute_close`), and the keys of the `given`s they meet;
//! * `Consults` from the `given`s reached: the key of each, and the rows that a value of its shape
//!   may name (`ReqVal.RowKey`): those of the values the request supplies at a key it matches, and,
//!   when a key it matches is not supplied, those of every unit of a site of a lower rank than the
//!   member, when an integer combination of their measures is its dimension (found among small
//!   coefficients);
//! * `Must` as the least fixpoint of its rules (`machine::tests::brute_must`).
//!
//! The keys are every key over an alphabet up to a length, and the key graphs must spell exactly
//! those that the definitions hold. On each request the theorems Done and Unavoidable are checked
//! at every place, and Covering and Irrelevance against requests that extend it or agree with it.

use crate::eval::cells::{
    frame_instance, instance_argument, instance_definition, instance_path, path_segments,
};
use crate::eval::context::{Ctx, Prepared};
use crate::eval::heap::{Cell, Heap, Req, Seg};
use crate::eval::outcome::{Memo, Outcome, Place};
use crate::eval::query::canon::path_of;
use crate::eval::query::graph::key_of_fallback;
use crate::eval::query::graph::tests::{all_keys, key_matches, rows_of, show};
use crate::eval::query::machine::tests::{brute_close, brute_must, must_ks, same_ks, Ks};
use crate::eval::query::machine::{close, Closure};
use crate::eval::query::world::{Kind, World};
use crate::eval::request::{ReqFactor, ReqVal, Request};
use crate::eval::{intake, must, query, total};
use crate::ir::annotations::{AnnNode, Annotations, MemberAnn, SizeAnn, UnitRank};
use crate::ir::program::{
    Argument, Branch, Definition, Exprs, Factor, MeasureDecl, Member, Node, Program, Table, UnitRow,
};
use crate::ir::syntax::{Direction, Elem, KeyPart, Meas, Op, Part, RangeOf, Ty};
use crate::math::rationals;
use crate::plan::bound::{sat_mul, LONGEST};
use crate::plan::lengths::{frames_of_all, is_seq, suppliable, Lengths};
use crate::plan::measures::member_ty;
use crate::plan::occurrences::{
    applications, body_op, definition_occurrences, node_parts, occurrences, roots_of,
};
use crate::plan::premises::Facts;
use crate::plan::reports::{Limits, Reason, Rejection, Report, Spot};
use crate::plan::room::RUNS_SIZE;
use crate::plan::scope::{copy_scope, push_scope};
use crate::plan::typing::{least_type, typed_as, Scope};
use crate::plan::{
    ann_rank, bound_of, concrete_values_of, given_reads_of, member_ann, member_families_of, plan,
    room_seen_of, run_factors_of, unit_rank, AnnRef,
};

// ---------------------------------------------------------------------------------------------
// The evidence of a program

/// An occurrence of an expression in a tree of the evidence while it is made: the occurrences of
/// its parts, the occurrence of the operand a binder reads, and its scope.
struct Occ {
    expr: usize,
    parts: Vec<usize>,
    op: Option<usize>,
    scope: Scope,
}

/// The evidence of a program in the making. An occurrence is made before its parts, so the node
/// of the occurrence `t` of `n` is `n - 1 - t`, and a part has a smaller node than its whole.
struct Making<'p> {
    program: &'p Program,
    rows: usize,
    occs: Vec<Occ>,
    /// (definition, label, occurrence of the root).
    members: Vec<(usize, usize, usize)>,
    /// (definition, measure, unit, occurrence of the root), and alike the ranks of the units.
    sizes: Vec<(usize, usize, usize, usize)>,
    units: Vec<(usize, usize, usize, usize)>,
    rank: Vec<(usize, usize)>,
    length: Vec<usize>,
    total: Vec<usize>,
}

/// The element type of a list operand, from its least type (`ranking::list_element`).
fn list_element(least: Option<Ty>, operand: usize) -> Elem {
    match least {
        Some(Ty::List(e)) => e,
        Some(Ty::Keyed(s, _)) => Elem::Inst(s),
        _ => panic!("the operand {} of a list operator has a list type", operand),
    }
}

fn raise<T: Ord + Copy>(slot: &mut T, need: T) -> bool {
    if need > *slot {
        *slot = need;
        true
    } else {
        false
    }
}

fn capped(n: u128) -> usize {
    n.min(LONGEST as u128 + 1) as usize
}

impl<'p> Making<'p> {
    fn new(program: &'p Program, rows: usize) -> Making<'p> {
        let mut m = Making {
            program,
            rows,
            occs: Vec::new(),
            members: Vec::new(),
            sizes: Vec::new(),
            units: Vec::new(),
            rank: Vec::new(),
            length: Vec::new(),
            total: Vec::new(),
        };
        for (d, def) in program.definitions.iter().enumerate() {
            for member in &def.members {
                let t = m.tree(d, member.expr);
                m.members.push((d, member.label, t));
            }
            for table in &def.tables {
                for row in &table.rows {
                    let t = m.tree(d, row.size);
                    m.sizes.push((d, table.measure, row.name, t));
                    m.units.push((d, table.measure, row.name, 0));
                }
            }
        }
        let n = m.occs.len();
        m.rank = vec![(0, 0); n];
        m.length = vec![0; n];
        m.total = vec![0; n];
        m
    }

    /// The tree of an expression of the definition `d`, breadth first: its root occurrence.
    fn tree(&mut self, d: usize, root: usize) -> usize {
        let program = self.program;
        let start = self.occs.len();
        self.occs.push(Occ {
            expr: root,
            parts: Vec::new(),
            op: None,
            scope: Scope {
                definition: d,
                binders: Vec::new(),
            },
        });
        // the operands of the list operators around each occurrence, the nearest first
        let mut ops: Vec<Vec<usize>> = vec![Vec::new()];
        let mut q = start;
        while q < self.occs.len() {
            let node = &program.exprs.nodes[self.occs[q].expr];
            if let Node::Binder(k) = node {
                self.occs[q].op = ops[q - start].get(*k).copied();
            }
            let parts = node_parts(node);
            let body = body_op(node).is_some();
            for (i, &part) in parts.iter().enumerate() {
                let (scope, around) = if body && i == 1 {
                    let elem =
                        list_element(least_type(program, &self.occs[q].scope, parts[0]), parts[0]);
                    let mut around = vec![self.occs[q].parts[0]];
                    around.extend(ops[q - start].iter().copied());
                    (push_scope(&self.occs[q].scope, Ty::Elem(elem)), around)
                } else {
                    (copy_scope(&self.occs[q].scope), ops[q - start].clone())
                };
                let id = self.occs.len();
                self.occs.push(Occ {
                    expr: part,
                    parts: Vec::new(),
                    op: None,
                    scope,
                });
                ops.push(around);
                self.occs[q].parts.push(id);
            }
            q += 1;
        }
        start
    }

    fn member_occ(&self, d: usize, l: usize) -> Option<usize> {
        self.members
            .iter()
            .find(|m| m.0 == d && m.1 == l)
            .map(|m| m.2)
    }

    /// The least rank and layer the rules of `Ranked` leave an occurrence.
    fn rank_need(&self, t: usize) -> (usize, usize) {
        let program = self.program;
        let occ = &self.occs[t];
        let node = &program.exprs.nodes[occ.expr];
        let given = matches!(node, Node::Given(_, _));
        let mut need = (0, 0);
        for &p in &occ.parts {
            let below = if given {
                (self.rank[p].0 + 1, 0)
            } else {
                (self.rank[p].0, self.rank[p].1 + 1)
            };
            need = need.max(below);
        }
        let d = occ.scope.definition;
        match node {
            Node::Name(l) => {
                if let Some(r) = self.member_occ(d, *l) {
                    need = need.max((self.rank[r].0, self.rank[r].1 + 1));
                }
            }
            Node::Binder(_) => {
                if let Some(o) = occ.op {
                    need = need.max(self.rank[o]);
                }
            }
            Node::Project(e, l, s, _) => {
                for &dd in s {
                    if let Some(r) = self.member_occ(dd, *l) {
                        let row = typed_as(program, &occ.scope, *e, &Ty::Elem(Elem::Row(dd)));
                        let least = if row {
                            self.rank[r].0
                        } else {
                            self.rank[r].0 + 1
                        };
                        need = need.max((least, 0));
                    }
                }
            }
            Node::Unit(fs) => {
                for f in fs {
                    for u in &self.units {
                        if u.1 == f.measure && u.2 == f.unit {
                            need = need.max((u.3 + 1, 0));
                        }
                    }
                }
            }
            Node::Unique(_) | Node::Index(_) => {
                for (dd, def) in program.definitions.iter().enumerate() {
                    for key in &def.key {
                        if let Some(r) = self.member_occ(dd, *key) {
                            need = need.max((self.rank[r].0 + 1, 0));
                        }
                    }
                }
            }
            _ => {}
        }
        need
    }

    /// Ranks and layers: raised until every rule holds. `floors` are least ranks of members.
    fn rank_all(&mut self, floors: &[(usize, usize, usize)]) {
        let program = self.program;
        let mut rounds = 0;
        let mut changed = true;
        while changed {
            changed = false;
            for t in 0..self.occs.len() {
                let need = self.rank_need(t);
                changed |= raise(&mut self.rank[t], need);
            }
            for t in 0..self.occs.len() {
                if let Node::Apply(f, _, args) = &program.exprs.nodes[self.occs[t].expr] {
                    for (i, a) in args.iter().enumerate() {
                        let arg = self.occs[t].parts[i];
                        if let Some(r) = self.member_occ(*f, a.label) {
                            let need = (self.rank[arg].0 + 1, 0);
                            changed |= raise(&mut self.rank[r], need);
                        }
                    }
                }
            }
            for &(d, l, least) in floors {
                if let Some(r) = self.member_occ(d, l) {
                    changed |= raise(&mut self.rank[r], (least, 0));
                }
            }
            for k in 0..self.units.len() {
                let need = self.rank[self.sizes[k].3].0 + 1;
                changed |= raise(&mut self.units[k].3, need);
            }
            rounds += 1;
            assert!(rounds < 100_000, "the program has a ranking");
        }
    }

    /// The least length the rules of `Long` leave an occurrence.
    fn length_need(&self, t: usize) -> usize {
        let program = self.program;
        let occ = &self.occs[t];
        let node = &program.exprs.nodes[occ.expr];
        let d = occ.scope.definition;
        let len = |i: usize| self.length[occ.parts[i]];
        match node {
            Node::List(es, _) => es.len(),
            Node::Append(_, _) => capped(len(0) as u128 + len(1) as u128),
            Node::Map(_, _)
            | Node::Filter(_, _)
            | Node::Sort(_, _, _)
            | Node::Top(_, _)
            | Node::Index(_) => len(0),
            Node::Choose(_, _, _) => (0..occ.parts.len()).step_by(2).map(len).fold(0, usize::max),
            Node::Name(l) => self.member_occ(d, *l).map_or(0, |r| self.length[r]),
            Node::Project(_, l, s, _) => s
                .iter()
                .filter_map(|&dd| self.member_occ(dd, *l))
                .map(|r| self.length[r])
                .fold(0, usize::max),
            Node::Given(l, _) => match member_ty(program, d, *l) {
                Some(ty) if is_seq(ty) => {
                    let mut n = if suppliable(ty) { self.rows } else { 0 };
                    if !occ.parts.is_empty() {
                        n = n.max(len(0));
                    }
                    n
                }
                _ => 0,
            },
            _ => 0,
        }
    }

    /// Lengths: raised until every rule holds, or for a bounded number of rounds (a program whose
    /// lengths grow without end is rejected by the plan).
    fn length_all(&mut self) {
        let program = self.program;
        let mut rounds = 0;
        let mut changed = true;
        while changed && rounds < 2_000 {
            changed = false;
            for t in 0..self.occs.len() {
                let need = self.length_need(t);
                changed |= raise(&mut self.length[t], need);
            }
            for t in 0..self.occs.len() {
                if let Node::Apply(f, _, args) = &program.exprs.nodes[self.occs[t].expr] {
                    for (i, a) in args.iter().enumerate() {
                        let arg = self.occs[t].parts[i];
                        if let Some(r) = self.member_occ(*f, a.label) {
                            let need = self.length[arg];
                            changed |= raise(&mut self.length[r], need);
                        }
                    }
                }
            }
            rounds += 1;
        }
    }

    fn occ_of(&self, a: AnnRef) -> usize {
        match a {
            AnnRef::Node(i) => self.occs.len() - 1 - i,
            AnnRef::Default => panic!("an occurrence has a tree"),
        }
    }

    /// Totals: the frames of the scope times the length, and `Program.TotalOk`, raised with the
    /// frames of the evidence so far until they hold.
    fn total_all(&mut self) {
        let program = self.program;
        let n = program.definitions.len();
        let mut rounds = 0;
        let mut changed = true;
        while changed && rounds < 200 {
            changed = false;
            let a = self.annotations();
            let facts = Facts::new(program, &a);
            let mut occs = Vec::new();
            let mut request_rows = Vec::new();
            for d in 0..n {
                occs.push(definition_occurrences(program, &a, d, 0));
                request_rows.push(facts.request_rows(program, d));
            }
            let frames = frames_of_all(program, &occs, &request_rows, self.rows);
            let apps = applications(program, &a);
            let lengths = Lengths {
                program,
                annotations: &a,
                apps: &apps,
                rows: self.rows,
            };
            for (d, f) in frames.iter().enumerate() {
                for root in roots_of(program, &a, d) {
                    for o in occurrences(program, &a, *f, root.expr, root.ann) {
                        let t = self.occ_of(o.ann);
                        let need = capped(sat_mul(o.frames, self.length[t] as u128));
                        changed |= raise(&mut self.total[t], need);
                    }
                }
            }
            for k in 0..self.members.len() {
                let (d, l, t) = self.members[k];
                if let Node::Given(gl, fb) = &program.exprs.nodes[self.occs[t].expr] {
                    let ty = member_ty(program, d, l);
                    if *gl == l && ty.is_some_and(is_seq) {
                        let mut need = lengths.arg_total(d, l);
                        if fb.is_some() {
                            need += self.total[self.occs[t].parts[0]] as u128;
                        }
                        if ty.is_some_and(suppliable) {
                            need += self.rows as u128;
                        }
                        changed |= raise(&mut self.total[t], capped(need));
                    }
                }
            }
            rounds += 1;
        }
    }

    fn annotations(&self) -> Annotations {
        let n = self.occs.len();
        let node_of = |t: usize| n - 1 - t;
        let mut nodes = Vec::new();
        for f in 0..n {
            let t = n - 1 - f;
            nodes.push(AnnNode {
                rank: self.rank[t].0,
                layer: self.rank[t].1,
                length: self.length[t],
                total: self.total[t],
                parts: self.occs[t].parts.iter().map(|&p| node_of(p)).collect(),
            });
        }
        Annotations {
            nodes,
            members: self
                .members
                .iter()
                .map(|&(definition, label, t)| MemberAnn {
                    definition,
                    label,
                    root: node_of(t),
                })
                .collect(),
            sizes: self
                .sizes
                .iter()
                .map(|&(definition, measure, unit, t)| SizeAnn {
                    definition,
                    measure,
                    unit,
                    root: node_of(t),
                })
                .collect(),
            unit_ranks: self
                .units
                .iter()
                .map(|&(definition, measure, unit, rank)| UnitRank {
                    definition,
                    measure,
                    unit,
                    rank,
                })
                .collect(),
        }
    }
}

/// The evidence of a program at `rows` rows, with the least ranks `floors` of members.
fn evidence(program: &Program, rows: usize, floors: &[(usize, usize, usize)]) -> Annotations {
    let mut m = Making::new(program, rows);
    m.rank_all(floors);
    m.length_all();
    m.total_all();
    m.annotations()
}

fn limits(rows: usize) -> Limits {
    Limits {
        steps: LONGEST,
        rows,
    }
}

/// A report as text: its spot and its reason.
fn report_text(r: &Report) -> String {
    let spot = match r.spot {
        Spot::Program => "program".to_string(),
        Spot::Measure(m) => format!("measure {}", m),
        Spot::Definition(d) => format!("definition {}", d),
        Spot::Member(d, l) => format!("member {} of {}", l, d),
        Spot::Size(d, m, u) => format!("size {} {} of {}", m, u, d),
    };
    let reason = match &r.reason {
        Reason::Cycle => "Cycle",
        Reason::DuplicateName => "DuplicateName",
        Reason::AnnotationShape(..) => "AnnotationShape",
        Reason::UnresolvedName(..) => "UnresolvedName",
        Reason::UnknownDefinition(..) => "UnknownDefinition",
        Reason::DuplicateArgument(..) => "DuplicateArgument",
        Reason::ArgumentNotGiven(..) => "ArgumentNotGiven",
        Reason::ApplicationOpen(..) => "ApplicationOpen",
        Reason::Rank(..) => "Rank",
        Reason::UnitRank => "UnitRank",
        Reason::RootOutOfRange => "RootOutOfRange",
        Reason::DuplicateMemberLabel => "DuplicateMemberLabel",
        Reason::DuplicateTableMeasure => "DuplicateTableMeasure",
        Reason::TableMeasureOutOfRange(..) => "TableMeasureOutOfRange",
        Reason::DuplicateUnitName(..) => "DuplicateUnitName",
        Reason::DuplicateKeyLabel => "DuplicateKeyLabel",
        Reason::KeyMemberMissing => "KeyMemberMissing",
        Reason::KeyNotPart => "KeyNotPart",
        Reason::KeyPartRange => "KeyPartRange",
        Reason::FactorOutOfRange => "FactorOutOfRange",
        Reason::FactorExponentZero => "FactorExponentZero",
        Reason::MeasureCycle => "MeasureCycle",
        Reason::DimensionEmpty => "DimensionEmpty",
        Reason::DimensionTooLarge => "DimensionTooLarge",
        Reason::OwnNotLinked => "OwnNotLinked",
        Reason::DeclaredTypeNotWellFormed => "DeclaredTypeNotWellFormed",
        Reason::RowMemberType => "RowMemberType",
        Reason::RowFallbackNotEmpty => "RowFallbackNotEmpty",
        Reason::NoType(..) => "NoType",
        Reason::DeclaredTypeMismatch => "DeclaredTypeMismatch",
        Reason::GivenNotWhole => "GivenNotWhole",
        Reason::GivenLabelMismatch => "GivenLabelMismatch",
        Reason::InstanceNotBound => "InstanceNotBound",
        Reason::RequestMakesInstance => "RequestMakesInstance",
        Reason::AboutMissing => "AboutMissing",
        Reason::GivenAboutOther => "GivenAboutOther",
        Reason::SizeNoType(..) => "SizeNoType",
        Reason::SizeTypeMismatch => "SizeTypeMismatch",
        Reason::SizeNotPositive => "SizeNotPositive",
        Reason::SizeReadsGiven => "SizeReadsGiven",
        Reason::SizeNotFactorForm => "SizeNotFactorForm",
        Reason::Length(..) => "Length",
        Reason::Total => "Total",
        Reason::TooManyDefinitions => "TooManyDefinitions",
        Reason::TooManyMeasures => "TooManyMeasures",
        Reason::TooManyOccurrences => "TooManyOccurrences",
        Reason::TooManyBodyOccurrences => "TooManyBodyOccurrences",
        Reason::TooManyMembers(..) => "TooManyMembers",
        Reason::TooManyRows(..) => "TooManyRows",
        Reason::TooManyOperands(..) => "TooManyOperands",
        Reason::LengthTooLong(..) => "LengthTooLong",
        Reason::BoundAboveSteps => "BoundAboveSteps",
        Reason::BoundAboveLongest => "BoundAboveLongest",
        Reason::RoomAboveLimit => "RoomAboveLimit",
        Reason::UnitSpanTooLarge(..) => "UnitSpanTooLarge",
    };
    format!("{}: {}", spot, reason)
}

/// A program planned with its evidence at `rows` rows.
fn planned(program: Program, rows: usize, floors: &[(usize, usize, usize)]) -> Prepared {
    let a = evidence(&program, rows, floors);
    if let Err(reports) = plan(&program, &a, &limits(rows)) {
        let texts: Vec<String> = reports.iter().map(report_text).collect();
        panic!("the program is planned, not: {}", texts.join("; "));
    }
    Prepared::new(program, a)
}

// ---------------------------------------------------------------------------------------------
// Programs

fn num_ty() -> Ty {
    Ty::Elem(Elem::Number)
}

fn bool_ty() -> Ty {
    Ty::Elem(Elem::Boolean)
}

/// A definition's own rows.
fn rows_ty(d: usize) -> Ty {
    Ty::List(Elem::Row(d))
}

/// A list of instances of one other definition, which a request may make.
fn insts_ty(d: usize) -> Ty {
    Ty::List(Elem::Inst(vec![d]))
}

fn dim() -> Meas {
    Meas::Dimension(vec![(0, 1)])
}

fn amount_ty() -> Ty {
    Ty::Elem(Elem::Measure(dim()))
}

fn member(label: usize, ty: Ty, expr: usize) -> Member {
    Member {
        label,
        ty,
        about: label,
        expr,
    }
}

fn def(members: Vec<Member>) -> Definition {
    Definition {
        members,
        key: Vec::new(),
        tables: Vec::new(),
    }
}

/// A definition with one table of the measure `measure` whose units `units` have the size `size`.
fn unit_def(members: Vec<Member>, measure: usize, units: &[usize], size: usize) -> Definition {
    Definition {
        members,
        key: Vec::new(),
        tables: vec![Table {
            measure,
            rows: units.iter().map(|&name| UnitRow { name, size }).collect(),
        }],
    }
}

fn program(exprs: Exprs, definitions: Vec<Definition>, measures: Vec<MeasureDecl>) -> Program {
    Program {
        exprs,
        definitions,
        measures,
        root: 0,
    }
}

fn num(e: &mut Exprs, n: i64) -> usize {
    e.intern(Node::Number(rationals::from_i64(n)))
}

/// The amount `n` of the unit `(measure, unit)` of the instance `instance` (an expression).
fn amount(e: &mut Exprs, n: i64, instance: usize, measure: usize, unit: usize) -> usize {
    let n = num(e, n);
    let u = e.intern(Node::Unit(vec![Factor {
        instance,
        measure,
        unit,
        exponent: 1,
    }]));
    e.intern(Node::Prim(Op::Mul, vec![n, u]))
}

/// Recursive rows. The root: `items` (0), instances of 1 with no fallback, and `total` (1), the sum of
/// the `total`s of the rows. The row: `rows` (0), rows of 1, `v` (1) a number (with the fallback
/// 3 when `fallback`), and `total` (2), `v` plus the sum of the `total`s of its rows.
fn rows_program(fallback: bool) -> Program {
    let mut e = Exprs::new();
    let three = num(&mut e, 3);
    let list = e.intern(Node::Given(0, None));
    let v = e.intern(Node::Given(1, if fallback { Some(three) } else { None }));
    let name0 = e.intern(Node::Name(0));
    let name1 = e.intern(Node::Name(1));
    let b0 = e.intern(Node::Binder(0));
    let pt = e.intern(Node::Project(b0, 2, vec![1], num_ty()));
    let sum0 = e.intern(Node::Sum(name0, pt, Elem::Number));
    let row_total = e.intern(Node::Prim(Op::Add, vec![name1, sum0]));
    program(
        e,
        vec![
            def(vec![
                member(0, insts_ty(1), list),
                member(1, num_ty(), sum0),
            ]),
            def(vec![
                member(0, rows_ty(1), list),
                member(1, num_ty(), v),
                member(2, num_ty(), row_total),
            ]),
        ],
        Vec::new(),
    )
}

/// Amounts. The root: `g` (0), a `given` amount of the dimension of the measure 0, and `parts` (1),
/// instances of 1 (with an empty fallback when `fallback`); with `compare`, also `x` (2), the amount 2
/// of the first unit of `units` of the first part, and `more` (3), whether `g` is more than `x`.
/// A unit of the row of `amount_program`: its measure, its name, and the factors `(measure, unit,
/// exponent)` of its size (none for a size that is a number).
type UnitDecl = (usize, usize, Vec<(usize, usize, i64)>);

/// The row has the units `(measure, unit, factors)` of `units`: of the size 10 when `factors` is
/// empty, else (a unit of a derived measure) 10 times the unit of the factors `(measure, unit,
/// exponent)` of the row itself.
fn amount_program(
    measures: Vec<MeasureDecl>,
    units: &[UnitDecl],
    fallback: bool,
    compare: bool,
) -> Program {
    let mut e = Exprs::new();
    let ten = num(&mut e, 10);
    let me = e.intern(Node::SelfInstance);
    let g = e.intern(Node::Given(0, None));
    let empty = e.intern(Node::List(Vec::new(), Elem::Inst(vec![1])));
    let parts = e.intern(Node::Given(1, if fallback { Some(empty) } else { None }));
    let mut root = vec![member(0, amount_ty(), g), member(1, insts_ty(1), parts)];
    if compare {
        let name1 = e.intern(Node::Name(1));
        let first = e.intern(Node::First(name1));
        let x = amount(&mut e, 2, first, units[0].0, units[0].1);
        let name0 = e.intern(Node::Name(0));
        let name2 = e.intern(Node::Name(2));
        let more = e.intern(Node::Prim(Op::Gt, vec![name0, name2]));
        root.push(member(2, amount_ty(), x));
        root.push(member(3, bool_ty(), more));
    }
    let mut tables: Vec<Table> = Vec::new();
    for (measure, name, factors) in units {
        let (measure, name) = (*measure, *name);
        let size = if factors.is_empty() {
            ten
        } else {
            let fs: Vec<Factor> = factors
                .iter()
                .map(|&(measure, unit, exponent)| Factor {
                    instance: me,
                    measure,
                    unit,
                    exponent,
                })
                .collect();
            let u = e.intern(Node::Unit(fs));
            e.intern(Node::Prim(Op::Mul, vec![ten, u]))
        };
        let row = UnitRow { name, size };
        match tables.iter_mut().find(|t| t.measure == measure) {
            Some(t) => t.rows.push(row),
            None => tables.push(Table {
                measure,
                rows: vec![row],
            }),
        }
    }
    let row = Definition {
        members: Vec::new(),
        key: Vec::new(),
        tables,
    };
    program(e, vec![def(root), row], measures)
}

/// A table with keys. The root: `rows` (0), instances of 1, `idx` (1) the index of them, `q` (2) a
/// number, and `hit` (3) the member `x` of the row whose key is `q`. The row: the key `k` (0), a
/// number, and `x` (1), a number with the fallback 0.
fn index_program() -> Program {
    let mut e = Exprs::new();
    let zero = num(&mut e, 0);
    let g0 = e.intern(Node::Given(0, None));
    let gx = e.intern(Node::Given(1, Some(zero)));
    let gq = e.intern(Node::Given(2, None));
    let name0 = e.intern(Node::Name(0));
    let name1 = e.intern(Node::Name(1));
    let name2 = e.intern(Node::Name(2));
    let idx = e.intern(Node::Index(name0));
    let look = e.intern(Node::Lookup(name1, vec![name2]));
    let hit = e.intern(Node::Project(look, 1, vec![1], num_ty()));
    let keyed = Ty::Keyed(vec![1], vec![KeyPart::Plain(Part::Number)]);
    let row = Definition {
        members: vec![member(0, num_ty(), g0), member(1, num_ty(), gx)],
        key: vec![0],
        tables: Vec::new(),
    };
    program(
        e,
        vec![
            def(vec![
                member(0, insts_ty(1), g0),
                member(1, keyed, idx),
                member(2, num_ty(), gq),
                member(3, num_ty(), hit),
            ]),
            row,
        ],
        Vec::new(),
    )
}

/// Many instances with unknown keys. The root: `items` (0), the list of `n` applications of 1,
/// `sorted` (1) by `k`, `big` (2) those whose `k` is more than 5, `top` (3) the `w` of the first
/// sorted, `count` (4) the sum of `w` over `big`. The applied definition: `k` (0), a number, and
/// `w` (1), a number with the fallback 1.
fn many_program(n: usize) -> Program {
    let mut e = Exprs::new();
    let one = num(&mut e, 1);
    let five = num(&mut e, 5);
    let mut apps = Vec::new();
    for i in 0..n {
        apps.push(e.intern(Node::Apply(1, i, Vec::new())));
    }
    let items = e.intern(Node::List(apps, Elem::Inst(vec![1])));
    let gk = e.intern(Node::Given(0, None));
    let gw = e.intern(Node::Given(1, Some(one)));
    let name0 = e.intern(Node::Name(0));
    let name1 = e.intern(Node::Name(1));
    let name2 = e.intern(Node::Name(2));
    let b0 = e.intern(Node::Binder(0));
    let bk = e.intern(Node::Project(b0, 0, vec![1], num_ty()));
    let bw = e.intern(Node::Project(b0, 1, vec![1], num_ty()));
    let sorted = e.intern(Node::Sort(name0, bk, Direction::Asc));
    let more = e.intern(Node::Prim(Op::Gt, vec![bk, five]));
    let big = e.intern(Node::Filter(name0, more));
    let first = e.intern(Node::First(name1));
    let top = e.intern(Node::Project(first, 1, vec![1], num_ty()));
    let count = e.intern(Node::Sum(name2, bw, Elem::Number));
    let list = Ty::List(Elem::Inst(vec![1]));
    program(
        e,
        vec![
            def(vec![
                member(0, Ty::List(Elem::Inst(vec![1])), items),
                member(1, Ty::List(Elem::Inst(vec![1])), sorted),
                member(2, list, big),
                member(3, num_ty(), top),
                member(4, num_ty(), count),
            ]),
            def(vec![member(0, num_ty(), gk), member(1, num_ty(), gw)]),
        ],
        Vec::new(),
    )
}

/// One place read twice (the R4 counterexample). The root: `a` (0), a list of numbers, `both` (1)
/// `append a a`, `head` (2) its first, `r` (3) an application of 1, and `twice` (4) the index of
/// `list [r, r]`. The applied definition has the key `k` (0), a number.
fn twice_program() -> Program {
    let mut e = Exprs::new();
    let ga = e.intern(Node::Given(0, None));
    let gk = e.intern(Node::Given(0, None));
    let name0 = e.intern(Node::Name(0));
    let name1 = e.intern(Node::Name(1));
    let name3 = e.intern(Node::Name(3));
    let both = e.intern(Node::Append(name0, name0));
    let head = e.intern(Node::First(name1));
    let r = e.intern(Node::Apply(1, 0, Vec::new()));
    let pair = e.intern(Node::List(vec![name3, name3], Elem::Inst(vec![1])));
    let twice = e.intern(Node::Index(pair));
    let keyed = Ty::Keyed(vec![1], vec![KeyPart::Plain(Part::Number)]);
    let applied = Definition {
        members: vec![member(0, num_ty(), gk)],
        key: vec![0],
        tables: Vec::new(),
    };
    program(
        e,
        vec![
            def(vec![
                member(0, Ty::List(Elem::Number), ga),
                member(1, Ty::List(Elem::Number), both),
                member(2, num_ty(), head),
                member(3, Ty::Elem(Elem::Inst(vec![1])), r),
                member(4, keyed, twice),
            ]),
            applied,
        ],
        Vec::new(),
    )
}

/// The member `g` of a definition with a unit `u` (0 of the measure 0) of the size 10: `given g`
/// with the fallback the amount 1 of `u` of the instance itself.
fn unit_row(e: &mut Exprs, members: Vec<Member>) -> Definition {
    let ten = num(e, 10);
    let own = e.intern(Node::SelfInstance);
    let fg = amount(e, 1, own, 0, 0);
    let g = e.intern(Node::Given(0, Some(fg)));
    let mut ms = members;
    ms.insert(0, member(0, amount_ty(), g));
    unit_def(ms, 0, &[0], ten)
}

/// `RenameRegionCex` (with `a_fallback`) and `OpenReadFixedCex` (without): the root has `a` (0),
/// instances of 1, and `b` (1), instances of 1 with no fallback; the instance is `unit_row`. The
/// Lean programs declare the lists `list (row 1)`, which a plan accepts only for the rows of a
/// definition itself, so the lists here are of instances, which a request makes alike.
fn region_program(a_fallback: bool) -> Program {
    let mut e = Exprs::new();
    let empty = e.intern(Node::List(Vec::new(), Elem::Inst(vec![1])));
    let ga = e.intern(Node::Given(0, if a_fallback { Some(empty) } else { None }));
    let gb = e.intern(Node::Given(1, None));
    let row = unit_row(&mut e, Vec::new());
    program(
        e,
        vec![
            def(vec![member(0, insts_ty(1), ga), member(1, insts_ty(1), gb)]),
            row,
        ],
        vec![MeasureDecl::Own],
    )
}

/// `RenameRegionCex2`: the root has `a` (0), instances of 1 with an empty fallback, and `c` (1),
/// instances of 1; the definition 1 has `b` (0), instances of 2; the definition 2 is `unit_row`
/// (lists of instances, as in `region_program`).
fn region2_program() -> Program {
    let mut e = Exprs::new();
    let empty = e.intern(Node::List(Vec::new(), Elem::Inst(vec![1])));
    let ga = e.intern(Node::Given(0, Some(empty)));
    let gc = e.intern(Node::Given(1, None));
    let gb = e.intern(Node::Given(0, None));
    let row2 = unit_row(&mut e, Vec::new());
    program(
        e,
        vec![
            def(vec![member(0, insts_ty(1), ga), member(1, insts_ty(1), gc)]),
            def(vec![member(0, insts_ty(2), gb)]),
            row2,
        ],
        vec![MeasureDecl::Own],
    )
}

/// `SuppliedFamilyCex`: the root has a unit (0 of the measure 0) whose size is `s` (1), a number,
/// beside a unit (1) of the constant size 10 that links the measure, `gl` (0), a list of amounts,
/// and `sum` (2), the sum of `gl`.
fn family_program() -> Program {
    let mut e = Exprs::new();
    let ten = num(&mut e, 10);
    let gl = e.intern(Node::Given(0, None));
    let gs = e.intern(Node::Given(1, None));
    let size = e.intern(Node::Name(1));
    let name0 = e.intern(Node::Name(0));
    let b0 = e.intern(Node::Binder(0));
    let sum = e.intern(Node::Sum(name0, b0, Elem::Measure(dim())));
    program(
        e,
        vec![Definition {
            members: vec![
                member(0, Ty::List(Elem::Measure(dim())), gl),
                member(1, num_ty(), gs),
                member(2, amount_ty(), sum),
            ],
            key: Vec::new(),
            tables: vec![Table {
                measure: 0,
                rows: vec![UnitRow { name: 0, size }, UnitRow { name: 1, size: ten }],
            }],
        }],
        vec![MeasureDecl::Own],
    )
}

/// `SelfLoopCexRecheck`: one definition, `rows` (0) rows of itself, `b` (1) a boolean, `kids` (2)
/// `choose rows [(any (list [self]) true, rows)]`, `all` (3) `choose (list [1]) [(b, append (list
/// [1]) (first kids).all)]`, and `filt` (4) `filter all true`.
fn self_loop_program() -> Program {
    let mut e = Exprs::new();
    let one = num(&mut e, 1);
    let yes = e.intern(Node::Boolean(true));
    let rows = e.intern(Node::Given(0, None));
    let gb = e.intern(Node::Given(1, None));
    let name0 = e.intern(Node::Name(0));
    let name1 = e.intern(Node::Name(1));
    let name2 = e.intern(Node::Name(2));
    let name3 = e.intern(Node::Name(3));
    let own = e.intern(Node::SelfInstance);
    let selves = e.intern(Node::List(vec![own], Elem::Inst(vec![0])));
    let any = e.intern(Node::Any(selves, yes));
    let kids = e.intern(Node::Choose(
        name0,
        vec![Branch {
            condition: any,
            value: name0,
        }],
        rows_ty(0),
    ));
    let ones = e.intern(Node::List(vec![one], Elem::Number));
    let first = e.intern(Node::First(name2));
    let numbers = Ty::List(Elem::Number);
    let deeper = e.intern(Node::Project(first, 3, vec![0], Ty::List(Elem::Number)));
    let longer = e.intern(Node::Append(ones, deeper));
    let all = e.intern(Node::Choose(
        ones,
        vec![Branch {
            condition: name1,
            value: longer,
        }],
        Ty::List(Elem::Number),
    ));
    let filt = e.intern(Node::Filter(name3, yes));
    program(
        e,
        vec![def(vec![
            member(0, rows_ty(0), rows),
            member(1, bool_ty(), gb),
            member(2, rows_ty(0), kids),
            member(3, numbers, all),
            member(4, Ty::List(Elem::Number), filt),
        ])],
        Vec::new(),
    )
}

// ---------------------------------------------------------------------------------------------
// Requests

/// A value of a request, as the tests write it.
/// A factor of a supplied amount: the path of its instance, its measure, unit and exponent.
type FactorAt = (Vec<Seg>, usize, usize, i64);

enum V {
    Num(i64),
    Rows(usize),
    Numbers(Vec<i64>),
    /// The number and the factors.
    Amount(i64, Vec<FactorAt>),
    /// A list of amounts.
    Amounts(Vec<(i64, Vec<FactorAt>)>),
}

/// A supplied amount.
fn amount_value(request: &mut Request, heap: &mut Heap, n: i64, fs: &[FactorAt]) -> usize {
    let factors = fs
        .iter()
        .map(|(p, measure, unit, exponent)| ReqFactor {
            path: path_of(heap, p),
            measure: *measure,
            unit: *unit,
            exponent: *exponent,
        })
        .collect();
    request.add(ReqVal::Amount(rationals::from_i64(n), factors))
}

fn req_value(request: &mut Request, heap: &mut Heap, v: &V) -> usize {
    match v {
        V::Num(n) => request.add(ReqVal::Num(rationals::from_i64(*n))),
        V::Rows(n) => request.add(ReqVal::Rows(*n)),
        V::Numbers(ns) => {
            let items = ns
                .iter()
                .map(|n| request.add(ReqVal::Num(rationals::from_i64(*n))))
                .collect();
            request.add(ReqVal::List(items))
        }
        V::Amount(n, fs) => amount_value(request, heap, *n, fs),
        V::Amounts(xs) => {
            let items = xs
                .iter()
                .map(|(n, fs)| amount_value(request, heap, *n, fs))
                .collect();
            request.add(ReqVal::List(items))
        }
    }
}

fn request(heap: &mut Heap, entries: &[(Vec<Seg>, V)]) -> Request {
    let mut r = Request::new();
    for (key, v) in entries {
        let k = path_of(heap, key);
        let x = req_value(&mut r, heap, v);
        r.supply(k, x);
    }
    r
}

fn l(x: usize) -> Seg {
    Seg::Label(x)
}

fn p(x: usize) -> Seg {
    Seg::Position(x)
}

fn a(x: usize) -> Seg {
    Seg::Application(x)
}

// ---------------------------------------------------------------------------------------------
// The brute force

/// The same key (`Seg` has no equality of its own).
fn same_key(x: &[Seg], y: &[Seg]) -> bool {
    x.len() == y.len()
        && x.iter().zip(y).all(|(s, t)| match (s, t) {
            (Seg::Label(a), Seg::Label(b)) => a == b,
            (Seg::Position(a), Seg::Position(b)) => a == b,
            (Seg::Application(a), Seg::Application(b)) => a == b,
            _ => false,
        })
}

/// A key of the world: one with the position `0`.
fn has_zero(k: &[Seg]) -> bool {
    k.iter().any(|s| matches!(s, Seg::Position(0)))
}

fn holds(keys: &[Vec<Seg>], k: &[Seg]) -> bool {
    keys.iter().any(|x| same_key(x, k))
}

/// A `given` that no argument binds at a concrete place of a closure: the key of the world it
/// consults, whether it has a fallback, and its member.
struct GivenKey {
    key: Vec<Seg>,
    fallback: bool,
    d: usize,
    l: usize,
}

fn given_keys(w: &mut World, heap: &mut Heap, ids: &[usize]) -> Vec<GivenKey> {
    let mut out = Vec::new();
    for &id in ids {
        let place = w.table.place(id);
        if let Node::Given(l, fb) = &w.ctx.program.exprs.nodes[place.expr] {
            let i = frame_instance(heap, place.frame);
            if instance_argument(heap, i, *l).is_none() {
                let mut key = path_segments(heap, instance_path(heap, i));
                key.push(Seg::Label(*l));
                out.push(GivenKey {
                    key,
                    fallback: fb.is_some(),
                    d: instance_definition(heap, i),
                    l: *l,
                });
            }
        }
    }
    out
}

/// The dimension of the amounts a value of a type may hold (`Shape.amount`, `.range`, `.list`).
fn amount_dim(ty: &Ty) -> Option<Vec<(usize, i64)>> {
    let e = match ty {
        Ty::Elem(e) | Ty::List(e) => e,
        Ty::Keyed(_, _) => return None,
    };
    match e {
        Elem::Measure(Meas::Dimension(d)) => Some(d.clone()),
        Elem::Range(RangeOf::Measure(Meas::Dimension(d))) => Some(d.clone()),
        _ => None,
    }
}

/// The dimension of a measure, in the own measures.
fn measure_dim(program: &Program, m: usize) -> Vec<(usize, i64)> {
    match &program.measures[m] {
        MeasureDecl::Own => vec![(m, 1)],
        MeasureDecl::Derived(v) => v.clone(),
    }
}

/// A dimension with its exponents summed per measure, the zero ones dropped, in order.
fn normal(d: &[(usize, i64)]) -> Vec<(usize, i64)> {
    let mut out: Vec<(usize, i64)> = Vec::new();
    for &(m, x) in d {
        match out.iter_mut().find(|y| y.0 == m) {
            Some(y) => y.1 += x,
            None => out.push((m, x)),
        }
    }
    out.retain(|y| y.1 != 0);
    out.sort();
    out
}

/// The paths of the sites over the alphabet up to a length, with their definitions.
fn sites(ctx: Ctx, heap: &mut Heap, alphabet: &[Seg], len: usize) -> Vec<(Vec<Seg>, usize)> {
    let mut out = Vec::new();
    for k in all_keys(alphabet, len) {
        if has_zero(&k) {
            continue;
        }
        let id = path_of(heap, &k);
        if let Some(d) = ctx.site(heap, id) {
            out.push((k, d));
        }
    }
    out
}

/// `Hnf.Nameable` by brute force: the units (definition, measure, unit) of the tables of the sites
/// of a rank below `rank`, when an integer combination of their measures, with coefficients of at
/// most 6, is the dimension `target`; none otherwise.
fn nameable(
    program: &Program,
    ann: &Annotations,
    site_defs: &[usize],
    rank: usize,
    target: &[(usize, i64)],
) -> Vec<(usize, usize, usize)> {
    let mut units = Vec::new();
    for &dd in site_defs {
        for t in &program.definitions[dd].tables {
            for r in &t.rows {
                let u = (dd, t.measure, r.name);
                if unit_rank(ann, dd, t.measure, r.name) < rank && !units.contains(&u) {
                    units.push(u);
                }
            }
        }
    }
    let mut measures: Vec<usize> = Vec::new();
    for u in &units {
        if !measures.contains(&u.1) {
            measures.push(u.1);
        }
    }
    let want = normal(target);
    let span = 13usize.pow(measures.len() as u32);
    let found = (0..span).any(|code| {
        let mut c = code;
        let mut sum = Vec::new();
        for &m in &measures {
            let x = (c % 13) as i64 - 6;
            c /= 13;
            for (q, e) in measure_dim(program, m) {
                sum.push((q, e * x));
            }
        }
        normal(&sum) == want
    });
    if found {
        units
    } else {
        Vec::new()
    }
}

/// The keys of the lists whose rows a path passes through (`ReqVal.RowKey.amount`): every prefix
/// that ends at a label followed by a position, of at most `rows` rows.
fn row_keys(path: &[Seg], rows: usize, out: &mut Vec<Vec<Seg>>) {
    for i in 0..path.len().saturating_sub(1) {
        if matches!(path[i], Seg::Label(_)) && matches!(path[i + 1], Seg::Position(_)) {
            let k = path[..=i].to_vec();
            if rows_of(&k) <= rows && !holds(out, &k) {
                out.push(k);
            }
        }
    }
}

/// `ReqVal.RowKey` of a supplied value.
fn value_row_keys(heap: &Heap, request: &Request, v: usize, rows: usize, out: &mut Vec<Vec<Seg>>) {
    let mut stack = vec![v];
    while let Some(x) = stack.pop() {
        match &request.values[x] {
            ReqVal::Amount(_, fs) => {
                for f in fs {
                    row_keys(&path_segments(heap, f.path), rows, out);
                }
            }
            ReqVal::Range(lo, hi) => {
                stack.push(*lo);
                stack.push(*hi);
            }
            ReqVal::List(items) => stack.extend(items.iter().copied()),
            _ => {}
        }
    }
}

/// The keys `Consults` adds to the keys of the `given`s reached: the rows that a value of the
/// shape of each may name.
fn consulted_rows(
    ctx: Ctx,
    heap: &mut Heap,
    reached: &[GivenKey],
    sites: &[(Vec<Seg>, usize)],
    rows: usize,
) -> Vec<Vec<Seg>> {
    let mut out = Vec::new();
    let site_defs: Vec<usize> = {
        let mut ds: Vec<usize> = sites.iter().map(|s| s.1).collect();
        ds.sort();
        ds.dedup();
        ds
    };
    for g in reached {
        let m = ctx.member(g.d, g.l).expect("a given is of a member");
        let target = match amount_dim(&m.ty) {
            Some(t) => t,
            None => continue,
        };
        // the values supplied at a key the key of the world matches; a request that widens the
        // request may supply a key the request does not, of a member with no fallback (`Extends`)
        let mut open = has_zero(&g.key) && !g.fallback;
        let own = path_of(heap, &g.key);
        match ctx.request.lookup(own) {
            Some(v) => value_row_keys(heap, ctx.request, v, rows, &mut out),
            None => open = !g.fallback,
        }
        for &(k, _) in &ctx.request.entries {
            let segs = path_segments(heap, k);
            if !same_key(&segs, &g.key) && key_matches(&g.key, &segs) {
                let v = ctx.request.lookup(k).expect("an entry is supplied");
                value_row_keys(heap, ctx.request, v, rows, &mut out);
            }
        }
        if open {
            let rank = ann_rank(ctx.annotations, member_ann(ctx.annotations, g.d, g.l));
            let units = nameable(ctx.program, ctx.annotations, &site_defs, rank, &target);
            for (path, dd) in sites {
                if units.iter().any(|u| u.0 == *dd) {
                    row_keys(path, rows, &mut out);
                }
            }
        }
    }
    out
}

fn has_present(heap: &Heap, o: &Outcome) -> bool {
    match o {
        Outcome::Violation(v) => heap
            .sources_of(*v)
            .iter()
            .any(|s| matches!(heap.cells[*s], Cell::Source(_, Req::Present))),
        Outcome::Val(_) => false,
    }
}

/// `Source.keyOf` of every `present` source of an outcome.
fn present_keys(heap: &Heap, o: &Outcome) -> Vec<Vec<Seg>> {
    let mut out = Vec::new();
    if let Outcome::Violation(v) = o {
        for &s in heap.sources_of(*v) {
            if let Cell::Source(subject, Req::Present) = heap.cells[s] {
                match heap.cells[subject] {
                    Cell::Subject(path, Some(member), _) => {
                        let mut k = path_segments(heap, path);
                        k.push(Seg::Label(member));
                        out.push(k);
                    }
                    _ => panic!("a present source names a key"),
                }
            }
        }
    }
    out
}

fn same_outcome(x: &Outcome, y: &Outcome) -> bool {
    match (x, y) {
        (Outcome::Val(a), Outcome::Val(b)) => a == b,
        (Outcome::Violation(a), Outcome::Violation(b)) => a == b,
        _ => false,
    }
}

/// What a case checks with: the keys to try and the paths of the sites.
struct Space {
    keys: Vec<Vec<Seg>>,
    sites: Vec<(Vec<Seg>, usize)>,
}

/// What a check counted, to show that it was not empty.
#[derive(Default)]
struct Counts {
    places: usize,
    needed: usize,
    known: usize,
    must: usize,
    open: usize,
}

/// The places of an answer to check: the root places, and all others or `most` spread over them.
fn places_of(ctx: Ctx, heap: &mut Heap, memo: &Memo, most: usize) -> Vec<Place> {
    let mut out = ctx.root_places(heap);
    let n = memo.entries.len();
    let step = n.div_ceil(most).max(1);
    for i in (0..n).step_by(step) {
        let q = memo.entries[i].place;
        if !out.iter().any(|x| x.frame == q.frame && x.expr == q.expr) {
            out.push(q);
        }
    }
    out
}

/// The keys over an alphabet up to `len` parts, and the sites up to `site_len` parts.
fn space(
    prepared: &Prepared,
    heap: &mut Heap,
    alphabet: &[Seg],
    len: usize,
    site_len: usize,
) -> Space {
    let nothing = Request::new();
    let ctx = Ctx::new(prepared, &nothing);
    Space {
        keys: all_keys(alphabet, len),
        sites: sites(ctx, heap, alphabet, site_len),
    }
}

/// The answer of `total` for a request the plan accepts (`Setup`).
fn answer(ctx: Ctx, heap: &mut Heap, rows: usize) -> Memo {
    assert!(intake(ctx, heap, rows), "the plan accepts the request");
    total(ctx, heap)
}

fn outcome_at(memo: &Memo, place: Place) -> &Outcome {
    let i = memo
        .index_of(place)
        .expect("a place of the answer has an entry");
    &memo.entries[i].outcome
}

/// The runs of the abstract step at every place of a world are at most the planner's factor of
/// its expression (`Room.Hq0`): `1 + Occ.rrOne` of its occurrences, the greatest of them, and
/// `RUNS_SIZE` at a place that checks the size of a unit. A run ends `Err(q)` only for a place `q`
/// with no set yet, which has its set before the next run; a rule of `compute` that ends `Err(x)`
/// makes the step run again; no place errs twice; so the runs are at most one more than the places
/// named by an `Err` at the place, which are places the record reads. The places checked, and
/// those whose runs reach the factor.
fn check_runs(w: &World, factors: &[(usize, u128)]) -> (usize, usize) {
    let mut checked = 0;
    let mut reached = 0;
    for id in 0..w.table.len() {
        let runs = w.runs_at[id] as u128;
        if runs == 0 {
            continue;
        }
        let p = w.table.place(id);
        let factor = match factors.iter().filter(|f| f.0 == p.expr).map(|f| f.1).max() {
            Some(f) => f,
            None => match w.ctx.program.exprs.nodes[p.expr] {
                Node::SizeOf(_, _) => RUNS_SIZE,
                _ => panic!(
                    "a place with runs is of an occurrence or checks a size: expr {}",
                    p.expr
                ),
            },
        };
        assert!(
            runs <= factor,
            "place (frame {}, expr {}): {} runs, factor {}",
            p.frame,
            p.expr,
            runs,
            factor
        );
        checked += 1;
        reached += (runs == factor) as usize;
    }
    (checked, reached)
}

/// `query` and `must` at the places of the answer of `total` for a request (at most `most` of
/// them) against the brute force, and Done and Unavoidable there.
fn check_request(
    prepared: &Prepared,
    heap: &mut Heap,
    request: &Request,
    rows: usize,
    space: &Space,
    most: usize,
) -> Counts {
    let ctx = Ctx::new(prepared, request);
    let memo = answer(ctx, heap, rows);
    let depth = bound_of(ctx.program, ctx.annotations, rows) as usize;
    let mut w = World::new(ctx, Kind::Widening, rows, depth);
    let nothing = Request::new();
    let accepting = Ctx::new(prepared, &nothing);
    let mut wa = World::new(accepting, Kind::Accepting, rows, depth);
    let mut counts = Counts::default();
    for place in places_of(ctx, heap, &memo, most) {
        let at = format!("place (frame {}, expr {})", place.frame, place.expr);
        let (needed, known) = query(ctx, heap, &memo, place, rows);
        let m = must_ks(must(ctx, heap, &memo, place, rows));
        let pending = brute_close(&mut w, heap, place, Closure::Pending);
        let reaches = brute_close(&mut w, heap, place, Closure::Reaches);
        let mut pg = given_keys(&mut w, heap, &pending);
        pg.retain(|g| !g.fallback);
        let rg = given_keys(&mut w, heap, &reaches);
        let consulted = consulted_rows(ctx, heap, &rg, &space.sites, rows);
        for k in &space.keys {
            let id = path_of(heap, k);
            let supplied = request.lookup(id).is_some();
            let b_needed = !supplied && pg.iter().any(|g| key_matches(&g.key, k));
            let b_reach = rg.iter().any(|g| key_matches(&g.key, k)) || holds(&consulted, k);
            let b_known = b_reach && (supplied || key_of_fallback(ctx, heap, id));
            assert_eq!(needed.spells(k), b_needed, "needed, {} {}", at, show(k));
            assert_eq!(known.spells(k), b_known, "known, {} {}", at, show(k));
            counts.needed += b_needed as usize;
            counts.known += b_known as usize;
        }
        let b = brute_must(&mut wa, heap, place);
        assert!(same_ks(&m, &b), "must {:?}, brute force {:?}, {}", m, b, at);
        let outcome = outcome_at(&memo, place);
        // Done: needed is empty exactly when the answer has no present source
        let mut none_needed = true;
        for g in &pg {
            let id = path_of(heap, &g.key);
            none_needed &= !has_zero(&g.key) && request.lookup(id).is_some();
        }
        assert_eq!(none_needed, !has_present(heap, outcome), "done, {}", at);
        // Unavoidable: a must key the request leaves unsupplied leaves no value
        let unsupplied = match &m {
            Ks::All => true,
            Ks::Keys(ks) => ks.iter().any(|k| request.lookup(*k).is_none()),
        };
        if unsupplied {
            assert!(
                matches!(outcome, Outcome::Violation(_)),
                "unavoidable, {}",
                at
            );
        }
        counts.must += match &m {
            Ks::All => 1,
            Ks::Keys(ks) => ks.len(),
        };
        counts.open += has_present(heap, outcome) as usize;
        counts.places += 1;
    }
    let factors = run_factors_of(ctx.program, ctx.annotations, rows);
    check_runs(&w, &factors);
    check_runs(&wa, &factors);
    counts
}

/// Covering: under an extension `wider` of `request`, every `present` source of the answer for a
/// place of both answers names a key of the earlier `needed`. The sources checked.
fn check_covering(
    prepared: &Prepared,
    heap: &mut Heap,
    request: &Request,
    wider: &Request,
    rows: usize,
) -> usize {
    let ctx = Ctx::new(prepared, request);
    let wide = Ctx::new(prepared, wider);
    let memo = answer(ctx, heap, rows);
    let memo_w = answer(wide, heap, rows);
    let mut checked = 0;
    for e in &memo_w.entries {
        if memo.index_of(e.place).is_none() {
            continue;
        }
        let keys = present_keys(heap, &e.outcome);
        if keys.is_empty() {
            continue;
        }
        let (needed, _) = query(ctx, heap, &memo, e.place, rows);
        for k in keys {
            assert!(needed.spells(&k), "covering: {} is needed", show(&k));
            checked += 1;
        }
    }
    checked
}

/// Irrelevance: a request `other` that differs from `request` only at the keys `changed` gives
/// every place whose `needed` and `known` hold none of them the same outcome. The places checked.
fn check_irrelevance(
    prepared: &Prepared,
    heap: &mut Heap,
    request: &Request,
    other: &Request,
    changed: &[Vec<Seg>],
    rows: usize,
) -> usize {
    let ctx = Ctx::new(prepared, request);
    let ctx_o = Ctx::new(prepared, other);
    let memo = answer(ctx, heap, rows);
    let memo_o = answer(ctx_o, heap, rows);
    let mut checked = 0;
    for e in &memo.entries {
        let i = match memo_o.index_of(e.place) {
            Some(i) => i,
            None => continue,
        };
        let (needed, known) = query(ctx, heap, &memo, e.place, rows);
        if changed
            .iter()
            .all(|k| !needed.spells(k) && !known.spells(k))
        {
            assert!(
                same_outcome(&e.outcome, &memo_o.entries[i].outcome),
                "irrelevance at place (frame {}, expr {})",
                e.place.frame,
                e.place.expr
            );
            checked += 1;
        }
    }
    checked
}

/// The place of the `given` of the label `l` in the instance at the path `path`, in an answer.
fn given_place(heap: &Heap, prepared: &Prepared, memo: &Memo, path: &[Seg], l: usize) -> Place {
    let found = memo.entries.iter().find(|e| {
        matches!(prepared.program.exprs.nodes[e.place.expr], Node::Given(x, _) if x == l)
            && same_key(
                &path_segments(
                    heap,
                    instance_path(heap, frame_instance(heap, e.place.frame)),
                ),
                path,
            )
    });
    found.expect("the answer has the place").place
}

// ---------------------------------------------------------------------------------------------
// The cases

#[test]
fn recursive_rows_with_and_without_fallbacks() {
    for fallback in [false, true] {
        // the requests below make up to three rows
        let rows = 3;
        let prepared = planned(rows_program(fallback), rows, &[]);
        let mut heap = Heap::new();
        let sp = space(
            &prepared,
            &mut heap,
            &[l(0), l(1), l(2), p(1), p(2), p(3)],
            5,
            0,
        );
        let empty = request(&mut heap, &[]);
        let partly = request(
            &mut heap,
            &[
                (vec![l(0)], V::Rows(2)),
                (vec![l(0), p(1), l(1)], V::Num(7)),
                (vec![l(0), p(1), l(0)], V::Rows(0)),
                (vec![l(0), p(2), l(0)], V::Rows(1)),
            ],
        );
        let more = request(
            &mut heap,
            &[
                (vec![l(0)], V::Rows(2)),
                (vec![l(0), p(1), l(1)], V::Num(7)),
                (vec![l(0), p(1), l(0)], V::Rows(0)),
                (vec![l(0), p(2), l(0)], V::Rows(1)),
                (vec![l(0), p(2), l(1)], V::Num(5)),
                (vec![l(0), p(2), l(0), p(1), l(1)], V::Num(1)),
                (vec![l(0), p(2), l(0), p(1), l(0)], V::Rows(0)),
            ],
        );
        let full = request(
            &mut heap,
            &[
                (vec![l(0)], V::Rows(2)),
                (vec![l(0), p(1), l(1)], V::Num(7)),
                (vec![l(0), p(1), l(0)], V::Rows(0)),
                (vec![l(0), p(2), l(0)], V::Rows(1)),
                (vec![l(0), p(2), l(1)], V::Num(6)),
                (vec![l(0), p(2), l(0), p(1), l(1)], V::Num(1)),
                (vec![l(0), p(2), l(0), p(1), l(0)], V::Rows(0)),
            ],
        );
        let mut total_counts = Counts::default();
        for r in [&empty, &partly, &more] {
            let c = check_request(&prepared, &mut heap, r, rows, &sp, 80);
            total_counts.places += c.places;
            total_counts.needed += c.needed;
            total_counts.known += c.known;
            total_counts.must += c.must;
            total_counts.open += c.open;
        }
        assert!(total_counts.needed > 0 && total_counts.known > 0 && total_counts.must > 0);
        assert!(check_covering(&prepared, &mut heap, &empty, &partly, rows) > 0);
        let changed = vec![vec![l(0), p(2), l(1)]];
        assert!(check_irrelevance(&prepared, &mut heap, &more, &full, &changed, rows) > 0);
        // a place the request supplies needs nothing
        let ctx = Ctx::new(&prepared, &partly);
        let memo = answer(ctx, &mut heap, rows);
        let v1 = given_place(&heap, &prepared, &memo, &[l(0), p(1)], 1);
        let (needed, known) = query(ctx, &mut heap, &memo, v1, rows);
        for k in &sp.keys {
            assert!(!needed.spells(k), "a supplied place needs {}", show(k));
        }
        assert!(known.spells(&[l(0), p(1), l(1)]));
        // the root total: by hand
        let roots = ctx.root_places(&mut heap);
        let (needed, known) = query(ctx, &mut heap, &memo, roots[1], rows);
        let initial_ctx = Ctx::new(&prepared, &empty);
        let initial = answer(initial_ctx, &mut heap, rows);
        assert!(initial.index_of(v1).is_none());
        let (initial_needed, initial_known) =
            query(initial_ctx, &mut heap, &initial, roots[1], rows);
        for position in [1, 2] {
            let key = [l(0), p(position), l(1)];
            assert_eq!(initial_needed.spells(&key), !fallback);
            assert_eq!(initial_known.spells(&key), fallback);
        }
        let unknown = [l(0), p(0), l(1)];
        assert!(!initial_needed.spells(&unknown));
        assert!(!initial_known.spells(&unknown));
        assert!(needed.spells(&[l(0), p(2), l(0), p(1), l(0)]));
        assert_eq!(needed.spells(&[l(0), p(2), l(1)]), !fallback);
        assert_eq!(known.spells(&[l(0), p(2), l(1)]), fallback);
        assert!(known.spells(&[l(0), p(1), l(1)]));
        assert!(!needed.spells(&[l(0)]));
    }
}

#[test]
fn amounts_consult_the_rows_of_the_units_they_may_name() {
    let rows = 1;
    let alphabet = [l(0), l(1), l(2), l(3), p(1), p(2)];
    // the dimension of `g` is that of a unit; then also that of a unit and of units of derived
    // measures of 4 and 3 times it; and last out of the span of the units of another measure and of
    // a derived measure of 2 times it
    let cases: Vec<(Vec<MeasureDecl>, Vec<UnitDecl>, bool, bool)> = vec![
        (
            vec![MeasureDecl::Own],
            vec![(0, 0, Vec::new())],
            false,
            true,
        ),
        (vec![MeasureDecl::Own], vec![(0, 0, Vec::new())], true, true),
        (
            vec![
                MeasureDecl::Own,
                MeasureDecl::Derived(vec![(0, 4)]),
                MeasureDecl::Derived(vec![(0, 3)]),
            ],
            vec![
                (1, 0, vec![(0, 0, 4)]),
                (2, 0, vec![(0, 0, 3)]),
                (0, 0, Vec::new()),
            ],
            false,
            false,
        ),
        (
            vec![
                MeasureDecl::Own,
                MeasureDecl::Own,
                MeasureDecl::Derived(vec![(1, 2)]),
            ],
            vec![(1, 0, Vec::new()), (2, 0, vec![(1, 0, 2)])],
            false,
            false,
        ),
    ];
    for (i, (measures, units, fallback, compare)) in cases.into_iter().enumerate() {
        let consults = i < 3;
        let prepared = planned(
            amount_program(measures, &units, fallback, compare),
            rows,
            &[(0, 0, 60)],
        );
        let mut heap = Heap::new();
        let sp = space(&prepared, &mut heap, &alphabet, 3, 3);
        let empty = request(&mut heap, &[]);
        let rows_only = request(&mut heap, &[(vec![l(1)], V::Rows(1))]);
        let named = request(
            &mut heap,
            &[
                (vec![l(1)], V::Rows(1)),
                (
                    vec![l(0)],
                    V::Amount(5, vec![(vec![l(1), p(1)], units[0].0, units[0].1, 1)]),
                ),
            ],
        );
        let mut requests = vec![&empty, &rows_only];
        if i == 0 {
            requests.push(&named);
        }
        for r in requests {
            let c = check_request(&prepared, &mut heap, r, rows, &sp, 60);
            assert!(c.places > 0);
        }
        // `g` consults the rows of its units exactly when its dimension is in their span
        let ctx = Ctx::new(&prepared, &empty);
        let memo = answer(ctx, &mut heap, rows);
        let roots = ctx.root_places(&mut heap);
        let (needed, known) = query(ctx, &mut heap, &memo, roots[0], rows);
        assert!(needed.spells(&[l(0)]));
        assert_eq!(known.spells(&[l(1)]), consults && fallback);
        if i == 0 {
            assert!(check_covering(&prepared, &mut heap, &empty, &rows_only, rows) > 0);
        }
    }
}

#[test]
fn an_index_and_a_lookup_with_known_and_unknown_keys() {
    let rows = 2;
    let prepared = planned(index_program(), rows, &[]);
    let mut heap = Heap::new();
    let sp = space(
        &prepared,
        &mut heap,
        &[l(0), l(1), l(2), l(3), p(1), p(2)],
        3,
        0,
    );
    let empty = request(&mut heap, &[]);
    let partly = request(
        &mut heap,
        &[
            (vec![l(0)], V::Rows(2)),
            (vec![l(0), p(1), l(0)], V::Num(1)),
            (vec![l(2)], V::Num(1)),
        ],
    );
    let full = request(
        &mut heap,
        &[
            (vec![l(0)], V::Rows(2)),
            (vec![l(0), p(1), l(0)], V::Num(1)),
            (vec![l(2)], V::Num(1)),
            (vec![l(0), p(2), l(0)], V::Num(2)),
        ],
    );
    let other = request(
        &mut heap,
        &[
            (vec![l(0)], V::Rows(2)),
            (vec![l(0), p(1), l(0)], V::Num(1)),
            (vec![l(2)], V::Num(1)),
            (vec![l(0), p(2), l(0)], V::Num(3)),
        ],
    );
    for r in [&empty, &partly, &full] {
        let c = check_request(&prepared, &mut heap, r, rows, &sp, 80);
        assert!(c.places > 0);
    }
    assert!(check_covering(&prepared, &mut heap, &empty, &partly, rows) > 0);
    let changed = vec![vec![l(0), p(2), l(0)]];
    check_irrelevance(&prepared, &mut heap, &full, &other, &changed, rows);
    // the lookup needs the unknown key of the second row
    let ctx = Ctx::new(&prepared, &partly);
    let memo = answer(ctx, &mut heap, rows);
    let roots = ctx.root_places(&mut heap);
    let (needed, known) = query(ctx, &mut heap, &memo, roots[3], rows);
    assert!(needed.spells(&[l(0), p(2), l(0)]));
    assert!(known.spells(&[l(2)]));
    assert!(known.spells(&[l(0), p(1), l(0)]));
}

#[test]
fn filter_and_sort_over_many_unknown_keys() {
    let n = 300;
    let rows = 1;
    let prepared = planned(many_program(n), rows, &[]);
    let mut heap = Heap::new();
    let sp = space(
        &prepared,
        &mut heap,
        &[a(0), a(1), a(150), a(299), l(0), l(1)],
        2,
        0,
    );
    let empty = request(&mut heap, &[]);
    let mut entries = Vec::new();
    for i in 0..n / 2 {
        entries.push((vec![a(i), l(0)], V::Num(((i * 7) % 13) as i64)));
    }
    let partly = request(&mut heap, &entries);
    let (mut needed, mut known) = (0, 0);
    for r in [&empty, &partly] {
        let c = check_request(&prepared, &mut heap, r, rows, &sp, 12);
        needed += c.needed;
        known += c.known;
    }
    assert!(needed > 0 && known > 0);
    let ctx = Ctx::new(&prepared, &partly);
    let memo = answer(ctx, &mut heap, rows);
    let roots = ctx.root_places(&mut heap);
    // the sort needs every unknown key, and knows the supplied ones and the fallbacks of `w`
    let (needed, known) = query(ctx, &mut heap, &memo, roots[3], rows);
    assert!(needed.spells(&[a(299), l(0)]));
    assert!(!needed.spells(&[a(0), l(0)]));
    assert!(known.spells(&[a(0), l(0)]));
    assert!(check_covering(&prepared, &mut heap, &empty, &partly, rows) > 0);
}

/// What `query` and `must` at the place `top` of `many_program(n)` cost, counted: the runs of the
/// abstract step and the sets of outcomes given to them, in the widening world of both closures of
/// `query` and in the accepting world of `must`.
fn many_cost(n: usize) -> [usize; 4] {
    let rows = 1;
    let prepared = planned(many_program(n), rows, &[]);
    let mut heap = Heap::new();
    let mut entries = Vec::new();
    for i in 0..n / 2 {
        entries.push((vec![a(i), l(0)], V::Num(((i * 7) % 13) as i64)));
    }
    let partly = request(&mut heap, &entries);
    let ctx = Ctx::new(&prepared, &partly);
    let memo = answer(ctx, &mut heap, rows);
    let top = ctx.root_places(&mut heap)[3];
    assert!(memo.index_of(top).is_some());
    let depth = bound_of(ctx.program, ctx.annotations, rows) as usize;
    let mut w = World::new(ctx, Kind::Widening, rows, depth);
    close(&mut w, &mut heap, top, Closure::Pending);
    close(&mut w, &mut heap, top, Closure::Reaches);
    let nothing = Request::new();
    let accepting = Ctx::new(&prepared, &nothing);
    let mut wa = World::new(accepting, Kind::Accepting, rows, depth);
    crate::eval::query::machine::must(&mut wa, &mut heap, top);
    [w.runs, w.gives, wa.runs, wa.gives]
}

/// Deciding an operator over one concrete list is `O(n)`, and `many_program` has a
/// fixed number of operator places over its `n` applications, so the work of `query` and `must`
/// is linear in `n`: three times the applications cost at most four times the runs and the sets
/// given (a quadratic cost would be nine times).
#[test]
fn the_cost_of_the_query_is_linear_in_the_list() {
    let small = many_cost(100);
    let large = many_cost(300);
    let mut i = 0;
    while i < 4 {
        assert!(
            large[i] <= 4 * small[i],
            "count {} grows from {} at 100 applications to {} at 300",
            i,
            small[i],
            large[i]
        );
        i += 1;
    }
}

#[test]
fn one_place_read_twice() {
    let rows = 2;
    let prepared = planned(twice_program(), rows, &[]);
    let mut heap = Heap::new();
    let sp = space(
        &prepared,
        &mut heap,
        &[a(0), l(0), l(1), l(2), l(3), l(4)],
        2,
        0,
    );
    let empty = request(&mut heap, &[]);
    let partly = request(&mut heap, &[(vec![l(0)], V::Numbers(vec![1, 2]))]);
    let full = request(
        &mut heap,
        &[
            (vec![l(0)], V::Numbers(vec![1, 2])),
            (vec![a(0), l(0)], V::Num(4)),
        ],
    );
    for r in [&empty, &partly, &full] {
        let c = check_request(&prepared, &mut heap, r, rows, &sp, 40);
        assert!(c.places > 0);
    }
    assert!(check_covering(&prepared, &mut heap, &empty, &partly, rows) > 0);
}

#[test]
fn the_counterexamples_of_the_world() {
    let alphabet = [l(0), l(1), p(1)];
    // RenameRegionCex, OpenReadFixedCex
    for a_fallback in [true, false] {
        // `both` makes two rows
        let rows = 2;
        let prepared = planned(region_program(a_fallback), rows, &[(1, 0, 60)]);
        let mut heap = Heap::new();
        let sp = space(&prepared, &mut heap, &alphabet, 3, 3);
        let empty = request(&mut heap, &[]);
        let both = request(
            &mut heap,
            &[(vec![l(0)], V::Rows(1)), (vec![l(1)], V::Rows(1))],
        );
        let b_only = request(&mut heap, &[(vec![l(1)], V::Rows(1))]);
        for r in [&empty, &both, &b_only] {
            let c = check_request(&prepared, &mut heap, r, rows, &sp, 60);
            assert!(c.places > 0);
        }
        // `a` without a fallback stays `present` when only `b` is supplied; with its fallback
        // nothing is `present` there
        let covered = check_covering(&prepared, &mut heap, &empty, &b_only, rows);
        assert_eq!(covered > 0, !a_fallback);
    }
    // RenameRegionCex2
    {
        let rows = 2;
        let prepared = planned(region2_program(), rows, &[(2, 0, 60)]);
        let mut heap = Heap::new();
        let sp = space(&prepared, &mut heap, &alphabet, 5, 5);
        let empty = request(&mut heap, &[]);
        let some = request(
            &mut heap,
            &[
                (vec![l(1)], V::Rows(1)),
                (vec![l(1), p(1), l(0)], V::Rows(1)),
            ],
        );
        for r in [&empty, &some] {
            let c = check_request(&prepared, &mut heap, r, rows, &sp, 60);
            assert!(c.places > 0);
        }
    }
    // SuppliedFamilyCex: the size of the unit 0 reads `s`, so while `s` is not supplied the
    // supplied list of amounts of that unit may have every size
    {
        let rows = 1;
        let prepared = planned(family_program(), rows, &[(0, 0, 60)]);
        let mut heap = Heap::new();
        let sp = space(&prepared, &mut heap, &[l(0), l(1), l(2)], 1, 1);
        let empty = request(&mut heap, &[]);
        let supplied = request(
            &mut heap,
            &[(
                vec![l(0)],
                V::Amounts(vec![(1, vec![(Vec::new(), 0, 0, 1)])]),
            )],
        );
        let sized = request(
            &mut heap,
            &[
                (
                    vec![l(0)],
                    V::Amounts(vec![(1, vec![(Vec::new(), 0, 0, 1)])]),
                ),
                (vec![l(1)], V::Num(4)),
            ],
        );
        for r in [&empty, &supplied, &sized] {
            let c = check_request(&prepared, &mut heap, r, rows, &sp, 60);
            assert!(c.places > 0);
        }
        assert!(check_covering(&prepared, &mut heap, &empty, &supplied, rows) > 0);
    }
    // SelfLoopCexRecheck: `all` would be longer than itself, so no plan accepts the program
    {
        let rows = 1;
        let p = self_loop_program();
        let ann = evidence(&p, rows, &[]);
        match plan(&p, &ann, &limits(rows)) {
            Ok(()) => panic!("the self loop is not planned"),
            Err(reports) => {
                let texts: Vec<String> = reports.iter().map(report_text).collect();
                // `all` and `filt` would be longer than themselves; `kids`, a list of rows that is
                // no `given`, is rejected as well
                assert!(
                    texts.len() == 3
                        && texts[0] == "member 2 of 0: RowMemberType"
                        && texts[1] == "member 3 of 0: Length"
                        && texts[2] == "member 4 of 0: Length",
                    "{}",
                    texts.join("; ")
                );
            }
        }
    }
}

/// One definition with two lists of its own rows, `c1` (0) and `c2` (1), with no fallback, and
/// `s` (2) `sum c1 (x => x.s) + sum c2 (x => x.s)`.
fn two_row_lists_program() -> Program {
    let mut e = Exprs::new();
    let g1 = e.intern(Node::Given(0, None));
    let g2 = e.intern(Node::Given(1, None));
    let name0 = e.intern(Node::Name(0));
    let name1 = e.intern(Node::Name(1));
    let b0 = e.intern(Node::Binder(0));
    let pt = e.intern(Node::Project(b0, 2, vec![0], num_ty()));
    let s1 = e.intern(Node::Sum(name0, pt, Elem::Number));
    let s2 = e.intern(Node::Sum(name1, pt, Elem::Number));
    let s = e.intern(Node::Prim(Op::Add, vec![s1, s2]));
    program(
        e,
        vec![def(vec![
            member(0, rows_ty(0), g1),
            member(1, rows_ty(0), g2),
            member(2, num_ty(), s),
        ])],
        Vec::new(),
    )
}

/// `xs` (0) a list of numbers with no fallback, and `m` (1)
/// `sum xs (x => sum A (a => sum A (b => a + b + x)))` with `A` a literal list of `k` numbers.
fn over_literals_program(k: usize) -> Program {
    let mut e = Exprs::new();
    let xs = e.intern(Node::Given(0, None));
    let name0 = e.intern(Node::Name(0));
    let mut items = Vec::new();
    for j in 0..k {
        items.push(num(&mut e, j as i64 + 1));
    }
    let lit = e.intern(Node::List(items, Elem::Number));
    let x = e.intern(Node::Binder(2));
    let a = e.intern(Node::Binder(1));
    let b = e.intern(Node::Binder(0));
    let ab = e.intern(Node::Prim(Op::Add, vec![a, b]));
    let sum = e.intern(Node::Prim(Op::Add, vec![ab, x]));
    let inner = e.intern(Node::Sum(lit, sum, Elem::Number));
    let mid = e.intern(Node::Sum(lit, inner, Elem::Number));
    let outer = e.intern(Node::Sum(name0, mid, Elem::Number));
    program(
        e,
        vec![def(vec![
            member(0, Ty::List(Elem::Number), xs),
            member(1, num_ty(), outer),
        ])],
        Vec::new(),
    )
}

/// The bound of the plan, the places that the widening world of `query` records for the first root
/// place whose expression is a `sum` (`sum_root`) or else a primitive operation, and the concrete
/// places that the place reaches (by brute force), for a request that supplies nothing.
fn reached(prepared: &Prepared, rows: usize, sum_root: bool) -> (u128, usize, usize) {
    let mut heap = Heap::new();
    let empty = request(&mut heap, &[]);
    let ctx = Ctx::new(prepared, &empty);
    answer(ctx, &mut heap, rows);
    let bound = bound_of(ctx.program, ctx.annotations, rows);
    let roots = ctx.root_places(&mut heap);
    let place = *roots
        .iter()
        .find(|q| match &prepared.program.exprs.nodes[q.expr] {
            Node::Sum(..) => sum_root,
            Node::Prim(..) => !sum_root,
            _ => false,
        })
        .expect("a root place of the expression");
    let mut w = World::new(ctx, Kind::Widening, rows, bound as usize);
    close(&mut w, &mut heap, place, Closure::Reaches);
    let mut wb = World::new(ctx, Kind::Widening, rows, bound as usize);
    let reaches = brute_close(&mut wb, &mut heap, place, Closure::Reaches);
    (bound, w.table.len(), reaches.len())
}

/// A list that a request may supply but that the rows limit 0 leaves empty: the body over it has
/// one frame for the frame of the scope (`Expr.children`), so the bound counts the bodies over the
/// literal lists inside it. The evidence has the totals `frames * length`: `A` has the total `k`
/// in the one frame of the body of `xs` and `(k + 1) * k` in the `k + 1` frames of the body of the
/// outer `A`; the bound is `1` for the `given` of `xs`, `2` for `m` (the `sum` over `xs`) and its
/// operand, `k + 2` for the `sum` over `A` in its body with `A` and its elements, `(k + 1) * (k + 2)`
/// for the inner `sum` with `A` and its elements, and `5 * (k + 1)^2` for `a + b + x`. The world of `query` records no more places than that, and the
/// concrete places reached are not more either.
#[test]
fn a_body_over_a_list_that_may_change_counts_a_frame_of_its_scope() {
    for k in [4usize, 16] {
        let prepared = planned(over_literals_program(k), 0, &[]);
        let (bound, world, concrete) = reached(&prepared, 0, true);
        let k = k as u128;
        assert_eq!(bound, 4 + 2 * (k + 1) + 6 * (k + 1) * (k + 1), "k = {}", k);
        assert!(world as u128 <= bound, "k = {}: {} places", k, world);
        assert!(concrete as u128 <= bound, "k = {}: {} places", k, concrete);
    }
}

/// Two lists of rows of the definition itself: the definition has `1 + 2 * rows` frames, the root
/// and twice the rows of a request (`Program.frames`). With the totals `frames * length` of the
/// evidence (`rows` long), the bound is `11 * frames + 4 * rows * frames`, and the world of `query`
/// records no more places than that.
#[test]
fn a_request_makes_twice_the_rows_of_a_definition() {
    for rows in 1..=6usize {
        let prepared = planned(two_row_lists_program(), rows, &[]);
        let (bound, world, _) = reached(&prepared, rows, false);
        let n = rows as u128;
        let frames = 1 + 2 * n;
        assert_eq!(bound, 11 * frames + 4 * n * frames, "rows = {}", rows);
        assert!(world as u128 <= bound, "rows = {}: {} places", rows, world);
    }
}

/// Junctions over `given`s. The root has `n` booleans `g_i` (`i`), `given` with no fallback; `all`
/// (`n`) is `and` over `g_0` to `g_(n-1)`; `some` (`n + 1`) is `or` over `g_0, g_1, g_0, g_2, g_1`
/// (each operand a name, so a place repeated).
fn junction_program(n: usize) -> Program {
    let mut e = Exprs::new();
    let mut members = Vec::new();
    let mut names = Vec::new();
    for i in 0..n {
        let g = e.intern(Node::Given(i, None));
        members.push(member(i, bool_ty(), g));
        names.push(e.intern(Node::Name(i)));
    }
    let all = e.intern(Node::And(names.clone()));
    let some = e.intern(Node::Or(vec![
        names[0], names[1], names[0], names[2], names[1],
    ]));
    members.push(member(n, bool_ty(), all));
    members.push(member(n + 1, bool_ty(), some));
    program(e, vec![def(members)], Vec::new())
}

/// A request that supplies booleans at the root.
fn bools(heap: &mut Heap, entries: &[(usize, bool)]) -> Request {
    let mut r = Request::new();
    for (label, b) in entries {
        let k = path_of(heap, &[l(*label)]);
        let x = r.add(ReqVal::Bool(*b));
        r.supply(k, x);
    }
    r
}

/// `needed` and `known` of `query` at a root place spell exactly the keys `[l(i)]` of `needed` and
/// `known` among the labels below `n`.
fn junction_keys(
    prepared: &Prepared,
    heap: &mut Heap,
    request: &Request,
    root: usize,
    n: usize,
    needed: &[usize],
    known: &[usize],
) {
    let ctx = Ctx::new(prepared, request);
    let memo = answer(ctx, heap, 0);
    let place = ctx.root_places(heap)[root];
    let (nd, kn) = query(ctx, heap, &memo, place, 0);
    for i in 0..n {
        let k = [l(i)];
        assert_eq!(
            nd.spells(&k),
            needed.contains(&i),
            "needed, root {} key {}",
            root,
            i
        );
        assert_eq!(
            kn.spells(&k),
            known.contains(&i),
            "known, root {} key {}",
            root,
            i
        );
    }
}

/// The first operand is read even though the second decides the outcome. Its key enters
/// `known` under a genuine extension, from outside both graphs of the empty query.
#[test]
fn empty_query_omits_a_read_that_an_extension_knows() {
    let mut e = Exprs::new();
    let x = e.intern(Node::Given(0, None));
    let name = e.intern(Node::Name(0));
    let no = e.intern(Node::Boolean(false));
    let both = e.intern(Node::And(vec![name, no]));
    let root = def(vec![member(0, bool_ty(), x), member(1, bool_ty(), both)]);
    let prepared = planned(program(e, vec![root], vec![]), 0, &[]);
    let mut heap = Heap::new();
    let empty = Request::new();
    let supplied = bools(&mut heap, &[(0, true)]);
    junction_keys(&prepared, &mut heap, &empty, 1, 1, &[], &[]);
    junction_keys(&prepared, &mut heap, &supplied, 1, 1, &[], &[0]);
    let ctx = Ctx::new(&prepared, &empty);
    let memo = answer(ctx, &mut heap, 0);
    let roots = ctx.root_places(&mut heap);
    let trace = crate::eval::explain(ctx, &mut heap, &memo, roots[1]);
    assert!(trace
        .iter()
        .any(|entry| crate::eval::outcome::same_place(entry.place, roots[0])));
}

/// With the fallback, every widening stops before x. Intake also accepts overriding the
/// fallback, which makes the very same root place need x and then know it.
#[test]
fn empty_query_loses_the_second_operand_after_a_fallback_override() {
    let mut e = Exprs::new();
    let no = e.intern(Node::Boolean(false));
    let gate = e.intern(Node::Given(0, Some(no)));
    let x = e.intern(Node::Given(1, None));
    let first = e.intern(Node::Name(0));
    let second = e.intern(Node::Name(1));
    let both = e.intern(Node::And(vec![first, second]));
    let root = def(vec![
        member(0, bool_ty(), gate),
        member(1, bool_ty(), x),
        member(2, bool_ty(), both),
    ]);
    let prepared = planned(program(e, vec![root], vec![]), 0, &[]);
    let mut heap = Heap::new();
    let empty = Request::new();
    let enabled = bools(&mut heap, &[(0, true)]);
    let full = bools(&mut heap, &[(0, true), (1, true)]);
    junction_keys(&prepared, &mut heap, &empty, 2, 2, &[], &[0]);
    junction_keys(&prepared, &mut heap, &enabled, 2, 2, &[1], &[0]);
    junction_keys(&prepared, &mut heap, &full, 2, 2, &[], &[0, 1]);
    let ctx = Ctx::new(&prepared, &empty);
    let target = ctx.root_places(&mut heap)[2];
    let depth = bound_of(ctx.program, ctx.annotations, 0) as usize;
    let mut w = World::new(ctx, Kind::Widening, 0, depth);
    let reached = brute_close(&mut w, &mut heap, target, Closure::Reaches);
    let keys = given_keys(&mut w, &mut heap, &reached);
    assert_eq!(keys.len(), 1);
    assert!(same_key(&keys[0].key, &[l(0)]));
    let ctx = Ctx::new(&prepared, &enabled);
    let memo = answer(ctx, &mut heap, 0);
    assert!(holds(
        &present_keys(&heap, outcome_at(&memo, target)),
        &[l(1)]
    ));
}

/// The fallback uses a local unit. A supplied amount can name the unit of a new row instead.
/// The row count then matters to the amount, and the row's member has its own new place.
#[test]
fn empty_query_cannot_see_a_unit_path_supplied_over_a_fallback() {
    let mut e = Exprs::new();
    let parts = e.intern(Node::Given(1, None));
    let root = unit_row(&mut e, vec![member(1, insts_ty(1), parts)]);
    let row = unit_row(&mut e, vec![]);
    let prepared = planned(
        program(e, vec![root, row], vec![MeasureDecl::Own]),
        1,
        &[(0, 0, 60), (1, 0, 60)],
    );
    let mut heap = Heap::new();
    let empty = Request::new();
    let factor = (vec![l(1), p(1)], 0, 0, 1);
    let named = request(
        &mut heap,
        &[(vec![l(0)], V::Amount(5, vec![factor.clone()]))],
    );
    let made = request(
        &mut heap,
        &[
            (vec![l(0)], V::Amount(5, vec![factor])),
            (vec![l(1)], V::Rows(1)),
        ],
    );
    let ctx = Ctx::new(&prepared, &empty);
    let initial = answer(ctx, &mut heap, 1);
    let target = ctx.root_places(&mut heap)[0];
    for (r, needs_parts, knows_parts) in [
        (&empty, false, false),
        (&named, true, false),
        (&made, false, true),
    ] {
        let ctx = Ctx::new(&prepared, r);
        let memo = answer(ctx, &mut heap, 1);
        let (needed, known) = query(ctx, &mut heap, &memo, target, 1);
        assert!(known.spells(&[l(0)]));
        assert_eq!(needed.spells(&[l(1)]), needs_parts);
        assert_eq!(known.spells(&[l(1)]), knows_parts);
        assert_eq!(has_present(&heap, outcome_at(&memo, target)), needs_parts);
        if knows_parts {
            let child = given_place(&heap, &prepared, &memo, &[l(1), p(1)], 0);
            assert!(initial.index_of(child).is_none());
        }
    }
}

/// `and` over 40 `given`s that may each be `present` (a junction is a left-to-right
/// scan, so this is quick; a search over the witnesses `present`, `true` and `false` of each would
/// have more than `2^40` leaves, as two of them go on). By
/// `GetJunction`, a run reads `g_k` exactly when every earlier one is other than `false`, and a run
/// that reads a `false` gives `false`: with nothing supplied, every `g_i` is needed; with `g_5`
/// supplied `false`, every run reads at most `g_0` to `g_5` and gives `false`, so nothing is
/// needed and `g_5` is known; with `g_5` supplied `true`, every other one is needed.
#[test]
fn a_long_junction_is_a_scan() {
    let n = 40;
    let prepared = planned(junction_program(n), 0, &[]);
    let mut heap = Heap::new();
    let empty = bools(&mut heap, &[]);
    let falsy = bools(&mut heap, &[(5, false)]);
    let truthy = bools(&mut heap, &[(5, true)]);
    let every: Vec<usize> = (0..n).collect();
    junction_keys(&prepared, &mut heap, &empty, n, n, &every, &[]);
    junction_keys(&prepared, &mut heap, &falsy, n, n, &[], &[5]);
    let others: Vec<usize> = (0..n).filter(|i| *i != 5).collect();
    junction_keys(&prepared, &mut heap, &truthy, n, n, &others, &[5]);
    let sp = space(
        &prepared,
        &mut heap,
        &[l(0), l(5), l(6), l(39), l(40)],
        1,
        0,
    );
    for r in [&empty, &falsy, &truthy] {
        let c = check_request(&prepared, &mut heap, r, 0, &sp, 50);
        assert!(c.places > 0);
    }
    assert!(check_covering(&prepared, &mut heap, &empty, &falsy, 0) > 0);
}

/// The runs of the step at `all` (`and` over 40 `given`s with nothing supplied) reach the planner's
/// factor `1 + Occ.rrOne = 1 + 40`: each run reads the next `g_i`, which has no set yet, and ends
/// `Err(g_i)`; the 41st run has every set. At each `name` operand the runs reach `1 + 1`: the first
/// ends `Err(g_i)`, the second has its set. No place runs more often than its factor.
#[test]
fn the_runs_of_a_step_reach_the_planned_factor() {
    let n = 40;
    let program = junction_program(n);
    let annotations = evidence(&program, 0, &[]);
    let factors = run_factors_of(&program, &annotations, 0);
    let prepared = planned(program, 0, &[]);
    let mut heap = Heap::new();
    let empty = bools(&mut heap, &[]);
    let ctx = Ctx::new(&prepared, &empty);
    let depth = bound_of(ctx.program, ctx.annotations, 0) as usize;
    let roots = ctx.root_places(&mut heap);
    let mut w = World::new(ctx, Kind::Widening, 0, depth);
    w.ensure(&mut heap, roots[n]);
    let all = w.id(roots[n]);
    assert_eq!(w.runs_at[all], n + 1);
    let (checked, reached) = check_runs(&w, &factors);
    // `all` and its 40 operands reach their factors; each of the 40 `given`s, with no value
    // supplied and no fallback, needs nothing and runs once, below its factor `1 + max 1 0`
    assert_eq!(reached, 1 + n);
    assert_eq!(checked, 1 + 2 * n);
}

/// `or` over `g_0, g_1, g_0, g_2, g_1` is the junction over `g_0, g_1, g_2`: a memo gives a place one
/// outcome, so a repeated operand decides as its first occurrence did. With `g_0` `true` nothing
/// else is read; with `g_0` `false` both others are needed; with `g_1` `true` every run gives `true`
/// (after `g_0`, whatever it is), so nothing is needed and `g_1` is known.
#[test]
fn a_junction_with_repeated_operands() {
    let n = 3;
    let prepared = planned(junction_program(n), 0, &[]);
    let mut heap = Heap::new();
    let empty = bools(&mut heap, &[]);
    let first_true = bools(&mut heap, &[(0, true)]);
    let first_false = bools(&mut heap, &[(0, false)]);
    let second_true = bools(&mut heap, &[(1, true)]);
    let some = n + 1;
    junction_keys(&prepared, &mut heap, &empty, some, n, &[0, 1, 2], &[]);
    junction_keys(&prepared, &mut heap, &first_true, some, n, &[], &[0]);
    junction_keys(&prepared, &mut heap, &first_false, some, n, &[1, 2], &[0]);
    junction_keys(&prepared, &mut heap, &second_true, some, n, &[], &[1]);
    let sp = space(&prepared, &mut heap, &[l(0), l(1), l(2), l(3)], 1, 0);
    for r in [&empty, &first_true, &first_false, &second_true] {
        let c = check_request(&prepared, &mut heap, r, 0, &sp, 50);
        assert!(c.places > 0);
    }
    assert!(check_covering(&prepared, &mut heap, &empty, &second_true, 0) > 0);
}

/// An amount over many units whose sizes may change. The root has `g` (0), a `given` amount of the
/// dimension `n` times the measure 0, and `s_i` (`i + 1`), a `given` number with no fallback, for
/// `i` below `n`; the root has the units `0` to `n - 1` of the measure 0, the unit `i` of the size
/// `s_i`, and the unit `n` of the size 10 (an own measure has a unit of a constant size).
fn many_units_program(n: usize) -> Program {
    let mut e = Exprs::new();
    let g = e.intern(Node::Given(0, None));
    let mut members = vec![member(
        0,
        Ty::Elem(Elem::Measure(Meas::Dimension(vec![(0, n as i64)]))),
        g,
    )];
    let mut rows = Vec::new();
    for i in 0..n {
        let s = e.intern(Node::Given(i + 1, None));
        members.push(member(i + 1, num_ty(), s));
        let size = e.intern(Node::Name(i + 1));
        rows.push(UnitRow { name: i, size });
    }
    let ten = num(&mut e, 10);
    rows.push(UnitRow { name: n, size: ten });
    let root = Definition {
        members,
        key: Vec::new(),
        tables: vec![Table { measure: 0, rows }],
    };
    program(e, vec![root], vec![MeasureDecl::Own])
}

/// A supplied amount whose 40 factors name 40 units of the root, each of a size that may change (a
/// `given` with no fallback). Its step reads the size of every unit (`ReadsSup.amount`), and a
/// size that may change has one witness, a violation with a `present` source, so the search at `g`
/// has one branch: this is quick. A run reads every size, so with `g` supplied every `s_i` that
/// is not supplied is needed and every one that is supplied is known; with nothing supplied `g` is
/// needed, and so is every `s_i`, as a request may yet supply `g` naming the unit `i`
/// (`AStep.openReads`, `UnitReads`).
#[test]
fn an_amount_of_many_units_whose_sizes_may_change() {
    let n = 40;
    let prepared = planned(many_units_program(n), 0, &[(0, 0, 10)]);
    let mut heap = Heap::new();
    let factors: Vec<FactorAt> = (0..n).map(|i| (Vec::new(), 0, i, 1)).collect();
    let empty = request(&mut heap, &[]);
    let supplied = request(&mut heap, &[(vec![l(0)], V::Amount(2, factors.clone()))]);
    let one_size = request(
        &mut heap,
        &[
            (vec![l(0)], V::Amount(2, factors.clone())),
            (vec![l(6)], V::Num(3)),
        ],
    );
    let sizes: Vec<usize> = (1..=n).collect();
    let every: Vec<usize> = (0..=n).collect();
    junction_keys(&prepared, &mut heap, &empty, 0, n + 1, &every, &[]);
    junction_keys(&prepared, &mut heap, &supplied, 0, n + 1, &sizes, &[0]);
    let others: Vec<usize> = (1..=n).filter(|i| *i != 6).collect();
    junction_keys(&prepared, &mut heap, &one_size, 0, n + 1, &others, &[0, 6]);
    let sp = space(
        &prepared,
        &mut heap,
        &[l(0), l(1), l(6), l(40), l(41)],
        1,
        0,
    );
    for r in [&empty, &supplied, &one_size] {
        let c = check_request(&prepared, &mut heap, r, 0, &sp, 50);
        assert!(c.places > 0);
    }
    assert!(check_covering(&prepared, &mut heap, &supplied, &one_size, 0) > 0);
}

/// The planner bounds `asked` of a place by `rd` (`Room.rd`, `reads` in
/// `plan/room.rs`). The step of a supplied amount reads the size of every unit it names
/// (`ReadsSup.amount`), so the abstract step at `g` needs all 40 sizes, each once; `rd` of a `given`
/// counts the size of every unit an amount of its type may name in every instance (`Room.supRd`):
/// the 41 units of the root, so 41.
#[test]
fn the_places_a_supplied_amount_needs_are_within_the_reads_of_its_given() {
    let n = 40;
    let program = many_units_program(n);
    // `rd` of the `given` at `g` (`plan/room.rs`, `reads`), as the planner counts it
    let rd = given_reads_of(&program, &evidence(&program, 0, &[(0, 0, 10)]), 0, 0, 0) as usize;
    let prepared = planned(program, 0, &[(0, 0, 10)]);
    let mut heap = Heap::new();
    let factors: Vec<FactorAt> = (0..n).map(|i| (Vec::new(), 0, i, 1)).collect();
    let supplied = request(&mut heap, &[(vec![l(0)], V::Amount(2, factors))]);
    let ctx = Ctx::new(&prepared, &supplied);
    let depth = bound_of(ctx.program, ctx.annotations, 0) as usize;
    let roots = ctx.root_places(&mut heap);
    let mut w = World::new(ctx, Kind::Widening, 0, depth);
    w.ensure(&mut heap, roots[0]);
    let g = w.id(roots[0]);
    assert!(
        !w.asked_twice,
        "a place was needed twice by the runs of one step"
    );
    assert!(
        w.asked_peak[g] <= rd,
        "the runs of the step at g needed {} places, rd is {}",
        w.asked_peak[g],
        rd
    );
}

/// The root (0) has `items` (0), instances of 1, and `r` (1),
/// `map(items, x => x.m)`. The item (1) has `kids` (0) and `kids2` (1), rows of 1, `c1` (2) and
/// `c2` (3), booleans, and `m` (4), `choose(c1: self, c2: first(kids).m, else first(kids2).m)`: the
/// record of `m` may hold `2^N - 1` instances.
fn recursive_member_program() -> Program {
    let mut e = Exprs::new();
    let kids = e.intern(Node::Given(0, None));
    let kids2 = e.intern(Node::Given(1, None));
    let c1 = e.intern(Node::Given(2, None));
    let c2 = e.intern(Node::Given(3, None));
    let me = e.intern(Node::SelfInstance);
    let name0 = e.intern(Node::Name(0));
    let name1 = e.intern(Node::Name(1));
    let name2 = e.intern(Node::Name(2));
    let name3 = e.intern(Node::Name(3));
    let f0 = e.intern(Node::First(name0));
    let f1 = e.intern(Node::First(name1));
    let m0 = e.intern(Node::Project(f0, 4, vec![1], inst_ty(1)));
    let m1 = e.intern(Node::Project(f1, 4, vec![1], inst_ty(1)));
    let m = e.intern(Node::Choose(
        m1,
        vec![
            Branch {
                condition: name2,
                value: me,
            },
            Branch {
                condition: name3,
                value: m0,
            },
        ],
        inst_ty(1),
    ));
    let b0 = e.intern(Node::Binder(0));
    let pm = e.intern(Node::Project(b0, 4, vec![1], inst_ty(1)));
    let r = e.intern(Node::Map(name0, pm));
    program(
        e,
        vec![
            def(vec![
                member(0, insts_ty(1), kids),
                member(1, Ty::List(Elem::Inst(vec![1])), r),
            ]),
            def(vec![
                member(0, rows_ty(1), kids),
                member(1, rows_ty(1), kids2),
                member(2, bool_ty(), c1),
                member(3, bool_ty(), c2),
                member(4, inst_ty(1), m),
            ]),
        ],
        Vec::new(),
    )
}

/// An instance of one definition.
fn inst_ty(d: usize) -> Ty {
    Ty::Elem(Elem::Inst(vec![d]))
}

/// The room of the recursive member program grows with the rows: it is planned up to three rows, and from
/// four on it is rejected for its room alone (the renamer's cells per entry of its memo included).
#[test]
fn the_room_rejects_records_that_grow_with_the_rows() {
    for rows in [1usize, 2, 3, 4, 5, 6, 10] {
        let program = recursive_member_program();
        let a = evidence(&program, rows, &[]);
        let found = plan(&program, &a, &limits(rows));
        if rows <= 3 {
            assert!(found.is_ok());
        } else {
            let reports = found.expect_err("the program is rejected");
            let texts: Vec<String> = reports.iter().map(report_text).collect();
            assert_eq!(texts, vec!["program: RoomAboveLimit".to_string()]);
        }
    }
}

/// A million rows of instances of 1 with a `price` (0) each, and their sum: the root has `items`
/// (0) and `total` (1).
fn million_program() -> Program {
    let mut e = Exprs::new();
    let items = e.intern(Node::Given(0, None));
    let name0 = e.intern(Node::Name(0));
    let b0 = e.intern(Node::Binder(0));
    let price = e.intern(Node::Project(b0, 0, vec![1], num_ty()));
    let total = e.intern(Node::Sum(name0, price, Elem::Number));
    program(
        e,
        vec![
            def(vec![
                member(0, insts_ty(1), items),
                member(1, num_ty(), total),
            ]),
            def(vec![member(0, num_ty(), items)]),
        ],
        Vec::new(),
    )
}

/// The sum over a million rows that a request supplies is planned: its room is within the cap.
#[test]
fn the_sum_over_a_million_rows_is_planned() {
    let rows = 1_000_000;
    let program = million_program();
    let a = evidence(&program, rows, &[]);
    let found = plan(&program, &a, &limits(rows));
    if let Err(reports) = found {
        let texts: Vec<String> = reports.iter().map(report_text).collect();
        panic!("the program is planned, not: {}", texts.join("; "));
    }
}

// ---------------------------------------------------------------------------------------------
// The leaves of a search against the planner's `Room.Λ`

/// The witnesses that `search` branches over at a place read in `Mode::Pass` (`push_witnesses`):
/// a `Top` set gives its `present` witness and its parts, `Single` its value, `Plain` its final
/// witness (when final) and its parts.
fn pass_witnesses(rep: &crate::eval::query::table::Rep) -> usize {
    use crate::eval::query::table::Rep;
    match rep {
        Rep::Top(p) => 1 + p.lists.len() + p.insts.len() + p.other.len(),
        Rep::Single(_) => 1,
        Rep::Plain(f, p) => usize::from(*f) + p.lists.len() + p.insts.len() + p.other.len(),
    }
}

/// The root has `as` (0), `choose(c: backward, else forward)`, where `forward` and `backward` are
/// lists of two applications of 1 with different arguments, `s` (1), `sum(as, a => first(top(
/// append(a.x, a.y), a.k)))`, `c` (2), a boolean with no fallback, and `t` (3), the same sum over
/// a third such list. The definition 1 has `x` (0) and `y` (1), lists of numbers, and `k` (2), a
/// number, all bound by the arguments. In `s` the operands of `append` and `top` are read at the
/// unknown element of `as`, which may be any of the four applications; in `t` at each element.
fn append_over_elements_program() -> Program {
    use crate::ir::program::Argument;
    let mut e = Exprs::new();
    let n1 = num(&mut e, 1);
    let n2 = num(&mut e, 2);
    let n3 = num(&mut e, 3);
    let n4 = num(&mut e, 4);
    let l1 = e.intern(Node::List(vec![n1], Elem::Number));
    let l2 = e.intern(Node::List(vec![n2], Elem::Number));
    let l3 = e.intern(Node::List(vec![n3], Elem::Number));
    let l4 = e.intern(Node::List(vec![n4], Elem::Number));
    let gx = e.intern(Node::Given(0, None));
    let gy = e.intern(Node::Given(1, None));
    let gk = e.intern(Node::Given(2, None));
    let mut apps = Vec::new();
    for (i, (x, y, k)) in [
        (l1, l3, n1),
        (l2, l4, n2),
        (l2, l4, n1),
        (l1, l3, n2),
        (l1, l3, n1),
        (l2, l4, n2),
    ]
    .into_iter()
    .enumerate()
    {
        apps.push(e.intern(Node::Apply(
            1,
            i,
            vec![
                Argument { label: 0, expr: x },
                Argument { label: 1, expr: y },
                Argument { label: 2, expr: k },
            ],
        )));
    }
    let forward = e.intern(Node::List(vec![apps[0], apps[1]], Elem::Inst(vec![1])));
    let backward = e.intern(Node::List(vec![apps[2], apps[3]], Elem::Inst(vec![1])));
    let gc = e.intern(Node::Given(2, None));
    let name0 = e.intern(Node::Name(0));
    let name2 = e.intern(Node::Name(2));
    let items = e.intern(Node::Choose(
        forward,
        vec![Branch {
            condition: name2,
            value: backward,
        }],
        insts_ty(1),
    ));
    let b0 = e.intern(Node::Binder(0));
    let px = e.intern(Node::Project(b0, 0, vec![1], Ty::List(Elem::Number)));
    let py = e.intern(Node::Project(b0, 1, vec![1], Ty::List(Elem::Number)));
    let pk = e.intern(Node::Project(b0, 2, vec![1], num_ty()));
    let both = e.intern(Node::Append(px, py));
    let best = e.intern(Node::Top(both, pk));
    let head = e.intern(Node::First(best));
    let s = e.intern(Node::Sum(name0, head, Elem::Number));
    let known = e.intern(Node::List(vec![apps[4], apps[5]], Elem::Inst(vec![1])));
    let t = e.intern(Node::Sum(known, head, Elem::Number));
    program(
        e,
        vec![
            def(vec![
                member(0, insts_ty(1), items),
                member(1, num_ty(), s),
                member(2, bool_ty(), gc),
                member(3, num_ty(), t),
            ]),
            def(vec![
                member(0, Ty::List(Elem::Number), gx),
                member(1, Ty::List(Elem::Number), gy),
                member(2, num_ty(), gk),
            ]),
        ],
        Vec::new(),
    )
}

/// `append` and `top` branch over the witnesses of both operands. Check the planner's
/// leaf bound at every reached place, including concrete and unknown elements.
#[test]
fn append_and_top_search_within_the_planned_leaves() {
    let rows = 1;
    let prepared = planned(append_over_elements_program(), rows, &[]);
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let mut heap = Heap::new();
    let roots = ctx.root_places(&mut heap);
    let depth = crate::plan::bound_of(ctx.program, ctx.annotations, rows) as usize;
    let mut w = World::new(ctx, Kind::Widening, rows, depth);
    for r in [roots[1], roots[3]] {
        close(&mut w, &mut heap, r, Closure::Pending);
        close(&mut w, &mut heap, r, Closure::Reaches);
    }
    let planner_leaves = 1;
    let places: Vec<Place> = w.table.places.clone();
    let mut met = [0usize; 2];
    let mut abstract_met = 0;
    for p in places {
        let (k, a, b) = match &ctx.program.exprs.nodes[p.expr] {
            Node::Append(a, b) => (0, *a, *b),
            Node::Top(a, b) => (1, *a, *b),
            _ => continue,
        };
        met[k] += 1;
        if crate::eval::cells::frame_positions(&heap, p.frame).contains(&0) {
            abstract_met += 1;
        }
        let ra = w.record(
            &mut heap,
            Place {
                frame: p.frame,
                expr: a,
            },
        );
        let rb = w.record(
            &mut heap,
            Place {
                frame: p.frame,
                expr: b,
            },
        );
        // a branch per witness of the first operand, then per witness of the second (an empty set
        // ends the branch: one leaf)
        let leaves = pass_witnesses(&ra.rep).max(1) * pass_witnesses(&rb.rep).max(1);
        assert!(
            leaves <= planner_leaves,
            "the search at ({}, {}) meets {} leaves, the planner counts {}",
            p.frame,
            p.expr,
            leaves,
            planner_leaves
        );
    }
    assert!(
        met[0] >= 3 && met[1] >= 3 && abstract_met >= 2,
        "{:?} {}",
        met,
        abstract_met
    );
}

// ---------------------------------------------------------------------------------------------
// An application in the body of a list operator is closed below (`Program.ClosedBelow`)

/// The root has `as` (0), instances of 1 that a request supplies, with no fallback, and `s` (1),
/// `sum(as, a => apply(2).h)` (the application at the path `[1, 0]`). Definition 1 has no member.
/// For `i < depth`, the definition `2 + i` has `h` (0), `apply(3 + i).h`, or `apply(3 + i).g` for the
/// last `i`, whose application binds `g` to 5 when `bound` holds. The definition `2 + depth` has `g`
/// (0), a number with no fallback. An application at the unknown element of `as` makes its instance
/// at the path `application depth, position 0`, and every instance below it has a position after an
/// application: no request supplies a member there.
fn apply_chain_program(depth: usize, bound: bool) -> Program {
    let mut e = Exprs::new();
    let gas = e.intern(Node::Given(0, None));
    let gg = e.intern(Node::Given(0, None));
    let five = num(&mut e, 5);
    let name0 = e.intern(Node::Name(0));
    let mut defs = vec![def(Vec::new()), def(Vec::new())];
    let mut i = 0;
    while i < depth {
        let target = 3 + i;
        let args = if bound && i + 1 == depth {
            vec![Argument {
                label: 0,
                expr: five,
            }]
        } else {
            Vec::new()
        };
        let inner = e.intern(Node::Apply(target, i, args));
        let projected = e.intern(Node::Project(inner, 0, vec![target], num_ty()));
        defs.push(def(vec![member(0, num_ty(), projected)]));
        i += 1;
    }
    defs.push(def(vec![member(0, num_ty(), gg)]));
    let outer = e.intern(Node::Apply(2, depth, Vec::new()));
    let ph = e.intern(Node::Project(outer, 0, vec![2], num_ty()));
    let s = e.intern(Node::Sum(name0, ph, Elem::Number));
    defs[0] = def(vec![member(0, insts_ty(1), gas), member(1, num_ty(), s)]);
    program(e, defs, Vec::new())
}

/// The reports of the plan of a program that the plan rejects.
fn rejected(program: &Program, rows: usize) -> Vec<Report> {
    let a = evidence(program, rows, &[]);
    match plan(program, &a, &limits(rows)) {
        Ok(()) => panic!("the program is planned"),
        Err(reports) => reports,
    }
}

/// The only report is `ApplicationOpen` of the scope at the application in the body of `s`.
fn assert_open_in_body(found: &[Report]) {
    let texts: Vec<String> = found.iter().map(report_text).collect();
    assert_eq!(found.len(), 1, "{}", texts.join("; "));
    assert!(matches!(found[0].spot, Spot::Member(0, 1)), "{}", texts[0]);
    assert!(
        matches!(found[0].rejection, Rejection::Scope),
        "{}",
        texts[0]
    );
    match &found[0].reason {
        Reason::ApplicationOpen(path) => assert_eq!(path, &vec![1, 0]),
        _ => panic!("{}", texts[0]),
    }
}

/// The direct case: the application in the body, of the definition 3 with `g`, binds no argument.
#[test]
fn an_open_application_in_a_body_is_rejected() {
    let mut e = Exprs::new();
    let gas = e.intern(Node::Given(0, None));
    let gg = e.intern(Node::Given(0, None));
    let name0 = e.intern(Node::Name(0));
    let inner = e.intern(Node::Apply(2, 0, Vec::new()));
    let pg = e.intern(Node::Project(inner, 0, vec![2], num_ty()));
    let s = e.intern(Node::Sum(name0, pg, Elem::Number));
    let p = program(
        e,
        vec![
            def(vec![member(0, insts_ty(1), gas), member(1, num_ty(), s)]),
            def(Vec::new()),
            def(vec![member(0, num_ty(), gg)]),
        ],
        Vec::new(),
    );
    assert_open_in_body(&rejected(&p, 1));
}

/// The body binds every input of definition 2, but its nested application leaves
/// `g` of definition 3 open. Planning must reject the outer application.
#[test]
fn an_open_application_below_an_application_in_a_body_is_rejected() {
    assert_open_in_body(&rejected(&apply_chain_program(1, false), 1));
}

/// Two levels: the body applies 2, 2 applies 3, and 3 applies 4 without binding its `g`.
#[test]
fn an_open_application_two_levels_below_an_application_in_a_body_is_rejected() {
    assert_open_in_body(&rejected(&apply_chain_program(2, false), 1));
}

/// Binding `g` in the nested application leaves only the list `as` to supply.
#[test]
fn a_bound_given_below_an_application_in_a_body_is_queried() {
    let rows = 1;
    let prepared = planned(apply_chain_program(1, true), rows, &[]);
    let mut heap = Heap::new();
    let empty = request(&mut heap, &[]);
    let ctx = Ctx::new(&prepared, &empty);
    let memo = answer(ctx, &mut heap, rows);
    let roots = ctx.root_places(&mut heap);
    let (needed, _) = query(ctx, &mut heap, &memo, roots[1], rows);
    assert!(needed.spells(&[l(0)]));
}

/// An instance of the part (2).
fn part_ty() -> Ty {
    Ty::Elem(Elem::Inst(vec![2]))
}

/// A shipment of orders and returns. The root: `orders` (0) and `returns` (1), lists of instances
/// of the order (1) with no fallback, `order_weight` (2) the `weight` of the `part` of the first
/// order, and `return_weight` (3) that of the first return. The order: `part` (0), an instance of
/// the part (2) made under `depth` nested bodies, `first(map([1], x => ... first(map([1], x =>
/// part())) ...))`. The part: `weight` (0), the number 1.
fn nested_part_program(depth: usize) -> Program {
    let mut e = Exprs::new();
    let one = num(&mut e, 1);
    let single = e.intern(Node::List(vec![one], Elem::Number));
    let mut part = e.intern(Node::Apply(2, 0, Vec::new()));
    for _ in 0..depth {
        let map = e.intern(Node::Map(single, part));
        part = e.intern(Node::First(map));
    }
    let orders = e.intern(Node::Given(0, None));
    let returns = e.intern(Node::Given(1, None));
    let mut weights = Vec::new();
    for list in 0..2 {
        let name = e.intern(Node::Name(list));
        let first = e.intern(Node::First(name));
        let of_part = e.intern(Node::Project(first, 0, vec![1], part_ty()));
        weights.push(e.intern(Node::Project(of_part, 0, vec![2], num_ty())));
    }
    program(
        e,
        vec![
            def(vec![
                member(0, insts_ty(1), orders),
                member(1, insts_ty(1), returns),
                member(2, num_ty(), weights[0]),
                member(3, num_ty(), weights[1]),
            ]),
            def(vec![member(0, part_ty(), part)]),
            def(vec![member(0, num_ty(), one)]),
        ],
        Vec::new(),
    )
}

/// The instance of an application is at the key of its frame, the application and one position
/// per binder of the frame (`Step.apply`), so a key below a root is longer than the longest key of
/// a site (`Room.Kd`) by the binders around the applications on it. With one row of each list and
/// `query` at every root place, the longest key of an instance in the heap is the row, the
/// application and `depth` positions: longer than `Kd`, and within the planner's bound of the keys
/// below a root (`Room.Kb`, which the renamer's cells per entry count).
#[test]
fn the_keys_below_a_root_count_the_binders_of_their_applications() {
    // the request makes two rows
    let rows = 2;
    let depth = 8;
    let prepared = planned(nested_part_program(depth), rows, &[]);
    let mut heap = Heap::new();
    let both = request(
        &mut heap,
        &[(vec![l(0)], V::Rows(1)), (vec![l(1)], V::Rows(1))],
    );
    let ctx = Ctx::new(&prepared, &both);
    let memo = answer(ctx, &mut heap, rows);
    let roots = ctx.root_places(&mut heap);
    for place in &roots {
        query(ctx, &mut heap, &memo, *place, rows);
    }
    let mut longest = 0;
    for id in 0..heap.cells.len() {
        if let Cell::Instance(_, path, _) = heap.cells[id] {
            longest = longest.max(path_segments(&heap, path).len() as u128);
        }
    }
    let seen = room_seen_of(ctx.program, ctx.annotations, rows);
    // the row, the application and one position per body
    assert_eq!(longest, 2 + 1 + depth as u128);
    assert!(
        longest > seen.site_parts,
        "a key of {} parts, sites of at most {}",
        longest,
        seen.site_parts
    );
    assert!(
        longest <= seen.key_parts,
        "a key of {} parts, the renamer's bound {}",
        longest,
        seen.key_parts
    );
}

/// A catalogue of shelves. The root: `shelves_i` (`i` in `0..m`), lists of instances of the shelf
/// (1) with no fallback, `open_i` (`m + i`, `i` in `0..m - 1`), booleans with no fallback, and
/// `price` (`2m - 1`), `first(choose(open_0: first(shelves_0).prices, ..., else
/// first(shelves_{m-1}).prices))`. The shelf: `prices` (0), the list `[1, ..., n]`.
fn shelves_program(m: usize, n: usize) -> Program {
    let mut e = Exprs::new();
    let mut items = Vec::new();
    for j in 0..n {
        items.push(num(&mut e, j as i64 + 1));
    }
    let prices = e.intern(Node::List(items, Elem::Number));
    let mut root = Vec::new();
    let mut values = Vec::new();
    for i in 0..m {
        let g = e.intern(Node::Given(i, None));
        root.push(member(i, insts_ty(1), g));
        let name = e.intern(Node::Name(i));
        let first = e.intern(Node::First(name));
        values.push(e.intern(Node::Project(first, 0, vec![1], Ty::List(Elem::Number))));
    }
    let mut branches = Vec::new();
    for (i, value) in values.iter().enumerate().take(m - 1) {
        let g = e.intern(Node::Given(m + i, None));
        root.push(member(m + i, bool_ty(), g));
        let open = e.intern(Node::Name(m + i));
        branches.push(Branch {
            condition: open,
            value: *value,
        });
    }
    let chosen = e.intern(Node::Choose(
        values[m - 1],
        branches,
        Ty::List(Elem::Number),
    ));
    let price = e.intern(Node::First(chosen));
    root.push(member(2 * m - 1, num_ty(), price));
    program(
        e,
        vec![
            def(root),
            def(vec![member(0, Ty::List(Elem::Number), prices)]),
        ],
        Vec::new(),
    )
}

/// In the widening world a `choose` whose conditions are not supplied holds the lists of every
/// branch, and a pick of it reads the elements of all of them (`ElemFrom.list`, `MayReadOwn.pick`):
/// `m` lists of `n` prices at the place of `price`. The place table holds no more ids than the
/// planner's `Room.Pid`, which counts the elements a pick reads by `cnt` (`F * el`), not by the
/// length of one list.
#[test]
fn a_pick_of_a_choose_of_many_lists_is_within_the_place_ids() {
    let (m, n, rows) = (30, 200, 1);
    let prepared = planned(shelves_program(m, n), rows, &[]);
    let mut heap = Heap::new();
    let empty = request(&mut heap, &[]);
    let ctx = Ctx::new(&prepared, &empty);
    answer(ctx, &mut heap, rows);
    let roots = ctx.root_places(&mut heap);
    let place = *roots
        .iter()
        .find(|q| matches!(&prepared.program.exprs.nodes[q.expr], Node::First(..)))
        .expect("the root place of the price");
    let depth = bound_of(ctx.program, ctx.annotations, rows) as usize;
    let mut w = World::new(ctx, Kind::Widening, rows, depth);
    close(&mut w, &mut heap, place, Closure::Pending);
    close(&mut w, &mut heap, place, Closure::Reaches);
    let mut prices = 0;
    for id in 0..w.table.len() {
        let q = w.table.place(id);
        prices += matches!(&prepared.program.exprs.nodes[q.expr], Node::Number(..)) as usize;
    }
    // every price of the first shelf of every list
    assert_eq!(prices, m * n);
    let seen = room_seen_of(ctx.program, ctx.annotations, rows);
    assert!(
        w.table.len() as u128 <= seen.pid,
        "{} ids, the planner's Pid {}",
        w.table.len(),
        seen.pid
    );
}

/// A catalogue of racks of items. The root: `racks_i` (`i` in `0..m`), lists of instances of the
/// item (1) with no fallback, `open_i` (`m + i`, `i` in `0..m - 1`), booleans with no fallback,
/// `code` (`2m - 1`), a number with no fallback, and `price` (`2m`), `first(lookup(index(
/// choose(open_0: racks_0, ..., else racks_{m-1})), code).prices) + 0`. The item, keyed by `code`:
/// `code` (0), a number with no fallback, and `prices` (1), the list `[1, ..., n]`.
fn racks_program(m: usize, n: usize) -> Program {
    let mut e = Exprs::new();
    let mut items = Vec::new();
    for j in 0..n {
        items.push(num(&mut e, j as i64 + 1));
    }
    let prices = e.intern(Node::List(items, Elem::Number));
    let item_code = e.intern(Node::Given(0, None));
    let mut root = Vec::new();
    let mut racks = Vec::new();
    for i in 0..m {
        let g = e.intern(Node::Given(i, None));
        root.push(member(i, insts_ty(1), g));
        racks.push(e.intern(Node::Name(i)));
    }
    let mut branches = Vec::new();
    for (i, rack) in racks.iter().enumerate().take(m - 1) {
        let g = e.intern(Node::Given(m + i, None));
        root.push(member(m + i, bool_ty(), g));
        let open = e.intern(Node::Name(m + i));
        branches.push(Branch {
            condition: open,
            value: *rack,
        });
    }
    let chosen = e.intern(Node::Choose(racks[m - 1], branches, insts_ty(1)));
    let by_code = e.intern(Node::Index(chosen));
    let g = e.intern(Node::Given(2 * m - 1, None));
    root.push(member(2 * m - 1, num_ty(), g));
    let code = e.intern(Node::Name(2 * m - 1));
    let item = e.intern(Node::Lookup(by_code, vec![code]));
    let item_prices = e.intern(Node::Project(item, 1, vec![1], Ty::List(Elem::Number)));
    let first = e.intern(Node::First(item_prices));
    let zero = num(&mut e, 0);
    let price = e.intern(Node::Prim(Op::Add, vec![first, zero]));
    root.push(member(2 * m, num_ty(), price));
    let item_def = Definition {
        members: vec![
            member(0, num_ty(), item_code),
            member(1, Ty::List(Elem::Number), prices),
        ],
        key: vec![0],
        tables: Vec::new(),
    };
    program(e, vec![def(root), item_def], Vec::new())
}

/// In the widening world the index of a `choose` whose conditions are not supplied holds the rows
/// of every branch, and a lookup of it may be any of them (`ElemFrom.list`, `MayOut.pick`): the
/// first price of `m` items, each with `n` prices, at the place of `price`. The place table holds no
/// more ids than the planner's `Room.Pid`, which counts the instances a lookup may be by `cnt`
/// (`1 + ei` of the table), not by the length of one table.
#[test]
fn a_lookup_of_an_index_of_many_tables_is_within_the_place_ids() {
    let (m, n, rows) = (40, 200, 1);
    let prepared = planned(racks_program(m, n), rows, &[]);
    let mut heap = Heap::new();
    let empty = request(&mut heap, &[]);
    let ctx = Ctx::new(&prepared, &empty);
    answer(ctx, &mut heap, rows);
    let roots = ctx.root_places(&mut heap);
    let place = *roots
        .iter()
        .find(|q| matches!(&prepared.program.exprs.nodes[q.expr], Node::Prim(..)))
        .expect("the root place of the price");
    let zero = match &prepared.program.exprs.nodes[place.expr] {
        Node::Prim(_, args) => args[1],
        _ => unreachable!("BUG: the root place of the price is a sum"),
    };
    let depth = bound_of(ctx.program, ctx.annotations, rows) as usize;
    let mut w = World::new(ctx, Kind::Widening, rows, depth);
    close(&mut w, &mut heap, place, Closure::Pending);
    close(&mut w, &mut heap, place, Closure::Reaches);
    let mut prices = 0;
    for id in 0..w.table.len() {
        let q = w.table.place(id);
        prices += (q.expr != zero
            && matches!(&prepared.program.exprs.nodes[q.expr], Node::Number(..)))
            as usize;
    }
    // every price of the item of every list
    assert_eq!(prices, m * n);
    let seen = room_seen_of(ctx.program, ctx.annotations, rows);
    assert!(
        w.table.len() as u128 <= seen.pid,
        "{} ids, the planner's Pid {}",
        w.table.len(),
        seen.pid
    );
}

/// A catalogue of coded items. The root: `open_i` (`i` in `0..m - 1`), booleans with no fallback,
/// `code` (`m - 1`), a number with no fallback, and `item` (`m`), `lookup(index(choose(open_0:
/// shelf_0, ..., else shelf_{m-1})), code)`, where `shelf_i` is the list of the `n` items with the
/// codes `i * n + 1` to `i * n + n`. The item, keyed by `code`: `code` (0), a number with no
/// fallback.
fn coded_items_program(m: usize, n: usize) -> Program {
    use crate::ir::program::Argument;
    let mut e = Exprs::new();
    let item_code = e.intern(Node::Given(0, None));
    let mut root = Vec::new();
    let mut shelves = Vec::new();
    let mut a = 0;
    for _ in 0..m {
        let mut items = Vec::new();
        for _ in 0..n {
            let c = num(&mut e, a as i64 + 1);
            items.push(e.intern(Node::Apply(1, a, vec![Argument { label: 0, expr: c }])));
            a += 1;
        }
        shelves.push(e.intern(Node::List(items, Elem::Inst(vec![1]))));
    }
    let mut branches = Vec::new();
    for (i, shelf) in shelves.iter().enumerate().take(m - 1) {
        let g = e.intern(Node::Given(i, None));
        root.push(member(i, bool_ty(), g));
        let open = e.intern(Node::Name(i));
        branches.push(Branch {
            condition: open,
            value: *shelf,
        });
    }
    let chosen = e.intern(Node::Choose(shelves[m - 1], branches, insts_ty(1)));
    let by_code = e.intern(Node::Index(chosen));
    let g = e.intern(Node::Given(m - 1, None));
    root.push(member(m - 1, num_ty(), g));
    let code = e.intern(Node::Name(m - 1));
    let item = e.intern(Node::Lookup(by_code, vec![code]));
    root.push(member(m, inst_ty(1), item));
    let item_def = Definition {
        members: vec![member(0, num_ty(), item_code)],
        key: vec![0],
        tables: Vec::new(),
    };
    program(e, vec![def(root), item_def], Vec::new())
}

/// A lookup is a pick (`Expr.picksFrom?`): from a table that may still change it reads every pending
/// element (`MayRead'.pick`; `pick_rules`, `by_elements`). The index of a `choose` whose conditions
/// are not supplied holds the items of every shelf, so the record of `item` reads the table, the
/// code and the `m * n` items. Every record of the world reads no more places than the planner's
/// `Occ.rrOne` of its expression (one less than its run factor), which counts the element thunks of
/// the table of a lookup as it does those of the list of `first`, `last` and `find`.
#[test]
fn a_lookup_of_an_index_of_many_lists_reads_within_its_record_bound() {
    let (m, n, rows) = (3, 4, 1);
    let program = coded_items_program(m, n);
    let annotations = evidence(&program, rows, &[]);
    let factors = run_factors_of(&program, &annotations, rows);
    let prepared = planned(program, rows, &[]);
    let mut heap = Heap::new();
    let empty = request(&mut heap, &[]);
    let ctx = Ctx::new(&prepared, &empty);
    answer(ctx, &mut heap, rows);
    let roots = ctx.root_places(&mut heap);
    let place = *roots
        .iter()
        .find(|q| matches!(&prepared.program.exprs.nodes[q.expr], Node::Lookup(..)))
        .expect("the root place of the item");
    let depth = bound_of(ctx.program, ctx.annotations, rows) as usize;
    let mut w = World::new(ctx, Kind::Widening, rows, depth);
    close(&mut w, &mut heap, place, Closure::Pending);
    close(&mut w, &mut heap, place, Closure::Reaches);
    // the table, the code and every item of every shelf
    let item = w.record(&mut heap, place);
    assert_eq!(item.reads.items.len(), 2 + m * n);
    for id in 0..w.table.len() {
        let q = w.table.place(id);
        let reads = w.record(&mut heap, q).reads.items.len() as u128;
        let factor = factors
            .iter()
            .filter(|f| f.0 == q.expr)
            .map(|f| f.1)
            .max()
            .expect("a place of the world is of an occurrence");
        assert!(
            reads < factor,
            "place (frame {}, expr {}): {} reads, the planner's rrOne {}",
            q.frame,
            q.expr,
            reads,
            factor - 1
        );
    }
}

/// A store with two crates of items. The root: `front` (0) and `back` (1), the lists of the items
/// with the codes `1` to `n` and `n + 1` to `2n`, and `stock` (2), a list of items that a request
/// may supply, with the fallback `append(front, back)`. The item: `code` (0), a number with no
/// fallback.
fn crates_program(n: usize) -> Program {
    let mut e = Exprs::new();
    let item_code = e.intern(Node::Given(0, None));
    let mut crates = Vec::new();
    let mut a = 0;
    for _ in 0..2 {
        let mut items = Vec::new();
        for _ in 0..n {
            let c = num(&mut e, a as i64 + 1);
            items.push(e.intern(Node::Apply(1, a, vec![Argument { label: 0, expr: c }])));
            a += 1;
        }
        crates.push(e.intern(Node::List(items, Elem::Inst(vec![1]))));
    }
    let front = e.intern(Node::Name(0));
    let back = e.intern(Node::Name(1));
    let both = e.intern(Node::Append(front, back));
    let stock = e.intern(Node::Given(2, Some(both)));
    let root = vec![
        member(0, insts_ty(1), crates[0]),
        member(1, insts_ty(1), crates[1]),
        member(2, insts_ty(1), stock),
    ];
    program(
        e,
        vec![def(root), def(vec![member(0, num_ty(), item_code)])],
        Vec::new(),
    )
}

/// The ids of every set of a record: its elements, families and reads, and the lists, instances
/// and other values of its outcomes.
fn record_sets(r: &crate::eval::query::table::Record) -> [usize; 6] {
    use crate::eval::query::table::Rep;
    let (lists, insts, other) = match &r.rep {
        Rep::Top(p) | Rep::Plain(_, p) => (
            p.lists.items.len(),
            p.insts.items.len(),
            p.other.items.len(),
        ),
        Rep::Single(_) => (0, 0, 0),
    };
    [
        r.elems.items.len(),
        r.families.items.len(),
        r.reads.items.len(),
        lists,
        insts,
        other,
    ]
}

/// In the accepting world every member key may be supplied, so a `given` with a fallback is
/// unsettled: its record holds the elements of its fallback (`ElemFrom.fallback`) and the element
/// of the list `[row0]` (`supplied`), the `2n` items of both crates and one row. Every set of every
/// record of the world has no more ids than the planner's `recSet`, which counts the elements of a
/// `given` as those of its fallback and the row, not the larger of the two.
#[test]
fn a_given_with_a_fallback_holds_its_fallback_and_the_row_within_the_record_bound() {
    let (n, rows) = (3, 1);
    let prepared = planned(crates_program(n), rows, &[]);
    let mut heap = Heap::new();
    let empty = request(&mut heap, &[]);
    let ctx = Ctx::new(&prepared, &empty);
    answer(ctx, &mut heap, rows);
    let roots = ctx.root_places(&mut heap);
    let place = *roots
        .iter()
        .find(|q| matches!(&prepared.program.exprs.nodes[q.expr], Node::Given(2, _)))
        .expect("the root place of the stock");
    let depth = bound_of(ctx.program, ctx.annotations, rows) as usize;
    let mut w = World::new(ctx, Kind::Accepting, rows, depth);
    // the items of both crates and the row at the position 0
    let stock = w.record(&mut heap, place);
    assert_eq!(stock.elems.items.len(), 2 * n + 1);
    let seen = room_seen_of(ctx.program, ctx.annotations, rows);
    for id in 0..w.table.len() {
        let q = w.table.place(id);
        let sets = record_sets(&w.record(&mut heap, q));
        for (k, s) in sets.iter().enumerate() {
            assert!(
                *s as u128 <= seen.rec_set,
                "place (frame {}, expr {}), set {}: {} ids, the planner's recSet {}",
                q.frame,
                q.expr,
                k,
                s,
                seen.rec_set
            );
        }
    }
}

/// A warehouse of racks of items. The root: `racks_i` (`i` in `0..m`), lists of instances of the
/// item (1) with no fallback, `open_i` (`m + i`, `i` in `0..m - 1`), booleans with no fallback, and
/// `picked` (`2m - 1`), `first(map(choose(open_0: racks_0, ..., else racks_{m-1}), x => x))`. The
/// item, keyed by `code`: `code` (0), a number with no fallback.
fn warehouse_program(m: usize) -> Program {
    let mut e = Exprs::new();
    let item_code = e.intern(Node::Given(0, None));
    let mut root = Vec::new();
    let mut racks = Vec::new();
    for i in 0..m {
        let g = e.intern(Node::Given(i, None));
        root.push(member(i, insts_ty(1), g));
        racks.push(e.intern(Node::Name(i)));
    }
    let mut branches = Vec::new();
    for (i, rack) in racks.iter().enumerate().take(m - 1) {
        let g = e.intern(Node::Given(m + i, None));
        root.push(member(m + i, bool_ty(), g));
        let open = e.intern(Node::Name(m + i));
        branches.push(Branch {
            condition: open,
            value: *rack,
        });
    }
    let chosen = e.intern(Node::Choose(racks[m - 1], branches, insts_ty(1)));
    let x = e.intern(Node::Binder(0));
    let same = e.intern(Node::Map(chosen, x));
    let picked = e.intern(Node::First(same));
    root.push(member(2 * m - 1, inst_ty(1), picked));
    let item_def = Definition {
        members: vec![member(0, num_ty(), item_code)],
        key: vec![0],
        tables: Vec::new(),
    };
    program(e, vec![def(root), item_def], Vec::new())
}

/// The operand of the `map` may change (the conditions of the `choose` are not supplied), so the
/// `map` has one element, its body at the unknown element (`ElemFrom.map`), whose binder is any
/// element of any rack (`MayOut.element`): `picked` may be the row at the position `0` of each of
/// the `m` racks. The record of `picked` at the root, a concrete frame, holds no more values than
/// `v` of the planner's concrete count of its occurrence, which counts the body of the `map` at the
/// unknown element too, not only at one element of one list.
#[test]
fn a_pick_of_a_map_over_a_changing_list_is_within_its_concrete_count() {
    use crate::eval::query::table::Rep;
    let (m, rows) = (10, 1);
    let program = warehouse_program(m);
    let annotations = evidence(&program, rows, &[]);
    let values = concrete_values_of(&program, &annotations, rows);
    let prepared = planned(program, rows, &[]);
    let mut heap = Heap::new();
    let empty = request(&mut heap, &[]);
    let ctx = Ctx::new(&prepared, &empty);
    answer(ctx, &mut heap, rows);
    let roots = ctx.root_places(&mut heap);
    let place = *roots
        .iter()
        .find(|q| matches!(&prepared.program.exprs.nodes[q.expr], Node::First(..)))
        .expect("the root place of the pick");
    let depth = bound_of(ctx.program, ctx.annotations, rows) as usize;
    let mut w = World::new(ctx, Kind::Widening, rows, depth);
    let picked = w.record(&mut heap, place);
    let held = match &picked.rep {
        Rep::Top(p) | Rep::Plain(_, p) => {
            p.lists.items.len() + p.insts.items.len() + p.other.items.len()
        }
        Rep::Single(_) => 1,
    };
    // the row at the position 0 of every rack
    assert_eq!(held, m);
    let v = values
        .iter()
        .filter(|x| x.0 == place.expr)
        .map(|x| x.1)
        .max()
        .expect("the pick is an occurrence of the program");
    assert!(
        held as u128 <= v,
        "the record of the pick holds {} values, the planner's concrete v {}",
        held,
        v
    );
}

/// Teams that hand their work down a chain of `c` delegates. The root: `teams` (0), instances of
/// the team (1) with no fallback, and `summary` (1), `first(teams).report`. The team (1): `subteams`
/// (0), rows of 1, `budget` (1), a number, `keeps` (2), a boolean, `owner` (3),
/// `choose(first(subteams).delegate_1, [(keeps, self)])`, `delegate_i` (`3 + i`, `i` in `1..=c`),
/// `delegate_{i+1}`, with `delegate_c := owner`, and `report` (`4 + c`), `delegate_1.budget + 0`.
/// The delegates and the owner have one rank: a name of the same instance reads the member of a lower
/// layer, the owner reads `delegate_1` one row deeper.
fn delegation_program(c: usize) -> Program {
    let mut e = Exprs::new();
    let subteams = e.intern(Node::Given(0, None));
    let budget = e.intern(Node::Given(1, None));
    let keeps = e.intern(Node::Given(2, None));
    let name_subteams = e.intern(Node::Name(0));
    let name_keeps = e.intern(Node::Name(2));
    let first_subteam = e.intern(Node::First(name_subteams));
    let deeper = e.intern(Node::Project(
        first_subteam,
        4,
        vec![1],
        Ty::Elem(Elem::Inst(vec![1])),
    ));
    let own = e.intern(Node::SelfInstance);
    let owner = e.intern(Node::Choose(
        deeper,
        vec![Branch {
            condition: name_keeps,
            value: own,
        }],
        Ty::Elem(Elem::Inst(vec![1])),
    ));
    let mut members = vec![
        member(0, rows_ty(1), subteams),
        member(1, num_ty(), budget),
        member(2, bool_ty(), keeps),
        member(3, Ty::Elem(Elem::Inst(vec![1])), owner),
    ];
    for i in 1..=c {
        let next = if i == c { 3 } else { 4 + i };
        let delegate = e.intern(Node::Name(next));
        members.push(member(3 + i, Ty::Elem(Elem::Inst(vec![1])), delegate));
    }
    let first_delegate = e.intern(Node::Name(4));
    let delegated = e.intern(Node::Project(first_delegate, 1, vec![1], num_ty()));
    let zero = num(&mut e, 0);
    let report = e.intern(Node::Prim(Op::Add, vec![delegated, zero]));
    members.push(member(4 + c, num_ty(), report));
    let teams = e.intern(Node::Given(0, None));
    let name_teams = e.intern(Node::Name(0));
    let first_team = e.intern(Node::First(name_teams));
    let summary = e.intern(Node::Project(first_team, 4 + c, vec![1], num_ty()));
    program(
        e,
        vec![
            def(vec![
                member(0, insts_ty(1), teams),
                member(1, num_ty(), summary),
            ]),
            def(members),
        ],
        Vec::new(),
    )
}

/// `delegate_1` of the team at the depth `d` may be the team of every depth from `d` to the rows
/// (`keeps` is not supplied, so `owner` is the team itself or `delegate_1` of its first subteam), so
/// its record holds that many instances and `report` there reads `delegate_1` and the budget of each.
/// Every record of the world reads fewer places than its run factor (`1 + Occ.rrOne`) and every set
/// of it has no more ids than the planner's `recSet`: the counts of the members reach their
/// fixpoint, also along a chain of `c` names of one rank on each row level.
#[test]
fn a_long_chain_of_delegates_through_rows_is_within_the_record_bound() {
    delegates_within_the_record_bound(20, 3);
}

/// Longer chains and more rows: the counts of the members do not depend on the length of the
/// chain, and reach the world at every row level.
#[test]
fn chains_of_delegates_through_more_rows_are_within_the_record_bound() {
    delegates_within_the_record_bound(60, 3);
    delegates_within_the_record_bound(20, 4);
    delegates_within_the_record_bound(20, 5);
    delegates_within_the_record_bound(60, 5);
}

#[test]
fn same_rank_delegation_chains_obey_the_planned_record_bound() {
    for &(c, rows) in &[(10, 6), (20, 6), (30, 6), (40, 6), (60, 6), (60, 12)] {
        let program = delegation_program(c);
        let annotations = evidence(&program, rows, &[]);
        if plan(&program, &annotations, &limits(rows)).is_ok() {
            delegates_within_the_record_bound(c, rows);
        }
    }
}

/// The world of `delegation_program(c)` at `rows` rows, closed from the root place of the summary,
/// is within the planner's counts.
fn delegates_within_the_record_bound(c: usize, rows: usize) {
    let program = delegation_program(c);
    let annotations = evidence(&program, rows, &[]);
    let factors = run_factors_of(&program, &annotations, rows);
    let prepared = planned(program, rows, &[]);
    let mut heap = Heap::new();
    let empty = request(&mut heap, &[]);
    let ctx = Ctx::new(&prepared, &empty);
    answer(ctx, &mut heap, rows);
    let roots = ctx.root_places(&mut heap);
    let place = *roots
        .iter()
        .find(|q| q.expr == prepared.program.definitions[0].members[1].expr)
        .expect("the root place of the summary");
    let depth = bound_of(ctx.program, ctx.annotations, rows) as usize;
    let mut w = World::new(ctx, Kind::Widening, rows, depth);
    close(&mut w, &mut heap, place, Closure::Pending);
    close(&mut w, &mut heap, place, Closure::Reaches);
    let seen = room_seen_of(ctx.program, ctx.annotations, rows);
    for id in 0..w.table.len() {
        let q = w.table.place(id);
        let r = w.record(&mut heap, q);
        let factor = factors
            .iter()
            .filter(|f| f.0 == q.expr)
            .map(|f| f.1)
            .max()
            .expect("the place is of an occurrence of the program");
        assert!(
            (r.reads.items.len() as u128) < factor,
            "place (frame {}, expr {}): {} reads, the planner's 1 + rrOne {}",
            q.frame,
            q.expr,
            r.reads.items.len(),
            factor
        );
        let sets = record_sets(&r);
        for (k, s) in sets.iter().enumerate() {
            assert!(
                *s as u128 <= seen.rec_set,
                "place (frame {}, expr {}), set {}: {} ids, the planner's recSet {}",
                q.frame,
                q.expr,
                k,
                s,
                seen.rec_set
            );
        }
    }
}

/// One definition: `x` (0) `first([w])`, `w` (1) `x`, `z` (2) `1`, with the evidence of the
/// program where `w` is `z`. The evidence is no ranking of `w` (a name must read a member below
/// it), so the program is rejected at the ranking of `w`, and the room, which is counted only for a
/// ranking, is not counted: `plan` reports and does not panic.
#[test]
fn evidence_that_is_no_ranking_is_rejected_without_a_room() {
    let program = |cyclic: bool| {
        let mut e = Exprs::new();
        let name_w = e.intern(Node::Name(1));
        let list = e.intern(Node::List(vec![name_w], Elem::Number));
        let first = e.intern(Node::First(list));
        let name_z = e.intern(Node::Name(2));
        let name_x = e.intern(Node::Name(0));
        let one = num(&mut e, 1);
        let w = if cyclic { name_x } else { name_z };
        program(
            e,
            vec![def(vec![
                member(0, num_ty(), first),
                member(1, num_ty(), w),
                member(2, num_ty(), one),
            ])],
            Vec::new(),
        )
    };
    let ranked = program(false);
    let annotations = evidence(&ranked, 2, &[]);
    assert!(plan(&ranked, &annotations, &limits(2)).is_ok());
    let cyclic = program(true);
    let texts: Vec<String> = match plan(&cyclic, &annotations, &limits(2)) {
        Ok(()) => Vec::new(),
        Err(reports) => reports.iter().map(report_text).collect(),
    };
    assert_eq!(texts, vec!["member 1 of 0: Rank".to_string()]);
}

/// The root has `items` (0), instances of 1 with no fallback, and `r` (1), an amount with no
/// fallback; the definition 1 is `unit_row` with `a_j` (`1 + j`, `j` in `0..m`), rows of 1 with no
/// fallback.
fn many_lists_program(m: usize) -> Program {
    let mut e = Exprs::new();
    let gi = e.intern(Node::Given(0, None));
    let mut ms = Vec::new();
    for j in 0..m {
        let ga = e.intern(Node::Given(1 + j, None));
        ms.push(member(1 + j, rows_ty(1), ga));
    }
    let row = unit_row(&mut e, ms);
    let gr = e.intern(Node::Given(1, None));
    program(
        e,
        vec![
            def(vec![member(0, insts_ty(1), gi), member(1, amount_ty(), gr)]),
            row,
        ],
        vec![MeasureDecl::Own],
    )
}

/// A global walk pushes one step per child of each canonical instance it visits, also when the
/// child is canonical to one it met before; so the steps of the walk of `r` are the requested rows
/// plus, per canonical row, the rows of each of its `m` unsettled lists. With 8 lists and 2 rows the
/// walk makes 18 steps, more than the canonical instances the planner counts (`Room.Ins`, 15); the
/// planner charges the steps vector `Room.Gst` elements.
#[test]
fn the_steps_of_a_global_walk_are_within_the_planners_count() {
    let rows = 2;
    let prepared = planned(many_lists_program(8), rows, &[(0, 1, 60)]);
    let mut heap = Heap::new();
    let req = request(&mut heap, &[(vec![l(0)], V::Rows(rows))]);
    let ctx = Ctx::new(&prepared, &req);
    let memo = answer(ctx, &mut heap, rows);
    crate::eval::query::world::take_walk_seen();
    for place in ctx.root_places(&mut heap) {
        query(ctx, &mut heap, &memo, place, rows);
    }
    let (steps, insts) = crate::eval::query::world::take_walk_seen();
    let seen = room_seen_of(ctx.program, ctx.annotations, rows);
    assert!(insts > 0, "the walk of `r` runs");
    assert!(
        steps as u128 <= seen.steps,
        "{steps} steps of a global walk, the planner's steps {}",
        seen.steps
    );
}

/// A chain of `k` regions below the rows of the root: the root has `items` (0), instances of 1, and
/// `top` (1), the sum of the `out` of its rows; the definition `j` (`1 ≤ j ≤ k`) has `kids` (the
/// label `10 + j`), instances of `j + 1`; the definition 1 has `out` (0), which reads
/// `first(.. first(first(self.kids).kids) ..).name` through the `k` lists; the definition `k + 1`
/// has `name` (0), a number with no fallback. The place `out` of a row of `items` reads `name` `k`
/// regions below the root of its node.
fn deep_read_program(k: usize) -> Program {
    let mut e = Exprs::new();
    let items = e.intern(Node::Given(0, None));
    let b0 = e.intern(Node::Binder(0));
    let outs = e.intern(Node::Project(b0, 0, vec![1], num_ty()));
    let items_name = e.intern(Node::Name(0));
    let top = e.intern(Node::Sum(items_name, outs, Elem::Number));
    let mut cur = e.intern(Node::Name(11));
    cur = e.intern(Node::First(cur));
    for j in 2..=k {
        let p = e.intern(Node::Project(cur, 10 + j, vec![j], insts_ty(j + 1)));
        cur = e.intern(Node::First(p));
    }
    let out = e.intern(Node::Project(cur, 0, vec![k + 1], num_ty()));
    let name = e.intern(Node::Given(0, None));
    let mut defs = vec![def(vec![
        member(0, insts_ty(1), items),
        member(1, num_ty(), top),
    ])];
    for j in 1..=k {
        let kids = e.intern(Node::Given(10 + j, None));
        let mut ms = vec![member(10 + j, insts_ty(j + 1), kids)];
        if j == 1 {
            ms.insert(0, member(0, num_ty(), out));
        }
        defs.push(def(ms));
    }
    defs.push(def(vec![member(0, num_ty(), name)]));
    program(e, defs, Vec::new())
}

/// `Machine::route` interns the path of an edge from the root of a node to the innermost root of
/// the place read, with its prefixes, and that path may cross several regions: on
/// `deep_read_program(k)` with nothing supplied, the place `out` of a row of `items` reads `name`
/// across `k` regions, and the keys after the first region are new cells.
/// The planner charges per root met `rho + 1` keys of at most `Kd` parts (the second sum of
/// `Room.Hglob`), one for each root on its key and the empty key.
#[test]
fn the_paths_of_edges_across_regions_are_within_the_planners_charge() {
    for k in 1..=3 {
        let rows = 5;
        let prepared = planned(deep_read_program(k), rows, &[]);
        let mut heap = Heap::new();
        let req = request(&mut heap, &[]);
        let ctx = Ctx::new(&prepared, &req);
        let memo = answer(ctx, &mut heap, rows);
        crate::eval::query::machine::take_route_seen();
        for place in ctx.root_places(&mut heap) {
            query(ctx, &mut heap, &memo, place, rows);
        }
        let (cells, deep) = crate::eval::query::machine::take_route_seen();
        let seen = room_seen_of(ctx.program, ctx.annotations, rows);
        assert_eq!(deep, k, "the edge of `out` crosses {k} regions");
        assert_eq!(
            cells,
            2 * k,
            "the path of that edge and its prefixes are new cells"
        );
        assert!(
            cells as u128 <= seen.rel,
            "{cells} cells of the paths of edges, the planner's {}",
            seen.rel
        );
    }
}

/// A chain of `k` applications below the rows of the root: the root has `items` (0), instances of
/// 1, and `top` (1), the sum of the `out` of its rows; the definition `j` (`1 ≤ j ≤ k`) has `sub`
/// (5), an instance of `j + 1`; the definition 1 has `out` (0), which reads `self.sub. .. .sub.name`
/// through the `k` applications; the definition `k + 1` has `name` (0), a number with no fallback.
/// The place `name` at the end of the chain of a row is a `given` below the root `[items, 0]` of
/// its node, and the keys below that root, `[sub]`, `[sub, sub]`, .., are held by no cell before
/// `visit_given` interns them for `k = 1`.
fn given_below_root_program(k: usize) -> Program {
    let mut e = Exprs::new();
    let items = e.intern(Node::Given(0, None));
    let b0 = e.intern(Node::Binder(0));
    let outs = e.intern(Node::Project(b0, 0, vec![1], num_ty()));
    let items_name = e.intern(Node::Name(0));
    let top = e.intern(Node::Sum(items_name, outs, Elem::Number));
    let mut cur = e.intern(Node::Name(5));
    for j in 2..=k {
        cur = e.intern(Node::Project(cur, 5, vec![j], inst_ty(j + 1)));
    }
    let out = e.intern(Node::Project(cur, 0, vec![k + 1], num_ty()));
    let name = e.intern(Node::Given(0, None));
    let mut defs = vec![def(vec![
        member(0, insts_ty(1), items),
        member(1, num_ty(), top),
    ])];
    for j in 1..=k {
        let sub = e.intern(Node::Apply(j + 1, j - 1, Vec::new()));
        let mut ms = vec![member(5, inst_ty(j + 1), sub)];
        if j == 1 {
            ms.insert(0, member(0, num_ty(), out));
        }
        defs.push(def(ms));
    }
    defs.push(def(vec![member(0, num_ty(), name)]));
    program(e, defs, Vec::new())
}

/// `Machine::visit_given` interns the key below the root of the node of a `given` that no argument
/// binds, with its prefixes, and those keys may be new cells: on `given_below_root_program(k)` with
/// nothing supplied, the `k` keys `[sub]`, .., `[sub, .., sub]` below the root `[items, 0]` are
///. The planner charges per root met, per instance of its own region, the application
/// and at most `bmax` positions after it (the third sum of `Room.Hglob`): `rootsMet 1 = 3`, the own
/// region of a root of 1 has the instance of 1 and the `k` instances of the chain, and `bmax = 0`,
/// so `(1 + 0) * 3 * (k + 1)`.
#[test]
fn the_keys_below_the_root_at_a_given_are_within_the_planners_charge() {
    for k in 1..=3 {
        let rows = 2;
        let prepared = planned(given_below_root_program(k), rows, &[]);
        let mut heap = Heap::new();
        let req = request(&mut heap, &[]);
        let ctx = Ctx::new(&prepared, &req);
        let memo = answer(ctx, &mut heap, rows);
        crate::eval::query::machine::take_given_rel_seen();
        for place in ctx.root_places(&mut heap) {
            query(ctx, &mut heap, &memo, place, rows);
        }
        let (cells, visits) = crate::eval::query::machine::take_given_rel_seen();
        let seen = room_seen_of(ctx.program, ctx.annotations, rows);
        assert!(visits > 0, "a `given` that no argument binds is visited");
        assert_eq!(
            cells, k,
            "the keys below the root `[items, 0]` are {k} new cells"
        );
        assert_eq!(
            seen.given,
            3 * (k as u128 + 1),
            "the planner's charge for the keys below the roots"
        );
        assert!(
            cells as u128 <= seen.given,
            "{cells} cells of the keys below the root at a `given`, the planner's {}",
            seen.given
        );
    }
}

/// The root: `x` (0), a number given with no fallback; `z_i` (`i` in 1..=k) `:= z_{i-1}` (a name,
/// `z_0` is `x`); `y` (k + 1) `:= x + 1`; `f` (k + 2) `:= first([x])`.
fn families_chain_program(k: usize) -> Program {
    let mut e = Exprs::new();
    let x = e.intern(Node::Given(0, None));
    let mut root = vec![member(0, num_ty(), x)];
    for i in 1..=k {
        let z = e.intern(Node::Name(i - 1));
        root.push(member(i, num_ty(), z));
    }
    let nx = e.intern(Node::Name(0));
    let one = num(&mut e, 1);
    let y = e.intern(Node::Prim(Op::Add, vec![nx, one]));
    root.push(member(k + 1, num_ty(), y));
    let l = e.intern(Node::List(vec![nx], Elem::Number));
    let f = e.intern(Node::First(l));
    root.push(member(k + 2, num_ty(), f));
    program(e, vec![def(root)], Vec::new())
}

/// The families of the record of every member place of the root, in the widening world with the
/// empty request, are at most `fa` of the planner's count of the member (`Room.Cnt`: "`fa` its
/// families").
#[test]
fn record_families_within_member_counts() {
    let (k, rows) = (20, 1);
    let program = families_chain_program(k);
    let annotations = evidence(&program, rows, &[]);
    let fams = member_families_of(&program, &annotations, rows);
    let prepared = planned(program, rows, &[]);
    let mut heap = Heap::new();
    let empty = request(&mut heap, &[]);
    let ctx = Ctx::new(&prepared, &empty);
    answer(ctx, &mut heap, rows);
    let roots = ctx.root_places(&mut heap);
    let depth = bound_of(ctx.program, ctx.annotations, rows) as usize;
    let mut w = World::new(ctx, Kind::Widening, rows, depth);
    let members = &prepared.program.definitions[0].members;
    let mut over = Vec::new();
    for (i, m) in members.iter().enumerate() {
        let r = w.record(&mut heap, roots[i]);
        let fa = fams[0]
            .iter()
            .find(|(l, _)| *l == m.label)
            .map(|(_, c)| *c)
            .expect("BUG: every member of the root has a count");
        if r.families.items.len() as u128 > fa {
            over.push((m.label, r.families.items.len(), fa));
        }
    }
    assert_eq!(over, Vec::new());
}

/// `g_i` (0..6) numbers given; `c6`, `c7` (6, 7) booleans given; `l` (8) a `choose` of three
/// literal lists of two names each; `p` (9) `product(l, x => x)`; `f` (10) `first(l)`; `m` (11)
/// `map(l, x => x)`; `e` (12) `last(m)`; `a` (13) `append(l, m)`; `h` (14)
/// `first(filter(a, x => c6))`; `k` (15) `choose(g0, c6 => g1)`.
fn families_forms_program() -> Program {
    let mut e = Exprs::new();
    let mut root = Vec::new();
    let mut names = Vec::new();
    for i in 0..6 {
        let g = e.intern(Node::Given(i, None));
        root.push(member(i, num_ty(), g));
        names.push(e.intern(Node::Name(i)));
    }
    for i in 6..8 {
        let g = e.intern(Node::Given(i, None));
        root.push(member(i, bool_ty(), g));
    }
    let n6 = e.intern(Node::Name(6));
    let n7 = e.intern(Node::Name(7));
    let l0 = e.intern(Node::List(vec![names[0], names[1]], Elem::Number));
    let l1 = e.intern(Node::List(vec![names[2], names[3]], Elem::Number));
    let l2 = e.intern(Node::List(vec![names[4], names[5]], Elem::Number));
    let ch = e.intern(Node::Choose(
        l0,
        vec![
            Branch {
                condition: n6,
                value: l1,
            },
            Branch {
                condition: n7,
                value: l2,
            },
        ],
        Ty::List(Elem::Number),
    ));
    root.push(member(8, Ty::List(Elem::Number), ch));
    let n8 = e.intern(Node::Name(8));
    let b0 = e.intern(Node::Binder(0));
    let p = e.intern(Node::Product(n8, b0));
    root.push(member(9, num_ty(), p));
    let f = e.intern(Node::First(n8));
    root.push(member(10, num_ty(), f));
    let m = e.intern(Node::Map(n8, b0));
    root.push(member(11, Ty::List(Elem::Number), m));
    let n11 = e.intern(Node::Name(11));
    let last = e.intern(Node::Last(n11));
    root.push(member(12, num_ty(), last));
    let a = e.intern(Node::Append(n8, n11));
    root.push(member(13, Ty::List(Elem::Number), a));
    let n13 = e.intern(Node::Name(13));
    let fl = e.intern(Node::Filter(n13, n6));
    let h = e.intern(Node::First(fl));
    root.push(member(14, num_ty(), h));
    let k = e.intern(Node::Choose(
        names[0],
        vec![Branch {
            condition: n6,
            value: names[1],
        }],
        num_ty(),
    ));
    root.push(member(15, num_ty(), k));
    program(e, vec![def(root)], Vec::new())
}

/// The families of the record of every member place of the root of `families_forms_program`, in
/// the widening world with the empty request, are at most `fa` of the planner's count of the member:
/// a `product` holds those of its body, a pick and a binder those of the elements it may take, a
/// `choose`, `append` and `filter` those of their parts, each its own place too.
#[test]
fn record_families_of_the_list_forms_within_member_counts() {
    let rows = 1;
    let program = families_forms_program();
    let annotations = evidence(&program, rows, &[]);
    let fams = member_families_of(&program, &annotations, rows);
    let prepared = planned(program, rows, &[]);
    let mut heap = Heap::new();
    let empty = request(&mut heap, &[]);
    let ctx = Ctx::new(&prepared, &empty);
    answer(ctx, &mut heap, rows);
    let roots = ctx.root_places(&mut heap);
    let depth = bound_of(ctx.program, ctx.annotations, rows) as usize;
    let mut w = World::new(ctx, Kind::Widening, rows, depth);
    let members = &prepared.program.definitions[0].members;
    let mut seen = Vec::new();
    let mut over = Vec::new();
    for (i, m) in members.iter().enumerate() {
        let r = w.record(&mut heap, roots[i]);
        let fa = fams[0]
            .iter()
            .find(|(l, _)| *l == m.label)
            .map(|(_, c)| *c)
            .expect("BUG: every member of the root has a count");
        let n = r.families.items.len();
        seen.push((m.label, n));
        if n as u128 > fa {
            over.push((m.label, n, fa));
        }
    }
    assert_eq!(over, Vec::new());
    // the product holds itself, its body at the unknown element and the twelve families of the six
    // names its elements may be (a name and its `given` each); `first` holds itself and those
    // twelve; `last` of the `map` holds itself and the thirteen of the body at the unknown element;
    // `append` itself and two names of two families each; `first` of the `filter` itself, the
    // twelve and the body of the `map`; the `choose` of numbers itself and its default and value,
    // two names
    assert_eq!(
        seen,
        vec![
            (0, 1),
            (1, 1),
            (2, 1),
            (3, 1),
            (4, 1),
            (5, 1),
            (6, 1),
            (7, 1),
            (8, 1),
            (9, 14),
            (10, 13),
            (11, 1),
            (12, 14),
            (13, 5),
            (14, 14),
            (15, 5),
        ]
    );
}

/// Each named path can reach the unknown row of a different list, even when the request
/// supplies no rows and every list has the same row definition.
#[test]
fn supplied_amount_reads_from_distinct_unknown_row_lists_fit_the_record() {
    let rows = 1;
    let lists = 4;
    let mut exprs = Exprs::new();
    let given = exprs.intern(Node::Given(0, None));
    let mut members = vec![member(
        0,
        Ty::Elem(Elem::Measure(Meas::Dimension(vec![(0, lists as i64)]))),
        given,
    )];
    for label in 1..=lists {
        let list = exprs.intern(Node::Given(label, None));
        members.push(member(label, insts_ty(1), list));
    }
    let size = num(&mut exprs, 2);
    let program = program(
        exprs,
        vec![
            def(members),
            unit_def(vec![member(0, num_ty(), size)], 0, &[0], size),
        ],
        vec![MeasureDecl::Own],
    );
    let prepared = planned(program, rows, &[(0, 0, 10)]);
    let rd = given_reads_of(&prepared.program, &prepared.annotations, rows, 0, 0);
    let run_factor = run_factors_of(&prepared.program, &prepared.annotations, rows)
        .into_iter()
        .find(|(expr, _)| *expr == given)
        .expect("BUG: the root given has a planner occurrence")
        .1;
    let mut heap = Heap::new();
    let factors = (1..=lists)
        .map(|label| (vec![l(label), p(1)], 0, 0, 1))
        .collect();
    let supplied = request(&mut heap, &[(vec![l(0)], V::Amount(2, factors))]);
    let ctx = Ctx::new(&prepared, &supplied);
    assert!(intake(ctx, &mut heap, rows));
    let root = ctx.root_places(&mut heap)[0];
    assert_eq!(root.expr, given);
    let depth = bound_of(ctx.program, ctx.annotations, rows) as usize;
    let mut world = World::new(ctx, Kind::Widening, rows, depth);
    let reads = world.record(&mut heap, root).reads.items.len() as u128;
    assert_eq!(reads, 8);
    assert!(reads <= rd);
    assert!(
        reads < run_factor,
        "given record reads {reads} distinct places, rrOne is {}, rd is {rd}",
        run_factor - 1
    );
}

/// A supplied outer row leads through an application to two inner lists. A repeated factor
/// shares its size place, while two units of the same instance read different size places.
#[test]
fn supplied_amount_reads_through_nested_rows_and_applications_fit_the_record() {
    let rows = 2;
    let mut exprs = Exprs::new();
    let given = exprs.intern(Node::Given(0, None));
    let outer = exprs.intern(Node::Given(1, None));
    let catalogue = exprs.intern(Node::Apply(2, 0, Vec::new()));
    let other = exprs.intern(Node::Given(2, None));
    let size = num(&mut exprs, 2);
    let program = program(
        exprs,
        vec![
            def(vec![
                member(
                    0,
                    Ty::Elem(Elem::Measure(Meas::Dimension(vec![(0, 5)]))),
                    given,
                ),
                member(1, insts_ty(1), outer),
            ]),
            def(vec![member(0, Ty::Elem(Elem::Inst(vec![2])), catalogue)]),
            def(vec![
                member(1, insts_ty(3), outer),
                member(2, insts_ty(3), other),
            ]),
            unit_def(Vec::new(), 0, &[0, 1], size),
        ],
        vec![MeasureDecl::Own],
    );
    let prepared = planned(program, rows, &[(0, 0, 10)]);
    let rd = given_reads_of(&prepared.program, &prepared.annotations, rows, 0, 0);
    let mut factors = Vec::new();
    for label in 1..=2 {
        for unit in 0..=1 {
            factors.push((vec![l(1), p(1), a(0), l(label), p(1)], 0, unit, 1));
        }
    }
    factors.push(factors[0].clone());
    for (row_count, expected) in [(None, 8), (Some(1), 8), (Some(0), 6)] {
        let mut entries = vec![(vec![l(0)], V::Amount(2, factors.clone()))];
        if let Some(n) = row_count {
            entries.push((vec![l(1)], V::Rows(1)));
            entries.push((vec![l(1), p(1), a(0), l(1)], V::Rows(n)));
        }
        let mut heap = Heap::new();
        let supplied = request(&mut heap, &entries);
        let ctx = Ctx::new(&prepared, &supplied);
        assert!(intake(ctx, &mut heap, rows));
        let root = ctx.root_places(&mut heap)[0];
        let depth = bound_of(ctx.program, ctx.annotations, rows) as usize;
        let mut world = World::new(ctx, Kind::Widening, rows, depth);
        let reads = world.record(&mut heap, root).reads.items.len();
        assert_eq!(reads, expected);
        assert!(reads as u128 <= rd);
    }
}

/// A root member returning its own instance makes total include its unit's synthetic size.
#[test]
fn the_synthetic_size_visited_by_reaches_fits_the_record_maximum() {
    let rows = 0;
    let mut exprs = Exprs::new();
    let own = exprs.intern(Node::SelfInstance);
    let ten = num(&mut exprs, 10);
    let root = unit_def(vec![member(0, inst_ty(0), own)], 0, &[0], ten);
    let prepared = planned(
        program(exprs, vec![root], vec![MeasureDecl::Own]),
        rows,
        &[],
    );
    let mut heap = Heap::new();
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let memo = answer(ctx, &mut heap, rows);
    let size_expr = ctx.size_of_expr(0, 0);
    let entry = memo
        .entries
        .iter()
        .find(|entry| entry.place.expr == size_expr)
        .expect("BUG: total includes the size of the unit of the returned instance")
        .place;

    drop(query(ctx, &mut heap, &memo, entry, rows));
    let depth = crate::eval::depth_limit(ctx, rows);
    let mut world = World::new(ctx, Kind::Widening, rows, depth);
    let pending = close(&mut world, &mut heap, entry, Closure::Pending);
    let reaches = close(&mut world, &mut heap, entry, Closure::Reaches);
    let size = world.id(entry);
    assert!(!pending.places.iter().any(|ids| ids.items.contains(&size)));
    assert!(reaches.places.iter().any(|ids| ids.items.contains(&size)));
    let record = world.record(&mut heap, entry);
    assert_eq!(record.reads.items.len(), 1);
    assert_eq!(world.table.place(record.reads.items[0]).expr, ten);

    let seen = room_seen_of(ctx.program, ctx.annotations, rows);
    let rrmax = seen.rrmax;
    assert_eq!(seen.rdmax, 1);
    assert_eq!(rrmax, 1);
    assert!(
        record.reads.items.len() as u128 <= rrmax,
        "Reaches visited the synthetic unit size with {} distinct read, but rrmax = {rrmax}",
        record.reads.items.len()
    );
}

#[test]
fn a_program_without_unit_rows_and_without_reads_has_zero_read_maxima() {
    let mut exprs = Exprs::new();
    let own = exprs.intern(Node::SelfInstance);
    let root = def(vec![member(0, inst_ty(0), own)]);
    let prepared = planned(program(exprs, vec![root], Vec::new()), 0, &[]);
    let seen = room_seen_of(&prepared.program, &prepared.annotations, 0);
    assert_eq!(seen.rrmax, 0);
    assert_eq!(seen.rdmax, 0);
}

/// Two reached roots lead to the same unit site through a list with an empty fallback.
#[test]
fn global_swap_below_an_unread_list() {
    let rows = 2;
    let mut e = Exprs::new();
    let a = e.intern(Node::Given(0, None));
    let b = e.intern(Node::Given(1, None));
    let amount = e.intern(Node::Given(2, None));
    let empty = e.intern(Node::List(Vec::new(), Elem::Inst(vec![2])));
    let inner = e.intern(Node::Given(0, Some(empty)));
    let size = num(&mut e, 10);
    let prepared = planned(
        program(
            e,
            vec![
                def(vec![
                    member(0, insts_ty(1), a),
                    member(1, insts_ty(1), b),
                    member(2, amount_ty(), amount),
                ]),
                def(vec![member(0, insts_ty(2), inner)]),
                unit_def(Vec::new(), 0, &[0], size),
            ],
            vec![MeasureDecl::Own],
        ),
        rows,
        &[(0, 2, 60)],
    );
    let mut heap = Heap::new();
    let req = Request::new();
    let ctx = Ctx::new(&prepared, &req);
    let memo = answer(ctx, &mut heap, rows);
    let place = ctx.root_places(&mut heap)[2];
    let (needed, known) = query(ctx, &mut heap, &memo, place, rows);
    for label in 0..=2 {
        assert!(needed.spells(&[l(label)]));
        assert!(!known.spells(&[l(label)]));
    }
    for label in 0..=1 {
        let below = [l(label), p(1), l(0)];
        assert!(!needed.spells(&below));
        // The global read consults this fallback key even though it reaches no size.
        assert!(known.spells(&below));
    }
}

/// A mortgage deduction of zero has the same value as the default. Only the
/// selected branch depends on the deduction schedule, even when another
/// requested rule has already read that schedule into the same memo.
#[test]
fn history_follows_the_consumers_reads_even_when_the_values_agree() {
    use crate::eval::cells::{instance_definition, path_push};
    use crate::eval::explain;

    let mut exprs = Exprs::new();
    let mortgage = exprs.intern(Node::Given(0, None));
    let eligible = exprs.intern(Node::Name(0));
    let zero = num(&mut exprs, 0);
    let schedule = exprs.intern(Node::Apply(1, 0, vec![]));
    let rate = exprs.intern(Node::Project(schedule, 0, vec![1], num_ty()));
    let rate_read = exprs.intern(Node::Name(1));
    let deduction = exprs.intern(Node::Choose(
        zero,
        vec![Branch {
            condition: eligible,
            value: rate_read,
        }],
        num_ty(),
    ));
    let taxpayer = def(vec![
        member(0, bool_ty(), mortgage),
        member(1, num_ty(), rate),
        member(2, num_ty(), deduction),
    ]);
    let rates = def(vec![member(0, num_ty(), zero)]);
    let prepared = planned(program(exprs, vec![taxpayer, rates], vec![]), 0, &[]);

    for supplied in [Some(false), Some(true), None, Some(false)] {
        let mut heap = Heap::new();
        let mut input = Request::new();
        if let Some(value) = supplied {
            let key = path_push(&mut heap, 0, l(0));
            let id = input.add(ReqVal::Bool(value));
            input.supply(key, id);
        }
        let ctx = Ctx::new(&prepared, &input);
        let memo = answer(ctx, &mut heap, 0);
        let roots = ctx.root_places(&mut heap);
        let direct = explain(ctx, &mut heap, &memo, roots[1]);
        let conditional = explain(ctx, &mut heap, &memo, roots[2]);
        let reads_schedule = |entry: &crate::eval::outcome::Explained| {
            let instance = frame_instance(&heap, entry.place.frame);
            instance_definition(&heap, instance) == 1
        };
        assert!(direct.iter().any(reads_schedule));
        assert_eq!(
            conditional.iter().any(reads_schedule),
            supplied == Some(true)
        );
        let result = outcome_at(&memo, roots[2]);
        if supplied.is_some() {
            assert!(matches!(result, Outcome::Val(_)));
            assert!(same_outcome(result, outcome_at(&memo, roots[1])));
        } else {
            let missing = present_keys(&heap, result);
            assert_eq!(missing.len(), 1);
            assert!(same_key(&missing[0], &[l(0)]));
        }
    }
}

#[test]
fn intake_checks_every_enclosing_row_without_adding_paths() {
    let mut exprs = Exprs::new();
    let staff = exprs.intern(Node::Given(1, None));
    let payments = exprs.intern(Node::Given(2, None));
    let amount = exprs.intern(Node::Given(3, None));
    let payroll = program(
        exprs,
        vec![
            def(vec![member(1, insts_ty(1), staff)]),
            def(vec![member(2, insts_ty(2), payments)]),
            def(vec![member(3, num_ty(), amount)]),
        ],
        Vec::new(),
    );
    let prepared = planned(payroll, 4, &[]);
    for (employee, payment, accepted) in [
        (1, 1, true),
        (2, 2, true),
        (0, 1, false),
        (3, 1, false),
        (1, 0, false),
        (1, 3, false),
    ] {
        let mut heap = Heap::new();
        let data = request(
            &mut heap,
            &[
                (vec![l(1), p(employee), l(2), p(payment), l(3)], V::Num(80)),
                (vec![l(1), p(employee), l(2)], V::Rows(2)),
                (vec![l(1)], V::Rows(2)),
            ],
        );
        let paths = heap.cells.len();
        assert_eq!(intake(Ctx::new(&prepared, &data), &mut heap, 4), accepted);
        assert_eq!(heap.cells.len(), paths);
    }
}

#[test]
fn squared_unit_uses_its_irrational_size() {
    let mut e = Exprs::new();
    let me = e.intern(Node::SelfInstance);
    let two = num(&mut e, 2);
    let size = e.intern(Node::Prim(Op::Sqrt, vec![two]));
    let area = e.intern(Node::Unit(vec![Factor {
        instance: me,
        measure: 0,
        unit: 0,
        exponent: 2,
    }]));
    let ty = Ty::Elem(Elem::Measure(Meas::Dimension(vec![(0, 2)])));
    let mut root = unit_def(vec![member(0, ty, area)], 0, &[0], size);
    root.tables[0].rows.push(UnitRow {
        name: 1,
        size: num(&mut e, 1),
    });
    let prepared = planned(program(e, vec![root], vec![MeasureDecl::Own]), 0, &[]);
    let mut heap = Heap::new();
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let memo = answer(ctx, &mut heap, 0);
    let root = ctx.root_places(&mut heap)[0];
    let Outcome::Val(id) = outcome_at(&memo, root) else {
        panic!("expected an area");
    };
    let Cell::Amount(n, crate::eval::heap::Measure::Dimension(d)) = heap.cells[*id] else {
        panic!("expected a rational area");
    };
    assert_eq!(heap.dims_of(d), &[(0, 2)]);
    assert!(rationals::same(&heap.rational(n), &rationals::from_i64(2)));
    let size_entry = memo
        .entries
        .iter()
        .find(|e| e.place.expr == size)
        .expect("unit size");
    let Outcome::Val(id) = size_entry.outcome else {
        panic!("expected a size");
    };
    assert!(matches!(heap.cells[id], Cell::Radical(..)));
}

#[test]
fn amount_over_root_unit_at_exact_limit() {
    let mut e = Exprs::new();
    let me = e.intern(Node::SelfInstance);
    let two = num(&mut e, 2);
    let size = e.intern(Node::Prim(Op::Sqrt, vec![two]));
    let unit = e.intern(Node::Unit(vec![Factor {
        instance: me,
        measure: 0,
        unit: 0,
        exponent: 1,
    }]));
    let rationals::Exact::Value(n) =
        rationals::power(&rationals::from_i64(2), &rationals::from_i64(32767))
    else {
        panic!("2^32767 fits the exact limit");
    };
    let literal = e.intern(Node::Number(n.clone()));
    let scaled = e.intern(Node::Prim(Op::Mul, vec![literal, unit]));
    let quotient = e.intern(Node::Prim(Op::Div, vec![scaled, unit]));
    let mut root = unit_def(vec![member(0, num_ty(), quotient)], 0, &[0], size);
    root.tables[0].rows.push(UnitRow {
        name: 1,
        size: num(&mut e, 1),
    });
    let prepared = planned(program(e, vec![root], vec![MeasureDecl::Own]), 0, &[]);
    let mut heap = Heap::new();
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let memo = answer(ctx, &mut heap, 0);
    let root = ctx.root_places(&mut heap)[0];
    for expr in [unit, scaled] {
        let entry = memo.entries.iter().find(|e| e.place.expr == expr).unwrap();
        let Outcome::Val(id) = entry.outcome else {
            panic!("expected an exact unit and product");
        };
        assert!(matches!(heap.cells[id], Cell::Radical(..)));
    }
    let id = match outcome_at(&memo, root) {
        Outcome::Val(id) => *id,
        Outcome::Violation(sources) => {
            for source in heap.sources_of(*sources) {
                if let Cell::Source(_, Req::PrecisionEnough(Op::Div, _)) = heap.cells[*source] {
                    panic!("division by the same root exhausted precision");
                }
            }
            panic!("unexpected violation");
        }
    };
    let Cell::Num(q) = heap.cells[id] else {
        panic!("expected the original rational");
    };
    assert!(rationals::same(&heap.rational(q), &n));
}

#[test]
fn list_fallback_requires_a_reachable_unbound_site() {
    use crate::plan::missing_list_fallback;

    for (second_call, via_row, expected) in [
        (false, false, None),
        (true, false, Some((1, 7))),
        (false, true, Some((1, 7))),
    ] {
        let mut exprs = Exprs::new();
        let data = exprs.intern(Node::Given(7, None));
        let empty = exprs.intern(Node::List(Vec::new(), Elem::Number));
        let bound = exprs.intern(Node::Apply(
            1,
            20,
            vec![Argument {
                label: 7,
                expr: empty,
            }],
        ));
        let free = exprs.intern(Node::Apply(1, 21, vec![]));
        let mut root = vec![member(1, Ty::Elem(Elem::Inst(vec![1])), bound)];
        if second_call {
            root.push(member(2, Ty::Elem(Elem::Inst(vec![1])), free));
        }
        if via_row {
            let rows = exprs.intern(Node::List(Vec::new(), Elem::Inst(vec![1])));
            let team = exprs.intern(Node::Given(3, Some(rows)));
            root.push(member(3, insts_ty(1), team));
        }
        let p = program(
            exprs,
            vec![
                def(root),
                def(vec![member(7, Ty::List(Elem::Number), data)]),
                def(vec![member(4, Ty::Elem(Elem::Inst(vec![1])), free)]),
            ],
            vec![],
        );
        let a = evidence(&p, 2, &[]);
        assert_eq!(missing_list_fallback(&p, &a), expected);
    }
}
