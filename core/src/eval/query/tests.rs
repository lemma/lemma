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
    Branch, Definition, Exprs, Factor, MeasureDecl, Member, Node, Program, Table, UnitRow,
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
use crate::plan::reports::{Limits, Reason, Report, Spot};
use crate::plan::scope::{copy_scope, push_scope};
use crate::plan::typing::{least_type, typed_as, Scope};
use crate::plan::{ann_rank, bound_of, member_ann, plan, unit_rank, AnnRef};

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

/// Design L.5: deciding an operator over one concrete list is `O(n)`, and `many_program` has a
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

/// `and` over 40 `given`s that may each be `present` (design B.2: a junction is a left-to-right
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

/// The program of room_design section 5: the root (0) has `items` (0), instances of 1, and `r` (1),
/// `map(items, x => x.m)`. The item (1) has `kids` (0) and `kids2` (1), rows of 1, `c1` (2) and
/// `c2` (3), booleans, and `m` (4), `choose(c1: self, c2: first(kids).m, else first(kids2).m)`: the
/// record of `m` may hold `2^N - 1` instances.
fn section5_program() -> Program {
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

/// The room of the section 5 program grows with the rows: it is planned up to four rows, and from
/// five on it is rejected for its room alone.
#[test]
fn the_room_rejects_records_that_grow_with_the_rows() {
    for rows in [1usize, 2, 3, 4, 5, 6, 10] {
        let program = section5_program();
        let a = evidence(&program, rows, &[]);
        let found = plan(&program, &a, &limits(rows));
        if rows <= 4 {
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
