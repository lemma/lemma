//! `query` and `required` of the crate (`eval::query`, `eval::required`) against the Lean definitions, on
//! planned programs and requests that the plan accepts (`Setup`).
//!
//! The evidence of each program is made by `Making`: ranks and layers raised
//! until every premise of the plan holds, and the program is planned with it. `SourceDemand`, `Known`
//! and `RequiredByForm` (`Query.lean`) are then computed by brute force:
//!
//! * `Pending` and `Reaches` as the closures of the reads of the records of the world at concrete
//!   places (`machine::tests::brute_close`), and the keys of the `given`s they meet;
//! * `Consults` from the `given`s reached: the key of each, and the rows that a value of its shape
//!   may name (`ReqVal.RowKey`): those of the values the request supplies at a key it matches, and,
//!   when a key it matches is not supplied, those of every unit of a site of a lower rank than the
//!   member, when an integer combination of their measures is its dimension (found among small
//!   coefficients);
//! * `RequiredByForm` as the least fixpoint of its rules (`machine::tests::brute_required`).
//!
//! The keys are every key over an alphabet up to a length, and the key graphs must spell exactly
//! those that the definitions hold. On each request the theorems Done and Unavoidable are checked
//! at every place, and Covering and Irrelevance against requests that extend it or agree with it.

use crate::eval::cells::{
    frame_instance, instance_argument, instance_definition, instance_path, path_of_prefix,
    path_segments,
};
use crate::eval::context::{Ctx, Prepared};
use crate::eval::heap::{Cell, Heap, Req, Seg};
use crate::eval::outcome::{Memo, Outcome, Place};
use crate::eval::query::graph::tests::{all_keys, key_matches, show};
use crate::eval::query::graph::{key_of_fallback, open_graph};
use crate::eval::query::machine::tests::{brute_close, brute_required, required_ks, same_ks, Ks};
use crate::eval::query::machine::{close, Closure};
use crate::eval::query::world::{Kind, World};
use crate::eval::request::{ReqFactor, ReqVal, Request};
use crate::eval::{intake, query, required, total};
use crate::ir::annotations::{AnnNode, Annotations, MemberAnn, SizeAnn, UnitRank};
use crate::ir::program::{
    Argument, Branch, Definition, Exprs, Factor, MeasureDecl, Member, Node, Program, Table, UnitRow,
};
use crate::ir::syntax::{Direction, Elem, KeyPart, Meas, Op, Part, RangeOf, Ty};
use crate::math::rationals;
use crate::plan::occurrences::{body_op, node_parts};
use crate::plan::reports::{Reason, Rejection, Report, Spot};
use crate::plan::scope::{copy_scope, push_scope};
use crate::plan::typing::{least_type, typed_as, Scope};
use crate::plan::{ann_rank, member_ann, missing_list_fallback, plan, unit_rank};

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
    occs: Vec<Occ>,
    /// (definition, label, occurrence of the root).
    members: Vec<(usize, usize, usize)>,
    /// (definition, measure, unit, occurrence of the root), and alike the ranks of the units.
    sizes: Vec<(usize, usize, usize, usize)>,
    units: Vec<(usize, usize, usize, usize)>,
    rank: Vec<(usize, usize)>,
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

impl<'p> Making<'p> {
    fn new(program: &'p Program) -> Making<'p> {
        let mut m = Making {
            program,
            occs: Vec::new(),
            members: Vec::new(),
            sizes: Vec::new(),
            units: Vec::new(),
            rank: Vec::new(),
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

    fn annotations(&self) -> Annotations {
        let n = self.occs.len();
        let node_of = |t: usize| n - 1 - t;
        let mut nodes = Vec::new();
        for f in 0..n {
            let t = n - 1 - f;
            nodes.push(AnnNode {
                rank: self.rank[t].0,
                layer: self.rank[t].1,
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

/// The evidence of a program, with the least ranks `floors` of members.
fn evidence(program: &Program, floors: &[(usize, usize, usize)]) -> Annotations {
    let mut m = Making::new(program);
    m.rank_all(floors);
    m.annotations()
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
        Reason::FactorOutOfRange => "FactorOutOfRange",
        Reason::FactorExponentZero => "FactorExponentZero",
        Reason::MeasureCycle => "MeasureCycle",
        Reason::DimensionEmpty => "DimensionEmpty",
        Reason::DimensionTooLarge => "DimensionTooLarge",
        Reason::OwnNotLinked => "OwnNotLinked",
        Reason::DeclaredTypeNotWellFormed => "DeclaredTypeNotWellFormed",
        Reason::RowMemberType => "RowMemberType",
        Reason::RowArguments => "RowArguments",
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
    };
    format!("{}: {}", spot, reason)
}

/// A program planned with its evidence.
pub(super) fn planned(program: Program, floors: &[(usize, usize, usize)]) -> Prepared {
    let a = evidence(&program, floors);
    if let Err(reports) = plan(&program, &a).expect("BUG: the machine has room for the program") {
        let texts: Vec<String> = reports.iter().map(report_text).collect();
        panic!("the program is planned, not: {}", texts.join("; "));
    }
    assert!(
        matches!(missing_list_fallback(&program, &a), Ok(None)),
        "a list that a request may supply has a fallback"
    );
    Prepared::new(program, a).expect("BUG: the machine has room for the program")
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
        row_arguments: Vec::new(),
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

/// The `given` of the label `label` of a list of `elem`, with the empty list as its fallback: a list
/// that a request may supply has one (`ListsNeverMissing`).
fn given_list(e: &mut Exprs, label: usize, elem: Elem) -> usize {
    let empty = e.intern(Node::List(Vec::new(), elem));
    e.intern(Node::Given(label, Some(empty)))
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

/// Recursive rows. The root: `items` (0), instances of 1, and `total` (1), the sum of
/// the `total`s of the rows. The row: `rows` (0), rows of 1, `v` (1) a number (with the fallback
/// 3 when `fallback`), and `total` (2), `v` plus the sum of the `total`s of its rows.
fn rows_program(fallback: bool) -> Program {
    let mut e = Exprs::new();
    let three = num(&mut e, 3);
    let list = given_list(&mut e, 0, Elem::Inst(vec![1]));
    let below = given_list(&mut e, 0, Elem::Row(1));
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
                member(0, rows_ty(1), below),
                member(1, num_ty(), v),
                member(2, num_ty(), row_total),
            ]),
        ],
        Vec::new(),
    )
}

/// A unit of the row of `amount_program`: its measure, its name, and the factors `(measure, unit,
/// exponent)` of its size (none for a size that is a number).
type UnitDecl = (usize, usize, Vec<(usize, usize, i64)>);

/// Amounts. The root: `g` (0), a `given` amount of the dimension of the measure 0, and `parts` (1),
/// instances of 1; with `compare`, also `x` (2), the amount 2 of the first unit of `units` of the
/// first part, `h` (4), a `given` amount like `g`, and `more` (3), whether `g` and `h` together are
/// more than `x`.
///
/// The row has the units `(measure, unit, factors)` of `units`: of the size 10 when `factors` is
/// empty, else (a unit of a derived measure) 10 times the unit of the factors `(measure, unit,
/// exponent)` of the row itself.
fn amount_program(measures: Vec<MeasureDecl>, units: &[UnitDecl], compare: bool) -> Program {
    let mut e = Exprs::new();
    let ten = num(&mut e, 10);
    let me = e.intern(Node::SelfInstance);
    let g = e.intern(Node::Given(0, None));
    let parts = given_list(&mut e, 1, Elem::Inst(vec![1]));
    let mut root = vec![member(0, amount_ty(), g), member(1, insts_ty(1), parts)];
    if compare {
        let name1 = e.intern(Node::Name(1));
        let first = e.intern(Node::First(name1));
        let x = amount(&mut e, 2, first, units[0].0, units[0].1);
        let name0 = e.intern(Node::Name(0));
        let name2 = e.intern(Node::Name(2));
        let h = e.intern(Node::Given(4, None));
        let name4 = e.intern(Node::Name(4));
        let both = e.intern(Node::Prim(Op::Add, vec![name0, name4]));
        let more = e.intern(Node::Prim(Op::Gt, vec![both, name2]));
        root.push(member(2, amount_ty(), x));
        root.push(member(3, bool_ty(), more));
        root.push(member(4, amount_ty(), h));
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
    let rows = given_list(&mut e, 0, Elem::Inst(vec![1]));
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
                member(0, insts_ty(1), rows),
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
/// `list [r, r]`. The applied definition has the key `k` (0) and `j` (1), numbers.
fn twice_program() -> Program {
    let mut e = Exprs::new();
    let ga = given_list(&mut e, 0, Elem::Number);
    let gk = e.intern(Node::Given(0, None));
    let gj = e.intern(Node::Given(1, None));
    let name0 = e.intern(Node::Name(0));
    let name1 = e.intern(Node::Name(1));
    let name3 = e.intern(Node::Name(3));
    let both = e.intern(Node::Append(name0, name0));
    let head = e.intern(Node::First(name1));
    let r = e.intern(Node::Apply(1, 0, Vec::new()));
    let pair = e.intern(Node::List(vec![name3, name3], Elem::Inst(vec![1])));
    let twice = e.intern(Node::Index(pair));
    let keyed = Ty::Keyed(
        vec![1],
        vec![KeyPart::Plain(Part::Number), KeyPart::Plain(Part::Number)],
    );
    let applied = Definition {
        members: vec![member(0, num_ty(), gk), member(1, num_ty(), gj)],
        key: vec![0, 1],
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

/// The root has `a` (0) and `b` (1), lists of instances of 1; the instance is `unit_row`.
fn two_lists_program() -> Program {
    let mut e = Exprs::new();
    let ga = given_list(&mut e, 0, Elem::Inst(vec![1]));
    let gb = given_list(&mut e, 1, Elem::Inst(vec![1]));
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

/// The root has `a` (0) and `c` (1), lists of instances of 1; the definition 1 has `b` (0), instances
/// of 2; the definition 2 is `unit_row`.
fn nested_lists_program() -> Program {
    let mut e = Exprs::new();
    let ga = given_list(&mut e, 0, Elem::Inst(vec![1]));
    let gc = given_list(&mut e, 1, Elem::Inst(vec![1]));
    let gb = given_list(&mut e, 0, Elem::Inst(vec![2]));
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

/// `SuppliedFamilyCex`: the root has the units 0 and 2 of the measure 0 whose sizes are `s` (1) and
/// `s2` (3), numbers, beside a unit (1) of the constant size 10 that links the measure, `gl` (0), a
/// list of amounts, and `sum` (2), the sum of `gl`.
fn family_program() -> Program {
    let mut e = Exprs::new();
    let ten = num(&mut e, 10);
    let gl = given_list(&mut e, 0, Elem::Measure(dim()));
    let gs = e.intern(Node::Given(1, None));
    let size = e.intern(Node::Name(1));
    let gs2 = e.intern(Node::Given(3, None));
    let size2 = e.intern(Node::Name(3));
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
                member(3, num_ty(), gs2),
            ],
            key: Vec::new(),
            tables: vec![Table {
                measure: 0,
                rows: vec![
                    UnitRow { name: 0, size },
                    UnitRow { name: 1, size: ten },
                    UnitRow {
                        name: 2,
                        size: size2,
                    },
                ],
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
    let rows = given_list(&mut e, 0, Elem::Row(0));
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

/// The key of some parts.
fn path_of(heap: &mut Heap, segs: &[Seg]) -> usize {
    path_of_prefix(heap, segs, segs.len())
}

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
/// that ends at a label followed by a position.
fn row_keys(path: &[Seg], out: &mut Vec<Vec<Seg>>) {
    for i in 0..path.len().saturating_sub(1) {
        if matches!(path[i], Seg::Label(_)) && matches!(path[i + 1], Seg::Position(_)) {
            let k = path[..=i].to_vec();
            if !holds(out, &k) {
                out.push(k);
            }
        }
    }
}

/// `ReqVal.RowKey` of a supplied value.
fn value_row_keys(heap: &Heap, request: &Request, v: usize, out: &mut Vec<Vec<Seg>>) {
    let mut stack = vec![v];
    while let Some(x) = stack.pop() {
        match &request.values[x] {
            ReqVal::Amount(_, fs) => {
                for f in fs {
                    row_keys(&path_segments(heap, f.path), out);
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
            Some(v) => value_row_keys(heap, ctx.request, v, &mut out),
            None => open = !g.fallback,
        }
        for &(k, _) in &ctx.request.entries {
            let segs = path_segments(heap, k);
            if !same_key(&segs, &g.key) && key_matches(&g.key, &segs) {
                let v = ctx.request.lookup(k).expect("an entry is supplied");
                value_row_keys(heap, ctx.request, v, &mut out);
            }
        }
        if open {
            let rank = ann_rank(ctx.annotations, member_ann(ctx.annotations, g.d, g.l));
            let units = nameable(ctx.program, ctx.annotations, &site_defs, rank, &target);
            for (path, dd) in sites {
                if units.iter().any(|u| u.0 == *dd) {
                    row_keys(path, &mut out);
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
    open: usize,
    known: usize,
    required: usize,
    present: usize,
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
fn answer(ctx: Ctx, heap: &mut Heap) -> Memo {
    assert!(intake(ctx, heap), "the plan accepts the request");
    total(ctx, heap).unwrap()
}

fn outcome_at(memo: &Memo, place: Place) -> &Outcome {
    let i = memo
        .index_of(place)
        .expect("a place of the answer has an entry");
    &memo.entries[i].outcome
}

/// The runs of the abstract step at every place of a world are, in every round that computes it, at
/// most one more than the places its record reads. A run ends `Err(q)` only for a place `q` with no set yet, which has its set before
/// the next run, and no place errs twice.
fn check_runs(w: &World) {
    for id in 0..w.table.len() {
        let runs = w.runs_at[id];
        if runs == 0 {
            continue;
        }
        let reads = w.reads_of(id).len();
        assert!(runs <= 1 + reads, "place {id}: {runs} runs, {reads} reads");
    }
}

/// `query` and `required` at the places of the answer of `total` for a request (at most `most` of
/// them) against the brute force, and Done and Unavoidable there.
fn check_request(
    prepared: &Prepared,
    heap: &mut Heap,
    request: &Request,
    space: &Space,
    most: usize,
) -> Counts {
    let ctx = Ctx::new(prepared, request);
    let memo = answer(ctx, heap);
    let mut w = World::new(ctx, Kind::Widening);
    let nothing = Request::new();
    let accepting = Ctx::new(prepared, &nothing);
    let mut wa = World::new(accepting, Kind::Accepting);
    let mut counts = Counts::default();
    for place in places_of(ctx, heap, &memo, most) {
        let at = format!("place (frame {}, expr {})", place.frame, place.expr);
        let (open, known) = query(ctx, heap, &memo, place).unwrap();
        let m = required_ks(required(ctx, heap, &memo, place).unwrap());
        let pending = brute_close(&mut w, heap, place, Closure::Pending);
        let raw = close(&mut w, heap, place, Closure::Pending).unwrap();
        let sources = open_graph(heap, &raw).unwrap();
        let selected = if pending.is_empty()
            || matches!(brute_required(&mut w, heap, place), Ks::All)
        {
            Vec::new()
        } else if matches!(&ctx.program.exprs.nodes[place.expr], Node::Choose(_, arms, _) if arms.len() == 1)
        {
            let mut ids = Vec::new();
            for id in w.reads_of(pending[0]).items {
                let read = w.table.place(id);
                if !matches!(brute_required(&mut w, heap, read), Ks::All) {
                    ids.extend(brute_close(&mut w, heap, read, Closure::Pending));
                }
            }
            ids
        } else {
            pending.clone()
        };
        let viable = given_keys(&mut w, heap, &selected);
        let reaches = brute_close(&mut w, heap, place, Closure::Reaches);
        let mut pg = given_keys(&mut w, heap, &pending);
        pg.retain(|g| !g.fallback);
        let rg = given_keys(&mut w, heap, &reaches);
        let consulted = consulted_rows(ctx, heap, &rg, &space.sites);
        for k in &space.keys {
            let id = path_of(heap, k);
            let supplied = request.lookup(id).is_some();
            let raw_open = !supplied && pg.iter().any(|g| key_matches(&g.key, k));
            assert_eq!(sources.spells(k), raw_open, "source, {} {}", at, show(k));
            let b_open = !supplied && viable.iter().any(|g| !g.fallback && key_matches(&g.key, k));
            let b_reach = rg.iter().any(|g| key_matches(&g.key, k)) || holds(&consulted, k);
            let b_known = b_reach && (supplied || key_of_fallback(ctx, heap, &mut w.paths, id));
            assert_eq!(open.spells(k), b_open, "open, {} {}", at, show(k));
            assert_eq!(known.spells(k), b_known, "known, {} {}", at, show(k));
            counts.open += b_open as usize;
            counts.known += b_known as usize;
        }
        let b = brute_required(&mut wa, heap, place);
        assert!(
            same_ks(&m, &b),
            "required {:?}, brute force {:?}, {}",
            m,
            b,
            at
        );
        let outcome = outcome_at(&memo, place);
        // The full source closure is empty exactly when no present source remains.
        let mut none_open = true;
        for g in &pg {
            let id = path_of(heap, &g.key);
            none_open &= !has_zero(&g.key) && request.lookup(id).is_some();
        }
        assert_eq!(none_open, !has_present(heap, outcome), "done, {}", at);
        // Unavoidable: a required key that the request leaves unsupplied leaves no value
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
        counts.required += match &m {
            Ks::All => 1,
            Ks::Keys(ks) => ks.len(),
        };
        counts.present += has_present(heap, outcome) as usize;
        counts.places += 1;
    }
    check_runs(&w);
    check_runs(&wa);
    counts
}

/// Covering: under an extension `wider` of `request`, every `present` source of the answer for a
/// place of both answers names a key of the earlier `open`. The sources checked.
fn check_covering(
    prepared: &Prepared,
    heap: &mut Heap,
    request: &Request,
    wider: &Request,
) -> usize {
    let ctx = Ctx::new(prepared, request);
    let wide = Ctx::new(prepared, wider);
    let memo = answer(ctx, heap);
    let memo_w = answer(wide, heap);
    let mut checked = 0;
    for e in &memo_w.entries {
        if memo.index_of(e.place).is_none() {
            continue;
        }
        let keys = present_keys(heap, &e.outcome);
        if keys.is_empty() {
            continue;
        }
        let (open, _) = query(ctx, heap, &memo, e.place).unwrap();
        for k in keys {
            assert!(open.spells(&k), "covering: {} is open", show(&k));
            checked += 1;
        }
    }
    checked
}

/// Irrelevance: a request `other` that differs from `request` only at the keys `changed` gives
/// every place whose `open` and `known` hold none of them the same outcome. The places checked.
fn check_irrelevance(
    prepared: &Prepared,
    heap: &mut Heap,
    request: &Request,
    other: &Request,
    changed: &[Vec<Seg>],
) -> usize {
    let ctx = Ctx::new(prepared, request);
    let ctx_o = Ctx::new(prepared, other);
    let memo = answer(ctx, heap);
    let memo_o = answer(ctx_o, heap);
    let mut checked = 0;
    for e in &memo.entries {
        let i = match memo_o.index_of(e.place) {
            Some(i) => i,
            None => continue,
        };
        let (open, known) = query(ctx, heap, &memo, e.place).unwrap();
        if changed.iter().all(|k| !open.spells(k) && !known.spells(k)) {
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
        let prepared = planned(rows_program(fallback), &[]);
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
            let c = check_request(&prepared, &mut heap, r, &sp, 80);
            total_counts.places += c.places;
            total_counts.open += c.open;
            total_counts.known += c.known;
            total_counts.required += c.required;
            total_counts.present += c.present;
        }
        assert_eq!(total_counts.open > 0, !fallback);
        assert_eq!(total_counts.required > 0, !fallback);
        assert!(total_counts.known > 0);
        // an extension supplies `v` of the second row; that of the row below it stays missing
        let wider = request(
            &mut heap,
            &[
                (vec![l(0)], V::Rows(2)),
                (vec![l(0), p(1), l(1)], V::Num(7)),
                (vec![l(0), p(1), l(0)], V::Rows(0)),
                (vec![l(0), p(2), l(0)], V::Rows(1)),
                (vec![l(0), p(2), l(1)], V::Num(5)),
            ],
        );
        let covered = check_covering(&prepared, &mut heap, &partly, &wider);
        assert_eq!(covered > 0, !fallback);
        let changed = vec![vec![l(0), p(2), l(1)]];
        assert!(check_irrelevance(&prepared, &mut heap, &more, &full, &changed) > 0);
        // a place the request supplies needs nothing
        let ctx = Ctx::new(&prepared, &partly);
        let memo = answer(ctx, &mut heap);
        let v1 = given_place(&heap, &prepared, &memo, &[l(0), p(1)], 1);
        let (open, known) = query(ctx, &mut heap, &memo, v1).unwrap();
        for k in &sp.keys {
            assert!(!open.spells(k), "a supplied place needs {}", show(k));
        }
        assert!(known.spells(&[l(0), p(1), l(1)]));
        // the root total: by hand
        let roots = ctx.root_places(&mut heap);
        let (open, known) = query(ctx, &mut heap, &memo, roots[1]).unwrap();
        let initial_ctx = Ctx::new(&prepared, &empty);
        let initial = answer(initial_ctx, &mut heap);
        assert!(initial.index_of(v1).is_none());
        let (initial_open, initial_known) =
            query(initial_ctx, &mut heap, &initial, roots[1]).unwrap();
        for position in [1, 2] {
            let key = [l(0), p(position), l(1)];
            assert!(!initial_open.spells(&key));
            assert!(!initial_known.spells(&key));
        }
        assert!(initial_known.spells(&[l(0)]));
        let deepest = [l(0), p(2), l(0), p(1), l(0)];
        assert!(!open.spells(&deepest));
        assert!(known.spells(&deepest));
        assert_eq!(open.spells(&[l(0), p(2), l(0), p(1), l(1)]), !fallback);
        assert_eq!(open.spells(&[l(0), p(2), l(1)]), !fallback);
        assert_eq!(known.spells(&[l(0), p(2), l(1)]), fallback);
        assert!(known.spells(&[l(0), p(1), l(1)]));
        assert!(!open.spells(&[l(0)]));
    }
}

#[test]
fn amounts_consult_the_rows_of_the_units_they_may_name() {
    let alphabet = [l(0), l(1), l(2), l(3), l(4), p(1), p(2)];
    // the dimension of `g` is that of a unit; then also that of a unit and of units of derived
    // measures of 4 and 3 times it; and last out of the span of the units of another measure and of
    // a derived measure of 2 times it
    let cases: Vec<(Vec<MeasureDecl>, Vec<UnitDecl>, bool)> = vec![
        (vec![MeasureDecl::Own], vec![(0, 0, Vec::new())], true),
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
        ),
        (
            vec![
                MeasureDecl::Own,
                MeasureDecl::Own,
                MeasureDecl::Derived(vec![(1, 2)]),
            ],
            vec![(1, 0, Vec::new()), (2, 0, vec![(1, 0, 2)])],
            false,
        ),
    ];
    for (i, (measures, units, compare)) in cases.into_iter().enumerate() {
        let consults = i < 2;
        let floors: &[(usize, usize, usize)] = if compare {
            &[(0, 0, 60), (0, 4, 60)]
        } else {
            &[(0, 0, 60)]
        };
        let prepared = planned(amount_program(measures, &units, compare), floors);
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
            let c = check_request(&prepared, &mut heap, r, &sp, 60);
            assert!(c.places > 0);
        }
        // `g` consults the rows of its units exactly when its dimension is in their span
        let ctx = Ctx::new(&prepared, &empty);
        let memo = answer(ctx, &mut heap);
        let roots = ctx.root_places(&mut heap);
        let (open, known) = query(ctx, &mut heap, &memo, roots[0]).unwrap();
        assert!(open.spells(&[l(0)]));
        assert_eq!(known.spells(&[l(1)]), consults);
        if compare {
            // an extension supplies `g`; `h` stays missing
            assert!(check_covering(&prepared, &mut heap, &rows_only, &named) > 0);
        }
    }
}

#[test]
fn an_index_and_a_lookup_with_known_and_unknown_keys() {
    let prepared = planned(index_program(), &[]);
    let mut heap = Heap::new();
    // A key alone cannot create a row in a list whose fallback is empty.
    let no_rows = Request::new();
    let ctx = Ctx::new(&prepared, &no_rows);
    let memo = answer(ctx, &mut heap);
    let hit = ctx.root_places(&mut heap)[3];
    assert!(has_present(&heap, outcome_at(&memo, hit)));
    let (open, known) = query(ctx, &mut heap, &memo, hit).unwrap();
    assert!(!open.spells(&[l(2)]));
    assert!(known.spells(&[l(0)]));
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
        let c = check_request(&prepared, &mut heap, r, &sp, 80);
        assert!(c.places > 0);
    }
    // an extension supplies `q`; the key of the second row stays missing
    let without_q = request(
        &mut heap,
        &[
            (vec![l(0)], V::Rows(2)),
            (vec![l(0), p(1), l(0)], V::Num(1)),
        ],
    );
    assert!(check_covering(&prepared, &mut heap, &without_q, &partly) > 0);
    let changed = vec![vec![l(0), p(2), l(0)]];
    check_irrelevance(&prepared, &mut heap, &full, &other, &changed);
    // the lookup needs the unknown key of the second row
    let ctx = Ctx::new(&prepared, &partly);
    let memo = answer(ctx, &mut heap);
    let roots = ctx.root_places(&mut heap);
    let (open, known) = query(ctx, &mut heap, &memo, roots[3]).unwrap();
    assert!(open.spells(&[l(0), p(2), l(0)]));
    assert!(known.spells(&[l(2)]));
    assert!(known.spells(&[l(0), p(1), l(0)]));
}

#[test]
fn filter_and_sort_over_many_unknown_keys() {
    let n = 300;
    let prepared = planned(many_program(n), &[]);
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
    let (mut open, mut known) = (0, 0);
    for r in [&empty, &partly] {
        let c = check_request(&prepared, &mut heap, r, &sp, 12);
        open += c.open;
        known += c.known;
    }
    assert!(open > 0 && known > 0);
    let ctx = Ctx::new(&prepared, &partly);
    let memo = answer(ctx, &mut heap);
    let roots = ctx.root_places(&mut heap);
    // the sort needs every unknown key, and knows the supplied ones and the fallbacks of `w`
    let (open, known) = query(ctx, &mut heap, &memo, roots[3]).unwrap();
    assert!(open.spells(&[a(299), l(0)]));
    assert!(!open.spells(&[a(0), l(0)]));
    assert!(known.spells(&[a(0), l(0)]));
    assert!(check_covering(&prepared, &mut heap, &empty, &partly) > 0);
}

/// What `query` and `required` at the place `top` of `many_program(n)` cost, counted: the runs of the
/// abstract step and the sets of outcomes given to them, in the widening world of both closures of
/// `query` and in the accepting world of `required`.
fn many_cost(n: usize) -> [usize; 4] {
    let prepared = planned(many_program(n), &[]);
    let mut heap = Heap::new();
    let mut entries = Vec::new();
    for i in 0..n / 2 {
        entries.push((vec![a(i), l(0)], V::Num(((i * 7) % 13) as i64)));
    }
    let partly = request(&mut heap, &entries);
    let ctx = Ctx::new(&prepared, &partly);
    let memo = answer(ctx, &mut heap);
    let top = ctx.root_places(&mut heap)[3];
    assert!(memo.index_of(top).is_some());
    let mut w = World::new(ctx, Kind::Widening);
    close(&mut w, &mut heap, top, Closure::Pending).unwrap();
    close(&mut w, &mut heap, top, Closure::Reaches).unwrap();
    let nothing = Request::new();
    let accepting = Ctx::new(&prepared, &nothing);
    let mut wa = World::new(accepting, Kind::Accepting);
    crate::eval::query::machine::required(&mut wa, &mut heap, top).unwrap();
    [w.runs, w.gives, wa.runs, wa.gives]
}

/// Deciding an operator over one concrete list is `O(n)`, and `many_program` has a
/// fixed number of operator places over its `n` applications, so the work of `query` and `required`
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
    let prepared = planned(twice_program(), &[]);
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
            (vec![a(0), l(1)], V::Num(5)),
        ],
    );
    // an extension supplies `k`; `j` stays missing
    let wider = request(
        &mut heap,
        &[
            (vec![l(0)], V::Numbers(vec![1, 2])),
            (vec![a(0), l(0)], V::Num(4)),
        ],
    );
    for r in [&empty, &partly, &wider, &full] {
        let c = check_request(&prepared, &mut heap, r, &sp, 40);
        assert!(c.places > 0);
    }
    assert!(check_covering(&prepared, &mut heap, &partly, &wider) > 0);
}

#[test]
fn the_counterexamples_of_the_world() {
    let alphabet = [l(0), l(1), p(1)];
    // the size of a unit of each row of two lists of one definition
    {
        let prepared = planned(two_lists_program(), &[(1, 0, 60)]);
        let mut heap = Heap::new();
        let sp = space(&prepared, &mut heap, &alphabet, 3, 3);
        let empty = request(&mut heap, &[]);
        let both = request(
            &mut heap,
            &[(vec![l(0)], V::Rows(1)), (vec![l(1)], V::Rows(1))],
        );
        let b_only = request(&mut heap, &[(vec![l(1)], V::Rows(1))]);
        for r in [&empty, &both, &b_only] {
            let c = check_request(&prepared, &mut heap, r, &sp, 60);
            assert!(c.places > 0);
            // every list has a fallback, so nothing is `present`
            assert_eq!(c.present, 0);
        }
    }
    // the same below a row
    {
        let prepared = planned(nested_lists_program(), &[(2, 0, 60)]);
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
            let c = check_request(&prepared, &mut heap, r, &sp, 60);
            assert!(c.places > 0);
        }
    }
    // SuppliedFamilyCex: the sizes of the units 0 and 2 read `s` and `s2`, so while one of them is not
    // supplied the supplied list of amounts of those units may have every size
    {
        let prepared = planned(family_program(), &[(0, 0, 60)]);
        let mut heap = Heap::new();
        let sp = space(&prepared, &mut heap, &[l(0), l(1), l(2), l(3)], 1, 1);
        let amounts = || {
            V::Amounts(vec![
                (1, vec![(Vec::new(), 0, 0, 1)]),
                (1, vec![(Vec::new(), 0, 2, 1)]),
            ])
        };
        let empty = request(&mut heap, &[]);
        let supplied = request(&mut heap, &[(vec![l(0)], amounts())]);
        let sized = request(
            &mut heap,
            &[(vec![l(0)], amounts()), (vec![l(1)], V::Num(4))],
        );
        let full = request(
            &mut heap,
            &[
                (vec![l(0)], amounts()),
                (vec![l(1)], V::Num(4)),
                (vec![l(3)], V::Num(6)),
            ],
        );
        for r in [&empty, &supplied, &sized, &full] {
            let c = check_request(&prepared, &mut heap, r, &sp, 60);
            assert!(c.places > 0);
        }
        // an extension supplies `s`; `s2` stays missing
        assert!(check_covering(&prepared, &mut heap, &supplied, &sized) > 0);
    }
    // SelfLoopCexRecheck: `kids`, a list of rows that is no `given`, is rejected
    {
        let p = self_loop_program();
        let ann = evidence(&p, &[]);
        match plan(&p, &ann).expect("BUG: the machine has room for the program") {
            Ok(()) => panic!("the self loop is not planned"),
            Err(reports) => {
                let texts: Vec<String> = reports.iter().map(report_text).collect();
                assert_eq!(texts, ["member 2 of 0: RowMemberType"]);
            }
        }
    }
}

/// `c` (2) a boolean with no fallback, `xs` (0) the list `[7]`, or none when `c`, and `m` (1)
/// `sum xs (x => sum A (a => sum A (b => a + b + x)))` with `A` a literal list of `k` numbers.
fn over_literals_program(k: usize) -> Program {
    let mut e = Exprs::new();
    let gc = e.intern(Node::Given(2, None));
    let name0 = e.intern(Node::Name(0));
    let name2 = e.intern(Node::Name(2));
    let seven = num(&mut e, 7);
    let one_number = e.intern(Node::List(vec![seven], Elem::Number));
    let no_number = e.intern(Node::List(Vec::new(), Elem::Number));
    let xs = e.intern(Node::Choose(
        one_number,
        vec![Branch {
            condition: name2,
            value: no_number,
        }],
        Ty::List(Elem::Number),
    ));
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
            member(2, bool_ty(), gc),
        ])],
        Vec::new(),
    )
}

/// Bodies over the literal lists inside a body over a list that may change: the concrete
/// places that the outer `sum` reaches, by brute force, are places of the world of `query`.
#[test]
fn a_body_over_a_list_that_may_change_reaches_its_literal_lists() {
    for k in [4usize, 16] {
        let prepared = planned(over_literals_program(k), &[]);
        let mut heap = Heap::new();
        let empty = request(&mut heap, &[]);
        let ctx = Ctx::new(&prepared, &empty);
        answer(ctx, &mut heap);
        let roots = ctx.root_places(&mut heap);
        let place = *roots
            .iter()
            .find(|q| matches!(prepared.program.exprs.nodes[q.expr], Node::Sum(..)))
            .expect("a root place of the sum");
        let mut w = World::new(ctx, Kind::Widening);
        close(&mut w, &mut heap, place, Closure::Reaches).unwrap();
        let mut wb = World::new(ctx, Kind::Widening);
        for id in brute_close(&mut wb, &mut heap, place, Closure::Reaches) {
            let q = wb.table.place(id);
            assert!(w.table.id_of(q).is_some(), "k = {k}: {} is reached", q.expr);
        }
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

/// `open` and `known` of `query` at a root place spell exactly the keys `[l(i)]` of `open` and
/// `known` among the labels below `n`.
fn junction_keys(
    prepared: &Prepared,
    heap: &mut Heap,
    request: &Request,
    root: usize,
    n: usize,
    open: &[usize],
    known: &[usize],
) {
    let ctx = Ctx::new(prepared, request);
    let memo = answer(ctx, heap);
    let place = ctx.root_places(heap)[root];
    let (nd, kn) = query(ctx, heap, &memo, place).unwrap();
    for i in 0..n {
        let k = [l(i)];
        assert_eq!(
            nd.spells(&k),
            open.contains(&i),
            "open, root {} key {}",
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

#[test]
fn inspection_of_a_mixed_failure_needs_the_missing_operand_and_preserves_its_sources() {
    use crate::eval::outcomes::is_bool;
    use crate::eval::storage::Reservations;
    use crate::eval::{explain, try_eval_with_roots};

    let mut e = Exprs::new();
    let quantity = e.intern(Node::Given(0, None));
    let input = e.intern(Node::Name(0));
    let price = e.intern(Node::Violate(1, vec![], num_ty()));
    let total = e.intern(Node::Prim(Op::Mul, vec![input, price]));
    let unavailable = e.intern(Node::IsVeto(total));
    let available = e.intern(Node::Prim(Op::Not, vec![unavailable]));
    let root = def(vec![
        member(0, num_ty(), quantity),
        member(1, bool_ty(), unavailable),
        member(2, bool_ty(), available),
    ]);
    let prepared = planned(program(e, vec![root], vec![]), &[]);
    for supplied in [false, true] {
        Reservations::check_prefixes(|host| {
            let mut heap = Heap::new();
            let data = if supplied {
                request(&mut heap, &[(vec![l(0)], V::Num(2))])
            } else {
                Request::new()
            };
            let ctx = Ctx::new(&prepared, &data);
            let memo = answer(ctx, &mut heap);
            let roots = ctx.root_places(&mut heap);
            for inspection in [roots[1], roots[2]] {
                let checked = super::try_required(ctx, &mut heap, &memo, inspection, host)?;
                let direct = required(ctx, &mut heap, &memo, inspection).unwrap();
                let quantity_key = path_of(&mut heap, &[l(0)]);
                for result in [checked, direct] {
                    let Ks::Keys(keys) = required_ks(result) else {
                        panic!("inspection settles when quantity is supplied");
                    };
                    assert_eq!(keys, [quantity_key]);
                }
            }
            Ok(())
        });
        let mut heap = Heap::new();
        let data = if supplied {
            request(&mut heap, &[(vec![l(0)], V::Num(2))])
        } else {
            Request::new()
        };
        let ctx = Ctx::new(&prepared, &data);
        assert!(intake(ctx, &heap));
        let host = Reservations {
            sizes: vec![],
            grants: usize::MAX,
        };
        let (memo, roots) = try_eval_with_roots(ctx, &mut heap, host).unwrap();
        let trace = explain(ctx, &mut heap, &memo, roots[1]).unwrap();
        let observed = trace.last().unwrap();
        assert_eq!(observed.reads.len(), 1);
        assert_eq!(observed.reads[0].expr, total);
        assert_eq!(observed.reads[0].frame, roots[1].frame);
        let Outcome::Violation(id) = *outcome_at(&memo, observed.reads[0]) else {
            panic!("a discontinued product has no price");
        };
        assert_eq!(heap.sources_of(id).len(), if supplied { 1 } else { 2 });
        if supplied {
            assert!(is_bool(&heap, true, observed.outcome));
            assert!(is_bool(&heap, false, *outcome_at(&memo, roots[2])));
            junction_keys(&prepared, &mut heap, &data, 1, 1, &[], &[0]);
            junction_keys(&prepared, &mut heap, &data, 2, 1, &[], &[0]);
        } else {
            assert!(matches!(observed.outcome, Outcome::Violation(v) if v == id));
            let other = Place {
                frame: roots[2].frame,
                expr: total,
            };
            let Outcome::Violation(other_id) = *outcome_at(&memo, other) else {
                panic!("both members read a mixed failure");
            };
            assert_ne!(id, other_id);
            assert_eq!(heap.sources_of(id)[0], heap.sources_of(other_id)[0]);
            assert_ne!(heap.sources_of(id)[1], heap.sources_of(other_id)[1]);
            assert!(same_outcome(
                outcome_at(&memo, roots[2]),
                outcome_at(&memo, other)
            ));
            junction_keys(&prepared, &mut heap, &data, 1, 1, &[0], &[]);
            junction_keys(&prepared, &mut heap, &data, 2, 1, &[0], &[]);
        }
    }
}

#[test]
fn inspection_selects_only_the_decided_provider_and_keeps_the_primary_in_the_explanation() {
    use crate::eval::outcomes::is_bool;
    use crate::eval::storage::Reservations;
    use crate::eval::{explain, try_eval_with_roots};

    let mut e = Exprs::new();
    let units = e.intern(Node::Given(0, None));
    let count = e.intern(Node::Name(0));
    let fee = num(&mut e, 40);
    let primary = e.intern(Node::Prim(Op::Div, vec![fee, count]));
    let guard = e.intern(Node::IsVeto(primary));
    let backup = num(&mut e, 18);
    let declined = e.intern(Node::Violate(1, vec![], num_ty()));
    let mut members = vec![member(0, num_ty(), units)];
    for (label, alternative) in [(1, backup), (2, declined)] {
        let price = e.intern(Node::Choose(
            primary,
            vec![Branch {
                condition: guard,
                value: alternative,
            }],
            num_ty(),
        ));
        members.push(member(label, num_ty(), price));
    }
    let prepared = planned(program(e, vec![def(members)], vec![]), &[]);
    for supplied in [None, Some(0), Some(2)] {
        let mut heap = Heap::new();
        let data = match supplied {
            None => Request::new(),
            Some(n) => request(&mut heap, &[(vec![l(0)], V::Num(n))]),
        };
        let ctx = Ctx::new(&prepared, &data);
        assert!(intake(ctx, &heap));
        let host = Reservations {
            sizes: vec![],
            grants: usize::MAX,
        };
        let (memo, roots) = try_eval_with_roots(ctx, &mut heap, host).unwrap();
        for (root, alternative) in [(roots[1], backup), (roots[2], declined)] {
            let at = |expr| Place {
                frame: root.frame,
                expr,
            };
            let first = outcome_at(&memo, at(primary));
            let decision = outcome_at(&memo, at(guard));
            let result = outcome_at(&memo, root);
            let trace = explain(ctx, &mut heap, &memo, root).unwrap();
            let guard_entry = trace.iter().find(|row| row.place.expr == guard).unwrap();
            assert_eq!(guard_entry.reads.len(), 1);
            assert_eq!(guard_entry.reads[0].expr, primary);
            let cause = trace.iter().find(|row| row.place.expr == primary).unwrap();
            assert!(same_outcome(first, &cause.outcome));
            let last = trace.last().unwrap();
            assert_eq!(last.reads[0].expr, guard);
            assert!(same_outcome(&last.outcome, result));
            match supplied {
                None => {
                    assert!(matches!(first, Outcome::Violation(_)));
                    assert!(same_outcome(first, decision));
                    assert!(same_outcome(first, result));
                    assert_eq!(last.reads.len(), 1);
                    assert!(memo.index_of(at(alternative)).is_none());
                }
                Some(0) => {
                    assert!(matches!(first, Outcome::Violation(_)));
                    assert!(is_bool(&heap, true, *decision));
                    assert_eq!(last.reads.len(), 2);
                    assert_eq!(last.reads[1].expr, alternative);
                    assert!(same_outcome(result, outcome_at(&memo, at(alternative))));
                    if alternative == declined {
                        assert!(matches!(result, Outcome::Violation(_)));
                        assert!(!same_outcome(result, first));
                    } else {
                        assert!(matches!(result, Outcome::Val(_)));
                    }
                }
                Some(_) => {
                    assert!(matches!(first, Outcome::Val(_)));
                    assert!(is_bool(&heap, false, *decision));
                    assert!(same_outcome(first, result));
                    assert_eq!(last.reads.len(), 2);
                    assert_eq!(last.reads[1].expr, primary);
                    assert!(memo.index_of(at(alternative)).is_none());
                }
            }
        }
    }
}

#[test]
fn inspecting_a_list_reads_the_list_without_forcing_its_elements() {
    let mut e = Exprs::new();
    let item = e.intern(Node::Violate(0, vec![], num_ty()));
    let items = e.intern(Node::List(vec![item], Elem::Number));
    let inspected = e.intern(Node::IsVeto(items));
    let root = def(vec![member(0, bool_ty(), inspected)]);
    let prepared = planned(program(e, vec![root], vec![]), &[]);
    let data = Request::new();
    let ctx = Ctx::new(&prepared, &data);
    let mut heap = Heap::new();
    let (memo, roots) = crate::eval::eval_with_roots(ctx, &mut heap).unwrap();
    let trace = crate::eval::explain(ctx, &mut heap, &memo, roots[0]).unwrap();
    assert_eq!(trace.len(), 2);
    assert_eq!(trace[0].place.expr, items);
    assert!(trace[0].reads.is_empty());
    assert_eq!(trace[1].place.expr, inspected);
    assert!(crate::eval::outcomes::is_bool(
        &heap,
        false,
        trace[1].outcome
    ));
    assert_eq!(memo.entries.len(), 2);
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
    let prepared = planned(program(e, vec![root], vec![]), &[]);
    let mut heap = Heap::new();
    let empty = Request::new();
    let supplied = bools(&mut heap, &[(0, true)]);
    junction_keys(&prepared, &mut heap, &empty, 1, 1, &[], &[]);
    junction_keys(&prepared, &mut heap, &supplied, 1, 1, &[], &[0]);
    let ctx = Ctx::new(&prepared, &empty);
    let memo = answer(ctx, &mut heap);
    let roots = ctx.root_places(&mut heap);
    let trace = crate::eval::explain(ctx, &mut heap, &memo, roots[1]).unwrap();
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
    let prepared = planned(program(e, vec![root], vec![]), &[]);
    let mut heap = Heap::new();
    let empty = Request::new();
    let enabled = bools(&mut heap, &[(0, true)]);
    let full = bools(&mut heap, &[(0, true), (1, true)]);
    junction_keys(&prepared, &mut heap, &empty, 2, 2, &[], &[0]);
    junction_keys(&prepared, &mut heap, &enabled, 2, 2, &[1], &[0]);
    junction_keys(&prepared, &mut heap, &full, 2, 2, &[], &[0, 1]);
    let ctx = Ctx::new(&prepared, &empty);
    let target = ctx.root_places(&mut heap)[2];
    let mut w = World::new(ctx, Kind::Widening);
    let reached = brute_close(&mut w, &mut heap, target, Closure::Reaches);
    let keys = given_keys(&mut w, &mut heap, &reached);
    assert_eq!(keys.len(), 1);
    assert!(same_key(&keys[0].key, &[l(0)]));
    let ctx = Ctx::new(&prepared, &enabled);
    let memo = answer(ctx, &mut heap);
    assert!(holds(
        &present_keys(&heap, outcome_at(&memo, target)),
        &[l(1)]
    ));
}

/// The fallback uses a local unit. A supplied amount can name the unit of a new row instead.
/// The row count then matters to the amount: without the row the amount has the wrong shape, and with
/// it the row's member has its own new place.
#[test]
fn empty_query_cannot_see_a_unit_path_supplied_over_a_fallback() {
    let mut e = Exprs::new();
    let parts = given_list(&mut e, 1, Elem::Inst(vec![1]));
    let root = unit_row(&mut e, vec![member(1, insts_ty(1), parts)]);
    let row = unit_row(&mut e, vec![]);
    let prepared = planned(
        program(e, vec![root, row], vec![MeasureDecl::Own]),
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
    let initial = answer(ctx, &mut heap);
    let target = ctx.root_places(&mut heap)[0];
    for (r, knows_parts, is_value) in [
        (&empty, false, true),
        (&named, true, false),
        (&made, true, true),
    ] {
        let ctx = Ctx::new(&prepared, r);
        let memo = answer(ctx, &mut heap);
        let (open, known) = query(ctx, &mut heap, &memo, target).unwrap();
        assert!(known.spells(&[l(0)]));
        assert!(open.ends.is_empty());
        assert_eq!(known.spells(&[l(1)]), knows_parts);
        let outcome = outcome_at(&memo, target);
        assert!(!has_present(&heap, outcome));
        assert_eq!(matches!(outcome, Outcome::Val(_)), is_value);
        if knows_parts && is_value {
            let child = given_place(&heap, &prepared, &memo, &[l(1), p(1)], 0);
            assert!(initial.index_of(child).is_none());
        }
    }
}

/// `and` over 40 `given`s that may each be `present` (a junction is a left-to-right
/// scan, so this is quick; a search over the witnesses `present`, `true` and `false` of each would
/// have more than `2^40` leaves, as two of them go on). By
/// `GetJunction`, a run reads `g_k` exactly when every earlier one is other than `false`, and a run
/// that reads a `false` gives `false`: with nothing supplied, every `g_i` is open; with `g_5`
/// supplied `false`, every run reads at most `g_0` to `g_5` and gives `false`, so nothing is
/// open and `g_5` is known; with `g_5` supplied `true`, every other one is open.
#[test]
fn a_long_junction_is_a_scan() {
    let n = 40;
    let prepared = planned(junction_program(n), &[]);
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
        let c = check_request(&prepared, &mut heap, r, &sp, 50);
        assert!(c.places > 0);
    }
    assert!(check_covering(&prepared, &mut heap, &empty, &falsy) > 0);
}

/// The step at `all` (`and` over 40 `given`s with nothing supplied) runs 41 times: each run reads the
/// next `g_i`, which has no set yet, and ends `Err(g_i)`; the 41st run has every set.
#[test]
fn a_step_runs_once_more_than_the_places_it_waits_for() {
    let n = 40;
    let prepared = planned(junction_program(n), &[]);
    let mut heap = Heap::new();
    let empty = bools(&mut heap, &[]);
    let ctx = Ctx::new(&prepared, &empty);
    let roots = ctx.root_places(&mut heap);
    let mut w = World::new(ctx, Kind::Widening);
    w.ensure(&mut heap, roots[n]).unwrap();
    let all = w.id(roots[n]).expect("room for a place");
    assert_eq!(w.runs_at[all], n + 1);
    check_runs(&w);
}

/// `or` over `g_0, g_1, g_0, g_2, g_1` is the junction over `g_0, g_1, g_2`: a memo gives a place one
/// outcome, so a repeated operand decides as its first occurrence did. With `g_0` `true` nothing
/// else is read; with `g_0` `false` both others are open; with `g_1` `true` every run gives `true`
/// (after `g_0`, whatever it is), so nothing is open and `g_1` is known.
#[test]
fn a_junction_with_repeated_operands() {
    let n = 3;
    let prepared = planned(junction_program(n), &[]);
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
        let c = check_request(&prepared, &mut heap, r, &sp, 50);
        assert!(c.places > 0);
    }
    assert!(check_covering(&prepared, &mut heap, &empty, &second_true) > 0);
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
/// is not supplied is open and every one that is supplied is known; with nothing supplied `g` is
/// open, and so is every `s_i`, as a request may yet supply `g` naming the unit `i`
/// (`AStep.openReads`, `UnitReads`).
#[test]
fn an_amount_of_many_units_whose_sizes_may_change() {
    let n = 40;
    let prepared = planned(many_units_program(n), &[(0, 0, 10)]);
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
        let c = check_request(&prepared, &mut heap, r, &sp, 50);
        assert!(c.places > 0);
    }
    assert!(check_covering(&prepared, &mut heap, &supplied, &one_size) > 0);
}

/// The root (0) has `items` (0), instances of 1, and `r` (1),
/// `map(items, x => x.m)`. The item (1) has `kids` (0) and `kids2` (1), rows of 1, `c1` (2) and
/// `c2` (3), booleans, and `m` (4), `choose(c1: self, c2: first(kids).m, else first(kids2).m)`: the
/// record of `m` may hold `2^N - 1` instances.
fn recursive_member_program() -> Program {
    let mut e = Exprs::new();
    let items = given_list(&mut e, 0, Elem::Inst(vec![1]));
    let kids = given_list(&mut e, 0, Elem::Row(1));
    let kids2 = given_list(&mut e, 1, Elem::Row(1));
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
                member(0, insts_ty(1), items),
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

/// A record may hold a number of instances that grows with the rows. The program is planned all the
/// same: a plan does not depend on a request.
#[test]
fn a_member_of_rows_of_itself_is_planned() {
    planned(recursive_member_program(), &[]);
}

// ---------------------------------------------------------------------------------------------
// The leaves of a search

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

/// `append` and `top` branch over the witnesses of both operands. One leaf at every reached place, including concrete and unknown elements.
#[test]
fn append_and_top_search_one_leaf() {
    let prepared = planned(append_over_elements_program(), &[]);
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let mut heap = Heap::new();
    let roots = ctx.root_places(&mut heap);
    let mut w = World::new(ctx, Kind::Widening);
    for r in [roots[1], roots[3]] {
        close(&mut w, &mut heap, r, Closure::Pending).unwrap();
        close(&mut w, &mut heap, r, Closure::Reaches).unwrap();
    }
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
        let ra = w
            .record(
                &mut heap,
                Place {
                    frame: p.frame,
                    expr: a,
                },
            )
            .unwrap();
        let rb = w
            .record(
                &mut heap,
                Place {
                    frame: p.frame,
                    expr: b,
                },
            )
            .unwrap();
        // a branch per witness of the first operand, then per witness of the second (an empty set
        // ends the branch: one leaf)
        let leaves = pass_witnesses(&ra.rep).max(1) * pass_witnesses(&rb.rep).max(1);
        assert_eq!(leaves, 1, "the search at ({}, {})", p.frame, p.expr);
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

/// The root has `as` (0), instances of 1 that a request may supply, and `s` (1),
/// `sum(as, a => apply(2).h)` (the application at the path `[1, 0]`). Definition 1 has no member.
/// For `i < depth`, the definition `2 + i` has `h` (0), `apply(3 + i).h`, or `apply(3 + i).g` for the
/// last `i`, whose application binds `g` to 5 when `bound` holds. The definition `2 + depth` has `g`
/// (0), a number with no fallback. An application at an element of `as` makes its instance at the path
/// `application depth, position`, and every instance below it has a position after an application: no
/// request supplies a member there.
fn apply_chain_program(depth: usize, bound: bool) -> Program {
    let mut e = Exprs::new();
    let gas = given_list(&mut e, 0, Elem::Inst(vec![1]));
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
fn rejected(program: &Program) -> Vec<Report> {
    let a = evidence(program, &[]);
    match plan(program, &a).expect("BUG: the machine has room for the program") {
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
    assert_open_in_body(&rejected(&p));
}

/// The body binds every input of definition 2, but its nested application leaves
/// `g` of definition 3 open. Planning must reject the outer application.
#[test]
fn an_open_application_below_an_application_in_a_body_is_rejected() {
    assert_open_in_body(&rejected(&apply_chain_program(1, false)));
}

/// Two levels: the body applies 2, 2 applies 3, and 3 applies 4 without binding its `g`.
#[test]
fn an_open_application_two_levels_below_an_application_in_a_body_is_rejected() {
    assert_open_in_body(&rejected(&apply_chain_program(2, false)));
}

/// Binding `g` in the nested application leaves only the list `as` to supply: with its rows nothing is
/// open, and the answer reads no other key.
#[test]
fn a_bound_given_below_an_application_in_a_body_is_queried() {
    let prepared = planned(apply_chain_program(1, true), &[]);
    let mut heap = Heap::new();
    let made = request(&mut heap, &[(vec![l(0)], V::Rows(2))]);
    let ctx = Ctx::new(&prepared, &made);
    let memo = answer(ctx, &mut heap);
    let roots = ctx.root_places(&mut heap);
    let (open, known) = query(ctx, &mut heap, &memo, roots[1]).unwrap();
    assert!(open.ends.is_empty());
    assert!(known.spells(&[l(0)]));
    assert_eq!(known.ends.len(), 1);
    assert_eq!(known.edges.len(), 1);
}

/// An instance of the part (2).
fn part_ty() -> Ty {
    Ty::Elem(Elem::Inst(vec![2]))
}

/// A shipment of orders and returns. The root: `orders` (0) and `returns` (1), lists of instances
/// of the order (1), `order_weight` (2) the `weight` of the `part` of the first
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
    let orders = given_list(&mut e, 0, Elem::Inst(vec![1]));
    let returns = given_list(&mut e, 1, Elem::Inst(vec![1]));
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
/// per binder of the frame (`Step.apply`). With one row of each list and `query` at every root
/// place, the longest key of an instance in the heap is the row, the application and `depth`
/// positions.
#[test]
fn the_keys_below_a_root_count_the_binders_of_their_applications() {
    // the request makes two rows
    let depth = 8;
    let prepared = planned(nested_part_program(depth), &[]);
    let mut heap = Heap::new();
    let both = request(
        &mut heap,
        &[(vec![l(0)], V::Rows(1)), (vec![l(1)], V::Rows(1))],
    );
    let ctx = Ctx::new(&prepared, &both);
    let memo = answer(ctx, &mut heap);
    let roots = ctx.root_places(&mut heap);
    for place in &roots {
        query(ctx, &mut heap, &memo, *place).unwrap();
    }
    let mut longest = 0;
    for id in 0..heap.cells.len() {
        if let Cell::Instance(_, path, _) = heap.cells[id] {
            longest = longest.max(path_segments(&heap, path).len() as u128);
        }
    }
    // the row, the application and one position per body
    assert_eq!(longest, 2 + 1 + depth as u128);
}

/// A catalogue of shelves. The root: `shelves_i` (`i` in `0..m`), lists of instances of the shelf
/// (1), `open_i` (`m + i`, `i` in `0..m - 1`), booleans with no fallback, and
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
        let g = given_list(&mut e, i, Elem::Inst(vec![1]));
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
/// `m` lists of `n` prices at the place of `price`, when every list has one shelf.
#[test]
fn a_pick_of_a_choose_reads_the_elements_of_every_list() {
    let (m, n) = (30, 200);
    let prepared = planned(shelves_program(m, n), &[]);
    let mut heap = Heap::new();
    let made: Vec<(Vec<Seg>, V)> = (0..m).map(|i| (vec![l(i)], V::Rows(1))).collect();
    let one_each = request(&mut heap, &made);
    let ctx = Ctx::new(&prepared, &one_each);
    answer(ctx, &mut heap);
    let roots = ctx.root_places(&mut heap);
    let place = *roots
        .iter()
        .find(|q| matches!(&prepared.program.exprs.nodes[q.expr], Node::First(..)))
        .expect("the root place of the price");
    let mut w = World::new(ctx, Kind::Widening);
    close(&mut w, &mut heap, place, Closure::Pending).unwrap();
    close(&mut w, &mut heap, place, Closure::Reaches).unwrap();
    let mut prices = 0;
    for id in 0..w.table.len() {
        let q = w.table.place(id);
        prices += matches!(&prepared.program.exprs.nodes[q.expr], Node::Number(..)) as usize;
    }
    // every price of the first shelf of every list
    assert_eq!(prices, m * n);
}

/// A catalogue of racks of items. The root: `racks_i` (`i` in `0..m`), lists of instances of the
/// item (1), `open_i` (`m + i`, `i` in `0..m - 1`), booleans with no fallback,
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
        let g = given_list(&mut e, i, Elem::Inst(vec![1]));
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
/// first price of `m` items, each with `n` prices, at the place of `price`, when every list has one
/// item.
#[test]
fn a_lookup_of_an_index_reads_the_rows_of_every_table() {
    let (m, n) = (40, 200);
    let prepared = planned(racks_program(m, n), &[]);
    let mut heap = Heap::new();
    let made: Vec<(Vec<Seg>, V)> = (0..m).map(|i| (vec![l(i)], V::Rows(1))).collect();
    let one_each = request(&mut heap, &made);
    let ctx = Ctx::new(&prepared, &one_each);
    answer(ctx, &mut heap);
    let roots = ctx.root_places(&mut heap);
    let place = *roots
        .iter()
        .find(|q| matches!(&prepared.program.exprs.nodes[q.expr], Node::Prim(..)))
        .expect("the root place of the price");
    let zero = match &prepared.program.exprs.nodes[place.expr] {
        Node::Prim(_, args) => args[1],
        _ => unreachable!("BUG: the root place of the price is a sum"),
    };
    let mut w = World::new(ctx, Kind::Widening);
    close(&mut w, &mut heap, place, Closure::Pending).unwrap();
    close(&mut w, &mut heap, place, Closure::Reaches).unwrap();
    let mut prices = 0;
    for id in 0..w.table.len() {
        let q = w.table.place(id);
        prices += (q.expr != zero
            && matches!(&prepared.program.exprs.nodes[q.expr], Node::Number(..)))
            as usize;
    }
    // every price of the item of every list
    assert_eq!(prices, m * n);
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
/// code and the `m * n` items.
#[test]
fn a_lookup_of_an_index_of_many_lists_reads_every_item() {
    let (m, n) = (3, 4);
    let prepared = planned(coded_items_program(m, n), &[]);
    let mut heap = Heap::new();
    let empty = request(&mut heap, &[]);
    let ctx = Ctx::new(&prepared, &empty);
    answer(ctx, &mut heap);
    let roots = ctx.root_places(&mut heap);
    let place = *roots
        .iter()
        .find(|q| matches!(&prepared.program.exprs.nodes[q.expr], Node::Lookup(..)))
        .expect("the root place of the item");
    let mut w = World::new(ctx, Kind::Widening);
    close(&mut w, &mut heap, place, Closure::Pending).unwrap();
    close(&mut w, &mut heap, place, Closure::Reaches).unwrap();
    // the table, the code and every item of every shelf
    let item = w.record(&mut heap, place).unwrap();
    assert_eq!(item.reads.items.len(), 2 + m * n);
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

/// In the accepting world every member key may be supplied, so a `given` with a fallback is
/// unsettled: its record holds the elements of its fallback (`ElemFrom.fallback`) and the element
/// of the list of the possible row (`supplied`), the `2n` items of both crates and one row.
#[test]
fn a_given_with_a_fallback_holds_its_fallback_and_the_row() {
    let n = 3;
    let prepared = planned(crates_program(n), &[]);
    let mut heap = Heap::new();
    let empty = request(&mut heap, &[]);
    let ctx = Ctx::new(&prepared, &empty);
    answer(ctx, &mut heap);
    let roots = ctx.root_places(&mut heap);
    let place = *roots
        .iter()
        .find(|q| matches!(&prepared.program.exprs.nodes[q.expr], Node::Given(2, _)))
        .expect("the root place of the stock");
    let mut w = World::new(ctx, Kind::Accepting);
    // the items of both crates and the possible row
    let stock = w.record(&mut heap, place).unwrap();
    assert_eq!(stock.elems.items.len(), 2 * n + 1);
}

/// A warehouse of racks of items. The root: `racks_i` (`i` in `0..m`), lists of instances of the
/// item (1), `open_i` (`m + i`, `i` in `0..m - 1`), booleans with no fallback, and
/// `picked` (`2m - 1`), `first(map(choose(open_0: racks_0, ..., else racks_{m-1}), x => x))`. The
/// item, keyed by `code`: `code` (0), a number with no fallback.
fn warehouse_program(m: usize) -> Program {
    let mut e = Exprs::new();
    let item_code = e.intern(Node::Given(0, None));
    let mut root = Vec::new();
    let mut racks = Vec::new();
    for i in 0..m {
        let g = given_list(&mut e, i, Elem::Inst(vec![1]));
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
/// element of any rack (`MayOut.element`): `picked` may be the row of each of the `m` racks.
#[test]
fn a_pick_of_a_map_over_a_changing_list_holds_the_row_of_every_rack() {
    use crate::eval::query::table::Rep;
    let m = 10;
    let prepared = planned(warehouse_program(m), &[]);
    let mut heap = Heap::new();
    let made: Vec<(Vec<Seg>, V)> = (0..m).map(|i| (vec![l(i)], V::Rows(1))).collect();
    let one_each = request(&mut heap, &made);
    let ctx = Ctx::new(&prepared, &one_each);
    answer(ctx, &mut heap);
    let roots = ctx.root_places(&mut heap);
    let place = *roots
        .iter()
        .find(|q| matches!(&prepared.program.exprs.nodes[q.expr], Node::First(..)))
        .expect("the root place of the pick");
    let mut w = World::new(ctx, Kind::Widening);
    let picked = w.record(&mut heap, place).unwrap();
    let held = match &picked.rep {
        Rep::Top(p) | Rep::Plain(_, p) => {
            p.lists.items.len() + p.insts.items.len() + p.other.items.len()
        }
        Rep::Single(_) => 1,
    };
    // the row of every rack
    assert_eq!(held, m);
}

/// Teams that hand their work down a chain of `c` delegates. The root: `teams` (0), instances of
/// the team (1), and `summary` (1), `first(teams).report`. The team (1): `subteams`
/// (0), rows of 1, `budget` (1), a number, `keeps` (2), a boolean, `owner` (3),
/// `choose(first(subteams).delegate_1, [(keeps, self)])`, `delegate_i` (`3 + i`, `i` in `1..=c`),
/// `delegate_{i+1}`, with `delegate_c := owner`, and `report` (`4 + c`), `delegate_1.budget + 0`.
/// The delegates and the owner have one rank: a name of the same instance reads the member of a lower
/// layer, the owner reads `delegate_1` one row deeper.
fn delegation_program(c: usize) -> Program {
    let mut e = Exprs::new();
    let subteams = given_list(&mut e, 0, Elem::Row(1));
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
    let teams = given_list(&mut e, 0, Elem::Inst(vec![1]));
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

/// `delegate_1` of the first team may be the team of every depth there is (`keeps` is not supplied, so `owner` is the team itself or `delegate_1` of its first subteam), so
/// its record holds that many instances, also along a chain of `c` names of one rank on each row
/// level.
#[test]
fn a_chain_of_delegates_through_rows_holds_the_team_of_every_level() {
    use crate::eval::query::table::Rep;
    for (c, rows) in [(20, 3), (60, 3), (20, 4), (20, 5), (60, 5), (60, 12)] {
        let prepared = planned(delegation_program(c), &[]);
        let mut heap = Heap::new();
        // one team, and below each team but the last one subteam
        let mut made = Vec::new();
        let mut list = vec![l(0)];
        for _ in 0..rows {
            made.push((list.clone(), V::Rows(1)));
            list.extend([p(1), l(0)]);
        }
        let nested = request(&mut heap, &made);
        let ctx = Ctx::new(&prepared, &nested);
        answer(ctx, &mut heap);
        let place = ctx.root_places(&mut heap)[1];
        let mut w = World::new(ctx, Kind::Widening);
        close(&mut w, &mut heap, place, Closure::Pending).unwrap();
        close(&mut w, &mut heap, place, Closure::Reaches).unwrap();
        let first_delegate = prepared.program.definitions[1].members[4].expr;
        let mut held = 0;
        for id in 0..w.table.len() {
            let q = w.table.place(id);
            if q.expr != first_delegate {
                continue;
            }
            if let Rep::Top(p) | Rep::Plain(_, p) = &w.record(&mut heap, q).unwrap().rep {
                held = held.max(p.insts.items.len());
            }
        }
        assert_eq!(held, rows, "{c} delegates");
    }
}

/// One definition: `x` (0) `first([w])`, `w` (1) `x`, `z` (2) `1`, with the evidence of the
/// program where `w` is `z`. The evidence is no ranking of `w` (a name must read a member below
/// it), so the program is rejected at the ranking of `w`.
#[test]
fn evidence_that_is_no_ranking_is_rejected() {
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
    let annotations = evidence(&ranked, &[]);
    assert!(matches!(plan(&ranked, &annotations), Ok(Ok(()))));
    let cyclic = program(true);
    let texts: Vec<String> =
        match plan(&cyclic, &annotations).expect("BUG: the machine has room for the program") {
            Ok(()) => Vec::new(),
            Err(reports) => reports.iter().map(report_text).collect(),
        };
    assert_eq!(texts, vec!["member 1 of 0: Rank".to_string()]);
}

/// The root has `items` (0), instances of 1, and `r` (1), an amount with no fallback; the definition
/// 1 is `unit_row` with `a_j` (`1 + j`, `j` in `0..m`), rows of 1.
fn many_lists_program(m: usize) -> Program {
    let mut e = Exprs::new();
    let gi = given_list(&mut e, 0, Elem::Inst(vec![1]));
    let mut ms = Vec::new();
    for j in 0..m {
        let ga = given_list(&mut e, 1 + j, Elem::Row(1));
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

/// A global walk pushes one step per child of each instance it visits: two rows, and below each the
/// one row of each of its 8 lists make 18 steps.
#[test]
fn a_global_walk_pushes_one_step_per_child() {
    let prepared = planned(many_lists_program(8), &[(0, 1, 60)]);
    let mut heap = Heap::new();
    let mut made = vec![(vec![l(0)], V::Rows(2))];
    for j in 1..=2 {
        for k in 1..=8 {
            made.push((vec![l(0), p(j), l(k)], V::Rows(1)));
        }
    }
    let req = request(&mut heap, &made);
    let ctx = Ctx::new(&prepared, &req);
    let memo = answer(ctx, &mut heap);
    crate::eval::query::world::take_walk_seen();
    for place in ctx.root_places(&mut heap) {
        query(ctx, &mut heap, &memo, place).unwrap();
    }
    let (steps, insts) = crate::eval::query::world::take_walk_seen();
    assert!(insts > 0, "the walk of `r` runs");
    assert_eq!(steps, 18);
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
/// the widening world with the empty request:
/// a `product` holds those of its body, a pick and a binder those of the elements it may take, a
/// `choose`, `append` and `filter` those of their parts, each its own place too.
#[test]
fn record_families_of_the_list_forms() {
    let prepared = planned(families_forms_program(), &[]);
    let mut heap = Heap::new();
    let empty = request(&mut heap, &[]);
    let ctx = Ctx::new(&prepared, &empty);
    answer(ctx, &mut heap);
    let roots = ctx.root_places(&mut heap);
    let mut w = World::new(ctx, Kind::Widening);
    let members = &prepared.program.definitions[0].members;
    let mut seen = Vec::new();
    for (i, m) in members.iter().enumerate() {
        let r = w.record(&mut heap, roots[i]).unwrap();
        let n = r.families.items.len();
        seen.push((m.label, n));
    }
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

/// Each named path reaches the row of a different list, also when every list has the same row
/// definition.
#[test]
fn supplied_amount_reads_from_distinct_row_lists() {
    let lists = 4;
    let mut exprs = Exprs::new();
    let given = exprs.intern(Node::Given(0, None));
    let mut members = vec![member(
        0,
        Ty::Elem(Elem::Measure(Meas::Dimension(vec![(0, lists as i64)]))),
        given,
    )];
    for label in 1..=lists {
        let list = given_list(&mut exprs, label, Elem::Inst(vec![1]));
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
    let prepared = planned(program, &[(0, 0, 10)]);
    let mut heap = Heap::new();
    let factors = (1..=lists)
        .map(|label| (vec![l(label), p(1)], 0, 0, 1))
        .collect();
    let mut entries = vec![(vec![l(0)], V::Amount(2, factors))];
    for label in 1..=lists {
        entries.push((vec![l(label)], V::Rows(1)));
    }
    let supplied = request(&mut heap, &entries);
    let ctx = Ctx::new(&prepared, &supplied);
    assert!(intake(ctx, &heap));
    let root = ctx.root_places(&mut heap)[0];
    assert_eq!(root.expr, given);
    let mut world = World::new(ctx, Kind::Widening);
    let id = world.ensure(&mut heap, root).unwrap();
    let reads = world.reads_of(id).len();
    assert_eq!(reads, 8);
}

/// A supplied outer row leads through an application to two inner lists. A repeated factor
/// shares its size place, while two units of the same instance read different size places.
#[test]
fn supplied_amount_reads_through_nested_rows_and_applications() {
    let mut exprs = Exprs::new();
    let given = exprs.intern(Node::Given(0, None));
    let outer = given_list(&mut exprs, 1, Elem::Inst(vec![1]));
    let catalogue = exprs.intern(Node::Apply(2, 0, Vec::new()));
    let first = given_list(&mut exprs, 1, Elem::Inst(vec![3]));
    let other = given_list(&mut exprs, 2, Elem::Inst(vec![3]));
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
                member(1, insts_ty(3), first),
                member(2, insts_ty(3), other),
            ]),
            unit_def(Vec::new(), 0, &[0, 1], size),
        ],
        vec![MeasureDecl::Own],
    );
    let prepared = planned(program, &[(0, 0, 10)]);
    let mut factors = Vec::new();
    for label in 1..=2 {
        for unit in 0..=1 {
            factors.push((vec![l(1), p(1), a(0), l(label), p(1)], 0, unit, 1));
        }
    }
    factors.push(factors[0].clone());
    for (row_count, expected) in [(None, 0), (Some(1), 8), (Some(0), 6)] {
        let mut entries = vec![(vec![l(0)], V::Amount(2, factors.clone()))];
        if let Some(n) = row_count {
            entries.push((vec![l(1)], V::Rows(1)));
            entries.push((vec![l(1), p(1), a(0), l(1)], V::Rows(n)));
            entries.push((vec![l(1), p(1), a(0), l(2)], V::Rows(1)));
        }
        let mut heap = Heap::new();
        let supplied = request(&mut heap, &entries);
        let ctx = Ctx::new(&prepared, &supplied);
        assert!(intake(ctx, &heap));
        let root = ctx.root_places(&mut heap)[0];
        let mut world = World::new(ctx, Kind::Widening);
        let id = world.ensure(&mut heap, root).unwrap();
        let reads = world.reads_of(id).len();
        assert_eq!(reads, expected);
    }
}

/// A root member returning its own instance makes total include its unit's synthetic size.
#[test]
fn the_synthetic_size_is_visited_by_reaches() {
    let mut exprs = Exprs::new();
    let own = exprs.intern(Node::SelfInstance);
    let ten = num(&mut exprs, 10);
    let root = unit_def(vec![member(0, inst_ty(0), own)], 0, &[0], ten);
    let prepared = planned(program(exprs, vec![root], vec![MeasureDecl::Own]), &[]);
    let mut heap = Heap::new();
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let memo = answer(ctx, &mut heap);
    let size_expr = ctx.size_of_expr(0, 0);
    let entry = memo
        .entries
        .iter()
        .find(|entry| entry.place.expr == size_expr)
        .expect("BUG: total includes the size of the unit of the returned instance")
        .place;

    drop(query(ctx, &mut heap, &memo, entry).unwrap());
    let mut world = World::new(ctx, Kind::Widening);
    let pending = close(&mut world, &mut heap, entry, Closure::Pending).unwrap();
    let reaches = close(&mut world, &mut heap, entry, Closure::Reaches).unwrap();
    let size = world.id(entry).expect("room for a place");
    assert!(!pending.places.contains(size));
    assert!(reaches.places.contains(size));
    let record = world.record(&mut heap, entry).unwrap();
    assert_eq!(record.reads.items.len(), 1);
    assert_eq!(world.table.place(record.reads.items[0]).expr, ten);
}

/// An amount that is not supplied consults the lists of the rows that may hold its units, also one of
/// a row of which no row is made, and needs none of them.
#[test]
fn an_amount_consults_the_lists_below_the_rows_there_are() {
    let mut e = Exprs::new();
    let a = given_list(&mut e, 0, Elem::Inst(vec![1]));
    let b = given_list(&mut e, 1, Elem::Inst(vec![1]));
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
        &[(0, 2, 60)],
    );
    let mut heap = Heap::new();
    let req = request(
        &mut heap,
        &[(vec![l(0)], V::Rows(1)), (vec![l(1)], V::Rows(1))],
    );
    let ctx = Ctx::new(&prepared, &req);
    let memo = answer(ctx, &mut heap);
    let place = ctx.root_places(&mut heap)[2];
    let (open, known) = query(ctx, &mut heap, &memo, place).unwrap();
    assert!(open.spells(&[l(2)]));
    assert!(!known.spells(&[l(2)]));
    for label in 0..=1 {
        assert!(!open.spells(&[l(label)]));
        assert!(known.spells(&[l(label)]));
        let below = [l(label), p(1), l(0)];
        assert!(!open.spells(&below));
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
    let prepared = planned(program(exprs, vec![taxpayer, rates], vec![]), &[]);

    for supplied in [Some(false), Some(true), None, Some(false)] {
        let mut heap = Heap::new();
        let mut input = Request::new();
        if let Some(value) = supplied {
            let key = path_push(&mut heap, 0, l(0));
            let id = input.add(ReqVal::Bool(value));
            input.supply(key, id);
        }
        let ctx = Ctx::new(&prepared, &input);
        let memo = answer(ctx, &mut heap);
        let roots = ctx.root_places(&mut heap);
        let direct = explain(ctx, &mut heap, &memo, roots[1]).unwrap();
        let conditional = explain(ctx, &mut heap, &memo, roots[2]).unwrap();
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
    let staff = given_list(&mut exprs, 1, Elem::Inst(vec![1]));
    let payments = given_list(&mut exprs, 2, Elem::Inst(vec![2]));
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
    let prepared = planned(payroll, &[]);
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
        assert_eq!(intake(Ctx::new(&prepared, &data), &heap), accepted);
        assert_eq!(heap.cells.len(), paths);
    }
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
        let a = evidence(&p, &[]);
        let found =
            missing_list_fallback(&p, &a).expect("BUG: the machine has room for the program");
        assert_eq!(found, expected);
    }
}

/// A part of a bill of materials: `components` (0), rows of itself, `quantity` (1), a number,
/// `own_cost` (2), an amount, and `unit_cost` (3), `own_cost` plus the sum of `quantity` times
/// `unit_cost` over the components. The part has the unit 0 of the measure 0, of the size 1.
fn bill_of_materials_program() -> Program {
    let mut e = Exprs::new();
    let one = num(&mut e, 1);
    let components = given_list(&mut e, 0, Elem::Row(0));
    let quantity = e.intern(Node::Given(1, None));
    let own_cost = e.intern(Node::Given(2, None));
    let name0 = e.intern(Node::Name(0));
    let name2 = e.intern(Node::Name(2));
    let b0 = e.intern(Node::Binder(0));
    let of_quantity = e.intern(Node::Project(b0, 1, vec![0], num_ty()));
    let of_cost = e.intern(Node::Project(b0, 3, vec![0], amount_ty()));
    let cost = e.intern(Node::Prim(Op::Mul, vec![of_quantity, of_cost]));
    let below = e.intern(Node::Sum(name0, cost, Elem::Measure(dim())));
    let unit_cost = e.intern(Node::Prim(Op::Add, vec![name2, below]));
    let members = vec![
        member(0, rows_ty(0), components),
        member(1, num_ty(), quantity),
        member(2, amount_ty(), own_cost),
        member(3, amount_ty(), unit_cost),
    ];
    program(
        e,
        vec![unit_def(members, 0, &[0], one)],
        vec![MeasureDecl::Own],
    )
}

/// The bill of materials with one component in each part: what `query` and `required` read of paths, and
/// what they put on the stack of places to compute. Those of `query` grow by the same amount for
/// every part, and those of `required` do not depend on the parts.
#[test]
fn query_reads_the_path_of_each_nested_part_once() {
    use crate::eval::cells::take_path_steps;
    use crate::eval::query::ways::take_stack_steps;
    let prepared = planned(bill_of_materials_program(), &[(0, 2, 60)]);
    let cost_of = |depth: usize| {
        let mut entries = Vec::new();
        let mut path = Vec::new();
        let below = |path: &[Seg], label: usize| {
            let mut key = path.to_vec();
            key.push(l(label));
            key
        };
        for level in 0..=depth {
            if level > 0 {
                entries.push((below(&path, 1), V::Num(1)));
            }
            entries.push((below(&path, 2), V::Amount(1, vec![(path.clone(), 0, 0, 1)])));
            if level < depth {
                let list = below(&path, 0);
                path = list.clone();
                path.push(p(1));
                entries.push((list, V::Rows(1)));
            }
        }
        let mut heap = Heap::new();
        let supplied = request(&mut heap, &entries);
        let ctx = Ctx::new(&prepared, &supplied);
        let memo = answer(ctx, &mut heap);
        let total = ctx.root_places(&mut heap)[3];
        assert!(matches!(outcome_at(&memo, total), Outcome::Val(_)));
        // the first query computes every place of the answer as well
        query(ctx, &mut heap, &memo, total).unwrap();
        take_path_steps();
        take_stack_steps();
        query(ctx, &mut heap, &memo, total).unwrap();
        let of_query = [take_path_steps(), take_stack_steps()];
        required(ctx, &mut heap, &memo, total).unwrap();
        (of_query, [take_path_steps(), take_stack_steps()])
    };
    let (of_50, required_50) = cost_of(50);
    let (of_100, required_100) = cost_of(100);
    let (of_200, required_200) = cost_of(200);
    for k in 0..2 {
        assert!(of_100[k] > of_50[k]);
        assert_eq!(of_200[k] - of_100[k], 2 * (of_100[k] - of_50[k]));
    }
    assert_eq!(required_50, required_100);
    assert_eq!(required_100, required_200);
}

#[test]
fn pending_choice_does_not_expand_applications_behind_an_empty_first_row() {
    let mut e = Exprs::new();
    let yes = e.intern(Node::Boolean(true));
    let mut definitions = vec![def(vec![member(0, bool_ty(), yes)])];
    let depth = 62;
    for d in 0..depth {
        let mut branches = Vec::new();
        for site in 0..2 {
            let child = e.intern(Node::Apply(d, site, Vec::new()));
            branches.push(e.intern(Node::Project(child, 0, vec![d], bool_ty())));
        }
        let both = e.intern(Node::And(branches));
        definitions.push(def(vec![member(0, bool_ty(), both)]));
    }
    let guard = e.intern(Node::Given(0, None));
    let rows = given_list(&mut e, 1, Elem::Inst(vec![depth]));
    let list = e.intern(Node::Name(1));
    let first = e.intern(Node::First(list));
    let field = e.intern(Node::Project(first, 0, vec![depth], bool_ty()));
    let condition = e.intern(Node::Name(0));
    let choice = e.intern(Node::Choose(
        field,
        vec![Branch {
            condition,
            value: yes,
        }],
        bool_ty(),
    ));
    definitions.push(def(vec![
        member(0, bool_ty(), guard),
        member(1, insts_ty(depth), rows),
        member(2, bool_ty(), choice),
    ]));
    let mut program = program(e, definitions, Vec::new());
    program.root = depth + 1;
    let prepared = planned(program, &[]);
    let empty = Request::new();
    let ctx = Ctx::new(&prepared, &empty);
    let mut heap = Heap::new();
    let memo = answer(ctx, &mut heap);
    let target = ctx.root_places(&mut heap)[2];
    let (open, known) = query(ctx, &mut heap, &memo, target).unwrap();
    assert!(open.spells(&[l(0)]));
    assert!(!open.spells(&[l(1)]));
    assert!(known.spells(&[l(1)]));
}

#[test]
fn opposite_arms_need_both_amounts_under_each_shared_guard_decision() {
    use crate::eval::storage::Reservations;

    let mut e = Exprs::new();
    let guard = e.intern(Node::Given(0, None));
    let x = e.intern(Node::Given(1, None));
    let y = e.intern(Node::Given(2, None));
    let test = e.intern(Node::Name(0));
    let a = e.intern(Node::Name(1));
    let b = e.intern(Node::Name(2));
    let first = e.intern(Node::Choose(
        b,
        vec![Branch {
            condition: test,
            value: a,
        }],
        num_ty(),
    ));
    let second = e.intern(Node::Choose(
        a,
        vec![Branch {
            condition: test,
            value: b,
        }],
        num_ty(),
    ));
    let left = e.intern(Node::Name(3));
    let right = e.intern(Node::Name(4));
    let sum = e.intern(Node::Prim(Op::Add, vec![left, right]));
    let root = def(vec![
        member(0, bool_ty(), guard),
        member(1, num_ty(), x),
        member(2, num_ty(), y),
        member(3, num_ty(), first),
        member(4, num_ty(), second),
        member(5, num_ty(), sum),
    ]);
    let prepared = planned(program(e, vec![root], vec![]), &[]);
    let data = Request::new();
    let ctx = Ctx::new(&prepared, &data);
    let mut heap = Heap::new();
    let memo = answer(ctx, &mut heap);
    let roots = ctx.root_places(&mut heap);
    let g = memo.index_of(roots[0]).unwrap();
    let free = Reservations::check_prefixes(|host| {
        let mut cells = Heap::new();
        let entries = answer(ctx, &mut cells);
        super::conditions::label_free(ctx, &mut cells, &entries, (1, true), host)
    });
    assert!(free[g]);
    assert!(!free[memo.index_of(roots[1]).unwrap()]);
    assert!(free[memo.index_of(roots[2]).unwrap()]);
    let target = memo.index_of(roots[5]).unwrap();
    for label in 0..3 {
        let keep = Reservations::check_prefixes(|host| {
            let mut cells = Heap::new();
            let entries = answer(ctx, &mut cells);
            let input = super::conditions::Selection {
                memo: &entries,
                target,
                guards: &[g],
            };
            let base = vec![false; entries.entries.len()];
            super::conditions::retain_label(ctx, &mut cells, input, &base, (label, true), host)
        });
        assert!(keep);
    }
    let public = Reservations::check_prefixes(|host| {
        let mut cells = Heap::new();
        let entries = answer(ctx, &mut cells);
        let got = super::try_required(ctx, &mut cells, &entries, roots[5], host)?;
        let required = (0..3)
            .map(|id| path_of(&mut cells, &[l(id)]))
            .collect::<Vec<_>>();
        Ok((required_ks(got), required))
    });
    assert_eq!(public.0, Ks::Keys(public.1));
    let direct = required(ctx, &mut heap, &memo, roots[5]).unwrap();
    let expected = (0..3)
        .map(|id| path_of(&mut heap, &[l(id)]))
        .collect::<Vec<_>>();
    assert_eq!(required_ks(direct), Ks::Keys(expected));
    let selected = Reservations::check_prefixes(|host| {
        let mut heap = Heap::new();
        let memo = answer(ctx, &mut heap);
        let mut sets = Vec::new();
        let mut rows = Vec::new();
        for row in &memo.entries {
            rows.push(sets.len());
            sets.push(
                match required_ks(
                    super::machine::required(
                        &mut World::new(ctx, Kind::Accepting),
                        &mut heap,
                        row.place,
                    )
                    .unwrap(),
                ) {
                    Ks::All => super::machine::KeySet::All,
                    Ks::Keys(keys) => {
                        let mut ids = super::table::IdSet::new();
                        for key in keys {
                            ids.insert(key);
                        }
                        super::machine::KeySet::Keys(ids)
                    }
                },
            );
        }
        let answers = super::conditions::Answers { sets, rows };
        let keys = answers.collect(ctx, &mut heap, &memo, target, &[g], host)?;
        let super::machine::RequiredKeys::Keys(finite) = keys else {
            panic!("the sum has a value when all three inputs are supplied");
        };
        let expected = (0..3)
            .map(|id| path_of(&mut heap, &[l(id)]))
            .collect::<Vec<_>>();
        Ok((finite, expected))
    });
    assert_eq!(selected.0, selected.1);
    for label in 0..3 {
        let key = path_of(&mut heap, &[l(label)]);
        let mut base = Vec::new();
        for row in &memo.entries {
            let open = match required_ks(
                super::machine::required(
                    &mut World::new(ctx, Kind::Accepting),
                    &mut heap,
                    row.place,
                )
                .unwrap(),
            ) {
                Ks::All => true,
                Ks::Keys(keys) => keys.contains(&key),
            };
            base.push(open);
        }
        let required = Reservations::check_prefixes(|host| {
            let mut heap = Heap::new();
            let memo = answer(ctx, &mut heap);
            super::conditions::mandatory(ctx, &mut heap, &memo, &base, target, &[g], host)
        });
        assert!(required);
        for decision in [false, true] {
            let left = Reservations::check_prefixes(|host| {
                let mut heap = Heap::new();
                let memo = answer(ctx, &mut heap);
                let same = super::conditions::flags(ctx, &mut heap, &memo, g, host)?;
                super::conditions::restrict(ctx, &mut heap, &memo, &base, &same, decision, host)
            });
            assert_eq!(left[target], 0);
            let first = memo.index_of(roots[3]).unwrap();
            let second = memo.index_of(roots[4]).unwrap();
            assert_eq!(left[first] == 0, label == 0 || (label == 1) == decision);
            assert_eq!(left[second] == 0, label == 0 || (label == 2) == decision);
        }
    }
}

#[test]
fn contradictory_guard_keeps_only_the_test_through_every_refusal_prefix() {
    use crate::eval::storage::Reservations;

    let mut e = Exprs::new();
    let guard = e.intern(Node::Given(0, None));
    let input = e.intern(Node::Given(1, None));
    let condition = e.intern(Node::Name(0));
    let price = e.intern(Node::Name(1));
    let zero = num(&mut e, 0);
    let inner = e.intern(Node::Choose(
        price,
        vec![Branch {
            condition,
            value: zero,
        }],
        num_ty(),
    ));
    let value = e.intern(Node::Name(2));
    let total = e.intern(Node::Choose(
        zero,
        vec![Branch { condition, value }],
        num_ty(),
    ));
    let root = def(vec![
        member(0, bool_ty(), guard),
        member(1, num_ty(), input),
        member(2, num_ty(), inner),
        member(3, num_ty(), total),
    ]);
    let prepared = planned(program(e, vec![root], vec![]), &[]);
    let data = Request::new();
    let ctx = Ctx::new(&prepared, &data);
    let checked = Reservations::check_prefixes(|host| {
        let mut heap = Heap::new();
        let memo = answer(ctx, &mut heap);
        let target = ctx.root_places(&mut heap)[3];
        let (open, known) = super::try_query(ctx, &mut heap, &memo, target, host)?;
        Ok((
            open.spells(&[l(0)]),
            open.spells(&[l(1)]),
            known.spells(&[l(1)]),
        ))
    });
    assert_eq!(checked, (true, false, false));
    let mut heap = Heap::new();
    let memo = answer(ctx, &mut heap);
    let target = ctx.root_places(&mut heap)[3];
    let (open, known) = query(ctx, &mut heap, &memo, target).unwrap();
    assert_eq!(
        (
            open.spells(&[l(0)]),
            open.spells(&[l(1)]),
            known.spells(&[l(1)])
        ),
        checked
    );
}

#[test]
fn strict_dependencies_follow_shared_operands_once_and_ignore_other_roots() {
    use crate::eval::storage::Reservations;

    let mut e = Exprs::new();
    let sales = e.intern(Node::Given(0, None));
    let rate = e.intern(Node::Given(1, None));
    let unused = e.intern(Node::Given(2, None));
    let one = num(&mut e, 1);
    let factor = e.intern(Node::Given(3, Some(one)));
    let a = e.intern(Node::Name(0));
    let b = e.intern(Node::Name(1));
    let f = e.intern(Node::Name(3));
    let subtotal = e.intern(Node::Prim(Op::Mul, vec![b, a]));
    let both = e.intern(Node::Prim(Op::Add, vec![subtotal, subtotal]));
    let total = e.intern(Node::Prim(Op::Mul, vec![both, f]));
    let root = def(vec![
        member(0, num_ty(), sales),
        member(1, num_ty(), rate),
        member(2, num_ty(), unused),
        member(3, num_ty(), factor),
        member(4, num_ty(), total),
    ]);
    let prepared = planned(program(e, vec![root], vec![]), &[]);
    let data = Request::new();
    let ctx = Ctx::new(&prepared, &data);
    let keys = Reservations::check_prefixes(|host| {
        let mut heap = Heap::new();
        let memo = answer(ctx, &mut heap);
        let target = ctx.root_places(&mut heap)[4];
        assert!(super::inspection::use_scan(ctx, &memo, target.expr));
        let result = super::try_required(ctx, &mut heap, &memo, target, host)?;
        let expected = vec![path_of(&mut heap, &[l(0)]), path_of(&mut heap, &[l(1)])];
        assert_eq!(required_ks(result), Ks::Keys(expected.clone()));
        let direct = required(ctx, &mut heap, &memo, target).unwrap();
        assert_eq!(required_ks(direct), Ks::Keys(expected.clone()));
        Ok(expected)
    });
    assert_eq!(keys.len(), 2);
}
