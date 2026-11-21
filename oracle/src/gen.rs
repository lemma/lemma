//! Random well-typed programs.
//!
//! Every generator returns an expression with a flag: whether the Rust static
//! semantics types it as `veto` (`Type::Never`), which happens when every value it
//! can take is a `veto` literal. Folds other than `count` need a body of a concrete
//! type, so their bodies are drawn until the flag is false.

use crate::ir::{Def, Expr, FoldKind, ListOp, OpKind, Param, Program, ResultDecl, Ty, INNER};
use crate::rng::Rng;

pub const ROOT: usize = 0;

/// The path segments applications are named with. Two applications may share one,
/// so they share their request keys.
const APPLY_NAMES: [&str; 2] = ["inner", "other"];

const VETO_MESSAGE: &str = "not eligible";

/// What a term may read where it is generated.
#[derive(Clone)]
struct Scope {
    def: usize,
    /// Parameters `0..params` of `def`.
    params: usize,
    /// Results `0..results` of `def`.
    results: usize,
    /// Enclosing binders: binder, element type, whether the elements are typed `veto`.
    bound: Vec<(usize, Ty, bool)>,
    /// Whether the term may apply `INNER`.
    apply: bool,
}

impl Scope {
    fn with_binder(&self, binder: usize, ty: Ty, never: bool) -> Scope {
        let mut scope = self.clone();
        scope.bound.push((binder, ty, never));
        scope
    }
}

/// A generated term and whether it is typed `veto`.
type Gen = (Expr, bool);

struct Generator<'a> {
    rng: &'a mut Rng,
    /// Indexed by definition; `ROOT` is filled after `INNER`.
    defs: Vec<Def>,
    /// Per definition and result: whether the result is typed `veto`.
    never: Vec<Vec<bool>>,
    binders: Vec<String>,
}

pub fn program(rng: &mut Rng) -> Program {
    let mut generator = Generator {
        rng,
        defs: vec![
            Def {
                name: "main".to_string(),
                params: Vec::new(),
                results: Vec::new(),
            },
            Def {
                name: "inner".to_string(),
                params: Vec::new(),
                results: Vec::new(),
            },
        ],
        never: vec![Vec::new(), Vec::new()],
        binders: Vec::new(),
    };
    generator.definition(INNER, "y", (1, 3), "s", (1, 3));
    generator.definition(ROOT, "x", (1, 4), "r", (1, 5));
    Program {
        defs: generator.defs,
        binders: generator.binders,
    }
}

impl Generator<'_> {
    /// Fills `def` with a number of parameters and results drawn from the given ranges.
    fn definition(
        &mut self,
        def: usize,
        param_prefix: &str,
        (min_params, max_params): (i64, i64),
        result_prefix: &str,
        (min_results, max_results): (i64, i64),
    ) {
        let params = self.rng.range(min_params, max_params);
        for index in 0..params {
            let index = usize::try_from(index).expect("BUG: small counts only");
            let param = self.param(def, index, format!("{param_prefix}{index}"));
            self.defs[def].params.push(param);
        }
        let results = self.rng.range(min_results, max_results);
        for index in 0..results {
            let index = usize::try_from(index).expect("BUG: small counts only");
            let ty = if def == ROOT {
                self.rng
                    .pick(vec![(3, Ty::Num), (2, Ty::Bool), (1, Ty::Inner)])
            } else {
                self.rng.pick(vec![(3, Ty::Num), (2, Ty::Bool)])
            };
            let scope = Scope {
                def,
                params: self.defs[def].params.len(),
                results: index,
                bound: Vec::new(),
                apply: def == ROOT,
            };
            let depth = u32::try_from(self.rng.range(2, 4)).expect("BUG: small depths only");
            let (body, never) = self.expr(&scope, ty, depth);
            self.defs[def].results.push(ResultDecl {
                name: format!("{result_prefix}{index}"),
                ty,
                body,
            });
            self.never[def].push(never);
        }
    }

    fn param(&mut self, def: usize, index: usize, name: String) -> Param {
        let ty = self.rng.pick(vec![(3, Ty::Num), (1, Ty::Bool)]);
        let (minimum, maximum) = if ty == Ty::Num {
            let minimum = self.rng.chance(35).then(|| self.rng.range(-2, 2));
            let maximum = self
                .rng
                .chance(35)
                .then(|| minimum.unwrap_or(-2) + self.rng.range(0, 5));
            (minimum, maximum)
        } else {
            (None, None)
        };
        let scope = Scope {
            def,
            params: index,
            results: 0,
            bound: Vec::new(),
            apply: false,
        };
        let default = match self.rng.below(10) {
            0..=4 => None,
            5..=7 => Some(self.literal(ty)),
            _ => {
                let depth = u32::try_from(self.rng.range(1, 2)).expect("BUG: small depths only");
                Some(self.expr(&scope, ty, depth).0)
            }
        };
        // A literal default that fails its literal bounds is a static error (`CORE.md` 6.5).
        let default = default.map(|default| match default {
            Expr::Num(numer, denom) => {
                if minimum.is_some_and(|low| numer < low * denom) {
                    Expr::Num(minimum.expect("BUG: checked above"), 1)
                } else if maximum.is_some_and(|high| numer > high * denom) {
                    Expr::Num(maximum.expect("BUG: checked above"), 1)
                } else {
                    Expr::Num(numer, denom)
                }
            }
            other => other,
        });
        Param {
            name,
            ty,
            default,
            minimum,
            maximum,
        }
    }

    fn literal(&mut self, ty: Ty) -> Expr {
        match ty {
            Ty::Num => {
                let denom = self.rng.pick(vec![(6, 1), (1, 2), (1, 3)]);
                Expr::Num(self.rng.range(-3, 6), denom)
            }
            Ty::Bool => Expr::Bool(self.rng.flip()),
            Ty::Inner => panic!("BUG: instances have no literals"),
        }
    }

    fn binder(&mut self) -> usize {
        let id = self.binders.len();
        self.binders.push(format!("e{id}"));
        id
    }

    fn expr(&mut self, scope: &Scope, ty: Ty, depth: u32) -> Gen {
        match ty {
            Ty::Num => self.number(scope, depth),
            Ty::Bool => self.boolean(scope, depth),
            Ty::Inner => (self.instance(scope, depth), false),
        }
    }

    /// An expression not typed `veto`.
    fn solid(&mut self, scope: &Scope, ty: Ty, depth: u32) -> Expr {
        for _ in 0..1000 {
            let (expr, never) = self.expr(scope, ty, depth);
            if !never {
                return expr;
            }
        }
        panic!("BUG: no {ty:?} expression of a concrete type in 1000 draws")
    }

    fn leaf(&mut self, scope: &Scope, ty: Ty) -> Gen {
        let mut options: Vec<(u64, Gen)> = vec![(4, (self.literal(ty), false))];
        for index in 0..scope.params {
            if self.defs[scope.def].params[index].ty == ty {
                options.push((
                    3,
                    (
                        Expr::Param {
                            def: scope.def,
                            index,
                        },
                        false,
                    ),
                ));
            }
        }
        for index in 0..scope.results {
            if self.defs[scope.def].results[index].ty == ty {
                options.push((
                    2,
                    (
                        Expr::Result {
                            def: scope.def,
                            index,
                        },
                        self.never[scope.def][index],
                    ),
                ));
            }
        }
        for (binder, element, never) in &scope.bound {
            if *element == ty {
                options.push((4, (Expr::Bound(*binder), *never)));
            }
        }
        let message = self.rng.flip().then(|| VETO_MESSAGE.to_string());
        options.push((1, (Expr::Veto(message), true)));
        self.rng.pick(options)
    }

    /// The fields of `INNER` of type `ty`, with whether each is typed `veto`.
    fn fields(&self, ty: Ty) -> Vec<(String, bool)> {
        let inner = &self.defs[INNER];
        let params = inner
            .params
            .iter()
            .filter(|param| param.ty == ty)
            .map(|param| (param.name.clone(), false));
        let results = inner
            .results
            .iter()
            .zip(&self.never[INNER])
            .filter(|(result, _)| result.ty == ty)
            .map(|(result, never)| (result.name.clone(), *never));
        params.chain(results).collect()
    }

    fn project(&mut self, scope: &Scope, ty: Ty, depth: u32) -> Gen {
        let fields = self.fields(ty);
        let (field, never) = fields[usize::try_from(
            self.rng
                .below(u64::try_from(fields.len()).expect("BUG: few fields")),
        )
        .expect("BUG: few fields")]
        .clone();
        let record = self.instance(scope, depth.saturating_sub(1));
        (Expr::Project(Box::new(record), field), never)
    }

    fn can_project(&self, scope: &Scope, ty: Ty) -> bool {
        scope.apply && !self.fields(ty).is_empty()
    }

    fn number(&mut self, scope: &Scope, depth: u32) -> Gen {
        if depth == 0 || self.rng.chance(25) {
            return self.leaf(scope, Ty::Num);
        }
        let below = depth - 1;
        let project = if self.can_project(scope, Ty::Num) {
            2
        } else {
            0
        };
        match self
            .rng
            .pick(vec![(4, 0), (2, 1), (3, 2), (2, 3), (project, 4)])
        {
            0 => {
                let op = self.rng.pick(vec![
                    (1, OpKind::Add),
                    (1, OpKind::Sub),
                    (1, OpKind::Mul),
                    (1, OpKind::Div),
                ]);
                let (left, left_never) = self.number(scope, below);
                let (right, right_never) = self.number(scope, below);
                // A literal division by a literal zero is a static error (`CORE.md` 6.5).
                let right = match (&left, right) {
                    (Expr::Num(..), Expr::Num(0, _)) if op == OpKind::Div => Expr::Num(2, 1),
                    (_, right) => right,
                };
                (Expr::Op(op, vec![left, right]), left_never && right_never)
            }
            1 => self.choose(scope, Ty::Num, depth),
            2 => {
                let kind = self.rng.pick(vec![
                    (3, FoldKind::Sum),
                    (1, FoldKind::Avg),
                    (1, FoldKind::Product),
                    (2, FoldKind::Min),
                    (2, FoldKind::Max),
                    (2, FoldKind::Count),
                ]);
                (self.fold(scope, kind, below), false)
            }
            3 => self.element(scope, Ty::Num, below),
            _ => self.project(scope, Ty::Num, depth),
        }
    }

    fn boolean(&mut self, scope: &Scope, depth: u32) -> Gen {
        if depth == 0 || self.rng.chance(25) {
            return self.leaf(scope, Ty::Bool);
        }
        let below = depth - 1;
        let project = if self.can_project(scope, Ty::Bool) {
            1
        } else {
            0
        };
        match self.rng.pick(vec![
            (3, 0),
            (1, 1),
            (1, 2),
            (2, 3),
            (2, 4),
            (1, 5),
            (2, 6),
            (1, 7),
            (project, 8),
        ]) {
            0 => {
                let op = self.rng.pick(vec![
                    (1, OpKind::Gt),
                    (1, OpKind::Lt),
                    (1, OpKind::Ge),
                    (1, OpKind::Le),
                    (1, OpKind::Is),
                    (1, OpKind::IsNot),
                ]);
                let left = self.number(scope, below).0;
                let right = self.number(scope, below).0;
                (Expr::Op(op, vec![left, right]), false)
            }
            1 => {
                let op = self.rng.pick(vec![(1, OpKind::Is), (1, OpKind::IsNot)]);
                let left = self.boolean(scope, below).0;
                let right = self.boolean(scope, below).0;
                (Expr::Op(op, vec![left, right]), false)
            }
            2 => {
                let operand = self.boolean(scope, below).0;
                (Expr::Op(OpKind::Not, vec![operand]), false)
            }
            3 => {
                let count = self.rng.range(1, 3);
                let operands = (0..count).map(|_| self.boolean(scope, below).0).collect();
                if self.rng.flip() {
                    (Expr::And(operands), false)
                } else {
                    (Expr::Or(operands), false)
                }
            }
            4 => {
                let ty = if scope.apply {
                    self.rng
                        .pick(vec![(3, Ty::Num), (2, Ty::Bool), (1, Ty::Inner)])
                } else {
                    self.rng.pick(vec![(3, Ty::Num), (2, Ty::Bool)])
                };
                let operand = self.expr(scope, ty, below).0;
                (Expr::IsVeto(Box::new(operand)), false)
            }
            5 => self.choose(scope, Ty::Bool, depth),
            6 => {
                let kind = self.rng.pick(vec![(1, FoldKind::Any), (1, FoldKind::All)]);
                (self.fold(scope, kind, below), false)
            }
            7 => self.element(scope, Ty::Bool, below),
            _ => self.project(scope, Ty::Bool, depth),
        }
    }

    fn instance(&mut self, scope: &Scope, depth: u32) -> Expr {
        assert!(scope.apply, "BUG: an instance outside the root");
        let results: Vec<usize> = (0..scope.results)
            .filter(|index| self.defs[scope.def].results[*index].ty == Ty::Inner)
            .collect();
        let result = if results.is_empty() { 0 } else { 2 };
        let choose = if depth > 0 { 1 } else { 0 };
        match self.rng.pick(vec![(4, 0), (result, 1), (choose, 2)]) {
            0 => {
                let mut args = Vec::new();
                for index in 0..self.defs[INNER].params.len() {
                    if self.rng.chance(40) {
                        let ty = self.defs[INNER].params[index].ty;
                        let arg = self.expr(scope, ty, depth.saturating_sub(1)).0;
                        args.push((index, arg));
                    }
                }
                let name = APPLY_NAMES[usize::from(self.rng.flip())].to_string();
                Expr::Apply {
                    def: INNER,
                    name,
                    args,
                }
            }
            1 => Expr::Result {
                def: scope.def,
                index: results[usize::try_from(
                    self.rng
                        .below(u64::try_from(results.len()).expect("BUG: few results")),
                )
                .expect("BUG: few results")],
            },
            _ => self.choose(scope, Ty::Inner, depth).0,
        }
    }

    fn choose(&mut self, scope: &Scope, ty: Ty, depth: u32) -> Gen {
        let below = depth.saturating_sub(1);
        let (default, mut never) = self.expr(scope, ty, below);
        let count = self.rng.range(0, 3);
        let branches = (0..count)
            .map(|_| {
                let condition = self.boolean(scope, below).0;
                let (body, body_never) = self.expr(scope, ty, below);
                never &= body_never;
                (condition, body)
            })
            .collect();
        (Expr::Choose(Box::new(default), branches), never)
    }

    /// A fold; its type is concrete.
    fn fold(&mut self, scope: &Scope, kind: FoldKind, depth: u32) -> Expr {
        let element = match kind {
            FoldKind::Count => self.rng.pick(vec![(1, Ty::Num), (1, Ty::Bool)]),
            FoldKind::Any | FoldKind::All => Ty::Bool,
            _ => Ty::Num,
        };
        let (list, never) = self.list(scope, element, depth);
        let binder = self.binder();
        let inner = scope.with_binder(binder, element, never);
        let body = match kind {
            FoldKind::Count => Expr::Bound(binder),
            _ => self.solid(&inner, element, depth.saturating_sub(1)),
        };
        Expr::Binding {
            op: ListOp::Fold(kind),
            list: Box::new(list),
            binder,
            body: Box::new(body),
        }
    }

    /// `first`, `last` or `find` of a list of `ty`.
    fn element(&mut self, scope: &Scope, ty: Ty, depth: u32) -> Gen {
        let (list, never) = self.list(scope, ty, depth);
        let expr = match self.rng.below(3) {
            0 => Expr::First(Box::new(list)),
            1 => Expr::Last(Box::new(list)),
            _ => {
                let binder = self.binder();
                let inner = scope.with_binder(binder, ty, never);
                let body = self.boolean(&inner, depth.saturating_sub(1)).0;
                Expr::Binding {
                    op: ListOp::Find,
                    list: Box::new(list),
                    binder,
                    body: Box::new(body),
                }
            }
        };
        (expr, never)
    }

    /// A list of `ty`, and whether its elements are typed `veto`.
    fn list(&mut self, scope: &Scope, ty: Ty, depth: u32) -> Gen {
        let below = depth.saturating_sub(1);
        let choice = if depth == 0 {
            0
        } else {
            self.rng.pick(vec![(3, 0), (2, 1), (2, 2)])
        };
        match choice {
            0 => {
                let count = self.rng.range(0, 3);
                let elements: Vec<Gen> = (0..count).map(|_| self.expr(scope, ty, below)).collect();
                let never = !elements.is_empty() && elements.iter().all(|(_, never)| *never);
                (
                    Expr::List(elements.into_iter().map(|(expr, _)| expr).collect(), ty),
                    never,
                )
            }
            1 => {
                let (list, never) = self.list(scope, ty, below);
                let binder = self.binder();
                let inner = scope.with_binder(binder, ty, never);
                let body = self.boolean(&inner, below).0;
                (
                    Expr::Binding {
                        op: ListOp::Filter,
                        list: Box::new(list),
                        binder,
                        body: Box::new(body),
                    },
                    never,
                )
            }
            _ => {
                let source = self.rng.pick(vec![(1, Ty::Num), (1, Ty::Bool)]);
                let (list, source_never) = self.list(scope, source, below);
                let binder = self.binder();
                let inner = scope.with_binder(binder, source, source_never);
                let (body, never) = self.expr(&inner, ty, below);
                (
                    Expr::Binding {
                        op: ListOp::Map,
                        list: Box::new(list),
                        binder,
                        body: Box::new(body),
                    },
                    never,
                )
            }
        }
    }
}
