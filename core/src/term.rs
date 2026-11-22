//! Terms, definitions and programs (`CORE.md` sections 4 and 5).

use std::collections::HashMap;

use crate::date::Date;
use crate::rational::RationalInteger;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct DefId(pub usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TermId(pub usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct BinderId(pub usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ImplicitId(pub usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FamilyId(pub usize);

/// A source location. Terms built directly in tests may have none.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct CoreSpan {
    pub line: usize,
    pub col: usize,
}

impl std::fmt::Display for CoreSpan {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Type {
    Bool,
    Number,
    Ratio,
    Measure(FamilyId),
    /// An intermediate product or quotient of measures whose dimension no named
    /// family in scope has (`CORE.md` 4.2). Only `*`, `/`, `^`, `as` and `in` take it.
    Dim(Dimension),
    Text,
    Date,
    Time,
    /// A half-open interval of an ordered type, stored with its lower end first.
    Range(Box<Type>),
    List(Box<Type>),
    Instance(DefId),
    /// An instance of one of the versions of a spec, sorted and distinct (`family(n)`, `CORE.md` 5.7).
    Versions(Vec<DefId>),
    /// The type of `veto`: unifies with every type.
    Never,
}

impl std::fmt::Display for Type {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Type::Bool => write!(f, "boolean"),
            Type::Number => write!(f, "number"),
            Type::Ratio => write!(f, "ratio"),
            Type::Measure(family) => write!(f, "measure#{}", family.0),
            Type::Dim(dimension) => write!(
                f,
                "dimension {}",
                dimension
                    .iter()
                    .map(|(base, exponent)| format!("#{}^{exponent}", base.0))
                    .collect::<Vec<_>>()
                    .join(" ")
            ),
            Type::Text => write!(f, "text"),
            Type::Date => write!(f, "date"),
            Type::Time => write!(f, "time"),
            Type::Range(element) => write!(f, "{element} range"),
            Type::List(element) => write!(f, "{element} list"),
            Type::Instance(def) => write!(f, "instance#{}", def.0),
            Type::Versions(defs) => write!(
                f,
                "one of instances {}",
                defs.iter()
                    .map(|def| format!("#{}", def.0))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Type::Never => write!(f, "veto"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Literal {
    Bool(bool),
    Number(RationalInteger),
    Ratio(RationalInteger),
    Text(String),
    Date(Date),
    Time(crate::date::Time),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Gt,
    Lt,
    Ge,
    Le,
    Is,
    IsNot,
    Not,
    /// `^`: exact when the result is rational, else correctly rounded to 28 decimal
    /// places (`CORE.md` 8.1).
    Pow,
    /// Floored `mod`: the result takes the sign of the divisor.
    Mod,
    Abs,
    /// `as percent`, `as permille`: a number as the ratio of the same value; a ratio unchanged.
    ToRatio,
    /// `lo...hi`: a range, stored with its lower end first.
    RangeOf,
    /// `x in r`: the lower end is included, the upper end is not.
    In,
    Lower,
    Upper,
    /// `as number`: a number unchanged, or the width of a number range.
    ToNumber,
    /// An approximate function of a number (`CORE.md` 8.1).
    Math(MathFunction),
}

/// The approximate functions of `CORE.md` 8.1 besides `^`: the exact value when it is
/// rational, else the value correctly rounded to 28 decimal places.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MathFunction {
    Sqrt,
    Sin,
    Cos,
    Tan,
    Asin,
    Acos,
    Atan,
    /// The natural logarithm.
    Log,
    Exp,
}

/// `-> round`, `-> floor`, `-> ceil`. An exact half rounds away from zero.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RoundingMode {
    Round,
    Floor,
    Ceil,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FoldKind {
    Sum,
    Avg,
    Product,
    Min,
    Max,
    Count,
    Any,
    All,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Term {
    Literal(Literal),
    /// `magnitude unit`, sized by the instance `owner` names (`CORE.md` 3.3, 7.11).
    MeasureLiteral {
        magnitude: RationalInteger,
        family: FamilyId,
        unit: usize,
        owner: UnitOwner,
    },
    Param {
        def: DefId,
        index: usize,
    },
    Result {
        def: DefId,
        index: usize,
    },
    Bound(BinderId),
    Implicit(ImplicitId),
    Project {
        record: TermId,
        field: String,
    },
    /// Application. `name` is the path segment of the instance (`CORE.md` 7.2).
    /// `provides` binds implicit parameters for this instance and everything below
    /// it, evaluated in the caller's scope (`SUGAR.md` gap G7).
    Apply {
        def: DefId,
        name: String,
        args: Vec<(usize, TermId)>,
        provides: Vec<(ImplicitId, TermId)>,
    },
    /// `find(versions(n), key).version` (`CORE.md` 5.7): the candidate whose version
    /// starts last at or before `key`. Candidates are ordered by start; `None` is the
    /// beginning of time. No candidate in force is a computation veto.
    Select {
        key: TermId,
        candidates: Vec<(Option<Date>, TermId)>,
    },
    /// The instances of a list parameter of instance type, one per request row.
    Rows {
        def: DefId,
        param: usize,
    },
    Op {
        op: Op,
        operands: Vec<TermId>,
    },
    And(Vec<TermId>),
    Or(Vec<TermId>),
    /// The operand expressed in `unit` of `family`. The operand must be of that family.
    As {
        operand: TermId,
        family: FamilyId,
        unit: usize,
    },
    /// The operand's magnitude in `unit` of `family`, as a number.
    InUnit {
        operand: TermId,
        family: FamilyId,
        unit: usize,
    },
    Choose {
        default: TermId,
        branches: Vec<(TermId, TermId)>,
    },
    Veto(Option<String>),
    IsVeto(TermId),
    ListLiteral(Vec<TermId>),
    /// An empty list of a stated element type (`row list` in expression position).
    EmptyList(Type),
    Map {
        list: TermId,
        binder: BinderId,
        body: TermId,
    },
    Fold {
        kind: FoldKind,
        list: TermId,
        binder: BinderId,
        body: TermId,
    },
    Filter {
        list: TermId,
        binder: BinderId,
        body: TermId,
    },
    First(TermId),
    Last(TermId),
    /// The list ordered by a per-element key; stable.
    Sort {
        list: TermId,
        binder: BinderId,
        body: TermId,
        descending: bool,
    },
    /// The first `count` elements.
    Top {
        list: TermId,
        count: TermId,
    },
    /// The first element for which `body` is true. No match is a computation veto.
    /// Elements after the match are not read (`CORE.md` 7.10).
    Find {
        list: TermId,
        binder: BinderId,
        body: TermId,
    },
    /// The elements of `left`, then those of `right`.
    Append {
        left: TermId,
        right: TermId,
    },
    /// Rounding to an integer (number only), or to a multiple of a positive literal step.
    Round {
        mode: RoundingMode,
        operand: TermId,
        step: Option<TermId>,
    },
}

/// The instance that sizes a measure literal (`CORE.md` 6.3, `OwnKind` in
/// `core/lean/LemmaCore/Basic.lean`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnitOwner {
    /// The enclosing instance when its definition owns the family; no instance for a
    /// static family. A dynamic family owned by another definition needs `Term`.
    Scope,
    /// The instance the term evaluates to.
    Term(TermId),
    /// The instance whose parameter the literal binds: the literal is a direct argument
    /// of an application of the family's owner, evaluated in the callee's frame.
    Callee,
}

#[derive(Debug, Clone)]
pub enum Predicate {
    Minimum(TermId),
    Maximum(TermId),
    Options(Vec<TermId>),
}

#[derive(Debug, Clone)]
pub struct ParamDecl {
    pub name: String,
    pub ty: Type,
    pub default: Option<TermId>,
    pub predicates: Vec<Predicate>,
    /// For a measure of a dynamic family owned by another definition: the instance
    /// term (a `uses` instance) whose scales size the parameter's values (`CORE.md` 6.3).
    pub origin: Option<TermId>,
    pub term: TermId,
}

#[derive(Debug, Clone)]
pub struct ResultDecl {
    pub name: String,
    pub body: Option<TermId>,
    /// Required when the result is read through a self-list (structural recursion).
    pub declared: Option<Type>,
    pub term: TermId,
}

#[derive(Debug, Clone)]
pub struct Def {
    pub name: String,
    pub params: Vec<ParamDecl>,
    pub results: Vec<ResultDecl>,
    pub providers: Vec<(ImplicitId, TermId)>,
}

#[derive(Debug, Clone)]
pub enum Scale {
    Literal(RationalInteger),
    /// A term of the owner definition, evaluated per instance.
    Term(TermId),
}

#[derive(Debug, Clone)]
pub struct Family {
    pub owner: DefId,
    pub units: Vec<(String, Scale)>,
    /// `-> trait duration` or `-> trait calendar`: a family date arithmetic accepts.
    pub kind: Option<FamilyKind>,
    /// Exponents of base families (`CORE.md` 4.2). A family of literal units is its
    /// own base; a family of compound units has the product of its factors'.
    pub dimension: Dimension,
}

impl Family {
    /// A family whose units are all literal: no instance sizes its values (`CORE.md` 3.3).
    pub fn is_static(&self) -> bool {
        self.units
            .iter()
            .all(|(_, scale)| matches!(scale, Scale::Literal(_)))
    }

    pub fn is_literal(&self, unit: usize) -> bool {
        matches!(self.units[unit].1, Scale::Literal(_))
    }

    /// The first unit with a literal scale, if any.
    pub fn first_literal_unit(&self) -> Option<usize> {
        self.units
            .iter()
            .position(|(_, scale)| matches!(scale, Scale::Literal(_)))
    }

    /// The unit a value of the family is shown in when no operand gives one: the unit
    /// with literal factor 1, else the first unit with a literal factor, else the first
    /// unit (`CORE.md` 7.10).
    pub fn fallback_unit(&self) -> usize {
        assert!(
            !self.units.is_empty(),
            "BUG: a family that types a term has at least one unit"
        );
        let one = crate::rational::rational_new(1, 1);
        self.units
            .iter()
            .position(|(_, scale)| matches!(scale, Scale::Literal(factor) if *factor == one))
            .or_else(|| self.first_literal_unit())
            .unwrap_or(0)
    }
}

/// A dimension: base families and their non-zero exponents.
pub type Dimension = std::collections::BTreeMap<FamilyId, i32>;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FamilyKind {
    Duration,
    Calendar,
}

#[derive(Debug, Clone)]
pub enum RootBinding {
    /// The request's effective date. Never rebound (`CORE.md` 1.7).
    Now,
    /// The version instant: the request's date at the root, rebound per element of a versions list.
    Effective,
    /// A global instance: an application evaluated at the root (`CORE.md` 5.5).
    Global(TermId),
}

#[derive(Debug, Clone)]
pub struct ImplicitDecl {
    pub ty: Type,
    pub root: RootBinding,
}

#[derive(Debug, Clone)]
pub struct Program {
    pub terms: Vec<Term>,
    pub spans: Vec<Option<CoreSpan>>,
    pub defs: Vec<Def>,
    pub families: Vec<Family>,
    pub implicits: Vec<ImplicitDecl>,
    pub binders: Vec<String>,
}

impl Program {
    pub fn term(&self, id: TermId) -> &Term {
        &self.terms[id.0]
    }

    pub fn span(&self, id: TermId) -> Option<CoreSpan> {
        self.spans[id.0]
    }

    pub fn def(&self, id: DefId) -> &Def {
        &self.defs[id.0]
    }

    pub fn result_body(&self, def: DefId, index: usize) -> TermId {
        self.defs[def.0].results[index]
            .body
            .expect("BUG: every result has a body after ProgramBuilder::finish")
    }
}

/// Builds core programs. Terms are hash-consed by structure and span.
pub struct ProgramBuilder {
    program: Program,
    interned: HashMap<(Term, Option<CoreSpan>), TermId>,
    span: Option<CoreSpan>,
}

impl Default for ProgramBuilder {
    fn default() -> Self {
        Self::new()
    }
}

impl ProgramBuilder {
    pub fn new() -> Self {
        ProgramBuilder {
            program: Program {
                terms: Vec::new(),
                spans: Vec::new(),
                defs: Vec::new(),
                families: Vec::new(),
                implicits: Vec::new(),
                binders: Vec::new(),
            },
            interned: HashMap::new(),
            span: None,
        }
    }

    /// Continues building from an existing program, keeping its terms and their ids.
    pub fn from_program(program: Program) -> Self {
        let interned = program
            .terms
            .iter()
            .zip(&program.spans)
            .enumerate()
            .map(|(index, (term, span))| ((term.clone(), *span), TermId(index)))
            .collect();
        ProgramBuilder {
            program,
            interned,
            span: None,
        }
    }

    /// Interns a term with an explicit span, for rewrites that keep source locations.
    pub fn term_at(&mut self, term: Term, span: Option<CoreSpan>) -> TermId {
        let saved = self.span;
        self.span = span;
        let id = self.term(term);
        self.span = saved;
        id
    }

    pub fn program(&self) -> &Program {
        &self.program
    }

    pub fn program_mut(&mut self) -> &mut Program {
        &mut self.program
    }

    pub fn finish(self) -> Program {
        for def in &self.program.defs {
            for result in &def.results {
                assert!(
                    result.body.is_some(),
                    "BUG: result '{}' of '{}' was declared without a body",
                    result.name,
                    def.name
                );
            }
        }
        self.program
    }

    /// Spans apply to the terms built after this call.
    pub fn at(&mut self, line: usize, col: usize) {
        self.span = Some(CoreSpan { line, col });
    }

    pub fn term(&mut self, term: Term) -> TermId {
        let key = (term, self.span);
        if let Some(id) = self.interned.get(&key) {
            return *id;
        }
        let id = TermId(self.program.terms.len());
        self.program.terms.push(key.0.clone());
        self.program.spans.push(key.1);
        self.interned.insert(key, id);
        id
    }

    pub fn term_count(&self) -> usize {
        self.program.terms.len()
    }

    pub fn def(&mut self, name: &str) -> DefId {
        self.program.defs.push(Def {
            name: name.to_string(),
            params: Vec::new(),
            results: Vec::new(),
            providers: Vec::new(),
        });
        DefId(self.program.defs.len() - 1)
    }

    pub fn param(
        &mut self,
        def: DefId,
        name: &str,
        ty: Type,
        default: Option<TermId>,
        predicates: Vec<Predicate>,
    ) -> TermId {
        let index = self.program.defs[def.0].params.len();
        let term = self.term(Term::Param { def, index });
        self.program.defs[def.0].params.push(ParamDecl {
            name: name.to_string(),
            ty,
            default,
            predicates,
            origin: None,
            term,
        });
        term
    }

    /// Names the instance that sizes a parameter of a dynamic family owned by another
    /// definition: the `uses` instance its type was named through.
    pub fn param_origin(&mut self, param: TermId, origin: TermId) {
        let Term::Param { def, index } = self.program.terms[param.0].clone() else {
            panic!("BUG: param_origin expects a parameter term");
        };
        self.program.defs[def.0].params[index].origin = Some(origin);
    }

    /// Declares a result; its body is set with `define`.
    pub fn result(&mut self, def: DefId, name: &str) -> TermId {
        let index = self.program.defs[def.0].results.len();
        let term = self.term(Term::Result { def, index });
        self.program.defs[def.0].results.push(ResultDecl {
            name: name.to_string(),
            body: None,
            declared: None,
            term,
        });
        term
    }

    pub fn define(&mut self, result: TermId, body: TermId) {
        let Term::Result { def, index } = self.program.terms[result.0].clone() else {
            panic!("BUG: define expects a result term");
        };
        self.program.defs[def.0].results[index].body = Some(body);
    }

    /// Sets the default of a parameter declared earlier, for defaults that read
    /// terms built after the parameter.
    pub fn set_default(&mut self, param: TermId, default: TermId) {
        let Term::Param { def, index } = self.program.terms[param.0].clone() else {
            panic!("BUG: set_default expects a parameter term");
        };
        self.program.defs[def.0].params[index].default = Some(default);
    }

    pub fn declare_type(&mut self, result: TermId, ty: Type) {
        let Term::Result { def, index } = self.program.terms[result.0].clone() else {
            panic!("BUG: declare_type expects a result term");
        };
        self.program.defs[def.0].results[index].declared = Some(ty);
    }

    pub fn provide(&mut self, def: DefId, implicit: ImplicitId, binding: TermId) {
        self.program.defs[def.0].providers.push((implicit, binding));
    }

    pub fn family(&mut self, owner: DefId) -> FamilyId {
        let id = FamilyId(self.program.families.len());
        self.program.families.push(Family {
            owner,
            units: Vec::new(),
            kind: None,
            dimension: Dimension::from([(id, 1)]),
        });
        id
    }

    pub fn family_dimension(&mut self, family: FamilyId, dimension: Dimension) {
        self.program.families[family.0].dimension = dimension;
    }

    pub fn family_kind(&mut self, family: FamilyId, kind: FamilyKind) {
        self.program.families[family.0].kind = Some(kind);
    }

    pub fn unit(&mut self, family: FamilyId, name: &str, scale: Scale) -> usize {
        let units = &mut self.program.families[family.0].units;
        units.push((name.to_string(), scale));
        units.len() - 1
    }

    pub fn now(&mut self) -> ImplicitId {
        self.program.implicits.push(ImplicitDecl {
            ty: Type::Date,
            root: RootBinding::Now,
        });
        ImplicitId(self.program.implicits.len() - 1)
    }

    pub fn effective(&mut self) -> ImplicitId {
        self.program.implicits.push(ImplicitDecl {
            ty: Type::Date,
            root: RootBinding::Effective,
        });
        ImplicitId(self.program.implicits.len() - 1)
    }

    /// The global instance of `def`; its open parameters are keyed `global.<name>.<param>`.
    pub fn global(&mut self, def: DefId) -> ImplicitId {
        let name = self.program.defs[def.0].name.clone();
        let root = self.term(Term::Apply {
            def,
            name: format!("global.{name}"),
            args: Vec::new(),
            provides: Vec::new(),
        });
        self.program.implicits.push(ImplicitDecl {
            ty: Type::Instance(def),
            root: RootBinding::Global(root),
        });
        ImplicitId(self.program.implicits.len() - 1)
    }

    pub fn binder(&mut self, name: &str) -> BinderId {
        self.program.binders.push(name.to_string());
        BinderId(self.program.binders.len() - 1)
    }

    pub fn number(&mut self, numer: i64, denom: i64) -> TermId {
        self.term(Term::Literal(Literal::Number(
            crate::rational::rational_new(numer, denom),
        )))
    }

    pub fn percent(&mut self, numer: i64, denom: i64) -> TermId {
        self.term(Term::Literal(Literal::Ratio(
            crate::rational::rational_new(numer, denom * 100),
        )))
    }

    pub fn boolean(&mut self, value: bool) -> TermId {
        self.term(Term::Literal(Literal::Bool(value)))
    }

    pub fn text(&mut self, value: &str) -> TermId {
        self.term(Term::Literal(Literal::Text(value.to_string())))
    }

    pub fn date(&mut self, iso: &str) -> TermId {
        self.term(Term::Literal(Literal::Date(parse_date(iso))))
    }

    pub fn measure(
        &mut self,
        numer: i64,
        denom: i64,
        family: FamilyId,
        unit: usize,
        owner: Option<TermId>,
    ) -> TermId {
        self.term(Term::MeasureLiteral {
            magnitude: crate::rational::rational_new(numer, denom),
            family,
            unit,
            owner: match owner {
                Some(owner) => UnitOwner::Term(owner),
                None => UnitOwner::Scope,
            },
        })
    }

    /// A measure literal sized by the instance whose parameter it binds.
    pub fn callee_measure(
        &mut self,
        numer: i64,
        denom: i64,
        family: FamilyId,
        unit: usize,
    ) -> TermId {
        self.term(Term::MeasureLiteral {
            magnitude: crate::rational::rational_new(numer, denom),
            family,
            unit,
            owner: UnitOwner::Callee,
        })
    }

    pub fn op(&mut self, op: Op, operands: Vec<TermId>) -> TermId {
        self.term(Term::Op { op, operands })
    }

    pub fn and(&mut self, operands: Vec<TermId>) -> TermId {
        self.term(Term::And(operands))
    }

    pub fn or(&mut self, operands: Vec<TermId>) -> TermId {
        self.term(Term::Or(operands))
    }

    pub fn choose(&mut self, default: TermId, branches: Vec<(TermId, TermId)>) -> TermId {
        self.term(Term::Choose { default, branches })
    }

    pub fn veto(&mut self, message: Option<&str>) -> TermId {
        self.term(Term::Veto(message.map(str::to_string)))
    }

    pub fn is_veto(&mut self, operand: TermId) -> TermId {
        self.term(Term::IsVeto(operand))
    }

    pub fn implicit(&mut self, implicit: ImplicitId) -> TermId {
        self.term(Term::Implicit(implicit))
    }

    pub fn project(&mut self, record: TermId, field: &str) -> TermId {
        self.term(Term::Project {
            record,
            field: field.to_string(),
        })
    }

    pub fn apply(&mut self, def: DefId, name: &str, args: Vec<(usize, TermId)>) -> TermId {
        self.apply_providing(def, name, args, Vec::new())
    }

    pub fn apply_providing(
        &mut self,
        def: DefId,
        name: &str,
        args: Vec<(usize, TermId)>,
        provides: Vec<(ImplicitId, TermId)>,
    ) -> TermId {
        self.term(Term::Apply {
            def,
            name: name.to_string(),
            args,
            provides,
        })
    }

    pub fn select(&mut self, key: TermId, candidates: Vec<(Option<Date>, TermId)>) -> TermId {
        self.term(Term::Select { key, candidates })
    }

    pub fn rows(&mut self, param: TermId) -> TermId {
        let Term::Param { def, index } = self.program.terms[param.0].clone() else {
            panic!("BUG: rows expects a parameter term");
        };
        self.term(Term::Rows { def, param: index })
    }

    pub fn as_unit(&mut self, operand: TermId, family: FamilyId, unit: usize) -> TermId {
        self.term(Term::As {
            operand,
            family,
            unit,
        })
    }

    pub fn in_unit(&mut self, operand: TermId, family: FamilyId, unit: usize) -> TermId {
        self.term(Term::InUnit {
            operand,
            family,
            unit,
        })
    }

    pub fn empty_list(&mut self, element: Type) -> TermId {
        self.term(Term::EmptyList(element))
    }

    pub fn list(&mut self, elements: Vec<TermId>) -> TermId {
        self.term(Term::ListLiteral(elements))
    }

    pub fn bound(&mut self, binder: BinderId) -> TermId {
        self.term(Term::Bound(binder))
    }

    pub fn map(&mut self, list: TermId, binder: BinderId, body: TermId) -> TermId {
        self.term(Term::Map { list, binder, body })
    }

    pub fn fold(&mut self, kind: FoldKind, list: TermId, binder: BinderId, body: TermId) -> TermId {
        self.term(Term::Fold {
            kind,
            list,
            binder,
            body,
        })
    }

    pub fn filter(&mut self, list: TermId, binder: BinderId, body: TermId) -> TermId {
        self.term(Term::Filter { list, binder, body })
    }

    pub fn first(&mut self, list: TermId) -> TermId {
        self.term(Term::First(list))
    }

    pub fn last(&mut self, list: TermId) -> TermId {
        self.term(Term::Last(list))
    }

    pub fn sort(
        &mut self,
        list: TermId,
        binder: BinderId,
        body: TermId,
        descending: bool,
    ) -> TermId {
        self.term(Term::Sort {
            list,
            binder,
            body,
            descending,
        })
    }

    pub fn top(&mut self, list: TermId, count: TermId) -> TermId {
        self.term(Term::Top { list, count })
    }

    pub fn find(&mut self, list: TermId, binder: BinderId, body: TermId) -> TermId {
        self.term(Term::Find { list, binder, body })
    }

    pub fn append(&mut self, left: TermId, right: TermId) -> TermId {
        self.term(Term::Append { left, right })
    }

    pub fn round(&mut self, mode: RoundingMode, operand: TermId, step: Option<TermId>) -> TermId {
        self.term(Term::Round {
            mode,
            operand,
            step,
        })
    }
}

pub fn parse_date(iso: &str) -> Date {
    Date::parse(iso).expect("BUG: dates written in core terms are valid ISO dates")
}
