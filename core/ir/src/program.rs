//! Programs (`CORE.md` 5): the arena the checker reads and the evaluator runs.
//!
//! This module mirrors `LemmaCore.Program` (`core/lean/LemmaCore/Basic.lean`). Terms
//! live in one vector and refer to each other by index ([`TermId`]); a term's
//! children have smaller ids than the term, which the checker verifies, so the arena
//! is a well-founded graph and `core/verified/LemmaVerified/Checker.lean` maps it to
//! the model's tree. Terms may be shared: the front end hash-conses them.
//!
//! Names are ids into [`Program::names`]: the checker compares names (a projection
//! looks a field up by name), and the Lean translation has no string equality. The
//! table holds no name twice.
//!
//! The program is generic over the scalar type `S` of literals, version starts and
//! the zeros of `sum`. Types are [`Ty`]: a base type under a number of list
//! constructors, the one recursive constructor of `LemmaCore.Ty`.
//!
//! Measures (`CORE.md` 3.3) mirror the model's forms: [`Family`] per measure family,
//! with its owner definition and a [`Scale`] per unit; the type [`Base::Measure`]; the
//! terms [`Term::MeasLit`], [`Term::Conv`], [`Term::Mop`] and [`Term::Mfold`]; the
//! literals of an application sized by the instance they bind ([`CalleeLit`]); and the
//! origin of a parameter of a family another definition owns ([`ParamDecl::origin`]).

/// An index into [`Program::terms`].
pub type TermId = usize;
/// An index into [`Program::defs`].
pub type DefId = usize;
/// An index into [`Program::binders`].
pub type BinderId = usize;
/// An index into [`Program::implicits`].
pub type ImplicitId = usize;
/// An index into [`Program::names`].
pub type NameId = usize;
/// An index into [`Program::families`].
pub type FamilyId = usize;

/// The scalar kinds: `K` of `LemmaCore.Ty K`.
#[derive(Clone, Copy)]
pub enum ScalarKind {
    Number,
    Ratio,
    Text,
    Date,
    Time,
    NumberRange,
    RatioRange,
    DateRange,
    TimeRange,
}

impl ScalarKind {
    fn code(self) -> usize {
        match self {
            ScalarKind::Number => 0,
            ScalarKind::Ratio => 1,
            ScalarKind::Text => 2,
            ScalarKind::Date => 3,
            ScalarKind::Time => 4,
            ScalarKind::NumberRange => 5,
            ScalarKind::RatioRange => 6,
            ScalarKind::DateRange => 7,
            ScalarKind::TimeRange => 8,
        }
    }

    pub fn same(self, other: ScalarKind) -> bool {
        self.code() == other.code()
    }

    /// Whether values of the kind have an order a `sort` key, `min` and `max` may use
    /// (`LemmaCore.PrimTyping.ordered`): numbers, ratios and dates, as `Term::Sort` and
    /// `fold_type` of `core/src/check.rs` admit.
    pub fn ordered(self) -> bool {
        match self {
            ScalarKind::Number | ScalarKind::Ratio | ScalarKind::Date => true,
            ScalarKind::Text
            | ScalarKind::Time
            | ScalarKind::NumberRange
            | ScalarKind::RatioRange
            | ScalarKind::DateRange
            | ScalarKind::TimeRange => false,
        }
    }
}

/// A type that is not a list.
#[derive(Clone)]
pub enum Base {
    Bool,
    Scalar(ScalarKind),
    /// An instance of one of the definitions.
    Inst(Vec<DefId>),
    /// A measure of a family; `sized` when every value has an owner or the family is
    /// static (`LemmaCore.Ty.measure`).
    Measure(FamilyId, bool),
}

/// `LemmaCore.Ty`: `lists` list constructors around `base`.
#[derive(Clone)]
pub struct Ty {
    pub lists: usize,
    pub base: Base,
}

/// What a primitive scalar type tells the checker: the kind of a literal, the typing of
/// operators (`LemmaCore.PrimTyping`), and which scalar is the number 1.
pub trait Scalar: Sized {
    fn kind(&self) -> ScalarKind;
    /// The result type of `op` applied to arguments of types `args`, if it applies.
    fn op_type(op: Op, args: &[Ty]) -> Option<Ty>;
    /// Whether the scalar equals the number 1: a unit whose literal scale is 1 is its
    /// family's fallback unit (`CORE.md` 7.10, `LemmaCore.Scale.isOne`).
    fn is_one(&self) -> bool;
}

pub enum Lit<S> {
    Bool(bool),
    Scalar(S),
}

#[derive(Clone, Copy)]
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
    Pow,
    Mod,
    Abs,
    ToRatio,
    RangeOf,
    InRange,
    Lower,
    Upper,
    ToNumber,
    Round,
    Floor,
    Ceil,
}

#[derive(Clone, Copy)]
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

/// How a measure literal, or a product into a family, finds the instance whose scales
/// size it (`LemmaCore.OwnKind`): none (a static family), the frame's instance, or the
/// instance a term evaluates to. A literal sized by the instance whose parameter it
/// binds is a [`CalleeLit`] of its application.
#[derive(Clone, Copy)]
pub enum OwnKind {
    Static,
    Frame,
    Term,
}

/// What a measure operation returns (`LemmaCore.MRes`): not a measure, the family,
/// unit and owner of an operand, the operands' family without an owner in a literal
/// unit, or a fresh value of a family in a unit.
#[derive(Clone, Copy)]
pub enum MRes {
    Plain,
    Keep(usize),
    Loose(usize),
    Fresh(FamilyId, usize, OwnKind),
}

/// An argument of an application that is the literal `n unit` of `family`, sized by
/// the instance it binds (`LemmaCore.CalleeLit`).
pub struct CalleeLit<S> {
    pub param: usize,
    pub n: S,
    pub family: FamilyId,
    pub unit: usize,
}

/// `LemmaCore.Term`, with children as ids.
pub enum Term<S> {
    Lit(Lit<S>),
    Veto(Option<String>),
    Param(DefId, usize),
    Result(DefId, usize),
    Bound(BinderId),
    Implicit(ImplicitId),
    Project(TermId, NameId),
    Apply {
        def: DefId,
        name: NameId,
        args: Vec<(usize, TermId)>,
        provides: Vec<(ImplicitId, TermId)>,
        /// Arguments that are literals sized by the instance they bind; in the model they
        /// follow `args`.
        callees: Vec<CalleeLit<S>>,
    },
    Select {
        key: TermId,
        candidates: Vec<(Option<S>, TermId)>,
    },
    Rows(DefId, usize),
    Op(Op, Vec<TermId>),
    And(Vec<TermId>),
    Or(Vec<TermId>),
    Choose {
        default: TermId,
        branches: Vec<(TermId, TermId)>,
    },
    IsVeto(TermId),
    ListLit(Vec<TermId>),
    EmptyList,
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
        zero: Option<S>,
    },
    Filter {
        list: TermId,
        binder: BinderId,
        body: TermId,
    },
    First(TermId),
    Last(TermId),
    Sort {
        list: TermId,
        binder: BinderId,
        body: TermId,
        descending: bool,
    },
    Top {
        list: TermId,
        count: TermId,
    },
    Find {
        list: TermId,
        binder: BinderId,
        body: TermId,
    },
    Append {
        left: TermId,
        right: TermId,
    },
    /// The measure literal `n unit` of `family`, sized by its owner; `owner` is the
    /// owner's term for [`OwnKind::Term`].
    MeasLit {
        n: S,
        family: FamilyId,
        unit: usize,
        own: OwnKind,
        owner: Option<TermId>,
    },
    /// `operand as unit`, or `operand in unit` when `to_num`.
    Conv {
        operand: TermId,
        family: FamilyId,
        unit: usize,
        to_num: bool,
    },
    /// A primitive on measure operands, applied to their base magnitudes; `owner` is
    /// the owner's term of a fresh result sized by a term.
    Mop {
        op: Op,
        operands: Vec<TermId>,
        res: MRes,
        owner: Option<TermId>,
    },
    /// A fold over measures: `sum`, `avg`, `min` or `max`; `zero` is the literal of an
    /// empty sum.
    Mfold {
        kind: FoldKind,
        list: TermId,
        binder: BinderId,
        body: TermId,
        res: MRes,
        zero: Option<TermId>,
    },
}

pub enum Pred {
    Minimum(TermId),
    Maximum(TermId),
    Options(Vec<TermId>),
}

pub enum ParamKind {
    Scalar,
    List,
    Rows(DefId),
}

pub struct ParamDecl {
    pub name: NameId,
    pub kind: ParamKind,
    pub ty: Ty,
    pub default: Option<TermId>,
    pub preds: Vec<Pred>,
    /// For a measure of a family another definition owns: the term of this definition's
    /// scope whose instance sizes a request value (`CORE.md` 6.3).
    pub origin: Option<TermId>,
}

pub struct ResultDecl {
    pub name: NameId,
    pub ty: Ty,
    pub body: TermId,
}

pub struct Def {
    pub name: NameId,
    pub params: Vec<ParamDecl>,
    pub results: Vec<ResultDecl>,
    pub providers: Vec<(ImplicitId, TermId)>,
}

pub enum RootBinding {
    Now,
    Effective,
    Global(TermId),
}

pub struct Implicit {
    pub root: RootBinding,
    pub ty: Ty,
}

/// The scale of a unit: a literal, or a term of the family's owner definition.
pub enum Scale<S> {
    Lit(S),
    Term(TermId),
}

/// A measure family: its owner definition and its units' scales.
pub struct Family<S> {
    pub owner: DefId,
    pub units: Vec<Scale<S>>,
}

pub struct Program<S> {
    pub terms: Vec<Term<S>>,
    pub defs: Vec<Def>,
    pub implicits: Vec<Implicit>,
    /// The name of each element binder.
    pub binders: Vec<NameId>,
    /// Every name of the program, each once.
    pub names: Vec<String>,
    pub families: Vec<Family<S>>,
}
