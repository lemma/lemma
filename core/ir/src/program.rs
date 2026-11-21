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
}

/// A type that is not a list.
#[derive(Clone)]
pub enum Base {
    Bool,
    Scalar(ScalarKind),
    /// An instance of one of the definitions.
    Inst(Vec<DefId>),
}

/// `LemmaCore.Ty`: `lists` list constructors around `base`.
#[derive(Clone)]
pub struct Ty {
    pub lists: usize,
    pub base: Base,
}

/// What a primitive scalar type tells the checker: the kind of a literal and the
/// typing of operators (`LemmaCore.PrimTyping`).
pub trait Scalar: Sized {
    fn kind(&self) -> ScalarKind;
    /// The result type of `op` applied to arguments of types `args`, if it applies.
    fn op_type(op: Op, args: &[Ty]) -> Option<Ty>;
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

pub struct Program<S> {
    pub terms: Vec<Term<S>>,
    pub defs: Vec<Def>,
    pub implicits: Vec<Implicit>,
    /// The name of each element binder.
    pub binders: Vec<NameId>,
    /// Every name of the program, each once.
    pub names: Vec<String>,
}
