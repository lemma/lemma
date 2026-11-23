//! The checker (`CORE.md` 6): typing and the one cycle check.
//!
//! [`check`] accepts a program or rejects it with the site and the reason.
//! `core/verified/LemmaVerified/Checker.lean` proves that an accepted program is
//! well typed (`LemmaCore.WTProgram`) and ranked (`LemmaCore.Ranked`), so type
//! soundness and termination hold for it.
//!
//! It runs in passes, each a loop:
//!
//! 1. Per term, in id order: its children come before it, its scope (the definition
//!    whose parameters it reads, the element binders it reads freely), and its type.
//!    Terms are shared, so a term's facts hold in every context that binds its free
//!    binders: an element binder is bound by one list operator, whose list fixes the
//!    binder's type.
//! 2. Per member (parameter, result, provider, implicit): its terms have no free
//!    binder, read only its own definition, and fit its declared type.
//! 3. Origins (`CORE.md` 6.3, `LemmaCore.Og`): per term, in id order, its [`Path`];
//!    then its [`Origin`] in passes in id order, a result read at its body's origin
//!    from the previous pass when the body comes later, until a pass changes nothing;
//!    and the checks that read origins: an argument, a default or an implicit's binding
//!    has its parameter's or implicit's origin, a kept operand or a rounding step in a
//!    dynamic unit has the result's, a kept operand or element is not of origin
//!    `several`, a conversion to a dynamic unit is not of origin `several`, and a
//!    measure, a term or a result, of origin `several` is loose (no owner, a literal
//!    unit).
//! 4. Ranks (`LemmaCore.Ranked`): the bound a term needs (`Bnd`) is computed from the
//!    ranks of the members it reads, and a member's rank must be at least the bound of
//!    every term that binds it. Starting from zero, a pass computes the bounds from the
//!    ranks and raises the ranks to the bounds; the program is accepted when a pass
//!    raises nothing. A cycle raises some rank on every pass and is rejected.
//!
//! A type is synthesized with what the model leaves open: `veto` has every type, and
//! an application of `d` is an instance of every set of definitions containing `d`
//! ([`Flex`]).

use crate::program::{
    Base, CalleeLit, Def, DefId, Family, FamilyId, FoldKind, ImplicitId, Lit, MRes, NameId, Op,
    OwnKind, ParamDecl, ParamKind, Pred, Program, ResultDecl, RootBinding, Scalar, ScalarKind,
    Scale, Term, TermId, Ty,
};

/// The base of a synthesized type.
#[derive(Clone)]
pub enum Flex {
    /// Every type: a `veto`.
    Any,
    Exact(Base),
    /// An instance of every set of definitions containing these.
    AtLeast(Vec<DefId>),
}

/// A synthesized type: `lists` list constructors around a [`Flex`]. The term has
/// every type the shape describes.
#[derive(Clone)]
pub struct Syn {
    pub lists: usize,
    pub flex: Flex,
}

/// Where a rejection is.
pub enum Site {
    Term(TermId),
    Param(DefId, usize),
    Result(DefId, usize),
    Provider(DefId, usize),
    Implicit(ImplicitId),
    Def(DefId),
    Family(FamilyId),
    /// The scale of a unit of a family.
    Scale(FamilyId, usize),
}

pub enum Reason {
    /// A child id is not smaller than its parent's.
    ChildNotBefore,
    /// A term id outside the program.
    UnknownTerm,
    UnknownDef,
    UnknownParam,
    UnknownResult,
    UnknownImplicit,
    UnknownBinder,
    UnknownName,
    /// A term reads parameters of two definitions.
    OwnerConflict,
    /// A member's term reads parameters of another definition.
    WrongOwner,
    /// A member's term reads an element binder outside its list operator.
    Unscoped,
    /// An element binder that no list operator binds, or two list operators bind.
    BinderNotBound,
    /// An element binder read in a term that comes before its list.
    BinderAfterList,
    TypeMismatch,
    NotAList,
    NotARecord,
    NotAScalar,
    NoField,
    FieldTypesDiffer,
    OperatorType,
    FoldType,
    /// A `sort` key, or the elements of a `min` or `max`, of a type without an order
    /// (`LemmaCore.OrdTy`).
    Unordered,
    /// A parameter whose kind does not fit its type.
    KindMismatch,
    /// A dependency cycle (`CORE.md` 6.2) through the member or definition at the site.
    Cycle,
    /// A binding of a pass-through global that is not an application of its
    /// definition (`CORE.md` 5.5).
    PassThroughShape,
    /// A vector or a number beyond the machine's size.
    TooLarge,
    UnknownFamily,
    UnknownUnit,
    /// A measure literal, or a literal scale, that is not a number.
    NotANumber,
    NotAMeasure,
    /// Measures of two families where one is required (`CORE.md` 4.2).
    MeasureMismatch,
    /// A conversion to a dynamic unit of a value that may have no owner, or a result of
    /// origin several in a dynamic unit (`CORE.md` 6.3, 7.10).
    Unsized,
    /// An owner that does not fit its kind: a term where none is read, none where one
    /// is, or a static owner of a dynamic family.
    OwnerMismatch,
    /// A literal sized by the instance it binds, for a parameter that is not a measure
    /// of a family the instance's definition owns.
    CalleeMismatch,
    /// An origin that differs from the one required (`CORE.md` 6.3): an argument or a
    /// default of another origin than its parameter's, a literal sized by the instance
    /// it binds for a parameter sized by a path, the zero of an empty sum or an operand
    /// of a measure operation that keeps another operand's owner of another origin than
    /// the result's.
    OriginMismatch,
    /// A parameter's origin term that is not a parameter or a result of its definition,
    /// or a field of one.
    OriginNotLocal,
    /// A measure of origin several in a family that has no literal unit to show it in.
    NoLiteralUnit,
    /// A measure, or a list of them, a term or a result, of origin several whose values
    /// may keep an owner or a dynamic unit (`CORE.md` 6.3, 7.10): values of different
    /// origins are combined only after a loose operation (a measure operation or a fold
    /// with a `loose` result) has put each in a literal unit without an owner.
    OwnedSeveral,
    /// A measure operation or a fold that keeps an operand's or an element's owner where
    /// that has origin several: values of several origins are combined by a `loose`
    /// result.
    KeptSeveral,
    /// The zero of an empty sum of measures is not a literal of the sum's family in the
    /// family's fallback unit (`CORE.md` 7.10).
    ZeroUnit,
}

pub struct Rejection {
    pub site: Site,
    pub reason: Reason,
}

/// The facts of a term that depend on its context: the definition whose parameters
/// and results it reads, and the element binders it reads freely.
pub struct Scope {
    pub owner: Option<DefId>,
    pub free: Vec<usize>,
}

/// The rank of every member.
pub struct Ranks {
    pub params: Vec<Vec<usize>>,
    pub results: Vec<Vec<usize>>,
    pub implicits: Vec<usize>,
    /// Per family, per unit: the rank of its scale term (0 for a literal scale).
    pub scales: Vec<Vec<usize>>,
}

/// An accepted program's types, bounds and ranks.
pub struct Checked {
    pub syns: Vec<Syn>,
    pub needs: Vec<usize>,
    pub ranks: Ranks,
    /// The height of every definition (`LemmaCore.Cfg.ht`).
    pub heights: Vec<usize>,
    /// The height every term needs.
    pub aheights: Vec<usize>,
    /// The path of every term.
    pub paths: Vec<Path>,
    /// The origin of every term (`CORE.md` 6.3).
    pub origins: Vec<Origin>,
}

fn reject<T>(site: Site, reason: Reason) -> Result<T, Rejection> {
    Err(Rejection { site, reason })
}

fn push_checked<T>(v: Vec<T>, x: T, t: TermId) -> Result<Vec<T>, Rejection> {
    if v.len() == usize::MAX {
        return reject(Site::Term(t), Reason::TooLarge);
    }
    let mut v = v;
    v.push(x);
    Ok(v)
}

fn succ(x: usize, t: TermId) -> Result<usize, Rejection> {
    if x == usize::MAX {
        return reject(Site::Term(t), Reason::TooLarge);
    }
    Ok(x + 1)
}

fn larger(a: usize, b: usize) -> usize {
    if a < b {
        b
    } else {
        a
    }
}

/* ---------------------------------------------------------------- types */

fn contains(v: &[usize], x: usize) -> bool {
    let mut found = false;
    for y in v {
        if *y == x {
            found = true;
        }
    }
    found
}

fn subset(a: &[usize], b: &[usize]) -> bool {
    let mut all = true;
    for x in a {
        if !contains(b, *x) {
            all = false;
        }
    }
    all
}

fn same_ids(a: &[usize], b: &[usize]) -> bool {
    let mut same = a.len() == b.len();
    let mut i = 0;
    while i < a.len() {
        if same && a[i] != b[i] {
            same = false;
        }
        i += 1;
    }
    same
}

/// The first index found: `found`, or `i` when it is a hit.
fn first_index(found: Option<usize>, i: usize, hit: bool) -> Option<usize> {
    match found {
        Some(j) => Some(j),
        None => {
            if hit {
                Some(i)
            } else {
                None
            }
        }
    }
}

fn base_eq(a: &Base, b: &Base) -> bool {
    match a {
        Base::Bool => matches!(b, Base::Bool),
        Base::Scalar(k) => match b {
            Base::Scalar(l) => k.same(*l),
            Base::Bool | Base::Inst(_) | Base::Measure(_, _) => false,
        },
        Base::Inst(ds) => match b {
            Base::Inst(es) => same_ids(ds, es),
            Base::Bool | Base::Scalar(_) | Base::Measure(_, _) => false,
        },
        Base::Measure(f, sized) => match b {
            Base::Measure(g, other) => *f == *g && *sized == *other,
            Base::Bool | Base::Scalar(_) | Base::Inst(_) => false,
        },
    }
}

fn ty_eq(a: &Ty, b: &Ty) -> bool {
    a.lists == b.lists && base_eq(&a.base, &b.base)
}

fn scalar_ty(kind: ScalarKind) -> Ty {
    Ty {
        lists: 0,
        base: Base::Scalar(kind),
    }
}

fn bool_syn() -> Syn {
    Syn {
        lists: 0,
        flex: Flex::Exact(Base::Bool),
    }
}

fn bool_ty() -> Ty {
    Ty {
        lists: 0,
        base: Base::Bool,
    }
}

fn syn_of_ty(ty: Ty) -> Syn {
    Syn {
        lists: ty.lists,
        flex: Flex::Exact(ty.base),
    }
}

/// A type the term has.
fn pick(s: Syn) -> Ty {
    match s.flex {
        Flex::Any => Ty {
            lists: s.lists,
            base: Base::Bool,
        },
        Flex::Exact(base) => Ty {
            lists: s.lists,
            base,
        },
        Flex::AtLeast(ds) => Ty {
            lists: s.lists,
            base: Base::Inst(ds),
        },
    }
}

fn is_any(f: &Flex) -> bool {
    matches!(f, Flex::Any)
}

/// Whether the term has type `ty`.
fn fits(s: &Syn, ty: &Ty) -> bool {
    match &s.flex {
        Flex::Any => s.lists <= ty.lists,
        Flex::Exact(base) => s.lists == ty.lists && base_eq(base, &ty.base),
        Flex::AtLeast(ds) => {
            s.lists == ty.lists
                && match &ty.base {
                    Base::Inst(es) => subset(ds, es),
                    Base::Bool | Base::Scalar(_) | Base::Measure(_, _) => false,
                }
        }
    }
}

fn union_step(
    out: Result<Vec<usize>, Rejection>,
    x: usize,
    t: TermId,
) -> Result<Vec<usize>, Rejection> {
    let out = out?;
    if contains(&out, x) {
        Ok(out)
    } else {
        push_checked(out, x, t)
    }
}

fn union(ds: Vec<usize>, es: &[usize], t: TermId) -> Result<Vec<usize>, Rejection> {
    let mut out = Ok(ds);
    for x in es {
        out = union_step(out, *x, t);
    }
    out
}

/// The types two terms both have, if they share one.
fn join(a: Syn, b: Syn, t: TermId) -> Result<Option<Syn>, Rejection> {
    if is_any(&a.flex) {
        if a.lists <= b.lists {
            return Ok(Some(b));
        }
        if is_any(&b.flex) {
            return Ok(Some(a));
        }
        return Ok(None);
    }
    if is_any(&b.flex) {
        if b.lists <= a.lists {
            return Ok(Some(a));
        }
        return Ok(None);
    }
    if a.lists != b.lists {
        return Ok(None);
    }
    let lists = a.lists;
    match a.flex {
        Flex::Any => Ok(None),
        Flex::Exact(x) => match b.flex {
            Flex::Exact(y) => {
                if base_eq(&x, &y) {
                    Ok(Some(Syn {
                        lists,
                        flex: Flex::Exact(x),
                    }))
                } else {
                    Ok(None)
                }
            }
            Flex::AtLeast(ds) => match x {
                Base::Inst(es) => {
                    if subset(&ds, &es) {
                        Ok(Some(Syn {
                            lists,
                            flex: Flex::Exact(Base::Inst(es)),
                        }))
                    } else {
                        Ok(None)
                    }
                }
                Base::Bool | Base::Scalar(_) | Base::Measure(_, _) => Ok(None),
            },
            Flex::Any => Ok(None),
        },
        Flex::AtLeast(ds) => match b.flex {
            Flex::Exact(y) => match y {
                Base::Inst(es) => {
                    if subset(&ds, &es) {
                        Ok(Some(Syn {
                            lists,
                            flex: Flex::Exact(Base::Inst(es)),
                        }))
                    } else {
                        Ok(None)
                    }
                }
                Base::Bool | Base::Scalar(_) | Base::Measure(_, _) => Ok(None),
            },
            Flex::AtLeast(es) => {
                let all = union(ds, &es, t)?;
                Ok(Some(Syn {
                    lists,
                    flex: Flex::AtLeast(all),
                }))
            }
            Flex::Any => Ok(None),
        },
    }
}

/// The types of a term that are lists.
fn as_list(s: Syn) -> Option<Syn> {
    if s.lists >= 1 {
        return Some(s);
    }
    if is_any(&s.flex) {
        return Some(Syn {
            lists: 1,
            flex: Flex::Any,
        });
    }
    None
}

/// The element types of a list term.
fn elem(s: Syn) -> Option<Syn> {
    if s.lists >= 1 {
        return Some(Syn {
            lists: s.lists - 1,
            flex: s.flex,
        });
    }
    if is_any(&s.flex) {
        return Some(s);
    }
    None
}

/// The type of the element binder of a list operator over a term of type `s`.
fn binder_ty(s: &Syn) -> Option<Ty> {
    if s.lists >= 1 {
        return Some(pick(Syn {
            lists: s.lists - 1,
            flex: s.flex.clone(),
        }));
    }
    if is_any(&s.flex) {
        return Some(bool_ty());
    }
    None
}

/// The definitions a record term is an instance of.
fn inst_defs(s: &Syn) -> Option<Vec<DefId>> {
    if s.lists != 0 {
        return None;
    }
    match &s.flex {
        Flex::Exact(Base::Inst(ds)) => Some(ds.clone()),
        Flex::AtLeast(ds) => Some(ds.clone()),
        Flex::Exact(Base::Bool)
        | Flex::Exact(Base::Scalar(_))
        | Flex::Exact(Base::Measure(_, _))
        | Flex::Any => None,
    }
}

fn is_scalar(s: &Syn) -> bool {
    s.lists == 0
        && match &s.flex {
            Flex::Any => true,
            Flex::Exact(Base::Scalar(_)) => true,
            Flex::Exact(Base::Bool)
            | Flex::Exact(Base::Inst(_))
            | Flex::Exact(Base::Measure(_, _))
            | Flex::AtLeast(_) => false,
        }
}

/// A field of a definition: its parameter or its result of that name, the
/// parameter first (`LemmaCore.fieldTerm`).
enum Field {
    Param(usize),
    Result(usize),
}

fn find_param(params: &[ParamDecl], f: NameId) -> Option<usize> {
    let mut found = None;
    let mut i = 0;
    while i < params.len() {
        found = first_index(found, i, params[i].name == f);
        i += 1;
    }
    found
}

fn find_result(results: &[ResultDecl], f: NameId) -> Option<usize> {
    let mut found = None;
    let mut i = 0;
    while i < results.len() {
        found = first_index(found, i, results[i].name == f);
        i += 1;
    }
    found
}

fn field_of(def: &Def, f: NameId) -> Option<Field> {
    if let Some(i) = find_param(&def.params, f) {
        return Some(Field::Param(i));
    }
    if let Some(i) = find_result(&def.results, f) {
        return Some(Field::Result(i));
    }
    None
}

fn field_ty(def: &Def, f: NameId) -> Option<Ty> {
    match field_of(def, f) {
        Some(Field::Param(i)) => Some(def.params[i].ty.clone()),
        Some(Field::Result(i)) => Some(def.results[i].ty.clone()),
        None => None,
    }
}

/* ---------------------------------------------------------------- scopes */

type Kids = Vec<(TermId, Option<usize>)>;

fn kid_step(out: Result<Kids, Rejection>, c: TermId, t: TermId) -> Result<Kids, Rejection> {
    push_checked(out?, (c, None), t)
}

fn kids_ids(out: Kids, ids: &[TermId], t: TermId) -> Result<Kids, Rejection> {
    let mut out = Ok(out);
    for c in ids {
        out = kid_step(out, *c, t);
    }
    out
}

fn kids_pairs(out: Kids, pairs: &[(usize, TermId)], t: TermId) -> Result<Kids, Rejection> {
    let mut out = Ok(out);
    for pair in pairs {
        out = kid_step(out, pair.1, t);
    }
    out
}

fn kids_candidates<S>(
    out: Kids,
    candidates: &[(Option<S>, TermId)],
    t: TermId,
) -> Result<Kids, Rejection> {
    let mut out = Ok(out);
    for candidate in candidates {
        out = kid_step(out, candidate.1, t);
    }
    out
}

fn kids_branches(out: Kids, branches: &[(TermId, TermId)], t: TermId) -> Result<Kids, Rejection> {
    let mut out = Ok(out);
    for branch in branches {
        out = kid_step(kid_step(out, branch.0, t), branch.1, t);
    }
    out
}

fn kids_list_op(list: TermId, binder: usize, body: TermId, t: TermId) -> Result<Kids, Rejection> {
    push_checked(
        push_checked(Vec::new(), (list, None), t)?,
        (body, Some(binder)),
        t,
    )
}

fn kids_one(c: TermId, t: TermId) -> Result<Kids, Rejection> {
    push_checked(Vec::new(), (c, None), t)
}

fn kids_two(a: TermId, b: TermId, t: TermId) -> Result<Kids, Rejection> {
    push_checked(push_checked(Vec::new(), (a, None), t)?, (b, None), t)
}

/// `out` with the term `c`, if any: an owner term or the zero of a fold.
fn kids_opt(out: Kids, c: &Option<TermId>, t: TermId) -> Result<Kids, Rejection> {
    match c {
        Some(c) => push_checked(out, (*c, None), t),
        None => Ok(out),
    }
}

/// The children of a term, each with the binder its list operator binds in it.
fn children<S>(term: &Term<S>, t: TermId) -> Result<Kids, Rejection> {
    match term {
        Term::Lit(_)
        | Term::Veto(_)
        | Term::Param(_, _)
        | Term::Result(_, _)
        | Term::Bound(_)
        | Term::Implicit(_)
        | Term::Rows(_, _)
        | Term::EmptyList => Ok(Vec::new()),
        Term::Project(r, _) => kids_one(*r, t),
        Term::Apply { args, provides, .. } => {
            let out = kids_pairs(Vec::new(), args, t)?;
            kids_pairs(out, provides, t)
        }
        Term::Select { key, candidates } => kids_candidates(kids_one(*key, t)?, candidates, t),
        Term::Op(_, ts) | Term::And(ts) | Term::Or(ts) | Term::ListLit(ts) => {
            kids_ids(Vec::new(), ts, t)
        }
        Term::Choose { default, branches } => kids_branches(kids_one(*default, t)?, branches, t),
        Term::IsVeto(c) | Term::First(c) | Term::Last(c) => kids_one(*c, t),
        Term::Map { list, binder, body }
        | Term::Fold {
            list, binder, body, ..
        }
        | Term::Filter { list, binder, body }
        | Term::Sort {
            list, binder, body, ..
        }
        | Term::Find { list, binder, body } => kids_list_op(*list, *binder, *body, t),
        Term::Top { list, count } => kids_two(*list, *count, t),
        Term::Append { left, right } => kids_two(*left, *right, t),
        Term::MeasLit { owner, .. } => kids_opt(Vec::new(), owner, t),
        Term::Conv { operand, .. } => kids_one(*operand, t),
        Term::Mop {
            operands, owner, ..
        } => kids_opt(kids_ids(Vec::new(), operands, t)?, owner, t),
        Term::Mfold {
            list,
            binder,
            body,
            zero,
            ..
        } => kids_opt(kids_list_op(*list, *binder, *body, t)?, zero, t),
    }
}

fn join_owner(a: Option<DefId>, b: Option<DefId>) -> Option<Option<DefId>> {
    match a {
        None => Some(b),
        Some(d) => match b {
            None => Some(Some(d)),
            Some(e) => {
                if d == e {
                    Some(Some(d))
                } else {
                    None
                }
            }
        },
    }
}

fn is_under(under: Option<usize>, x: usize) -> bool {
    match under {
        Some(b) => b == x,
        None => false,
    }
}

fn free_step(
    out: Result<Vec<usize>, Rejection>,
    x: usize,
    under: Option<usize>,
    t: TermId,
) -> Result<Vec<usize>, Rejection> {
    let out = out?;
    if is_under(under, x) || contains(&out, x) {
        Ok(out)
    } else {
        push_checked(out, x, t)
    }
}

/// `out` with the binders of `more` that `under` does not bind.
fn add_free(
    out: Vec<usize>,
    more: &[usize],
    under: Option<usize>,
    t: TermId,
) -> Result<Vec<usize>, Rejection> {
    let mut out = Ok(out);
    for x in more {
        out = free_step(out, *x, under, t);
    }
    out
}

fn scope_kid(
    acc: Result<Scope, Rejection>,
    kid: (TermId, Option<usize>),
    t: TermId,
    scopes: &[Scope],
) -> Result<Scope, Rejection> {
    let acc = acc?;
    let c = kid.0;
    if c >= t {
        return reject(Site::Term(t), Reason::ChildNotBefore);
    }
    let owner = match join_owner(acc.owner, scopes[c].owner) {
        Some(o) => o,
        None => return reject(Site::Term(t), Reason::OwnerConflict),
    };
    let free = add_free(acc.free, &scopes[c].free, kid.1, t)?;
    Ok(Scope { owner, free })
}

/// The owner definition of family `f`, if it exists.
fn family_owner<S>(p: &Program<S>, f: FamilyId) -> Option<DefId> {
    if f < p.families.len() {
        Some(p.families[f].owner)
    } else {
        None
    }
}

/// The definition a value sized by the frame's instance reads: the family's owner.
fn frame_owner<S>(p: &Program<S>, f: FamilyId, own: OwnKind) -> Option<DefId> {
    match own {
        OwnKind::Frame => family_owner(p, f),
        OwnKind::Static | OwnKind::Term => None,
    }
}

fn fresh_owner<S>(p: &Program<S>, res: &MRes) -> Option<DefId> {
    match res {
        MRes::Fresh(g, _, own) => frame_owner(p, *g, *own),
        MRes::Plain | MRes::Keep(_) | MRes::Loose(_) => None,
    }
}

/// The scope of a term before its children's: the definition whose parameters,
/// results or own instance it reads, and the binder it reads.
fn base_scope<S>(p: &Program<S>, term: &Term<S>) -> Scope {
    match term {
        Term::Param(d, _) | Term::Result(d, _) | Term::Rows(d, _) => Scope {
            owner: Some(*d),
            free: Vec::new(),
        },
        Term::Bound(b) => Scope {
            owner: None,
            free: [*b].to_vec(),
        },
        Term::MeasLit { family, own, .. } => Scope {
            owner: frame_owner(p, *family, *own),
            free: Vec::new(),
        },
        Term::Mop { res, .. } => Scope {
            owner: fresh_owner(p, res),
            free: Vec::new(),
        },
        _ => Scope {
            owner: None,
            free: Vec::new(),
        },
    }
}

fn scope_term<S>(
    p: &Program<S>,
    term: &Term<S>,
    t: TermId,
    scopes: &[Scope],
) -> Result<Scope, Rejection> {
    let kids = children(term, t)?;
    let mut acc = Ok(base_scope(p, term));
    for kid in kids {
        acc = scope_kid(acc, kid, t, scopes);
    }
    acc
}

/* ---------------------------------------------------------------- typing */

fn type_lit<S: Scalar>(l: &Lit<S>) -> Syn {
    match l {
        Lit::Bool(_) => bool_syn(),
        Lit::Scalar(s) => syn_of_ty(scalar_ty(s.kind())),
    }
}

fn param_decl<S>(p: &Program<S>, d: DefId, i: usize, t: TermId) -> Result<&ParamDecl, Rejection> {
    if d >= p.defs.len() {
        return reject(Site::Term(t), Reason::UnknownDef);
    }
    if i >= p.defs[d].params.len() {
        return reject(Site::Term(t), Reason::UnknownParam);
    }
    Ok(&p.defs[d].params[i])
}

fn type_result<S>(p: &Program<S>, d: DefId, i: usize, t: TermId) -> Result<Syn, Rejection> {
    if d >= p.defs.len() {
        return reject(Site::Term(t), Reason::UnknownDef);
    }
    if i >= p.defs[d].results.len() {
        return reject(Site::Term(t), Reason::UnknownResult);
    }
    Ok(syn_of_ty(p.defs[d].results[i].ty.clone()))
}

fn type_rows<S>(p: &Program<S>, d: DefId, i: usize, t: TermId) -> Result<Syn, Rejection> {
    let decl = param_decl(p, d, i, t)?;
    match decl.kind {
        ParamKind::Rows(_) => Ok(syn_of_ty(decl.ty.clone())),
        ParamKind::Scalar | ParamKind::List => reject(Site::Term(t), Reason::KindMismatch),
    }
}

fn type_bound(
    b: usize,
    t: TermId,
    syns: &[Syn],
    lists: &[Option<TermId>],
) -> Result<Syn, Rejection> {
    if b >= lists.len() {
        return reject(Site::Term(t), Reason::UnknownBinder);
    }
    let entry = lists[b];
    match entry {
        None => reject(Site::Term(t), Reason::BinderNotBound),
        Some(l) => {
            if l >= t {
                return reject(Site::Term(t), Reason::BinderAfterList);
            }
            match binder_ty(&syns[l]) {
                Some(ty) => Ok(syn_of_ty(ty)),
                None => reject(Site::Term(l), Reason::NotAList),
            }
        }
    }
}

fn type_implicit<S>(p: &Program<S>, g: ImplicitId, t: TermId) -> Result<Syn, Rejection> {
    if g >= p.implicits.len() {
        return reject(Site::Term(t), Reason::UnknownImplicit);
    }
    Ok(syn_of_ty(p.implicits[g].ty.clone()))
}

fn project_step<S>(
    found: Result<Option<Ty>, Rejection>,
    p: &Program<S>,
    d: DefId,
    f: NameId,
    t: TermId,
) -> Result<Option<Ty>, Rejection> {
    let found = found?;
    if d >= p.defs.len() {
        return reject(Site::Term(t), Reason::UnknownDef);
    }
    let ty = match field_ty(&p.defs[d], f) {
        Some(ty) => ty,
        None => return reject(Site::Term(t), Reason::NoField),
    };
    match found {
        None => Ok(Some(ty)),
        Some(prev) => {
            if ty_eq(&prev, &ty) {
                Ok(Some(prev))
            } else {
                reject(Site::Term(t), Reason::FieldTypesDiffer)
            }
        }
    }
}

/// The type of field `f` of every definition of `ds`, which must agree.
fn project_ty<S>(p: &Program<S>, ds: &[DefId], f: NameId, t: TermId) -> Result<Ty, Rejection> {
    let mut found = Ok(None);
    for d in ds {
        found = project_step(found, p, *d, f, t);
    }
    match found? {
        Some(ty) => Ok(ty),
        None => reject(Site::Term(t), Reason::NotARecord),
    }
}

fn type_project<S>(
    p: &Program<S>,
    r: TermId,
    f: NameId,
    t: TermId,
    syns: &[Syn],
) -> Result<Syn, Rejection> {
    if f >= p.names.len() {
        return reject(Site::Term(t), Reason::UnknownName);
    }
    match inst_defs(&syns[r]) {
        Some(ds) => {
            let ty = project_ty(p, &ds, f, t)?;
            Ok(syn_of_ty(ty))
        }
        None => reject(Site::Term(r), Reason::NotARecord),
    }
}

fn arg_step(
    st: Result<(), Rejection>,
    params: &[ParamDecl],
    arg: (usize, TermId),
    t: TermId,
    syns: &[Syn],
) -> Result<(), Rejection> {
    st?;
    if arg.0 >= params.len() {
        return reject(Site::Term(t), Reason::UnknownParam);
    }
    if !fits(&syns[arg.1], &params[arg.0].ty) {
        return reject(Site::Term(arg.1), Reason::TypeMismatch);
    }
    Ok(())
}

fn type_args(
    params: &[ParamDecl],
    args: &[(usize, TermId)],
    t: TermId,
    syns: &[Syn],
) -> Result<(), Rejection> {
    let mut st = Ok(());
    for arg in args {
        st = arg_step(st, params, *arg, t, syns);
    }
    st
}

fn provide_step<S>(
    st: Result<(), Rejection>,
    p: &Program<S>,
    provide: (ImplicitId, TermId),
    t: TermId,
    syns: &[Syn],
) -> Result<(), Rejection> {
    st?;
    if provide.0 >= p.implicits.len() {
        return reject(Site::Term(t), Reason::UnknownImplicit);
    }
    if !fits(&syns[provide.1], &p.implicits[provide.0].ty) {
        return reject(Site::Term(provide.1), Reason::TypeMismatch);
    }
    Ok(())
}

fn type_provides<S>(
    p: &Program<S>,
    provides: &[(ImplicitId, TermId)],
    t: TermId,
    syns: &[Syn],
) -> Result<(), Rejection> {
    let mut st = Ok(());
    for provide in provides {
        st = provide_step(st, p, *provide, t, syns);
    }
    st
}

/// The family and sizedness of the measures of a type, under its list constructors.
fn elem_measure_of(ty: &Ty) -> Option<(FamilyId, bool)> {
    match &ty.base {
        Base::Measure(f, sized) => Some((*f, *sized)),
        Base::Bool | Base::Scalar(_) | Base::Inst(_) => None,
    }
}

/// The family and sizedness of a measure type.
fn measure_of(ty: &Ty) -> Option<(FamilyId, bool)> {
    if ty.lists != 0 {
        return None;
    }
    match &ty.base {
        Base::Measure(f, sized) => Some((*f, *sized)),
        Base::Bool | Base::Scalar(_) | Base::Inst(_) => None,
    }
}

/// A literal sized by the instance whose parameter it binds (`LemmaCore.CalleeLit`):
/// a number in a unit of a family `d` owns, for a parameter of a measure type of that
/// family.
fn callee_step<S: Scalar>(
    st: Result<(), Rejection>,
    p: &Program<S>,
    d: DefId,
    c: &CalleeLit<S>,
    t: TermId,
) -> Result<(), Rejection> {
    st?;
    let params: &[ParamDecl] = &p.defs[d].params;
    if c.param >= params.len() {
        return reject(Site::Term(t), Reason::UnknownParam);
    }
    let fam = unit_of(p, c.family, c.unit, t)?;
    require_number(&c.n, t)?;
    if fam.owner != d {
        return reject(Site::Term(t), Reason::CalleeMismatch);
    }
    match measure_of(&params[c.param].ty) {
        Some((f, _)) => {
            if f == c.family {
                Ok(())
            } else {
                reject(Site::Term(t), Reason::CalleeMismatch)
            }
        }
        None => reject(Site::Term(t), Reason::CalleeMismatch),
    }
}

fn type_callees<S: Scalar>(
    p: &Program<S>,
    d: DefId,
    callees: &[CalleeLit<S>],
    t: TermId,
) -> Result<(), Rejection> {
    let mut st = Ok(());
    for c in callees {
        st = callee_step(st, p, d, c, t);
    }
    st
}

fn type_apply<S: Scalar>(
    p: &Program<S>,
    d: DefId,
    args: &[(usize, TermId)],
    provides: &[(ImplicitId, TermId)],
    callees: &[CalleeLit<S>],
    t: TermId,
    syns: &[Syn],
) -> Result<Syn, Rejection> {
    if d >= p.defs.len() {
        return reject(Site::Term(t), Reason::UnknownDef);
    }
    type_args(&p.defs[d].params, args, t, syns)?;
    type_provides(p, provides, t, syns)?;
    type_callees(p, d, callees, t)?;
    Ok(Syn {
        lists: 0,
        flex: Flex::AtLeast([d].to_vec()),
    })
}

/// The join of `acc` with the type of term `c`.
fn join_step(
    acc: Result<Syn, Rejection>,
    c: TermId,
    t: TermId,
    syns: &[Syn],
) -> Result<Syn, Rejection> {
    match join(acc?, syns[c].clone(), t)? {
        Some(s) => Ok(s),
        None => reject(Site::Term(c), Reason::TypeMismatch),
    }
}

fn any_syn() -> Syn {
    Syn {
        lists: 0,
        flex: Flex::Any,
    }
}

fn type_candidates<S>(
    candidates: &[(Option<S>, TermId)],
    t: TermId,
    syns: &[Syn],
) -> Result<Syn, Rejection> {
    let mut acc = Ok(any_syn());
    for candidate in candidates {
        acc = join_step(acc, candidate.1, t, syns);
    }
    acc
}

fn type_select<S>(
    key: TermId,
    candidates: &[(Option<S>, TermId)],
    t: TermId,
    syns: &[Syn],
) -> Result<Syn, Rejection> {
    if !is_scalar(&syns[key]) {
        return reject(Site::Term(key), Reason::NotAScalar);
    }
    type_candidates(candidates, t, syns)
}

fn is_free(s: &Syn) -> bool {
    s.lists == 0 && is_any(&s.flex)
}

fn fallback_step(found: Option<Ty>, s: &Syn) -> Option<Ty> {
    match found {
        Some(ty) => Some(ty),
        None => {
            if is_free(s) {
                None
            } else {
                Some(pick(s.clone()))
            }
        }
    }
}

/// The type of the first operand that does not have every type.
fn op_fallback(ts: &[TermId], syns: &[Syn]) -> Option<Ty> {
    let mut found = None;
    for c in ts {
        found = fallback_step(found, &syns[*c]);
    }
    found
}

fn op_arg_step(
    out: Result<Vec<Ty>, Rejection>,
    s: &Syn,
    fallback: &Option<Ty>,
    t: TermId,
) -> Result<Vec<Ty>, Rejection> {
    let out = out?;
    let ty = if is_free(s) {
        match fallback {
            Some(ty) => ty.clone(),
            None => panic!("BUG: an operator with an operand of every type has a fallback"),
        }
    } else {
        pick(s.clone())
    };
    push_checked(out, ty, t)
}

/// The operand types an operator is typed at: an operand with every type takes the
/// fallback's.
fn op_args(
    ts: &[TermId],
    syns: &[Syn],
    fallback: &Option<Ty>,
    t: TermId,
) -> Result<Vec<Ty>, Rejection> {
    let mut out = Ok(Vec::new());
    for c in ts {
        out = op_arg_step(out, &syns[*c], fallback, t);
    }
    out
}

/// An operator's type. Operands that all have every type (vetoes) make an operator that
/// vetoes, which has every type (`LemmaCore.Typed.opVeto`).
fn type_op<S: Scalar>(o: Op, ts: &[TermId], t: TermId, syns: &[Syn]) -> Result<Syn, Rejection> {
    let fallback = op_fallback(ts, syns);
    if fallback.is_none() && !ts.is_empty() {
        return Ok(any_syn());
    }
    let args = op_args(ts, syns, &fallback, t)?;
    match S::op_type(o, &args) {
        Some(ty) => Ok(syn_of_ty(ty)),
        None => reject(Site::Term(t), Reason::OperatorType),
    }
}

fn bool_step(st: Result<(), Rejection>, c: TermId, syns: &[Syn]) -> Result<(), Rejection> {
    st?;
    require_bool(c, syns)
}

fn type_junction(ts: &[TermId], syns: &[Syn]) -> Result<Syn, Rejection> {
    let mut st = Ok(());
    for c in ts {
        st = bool_step(st, *c, syns);
    }
    st?;
    Ok(bool_syn())
}

fn branch_step(
    acc: Result<Syn, Rejection>,
    branch: (TermId, TermId),
    t: TermId,
    syns: &[Syn],
) -> Result<Syn, Rejection> {
    let acc = acc?;
    require_bool(branch.0, syns)?;
    join_step(Ok(acc), branch.1, t, syns)
}

fn type_choose(
    default: TermId,
    branches: &[(TermId, TermId)],
    t: TermId,
    syns: &[Syn],
) -> Result<Syn, Rejection> {
    let mut acc = Ok(syns[default].clone());
    for branch in branches {
        acc = branch_step(acc, *branch, t, syns);
    }
    acc
}

fn type_list_lit(ts: &[TermId], t: TermId, syns: &[Syn]) -> Result<Syn, Rejection> {
    let mut acc = Ok(any_syn());
    for c in ts {
        acc = join_step(acc, *c, t, syns);
    }
    let acc = acc?;
    let lists = succ(acc.lists, t)?;
    Ok(Syn {
        lists,
        flex: acc.flex,
    })
}

fn is_list_of(entry: Option<TermId>, list: TermId) -> bool {
    match entry {
        Some(l) => l == list,
        None => false,
    }
}

/// The element type of a list operator's binder.
fn list_elem(
    list: TermId,
    binder: usize,
    t: TermId,
    syns: &[Syn],
    lists: &[Option<TermId>],
) -> Result<Ty, Rejection> {
    if binder >= lists.len() {
        return reject(Site::Term(t), Reason::UnknownBinder);
    }
    if !is_list_of(lists[binder], list) {
        return reject(Site::Term(t), Reason::BinderNotBound);
    }
    match binder_ty(&syns[list]) {
        Some(ty) => Ok(ty),
        None => reject(Site::Term(list), Reason::NotAList),
    }
}

fn list_syn(ty: Ty, t: TermId) -> Result<Syn, Rejection> {
    let lists = succ(ty.lists, t)?;
    Ok(Syn {
        lists,
        flex: Flex::Exact(ty.base),
    })
}

fn op_is<S: Scalar>(o: Op, args: &[Ty], ty: &Ty) -> bool {
    match S::op_type(o, args) {
        Some(r) => ty_eq(&r, ty),
        None => false,
    }
}

fn zero_fits<S: Scalar>(zero: &Option<S>, ty: &Ty) -> bool {
    match zero {
        Some(z) => {
            ty.lists == 0
                && match &ty.base {
                    Base::Scalar(k) => k.same(z.kind()),
                    Base::Bool | Base::Inst(_) | Base::Measure(_, _) => false,
                }
        }
        None => false,
    }
}

/// The side conditions of a `sum`, `avg` or `product` over `ty` (`LemmaCore.FoldOK`).
fn fold_ok<S: Scalar>(kind: FoldKind, ty: &Ty, zero: &Option<S>) -> bool {
    let both = [ty.clone(), ty.clone()];
    match kind {
        FoldKind::Sum => op_is::<S>(Op::Add, &both, ty) && zero_fits(zero, ty),
        FoldKind::Avg => {
            op_is::<S>(Op::Add, &both, ty)
                && op_is::<S>(Op::Div, &[ty.clone(), scalar_ty(ScalarKind::Number)], ty)
        }
        FoldKind::Product => op_is::<S>(Op::Mul, &both, ty),
        FoldKind::Min | FoldKind::Max | FoldKind::Count | FoldKind::Any | FoldKind::All => true,
    }
}

fn type_fold<S: Scalar>(
    kind: FoldKind,
    body: TermId,
    zero: &Option<S>,
    t: TermId,
    syns: &[Syn],
) -> Result<Syn, Rejection> {
    match kind {
        FoldKind::Count => Ok(syn_of_ty(scalar_ty(ScalarKind::Number))),
        FoldKind::Any | FoldKind::All => {
            if fits(&syns[body], &bool_ty()) {
                Ok(bool_syn())
            } else {
                reject(Site::Term(body), Reason::TypeMismatch)
            }
        }
        FoldKind::Min | FoldKind::Max => {
            let ty = pick(syns[body].clone());
            if ordered_ty(&ty) {
                Ok(syn_of_ty(ty))
            } else {
                reject(Site::Term(body), Reason::Unordered)
            }
        }
        FoldKind::Sum | FoldKind::Avg | FoldKind::Product => {
            let ty = pick(syns[body].clone());
            if fold_ok::<S>(kind, &ty, zero) {
                Ok(syn_of_ty(ty))
            } else {
                reject(Site::Term(t), Reason::FoldType)
            }
        }
    }
}

/// Whether a type has an order (`LemmaCore.OrdTy`): a scalar of an ordered kind or a
/// measure.
fn ordered_ty(ty: &Ty) -> bool {
    ty.lists == 0
        && match &ty.base {
            Base::Scalar(k) => k.ordered(),
            Base::Measure(_, _) => true,
            Base::Bool | Base::Inst(_) => false,
        }
}

/// A `sort` key has an ordered type; a key that has every type (a `veto`) has one.
fn require_ordered_key(body: TermId, syns: &[Syn]) -> Result<(), Rejection> {
    let s = &syns[body];
    if s.lists == 0 && is_any(&s.flex) {
        return Ok(());
    }
    if ordered_ty(&pick(s.clone())) {
        Ok(())
    } else {
        reject(Site::Term(body), Reason::Unordered)
    }
}

fn require_bool(body: TermId, syns: &[Syn]) -> Result<(), Rejection> {
    if fits(&syns[body], &bool_ty()) {
        Ok(())
    } else {
        reject(Site::Term(body), Reason::TypeMismatch)
    }
}

/* ---------------------------------------------------------------- measures */

fn family_of<S>(p: &Program<S>, f: FamilyId, t: TermId) -> Result<&Family<S>, Rejection> {
    if f >= p.families.len() {
        return reject(Site::Term(t), Reason::UnknownFamily);
    }
    Ok(&p.families[f])
}

fn is_term_scale<S>(scale: &Scale<S>) -> bool {
    match scale {
        Scale::Term(_) => true,
        Scale::Lit(_) => false,
    }
}

/// Whether a scale is the literal 1 (`LemmaCore.Scale.isOne`).
fn is_one_scale<S: Scalar>(scale: &Scale<S>) -> bool {
    match scale {
        Scale::Lit(s) => s.is_one(),
        Scale::Term(_) => false,
    }
}

/// The first unit whose scale is the literal 1.
fn first_one<S: Scalar>(units: &[Scale<S>]) -> Option<usize> {
    let mut found = None;
    let mut u = 0;
    while u < units.len() {
        found = first_index(found, u, is_one_scale(&units[u]));
        u += 1;
    }
    found
}

/// The first unit with a literal scale.
fn first_literal<S>(units: &[Scale<S>]) -> Option<usize> {
    let mut found = None;
    let mut u = 0;
    while u < units.len() {
        found = first_index(found, u, !is_term_scale(&units[u]));
        u += 1;
    }
    found
}

/// The fallback unit of a family (`CORE.md` 7.10, `LemmaCore.Family.fallback`): the
/// first unit whose scale is the literal 1, else the first unit with a literal scale,
/// else the first unit.
fn fallback_unit<S: Scalar>(fam: &Family<S>) -> usize {
    match first_one(&fam.units) {
        Some(u) => u,
        // No unit has a literal scale: the first unit, unit 0.
        None => first_literal(&fam.units).unwrap_or(0),
    }
}

/// Whether term `z` is a literal of family `f` in the fallback unit of `fam`, the family.
fn in_fallback_unit<S: Scalar>(p: &Program<S>, fam: &Family<S>, z: TermId, f: FamilyId) -> bool {
    match &p.terms[z] {
        Term::MeasLit { family, unit, .. } => *family == f && *unit == fallback_unit(fam),
        _ => false,
    }
}

/// Whether every unit of a family has a literal scale (`LemmaCore.Family.static`).
fn is_static<S>(fam: &Family<S>) -> bool {
    let mut all = true;
    let units: &[Scale<S>] = &fam.units;
    for scale in units {
        if is_term_scale(scale) {
            all = false;
        }
    }
    all
}

/// Whether unit `u` of a family has a scale term.
fn dynamic_unit<S>(fam: &Family<S>, u: usize) -> bool {
    is_term_scale(&fam.units[u])
}

fn number_ty() -> Ty {
    scalar_ty(ScalarKind::Number)
}

fn inst_ty(d: DefId) -> Ty {
    Ty {
        lists: 0,
        base: Base::Inst([d].to_vec()),
    }
}

fn measure_ty(f: FamilyId, sized: bool) -> Ty {
    Ty {
        lists: 0,
        base: Base::Measure(f, sized),
    }
}

fn measure_syn(f: FamilyId, sized: bool) -> Syn {
    Syn {
        lists: 0,
        flex: Flex::Exact(Base::Measure(f, sized)),
    }
}

fn is_none_term(c: &Option<TermId>) -> bool {
    c.is_none()
}

/// A literal without an owner in a unit with a literal scale of a dynamic family
/// (`LemmaCore.Typed.measLitLoose`): unsized, of origin `several` (the zero of a `loose`
/// sum, `CORE.md` 6.3).
fn is_loose_lit<S>(fam: &Family<S>, u: usize, own: OwnKind, owner: &Option<TermId>) -> bool {
    match own {
        OwnKind::Static => is_none_term(owner) && !is_static(fam) && !dynamic_unit(fam, u),
        OwnKind::Frame | OwnKind::Term => false,
    }
}

/// The owner of a literal or of a fresh result (`LemmaCore.Typed.measLitStatic`,
/// `measLitSelf`, `measLitTerm`, `mopFresh`, `mopFreshTerm`): none for a static family,
/// the frame's instance (the scope reads the family's owner), or a term of an instance
/// of the family's owner.
fn owner_ok<S>(
    fam: &Family<S>,
    own: OwnKind,
    owner: &Option<TermId>,
    t: TermId,
    syns: &[Syn],
) -> Result<(), Rejection> {
    match own {
        OwnKind::Static => {
            if is_none_term(owner) && is_static(fam) {
                Ok(())
            } else {
                reject(Site::Term(t), Reason::OwnerMismatch)
            }
        }
        OwnKind::Frame => {
            if is_none_term(owner) {
                Ok(())
            } else {
                reject(Site::Term(t), Reason::OwnerMismatch)
            }
        }
        OwnKind::Term => match owner {
            Some(c) => {
                if fits(&syns[*c], &inst_ty(fam.owner)) {
                    Ok(())
                } else {
                    reject(Site::Term(*c), Reason::TypeMismatch)
                }
            }
            None => reject(Site::Term(t), Reason::OwnerMismatch),
        },
    }
}

/// A unit of family `f`.
fn unit_of<S>(p: &Program<S>, f: FamilyId, u: usize, t: TermId) -> Result<&Family<S>, Rejection> {
    let fam = family_of(p, f, t)?;
    if u >= fam.units.len() {
        return reject(Site::Term(t), Reason::UnknownUnit);
    }
    Ok(fam)
}

fn require_number<S: Scalar>(n: &S, t: TermId) -> Result<(), Rejection> {
    if n.kind().same(ScalarKind::Number) {
        Ok(())
    } else {
        reject(Site::Term(t), Reason::NotANumber)
    }
}

/// The sizedness of a term of a measure type of family `f`: a veto has every type, a
/// sized one among them.
fn measure_in(s: &Syn, f: FamilyId) -> Option<bool> {
    if s.lists != 0 {
        return None;
    }
    match &s.flex {
        Flex::Any => Some(true),
        Flex::Exact(Base::Measure(g, sized)) => {
            if *g == f {
                Some(*sized)
            } else {
                None
            }
        }
        Flex::Exact(Base::Bool)
        | Flex::Exact(Base::Scalar(_))
        | Flex::Exact(Base::Inst(_))
        | Flex::AtLeast(_) => None,
    }
}

/// A conversion within one family; to a dynamic unit only of a sized value
/// (`LemmaCore.Typed.conv`).
fn type_conv<S>(
    p: &Program<S>,
    e: TermId,
    f: FamilyId,
    u: usize,
    to_num: bool,
    t: TermId,
    syns: &[Syn],
) -> Result<Syn, Rejection> {
    let sized = match measure_in(&syns[e], f) {
        Some(sized) => sized,
        None => return reject(Site::Term(e), Reason::MeasureMismatch),
    };
    let fam = unit_of(p, f, u, t)?;
    if !sized && dynamic_unit(fam, u) {
        return reject(Site::Term(t), Reason::Unsized);
    }
    if to_num {
        Ok(syn_of_ty(number_ty()))
    } else {
        Ok(measure_syn(f, sized))
    }
}

/// The operators that combine measures of one dimension (`LemmaCore.Op.additive`).
fn additive(o: Op) -> bool {
    matches!(
        o,
        Op::Add
            | Op::Sub
            | Op::Gt
            | Op::Lt
            | Op::Ge
            | Op::Le
            | Op::Is
            | Op::IsNot
            | Op::RangeOf
            | Op::InRange
    )
}

/// The family of a measure type.
fn measure_family(ty: &Ty) -> Option<FamilyId> {
    if ty.lists != 0 {
        return None;
    }
    match &ty.base {
        Base::Measure(f, _) => Some(*f),
        Base::Bool | Base::Scalar(_) | Base::Inst(_) => None,
    }
}

fn first_step(found: Option<FamilyId>, ty: &Ty) -> Option<FamilyId> {
    match found {
        Some(f) => Some(f),
        None => measure_family(ty),
    }
}

/// The family of the first measure among types (`LemmaCore.measFamTy`).
fn first_family(tys: &[Ty]) -> Option<FamilyId> {
    let mut found = None;
    for ty in tys {
        found = first_step(found, ty);
    }
    found
}

fn in_family(ty: &Ty, f: FamilyId) -> bool {
    match measure_family(ty) {
        Some(g) => g == f,
        None => true,
    }
}

/// The measures among `tys` are of one family (`LemmaCore.OneFam`).
fn one_family(o: Op, tys: &[Ty]) -> bool {
    if !additive(o) {
        return true;
    }
    match first_family(tys) {
        None => true,
        Some(f) => {
            let mut all = true;
            for ty in tys {
                if !in_family(ty, f) {
                    all = false;
                }
            }
            all
        }
    }
}

/// The type a primitive reads for an operand: a measure's base magnitude is a number
/// (`LemmaCore.baseTy`).
fn base_ty(ty: &Ty) -> Ty {
    match measure_of(ty) {
        Some(_) => number_ty(),
        None => ty.clone(),
    }
}

fn base_step(out: Result<Vec<Ty>, Rejection>, ty: &Ty, t: TermId) -> Result<Vec<Ty>, Rejection> {
    push_checked(out?, base_ty(ty), t)
}

fn base_tys(tys: &[Ty], t: TermId) -> Result<Vec<Ty>, Rejection> {
    let mut out = Ok(Vec::new());
    for ty in tys {
        out = base_step(out, ty, t);
    }
    out
}

/// A result that is a measure: the primitive returns a number, and no owner term.
fn number_result(r: &Ty, owner: &Option<TermId>, t: TermId) -> Result<(), Rejection> {
    if !ty_eq(r, &number_ty()) {
        return reject(Site::Term(t), Reason::OperatorType);
    }
    if !is_none_term(owner) {
        return reject(Site::Term(t), Reason::OwnerMismatch);
    }
    Ok(())
}

fn keep_result(args: &[Ty], k: usize, t: TermId) -> Result<Syn, Rejection> {
    if k >= args.len() {
        return reject(Site::Term(t), Reason::NotAMeasure);
    }
    match measure_of(&args[k]) {
        Some((f, sized)) => Ok(measure_syn(f, sized)),
        None => reject(Site::Term(t), Reason::NotAMeasure),
    }
}

/// A result of origin several in a literal unit of the operands' family: it has no
/// owner, so no scale term sizes it.
fn loose_result<S>(p: &Program<S>, args: &[Ty], u: usize, t: TermId) -> Result<Syn, Rejection> {
    match first_family(args) {
        Some(f) => {
            let fam = unit_of(p, f, u, t)?;
            if dynamic_unit(fam, u) {
                return reject(Site::Term(t), Reason::Unsized);
            }
            Ok(measure_syn(f, false))
        }
        None => reject(Site::Term(t), Reason::NotAMeasure),
    }
}

/// The type an operand of a measure operation with every type takes: that of the first
/// operand that has not, or number.
fn mop_fallback(ts: &[TermId], syns: &[Syn]) -> Ty {
    match op_fallback(ts, syns) {
        Some(ty) => ty,
        None => number_ty(),
    }
}

/// A measure operation (`LemmaCore.Typed.mopPlain`, `mopKeep`, `mopLoose`, `mopFresh`,
/// `mopFreshTerm`): the primitive is typed at the operands' base types, and the
/// measures of an additive operator are of one family. An operand with every type takes
/// the type of the first that has not, or number.
fn type_mop<S: Scalar>(
    p: &Program<S>,
    o: Op,
    ts: &[TermId],
    res: &MRes,
    owner: &Option<TermId>,
    t: TermId,
    syns: &[Syn],
) -> Result<Syn, Rejection> {
    let fallback = Some(mop_fallback(ts, syns));
    let args = op_args(ts, syns, &fallback, t)?;
    if !one_family(o, &args) {
        return reject(Site::Term(t), Reason::MeasureMismatch);
    }
    let bases = base_tys(&args, t)?;
    let r = match S::op_type(o, &bases) {
        Some(r) => r,
        None => return reject(Site::Term(t), Reason::OperatorType),
    };
    match res {
        MRes::Plain => {
            if is_none_term(owner) {
                Ok(syn_of_ty(r))
            } else {
                reject(Site::Term(t), Reason::OwnerMismatch)
            }
        }
        MRes::Keep(k) => {
            number_result(&r, owner, t)?;
            keep_result(&args, *k, t)
        }
        MRes::Loose(u) => {
            number_result(&r, owner, t)?;
            loose_result(p, &args, *u, t)
        }
        MRes::Fresh(g, u, own) => {
            if !ty_eq(&r, &number_ty()) {
                return reject(Site::Term(t), Reason::OperatorType);
            }
            let fam = unit_of(p, *g, *u, t)?;
            owner_ok(fam, *own, owner, t, syns)?;
            Ok(measure_syn(*g, true))
        }
    }
}

/// The family and sizedness of a term that has exactly a measure type.
fn measure_syn_of(s: &Syn) -> Option<(FamilyId, bool)> {
    if s.lists != 0 {
        return None;
    }
    match &s.flex {
        Flex::Exact(Base::Measure(f, sized)) => Some((*f, *sized)),
        Flex::Exact(Base::Bool)
        | Flex::Exact(Base::Scalar(_))
        | Flex::Exact(Base::Inst(_))
        | Flex::AtLeast(_)
        | Flex::Any => None,
    }
}

fn is_meas_lit<S>(term: &Term<S>) -> bool {
    matches!(term, Term::MeasLit { .. })
}

/// The result of a fold over measures of family `f`: the elements' family, unit and
/// owner (`keep`: the first element's for a `sum` or `avg`, the picked element's for a
/// `min` or `max`), or no owner in a literal unit (`loose`, origin several); a unit with
/// a scale term is not literal. The ranking judgment (`LemmaCore.Bnd.mfold`) reads the
/// body at its own type, so a loose result may be of a sized body.
fn sum_result<S>(
    p: &Program<S>,
    f: FamilyId,
    sized: bool,
    res: &MRes,
    t: TermId,
) -> Result<Syn, Rejection> {
    match res {
        MRes::Keep(_) => Ok(measure_syn(f, sized)),
        MRes::Loose(u) => {
            let fam = unit_of(p, f, *u, t)?;
            if dynamic_unit(fam, *u) {
                return reject(Site::Term(t), Reason::Unsized);
            }
            Ok(measure_syn(f, false))
        }
        MRes::Plain | MRes::Fresh(_, _, _) => reject(Site::Term(t), Reason::FoldType),
    }
}

/// The zero `z` of an empty sum of measures of family `f` is a literal of `f` in its
/// fallback unit.
fn zero_unit_ok<S: Scalar>(p: &Program<S>, z: TermId, f: FamilyId) -> Result<(), Rejection> {
    let fam = family_of(p, f, z)?;
    if in_fallback_unit(p, fam, z, f) {
        Ok(())
    } else {
        reject(Site::Term(z), Reason::ZeroUnit)
    }
}

/// An empty sum's zero: a measure literal of the family in its fallback unit (`CORE.md`
/// 7.10, `LemmaCore.ZeroLit`), sized for a sum that keeps an element's owner (the zero of
/// a `loose` sum has no owner, `LemmaCore.Typed.measLitLoose`).
fn zero_ok<S: Scalar>(
    p: &Program<S>,
    zero: &Option<TermId>,
    f: FamilyId,
    sized: bool,
    t: TermId,
    syns: &[Syn],
) -> Result<(), Rejection> {
    match zero {
        Some(z) => {
            if !is_meas_lit(&p.terms[*z]) {
                return reject(Site::Term(*z), Reason::FoldType);
            }
            if !(fits(&syns[*z], &measure_ty(f, true))
                || (!sized && fits(&syns[*z], &measure_ty(f, false))))
            {
                return reject(Site::Term(*z), Reason::TypeMismatch);
            }
            zero_unit_ok(p, *z, f)
        }
        None => reject(Site::Term(t), Reason::FoldType),
    }
}

fn is_keep_res(res: &MRes) -> bool {
    matches!(res, MRes::Keep(_))
}

/// The family of a `sum` from its zero, for a body that has every type (it vetoes, so
/// every element's value is a veto and an empty sum is its zero).
fn zero_family(kind: FoldKind, zero: &Option<TermId>, syns: &[Syn]) -> Option<(FamilyId, bool)> {
    match kind {
        FoldKind::Sum => match zero {
            Some(z) => measure_syn_of(&syns[*z]),
            None => None,
        },
        FoldKind::Min
        | FoldKind::Max
        | FoldKind::Avg
        | FoldKind::Product
        | FoldKind::Count
        | FoldKind::Any
        | FoldKind::All => None,
    }
}

/// The family of the measures a fold over measures folds: its body's, or a `sum`'s
/// zero's for a body of every type, which is a measure of every family.
fn fold_family(
    kind: FoldKind,
    body: TermId,
    zero: &Option<TermId>,
    syns: &[Syn],
) -> Option<(FamilyId, bool)> {
    match measure_syn_of(&syns[body]) {
        Some(x) => Some(x),
        None => {
            if is_free(&syns[body]) {
                zero_family(kind, zero, syns)
            } else {
                None
            }
        }
    }
}

/// A fold over measures (`LemmaCore.Typed.mfoldPickKeep`, `mfoldPickLoose`,
/// `mfoldSumKeep`, `mfoldSumLoose`, `mfoldAvgKeep`, `mfoldAvgLoose`). Measures are
/// ordered, so `min` and `max` need no further condition.
fn type_mfold<S: Scalar>(
    p: &Program<S>,
    kind: FoldKind,
    body: TermId,
    res: &MRes,
    zero: &Option<TermId>,
    t: TermId,
    syns: &[Syn],
) -> Result<Syn, Rejection> {
    let (f, sized) = match fold_family(kind, body, zero, syns) {
        Some(x) => x,
        None => return reject(Site::Term(body), Reason::NotAMeasure),
    };
    match kind {
        FoldKind::Min | FoldKind::Max => {
            if !is_none_term(zero) {
                return reject(Site::Term(t), Reason::FoldType);
            }
            sum_result(p, f, sized, res, t)
        }
        FoldKind::Sum => {
            zero_ok(p, zero, f, is_keep_res(res), t, syns)?;
            sum_result(p, f, sized, res, t)
        }
        FoldKind::Avg => {
            if !is_none_term(zero) {
                return reject(Site::Term(t), Reason::FoldType);
            }
            sum_result(p, f, sized, res, t)
        }
        FoldKind::Product | FoldKind::Count | FoldKind::Any | FoldKind::All => {
            reject(Site::Term(t), Reason::FoldType)
        }
    }
}

fn type_term<S: Scalar>(
    p: &Program<S>,
    term: &Term<S>,
    t: TermId,
    syns: &[Syn],
    lists: &[Option<TermId>],
) -> Result<Syn, Rejection> {
    match term {
        Term::Lit(l) => Ok(type_lit(l)),
        Term::Veto(_) => Ok(Syn {
            lists: 0,
            flex: Flex::Any,
        }),
        Term::Param(d, i) => {
            let decl = param_decl(p, *d, *i, t)?;
            Ok(syn_of_ty(decl.ty.clone()))
        }
        Term::Result(d, i) => type_result(p, *d, *i, t),
        Term::Rows(d, i) => type_rows(p, *d, *i, t),
        Term::Bound(b) => type_bound(*b, t, syns, lists),
        Term::Implicit(g) => type_implicit(p, *g, t),
        Term::Project(r, f) => type_project(p, *r, *f, t, syns),
        Term::Apply {
            def,
            args,
            provides,
            callees,
            ..
        } => type_apply(p, *def, args, provides, callees, t, syns),
        Term::Select { key, candidates } => type_select(*key, candidates, t, syns),
        Term::Op(o, ts) => type_op::<S>(*o, ts, t, syns),
        Term::And(ts) | Term::Or(ts) => type_junction(ts, syns),
        Term::Choose { default, branches } => type_choose(*default, branches, t, syns),
        Term::IsVeto(_) => Ok(bool_syn()),
        Term::ListLit(ts) => type_list_lit(ts, t, syns),
        Term::EmptyList => Ok(Syn {
            lists: 1,
            flex: Flex::Any,
        }),
        Term::Map { list, binder, body } => {
            list_elem(*list, *binder, t, syns, lists)?;
            let s = syns[*body].clone();
            let n = succ(s.lists, t)?;
            Ok(Syn {
                lists: n,
                flex: s.flex,
            })
        }
        Term::Fold {
            kind,
            list,
            binder,
            body,
            zero,
        } => {
            list_elem(*list, *binder, t, syns, lists)?;
            type_fold::<S>(*kind, *body, zero, t, syns)
        }
        Term::Filter { list, binder, body } => {
            let te = list_elem(*list, *binder, t, syns, lists)?;
            require_bool(*body, syns)?;
            list_syn(te, t)
        }
        Term::Sort {
            list, binder, body, ..
        } => {
            let te = list_elem(*list, *binder, t, syns, lists)?;
            require_ordered_key(*body, syns)?;
            list_syn(te, t)
        }
        Term::Find { list, binder, body } => {
            let te = list_elem(*list, *binder, t, syns, lists)?;
            require_bool(*body, syns)?;
            Ok(syn_of_ty(te))
        }
        Term::First(l) | Term::Last(l) => match elem(syns[*l].clone()) {
            Some(s) => Ok(s),
            None => reject(Site::Term(*l), Reason::NotAList),
        },
        Term::Top { list, count } => {
            if !fits(&syns[*count], &scalar_ty(ScalarKind::Number)) {
                return reject(Site::Term(*count), Reason::TypeMismatch);
            }
            match as_list(syns[*list].clone()) {
                Some(s) => Ok(s),
                None => reject(Site::Term(*list), Reason::NotAList),
            }
        }
        Term::Append { left, right } => match join(syns[*left].clone(), syns[*right].clone(), t)? {
            Some(s) => match as_list(s) {
                Some(l) => Ok(l),
                None => reject(Site::Term(t), Reason::NotAList),
            },
            None => reject(Site::Term(t), Reason::TypeMismatch),
        },
        Term::MeasLit {
            n,
            family,
            unit,
            own,
            owner,
        } => {
            let fam = unit_of(p, *family, *unit, t)?;
            require_number(n, t)?;
            if is_loose_lit(fam, *unit, *own, owner) {
                return Ok(measure_syn(*family, false));
            }
            owner_ok(fam, *own, owner, t, syns)?;
            Ok(measure_syn(*family, true))
        }
        Term::Conv {
            operand,
            family,
            unit,
            to_num,
        } => type_conv(p, *operand, *family, *unit, *to_num, t, syns),
        Term::Mop {
            op,
            operands,
            res,
            owner,
        } => type_mop::<S>(p, *op, operands, res, owner, t, syns),
        Term::Mfold {
            kind,
            list,
            binder,
            body,
            res,
            zero,
        } => {
            list_elem(*list, *binder, t, syns, lists)?;
            type_mfold(p, *kind, *body, res, zero, t, syns)
        }
    }
}

/// Per binder, the list of the first list operator that binds it.
fn binder_lists<S>(p: &Program<S>) -> Vec<Option<TermId>> {
    let mut lists = Vec::new();
    let mut pass = 0;
    while pass < p.binders.len() {
        lists.push(None);
        pass += 1;
    }
    let terms: &[Term<S>] = &p.terms;
    for term in terms {
        lists = note_binder(lists, term);
    }
    lists
}

fn note_binder<S>(lists: Vec<Option<TermId>>, term: &Term<S>) -> Vec<Option<TermId>> {
    let mut lists = lists;
    let bound = match term {
        Term::Map { list, binder, .. }
        | Term::Fold { list, binder, .. }
        | Term::Filter { list, binder, .. }
        | Term::Sort { list, binder, .. }
        | Term::Find { list, binder, .. }
        | Term::Mfold { list, binder, .. } => Some((*binder, *list)),
        _ => None,
    };
    if let Some((b, l)) = bound {
        if b < lists.len() {
            lists[b] = match lists[b] {
                Some(first) => Some(first),
                None => Some(l),
            };
        }
    }
    lists
}

/* ---------------------------------------------------------------- members */

/// A member's term: no free binder, and it reads only definition `d`.
fn member_scope(scope: &Scope, d: Option<DefId>) -> Option<Reason> {
    if !scope.free.is_empty() {
        return Some(Reason::Unscoped);
    }
    match scope.owner {
        None => None,
        Some(o) => match d {
            Some(e) => {
                if o == e {
                    None
                } else {
                    Some(Reason::WrongOwner)
                }
            }
            None => Some(Reason::WrongOwner),
        },
    }
}

/// A term of a member of definition `d` (none for a global), of type `ty` if given.
fn member_term(
    a: TermId,
    d: Option<DefId>,
    ty: Option<&Ty>,
    scopes: &[Scope],
    syns: &[Syn],
) -> Option<Reason> {
    if a >= scopes.len() {
        return Some(Reason::UnknownTerm);
    }
    if let Some(reason) = member_scope(&scopes[a], d) {
        return Some(reason);
    }
    match ty {
        Some(ty) => {
            if fits(&syns[a], ty) {
                None
            } else {
                Some(Reason::TypeMismatch)
            }
        }
        None => None,
    }
}

/// The first reason: `found`, or `next`.
fn first_reason(found: Option<Reason>, next: Option<Reason>) -> Option<Reason> {
    match found {
        Some(reason) => Some(reason),
        None => next,
    }
}

fn member_terms(ts: &[TermId], d: DefId, scopes: &[Scope], syns: &[Syn]) -> Option<Reason> {
    let mut found = None;
    for a in ts {
        found = first_reason(found, member_term(*a, Some(d), None, scopes, syns));
    }
    found
}

fn pred_reason(pred: &Pred, d: DefId, scopes: &[Scope], syns: &[Syn]) -> Option<Reason> {
    match pred {
        Pred::Minimum(a) | Pred::Maximum(a) => member_term(*a, Some(d), None, scopes, syns),
        Pred::Options(ts) => member_terms(ts, d, scopes, syns),
    }
}

fn check_preds(preds: &[Pred], d: DefId, scopes: &[Scope], syns: &[Syn]) -> Option<Reason> {
    let mut found = None;
    for pred in preds {
        found = first_reason(found, pred_reason(pred, d, scopes, syns));
    }
    found
}

/// `LemmaCore.ParamOK`: a parameter's kind agrees with its type.
fn kind_ok<S>(p: &Program<S>, decl: &ParamDecl) -> bool {
    match decl.kind {
        ParamKind::Scalar => true,
        ParamKind::List => decl.ty.lists >= 1,
        ParamKind::Rows(rd) => {
            rd < p.defs.len()
                && decl.ty.lists == 1
                && match &decl.ty.base {
                    Base::Inst(ds) => ds.len() == 1 && ds[0] == rd,
                    Base::Bool | Base::Scalar(_) | Base::Measure(_, _) => false,
                }
        }
    }
}

fn check_param<S>(
    p: &Program<S>,
    d: DefId,
    i: usize,
    scopes: &[Scope],
    syns: &[Syn],
) -> Result<(), Rejection> {
    let decl = &p.defs[d].params[i];
    if decl.name >= p.names.len() {
        return reject(Site::Param(d, i), Reason::UnknownName);
    }
    if !kind_ok(p, decl) {
        return reject(Site::Param(d, i), Reason::KindMismatch);
    }
    if let Some(a) = decl.default {
        if let Some(reason) = member_term(a, Some(d), Some(&decl.ty), scopes, syns) {
            return reject(Site::Param(d, i), reason);
        }
    }
    if let Some(reason) = origin_reason(p, d, decl, scopes, syns) {
        return reject(Site::Param(d, i), reason);
    }
    match check_preds(&decl.preds, d, scopes, syns) {
        Some(reason) => reject(Site::Param(d, i), reason),
        None => Ok(()),
    }
}

/// `LemmaCore.ParamOK.measure`: the family of a measure parameter, or of a list of
/// measures, exists, and its values are sized by its origin, a term of an instance of the
/// family's owner, or by the parameter's own instance or no owner (`CORE.md` 6.3: a
/// parameter of a family another definition owns is named through the `uses` instance
/// that sizes it). Only a measure parameter or a list of measures has an origin.
fn origin_reason<S>(
    p: &Program<S>,
    d: DefId,
    decl: &ParamDecl,
    scopes: &[Scope],
    syns: &[Syn],
) -> Option<Reason> {
    match elem_measure_of(&decl.ty) {
        Some((f, _)) => {
            if f >= p.families.len() {
                return Some(Reason::UnknownFamily);
            }
            let fam = &p.families[f];
            match decl.origin {
                Some(a) => member_term(a, Some(d), Some(&inst_ty(fam.owner)), scopes, syns),
                None => {
                    if is_static(fam) || fam.owner == d {
                        None
                    } else {
                        Some(Reason::OwnerMismatch)
                    }
                }
            }
        }
        None => {
            if decl.origin.is_some() {
                Some(Reason::OwnerMismatch)
            } else {
                None
            }
        }
    }
}

fn check_params<S>(
    p: &Program<S>,
    d: DefId,
    scopes: &[Scope],
    syns: &[Syn],
) -> Result<(), Rejection> {
    let mut st = Ok(());
    let mut i = 0;
    while i < p.defs[d].params.len() {
        st = match st {
            Ok(()) => check_param(p, d, i, scopes, syns),
            Err(e) => Err(e),
        };
        i += 1;
    }
    st
}

fn check_result<S>(
    p: &Program<S>,
    d: DefId,
    i: usize,
    scopes: &[Scope],
    syns: &[Syn],
) -> Result<(), Rejection> {
    let decl = &p.defs[d].results[i];
    if decl.name >= p.names.len() {
        return reject(Site::Result(d, i), Reason::UnknownName);
    }
    if !family_known(p, &decl.ty) {
        return reject(Site::Result(d, i), Reason::UnknownFamily);
    }
    match member_term(decl.body, Some(d), Some(&decl.ty), scopes, syns) {
        Some(reason) => reject(Site::Result(d, i), reason),
        None => Ok(()),
    }
}

/// Whether the family of the measures of a declared type, if it has one, exists.
fn family_known<S>(p: &Program<S>, ty: &Ty) -> bool {
    match elem_measure_of(ty) {
        Some((f, _)) => f < p.families.len(),
        None => true,
    }
}

fn check_results<S>(
    p: &Program<S>,
    d: DefId,
    scopes: &[Scope],
    syns: &[Syn],
) -> Result<(), Rejection> {
    let mut st = Ok(());
    let mut i = 0;
    while i < p.defs[d].results.len() {
        st = match st {
            Ok(()) => check_result(p, d, i, scopes, syns),
            Err(e) => Err(e),
        };
        i += 1;
    }
    st
}

fn check_provider<S>(
    p: &Program<S>,
    d: DefId,
    k: usize,
    scopes: &[Scope],
    syns: &[Syn],
) -> Result<(), Rejection> {
    let provider = &p.defs[d].providers[k];
    if provider.0 >= p.implicits.len() {
        return reject(Site::Provider(d, k), Reason::UnknownImplicit);
    }
    let ty = &p.implicits[provider.0].ty;
    match member_term(provider.1, Some(d), Some(ty), scopes, syns) {
        Some(reason) => reject(Site::Provider(d, k), reason),
        None => Ok(()),
    }
}

fn check_providers<S>(
    p: &Program<S>,
    d: DefId,
    scopes: &[Scope],
    syns: &[Syn],
) -> Result<(), Rejection> {
    let mut st = Ok(());
    let mut k = 0;
    while k < p.defs[d].providers.len() {
        st = match st {
            Ok(()) => check_provider(p, d, k, scopes, syns),
            Err(e) => Err(e),
        };
        k += 1;
    }
    st
}

fn check_implicit<S>(
    p: &Program<S>,
    g: ImplicitId,
    scopes: &[Scope],
    syns: &[Syn],
) -> Result<(), Rejection> {
    let implicit = &p.implicits[g];
    if !family_known(p, &implicit.ty) {
        return reject(Site::Implicit(g), Reason::UnknownFamily);
    }
    let found = implicit_reason(&implicit.root, &implicit.ty, scopes, syns);
    match found {
        Some(reason) => reject(Site::Implicit(g), reason),
        None => Ok(()),
    }
}

fn implicit_reason(root: &RootBinding, ty: &Ty, scopes: &[Scope], syns: &[Syn]) -> Option<Reason> {
    match root {
        RootBinding::Now | RootBinding::Effective => {
            if ty_eq(ty, &scalar_ty(ScalarKind::Date)) {
                None
            } else {
                Some(Reason::KindMismatch)
            }
        }
        RootBinding::Global(a) => member_term(*a, None, Some(ty), scopes, syns),
    }
}

fn check_implicits<S>(p: &Program<S>, scopes: &[Scope], syns: &[Syn]) -> Result<(), Rejection> {
    let mut st = Ok(());
    let mut g = 0;
    while g < p.implicits.len() {
        st = match st {
            Ok(()) => check_implicit(p, g, scopes, syns),
            Err(e) => Err(e),
        };
        g += 1;
    }
    st
}

fn check_def<S>(p: &Program<S>, d: DefId, scopes: &[Scope], syns: &[Syn]) -> Result<(), Rejection> {
    check_params(p, d, scopes, syns)?;
    check_results(p, d, scopes, syns)?;
    check_providers(p, d, scopes, syns)
}

/// A unit's scale (`LemmaCore.WTProgram.families`): a number, or a term of the owner
/// definition of type number.
fn scale_reason<S: Scalar>(
    scale: &Scale<S>,
    owner: DefId,
    scopes: &[Scope],
    syns: &[Syn],
) -> Option<Reason> {
    match scale {
        Scale::Lit(s) => {
            if s.kind().same(ScalarKind::Number) {
                None
            } else {
                Some(Reason::NotANumber)
            }
        }
        Scale::Term(a) => member_term(*a, Some(owner), Some(&number_ty()), scopes, syns),
    }
}

fn check_scale<S: Scalar>(
    st: Result<(), Rejection>,
    p: &Program<S>,
    f: FamilyId,
    u: usize,
    scopes: &[Scope],
    syns: &[Syn],
) -> Result<(), Rejection> {
    st?;
    let fam = &p.families[f];
    match scale_reason(&fam.units[u], fam.owner, scopes, syns) {
        Some(reason) => reject(Site::Scale(f, u), reason),
        None => Ok(()),
    }
}

fn check_family<S: Scalar>(
    p: &Program<S>,
    f: FamilyId,
    scopes: &[Scope],
    syns: &[Syn],
) -> Result<(), Rejection> {
    if p.families[f].owner >= p.defs.len() {
        return reject(Site::Family(f), Reason::UnknownDef);
    }
    let mut st = Ok(());
    let mut u = 0;
    while u < p.families[f].units.len() {
        st = check_scale(st, p, f, u, scopes, syns);
        u += 1;
    }
    st
}

fn check_families<S: Scalar>(
    p: &Program<S>,
    scopes: &[Scope],
    syns: &[Syn],
) -> Result<(), Rejection> {
    let mut st = Ok(());
    let mut f = 0;
    while f < p.families.len() {
        st = match st {
            Ok(()) => check_family(p, f, scopes, syns),
            Err(e) => Err(e),
        };
        f += 1;
    }
    st
}

fn check_members<S: Scalar>(
    p: &Program<S>,
    scopes: &[Scope],
    syns: &[Syn],
) -> Result<(), Rejection> {
    let mut st = Ok(());
    let mut d = 0;
    while d < p.defs.len() {
        st = match st {
            Ok(()) => check_def(p, d, scopes, syns),
            Err(e) => Err(e),
        };
        d += 1;
    }
    st?;
    check_implicits(p, scopes, syns)?;
    check_families(p, scopes, syns)
}

/* ---------------------------------------------------------------- ranks */

fn zeros(n: usize) -> Vec<usize> {
    vec![0; n]
}

fn zero_ranks<S>(p: &Program<S>) -> Ranks {
    let mut params = Vec::new();
    let mut results = Vec::new();
    let defs: &[Def] = &p.defs;
    for def in defs {
        params.push(zeros(def.params.len()));
        results.push(zeros(def.results.len()));
    }
    let mut scales = Vec::new();
    let families: &[Family<S>] = &p.families;
    for fam in families {
        scales.push(zeros(fam.units.len()));
    }
    Ranks {
        params,
        results,
        implicits: zeros(p.implicits.len()),
        scales,
    }
}

fn need_ids(acc: usize, ids: &[TermId], needs: &[usize]) -> usize {
    let mut acc = acc;
    for c in ids {
        acc = larger(acc, needs[*c]);
    }
    acc
}

fn need_candidates<S>(acc: usize, candidates: &[(Option<S>, TermId)], needs: &[usize]) -> usize {
    let mut acc = acc;
    for candidate in candidates {
        acc = larger(acc, needs[candidate.1]);
    }
    acc
}

fn need_branches(acc: usize, branches: &[(TermId, TermId)], needs: &[usize]) -> usize {
    let mut acc = acc;
    for branch in branches {
        acc = larger(larger(acc, needs[branch.0]), needs[branch.1]);
    }
    acc
}

fn need_fields<S>(
    p: &Program<S>,
    acc: usize,
    ds: &[DefId],
    f: NameId,
    t: TermId,
    ranks: &Ranks,
) -> Result<usize, Rejection> {
    let mut acc = Ok(acc);
    for d in ds {
        acc = field_need_step(p, acc, *d, f, t, ranks);
    }
    acc
}

/// The rank of field `f` of definition `d`.
fn field_rank<S>(p: &Program<S>, d: DefId, f: NameId, ranks: &Ranks) -> usize {
    match field_of(&p.defs[d], f) {
        Some(Field::Param(i)) => ranks.params[d][i],
        Some(Field::Result(i)) => ranks.results[d][i],
        None => panic!("BUG: a typed projection has its field in every definition"),
    }
}

fn field_need_step<S>(
    p: &Program<S>,
    acc: Result<usize, Rejection>,
    d: DefId,
    f: NameId,
    t: TermId,
    ranks: &Ranks,
) -> Result<usize, Rejection> {
    let acc = acc?;
    Ok(larger(acc, succ(field_rank(p, d, f, ranks), t)?))
}

/// The largest rank of field `f` over definitions `ds`: a field that may have the
/// reader's rank (`LemmaCore.Bnd.projectRow`, `LemmaCore.Bnd.pass`).
fn field_ranks<S>(p: &Program<S>, acc: usize, ds: &[DefId], f: NameId, ranks: &Ranks) -> usize {
    let mut acc = acc;
    for d in ds {
        acc = larger(acc, field_rank(p, *d, f, ranks));
    }
    acc
}

fn binder_list(lists: &[Option<TermId>], b: usize) -> Option<TermId> {
    lists[b]
}

/// Whether `l` is `rows(x)` of a parameter `x` without default: its elements are the
/// request rows of the frame's instance (`LemmaCore.rowList`).
fn row_list<S>(p: &Program<S>, l: TermId) -> bool {
    match &p.terms[l] {
        Term::Rows(d, i) => {
            let decl = &p.defs[*d].params[*i];
            match decl.kind {
                ParamKind::Rows(_) => decl.default.is_none(),
                ParamKind::Scalar | ParamKind::List => false,
            }
        }
        _ => false,
    }
}

/// Whether binder `b` ranges over request rows.
fn row_binder<S>(p: &Program<S>, lists: &[Option<TermId>], b: usize) -> bool {
    let list = binder_list(lists, b);
    match list {
        Some(l) => row_list(p, l),
        None => false,
    }
}

/// The definition `R` of a global whose bindings pass fields through: its root
/// binding is `R()`, of type `inst [R]` (`LemmaCore.passOf`).
fn pass_of<S>(p: &Program<S>, g: ImplicitId) -> Option<DefId> {
    let implicit = &p.implicits[g];
    match implicit.root {
        RootBinding::Global(a) => match &p.terms[a] {
            Term::Apply {
                def,
                args,
                provides,
                callees,
                ..
            } => {
                if args.is_empty()
                    && provides.is_empty()
                    && callees.is_empty()
                    && implicit.ty.lists == 0
                {
                    match &implicit.ty.base {
                        Base::Inst(ds) => {
                            if same_ids(ds, &[*def]) {
                                Some(*def)
                            } else {
                                None
                            }
                        }
                        Base::Bool | Base::Scalar(_) | Base::Measure(_, _) => None,
                    }
                } else {
                    None
                }
            }
            _ => None,
        },
        RootBinding::Now | RootBinding::Effective => None,
    }
}

fn passes_of<S>(p: &Program<S>) -> Vec<Option<DefId>> {
    let mut passes = Vec::new();
    let mut g = 0;
    while g < p.implicits.len() {
        passes.push(pass_of(p, g));
        g += 1;
    }
    passes
}

/// The context of the terms that bind implicit `g` (`LemmaCore.ptOf`): `g` itself
/// for a pass-through global, the strict context otherwise.
fn ctx_of(passes: &[Option<DefId>], g: ImplicitId) -> Option<ImplicitId> {
    if passes[g].is_some() {
        Some(g)
    } else {
        None
    }
}

fn same_ctx(a: Option<ImplicitId>, b: Option<ImplicitId>) -> bool {
    match a {
        Some(x) => match b {
            Some(y) => x == y,
            None => false,
        },
        None => b.is_none(),
    }
}

/// What the bounds read besides the ranks, computed once: the binders' lists, the
/// pass-through globals, the instance definitions of every term's type, and the terms
/// each context reaches.
struct Facts {
    lists: Vec<Option<TermId>>,
    passes: Vec<Option<DefId>>,
    insts: Vec<Option<Vec<DefId>>>,
    reaches: Reaches,
}

fn insts_of(syns: &[Syn]) -> Vec<Option<Vec<DefId>>> {
    let mut insts = Vec::new();
    for syn in syns {
        insts.push(inst_defs(syn));
    }
    insts
}

/// The bound projection `t` needs in context `c` (`LemmaCore.Bnd`'s `pt`). A field of
/// a request row, and in the context of a pass-through global a field of its outer
/// binding, may have the reader's rank.
fn need_project<S>(
    p: &Program<S>,
    facts: &Facts,
    c: Option<ImplicitId>,
    t: TermId,
    needs: &[usize],
    ranks: &Ranks,
) -> Result<usize, Rejection> {
    let (r, f) = match &p.terms[t] {
        Term::Project(r, f) => (*r, *f),
        _ => panic!("BUG: the bound of a projection"),
    };
    let ds = match &facts.insts[r] {
        Some(ds) => ds,
        None => panic!("BUG: a typed projection reads an instance"),
    };
    match &p.terms[r] {
        Term::Bound(b) => {
            if row_binder(p, &facts.lists, *b) {
                Ok(larger(needs[r], field_ranks(p, 0, ds, f, ranks)))
            } else {
                need_fields(p, needs[r], ds, f, t, ranks)
            }
        }
        Term::Implicit(g) => {
            let pass = facts.passes[*g];
            if same_ctx(c, Some(*g)) && pass.is_some() {
                Ok(larger(needs[r], field_ranks(p, 0, ds, f, ranks)))
            } else {
                need_fields(p, needs[r], ds, f, t, ranks)
            }
        }
        _ => need_fields(p, needs[r], ds, f, t, ranks),
    }
}

/// The bound term `t` needs (`LemmaCore.Bnd`) in context `c`, from its children's and
/// the ranks. The list of a list operator and the operator's element binder are
/// bounded by the list's strict bound (`strict`) in every context: the binder's bound
/// is fixed where its operator is, and a binding of an implicit in the operator's body
/// is checked in the implicit's own context.
fn need_term<S>(
    p: &Program<S>,
    facts: &Facts,
    c: Option<ImplicitId>,
    t: TermId,
    needs: &[usize],
    strict: &[usize],
    ranks: &Ranks,
) -> Result<usize, Rejection> {
    let term = &p.terms[t];
    match term {
        Term::Lit(_) | Term::Veto(_) | Term::EmptyList | Term::Apply { .. } => Ok(0),
        Term::Param(d, i) | Term::Rows(d, i) => succ(ranks.params[*d][*i], t),
        Term::Result(d, i) => succ(ranks.results[*d][*i], t),
        Term::Implicit(g) => succ(ranks.implicits[*g], t),
        Term::Bound(b) => match binder_list(&facts.lists, *b) {
            Some(l) => succ(strict[l], t),
            None => panic!("BUG: a typed element binder has its list"),
        },
        Term::Project(_, _) => need_project(p, facts, c, t, needs, ranks),
        Term::Select { key, candidates } => Ok(need_candidates(needs[*key], candidates, needs)),
        Term::Op(_, ts) | Term::And(ts) | Term::Or(ts) | Term::ListLit(ts) => {
            Ok(need_ids(0, ts, needs))
        }
        Term::Choose { default, branches } => Ok(need_branches(needs[*default], branches, needs)),
        Term::IsVeto(c) | Term::First(c) | Term::Last(c) => Ok(needs[*c]),
        Term::Top { list, count } => Ok(larger(needs[*list], needs[*count])),
        Term::Append { left, right } => Ok(larger(needs[*left], needs[*right])),
        Term::Map { list, body, .. }
        | Term::Fold { list, body, .. }
        | Term::Filter { list, body, .. }
        | Term::Sort { list, body, .. }
        | Term::Find { list, body, .. } => Ok(larger(succ(strict[*list], t)?, needs[*body])),
        Term::MeasLit {
            family,
            unit,
            owner,
            ..
        } => Ok(larger(
            scale_need(p, *family, *unit, t, ranks)?,
            opt_need(owner, needs),
        )),
        Term::Conv {
            operand,
            family,
            unit,
            ..
        } => Ok(larger(
            needs[*operand],
            scale_need(p, *family, *unit, t, ranks)?,
        )),
        Term::Mop {
            operands, owner, ..
        } => Ok(larger(need_ids(0, operands, needs), opt_need(owner, needs))),
        Term::Mfold {
            list, body, zero, ..
        } => Ok(larger(
            larger(succ(strict[*list], t)?, needs[*body]),
            opt_need(zero, needs),
        )),
    }
}

/// The bound a read of unit `u`'s scale needs: above the scale's rank if it is a term.
fn scale_need<S>(
    p: &Program<S>,
    f: FamilyId,
    u: usize,
    t: TermId,
    ranks: &Ranks,
) -> Result<usize, Rejection> {
    if dynamic_unit(&p.families[f], u) {
        succ(ranks.scales[f][u], t)
    } else {
        Ok(0)
    }
}

fn opt_need(c: &Option<TermId>, needs: &[usize]) -> usize {
    match c {
        Some(c) => needs[*c],
        None => 0,
    }
}

/* ---------------------------------------------------------------- contexts */

fn mark(reach: Vec<bool>, t: TermId) -> Vec<bool> {
    let mut reach = reach;
    reach[t] = true;
    reach
}

fn mark_terms(reach: Vec<bool>, ts: &[TermId]) -> Vec<bool> {
    let mut reach = reach;
    for a in ts {
        reach = mark(reach, *a);
    }
    reach
}

fn mark_preds(reach: Vec<bool>, preds: &[Pred]) -> Vec<bool> {
    let mut reach = reach;
    for pred in preds {
        reach = match pred {
            Pred::Minimum(a) | Pred::Maximum(a) => mark(reach, *a),
            Pred::Options(ts) => mark_terms(reach, ts),
        };
    }
    reach
}

fn mark_params(reach: Vec<bool>, params: &[ParamDecl]) -> Vec<bool> {
    let mut reach = reach;
    for decl in params {
        if let Some(a) = decl.default {
            reach = mark(reach, a);
        }
        reach = mark_preds(reach, &decl.preds);
        if let Some(a) = decl.origin {
            reach = mark(reach, a);
        }
    }
    reach
}

fn mark_scales<S>(reach: Vec<bool>, units: &[Scale<S>]) -> Vec<bool> {
    let mut reach = reach;
    for scale in units {
        if let Scale::Term(a) = scale {
            reach = mark(reach, *a);
        }
    }
    reach
}

fn mark_results(reach: Vec<bool>, results: &[ResultDecl]) -> Vec<bool> {
    let mut reach = reach;
    for r in results {
        reach = mark(reach, r.body);
    }
    reach
}

/// Marks the bindings of implicits whose context is `c`.
fn mark_bindings(
    reach: Vec<bool>,
    bindings: &[(ImplicitId, TermId)],
    passes: &[Option<DefId>],
    c: Option<ImplicitId>,
) -> Vec<bool> {
    let mut reach = reach;
    for binding in bindings {
        if same_ctx(ctx_of(passes, binding.0), c) {
            reach = mark(reach, binding.1);
        }
    }
    reach
}

/// The roots of context `c`: in the strict context the members' terms (scale terms
/// and origins among them) and the root bindings of globals, and in every context the
/// bindings of the implicits whose context it is.
fn roots_of<S>(p: &Program<S>, passes: &[Option<DefId>], c: Option<ImplicitId>) -> Vec<bool> {
    let mut reach = vec![false; p.terms.len()];
    let defs: &[Def] = &p.defs;
    for def in defs {
        if same_ctx(c, None) {
            reach = mark_params(reach, &def.params);
            reach = mark_results(reach, &def.results);
        }
        reach = mark_bindings(reach, &def.providers, passes, c);
    }
    let implicits: &[crate::program::Implicit] = &p.implicits;
    for implicit in implicits {
        if same_ctx(c, None) {
            if let RootBinding::Global(a) = implicit.root {
                reach = mark(reach, a);
            }
        }
    }
    let families: &[Family<S>] = &p.families;
    for fam in families {
        if same_ctx(c, None) {
            reach = mark_scales(reach, &fam.units);
        }
    }
    let terms: &[Term<S>] = &p.terms;
    for term in terms {
        if let Term::Apply { provides, .. } = term {
            reach = mark_bindings(reach, provides, passes, c);
        }
    }
    reach
}

fn is_apply<S>(term: &Term<S>) -> bool {
    matches!(term, Term::Apply { .. })
}

fn arg_kids<S>(term: &Term<S>, t: TermId) -> Result<Kids, Rejection> {
    match term {
        Term::Apply { args, .. } => kids_pairs(Vec::new(), args, t),
        _ => panic!("BUG: the arguments of an application"),
    }
}

/// Marks the children a reached term evaluates in its own context: all but the
/// bindings of an application, which are roots of their own contexts.
fn mark_children<S>(reach: Vec<bool>, term: &Term<S>, t: TermId) -> Result<Vec<bool>, Rejection> {
    let kids = if is_apply(term) {
        arg_kids(term, t)?
    } else {
        children(term, t)?
    };
    let ks: &[(TermId, Option<usize>)] = &kids;
    let mut reach = reach;
    for kid in ks {
        reach = mark(reach, kid.0);
    }
    Ok(reach)
}

fn reach_step<S>(
    reach: Result<Vec<bool>, Rejection>,
    p: &Program<S>,
    t: TermId,
) -> Result<Vec<bool>, Rejection> {
    let reach = reach?;
    if reach[t] {
        mark_children(reach, &p.terms[t], t)
    } else {
        Ok(reach)
    }
}

/// The terms evaluated in context `c` (`LemmaCore.Bnd`'s `pt`), from its roots down.
fn reach_of<S>(
    p: &Program<S>,
    passes: &[Option<DefId>],
    c: Option<ImplicitId>,
) -> Result<Vec<bool>, Rejection> {
    let mut reach = Ok(roots_of(p, passes, c));
    let mut t = p.terms.len();
    while t > 0 {
        t -= 1;
        reach = reach_step(reach, p, t);
    }
    reach
}

/// The reach of every pass-through global's context; empty for other implicits.
fn pass_reaches<S>(p: &Program<S>, passes: &[Option<DefId>]) -> Result<Vec<Vec<bool>>, Rejection> {
    let mut out = Ok(Vec::new());
    let mut g = 0;
    while g < p.implicits.len() {
        out = pass_reach_step(out, p, passes, g);
        g += 1;
    }
    out
}

fn pass_reach_step<S>(
    out: Result<Vec<Vec<bool>>, Rejection>,
    p: &Program<S>,
    passes: &[Option<DefId>],
    g: ImplicitId,
) -> Result<Vec<Vec<bool>>, Rejection> {
    let mut out = out?;
    let pass = passes[g];
    match pass {
        Some(_) => out.push(reach_of(p, passes, Some(g))?),
        None => out.push(Vec::new()),
    }
    Ok(out)
}

/// Every binding of a pass-through global of definition `R` is an application of `R`
/// (`CORE.md` 5.5).
fn binding_shape<S>(
    p: &Program<S>,
    bindings: &[(ImplicitId, TermId)],
    passes: &[Option<DefId>],
    t: TermId,
) -> Result<(), Rejection> {
    let mut st = Ok(());
    for binding in bindings {
        st = binding_shape_step(st, p, binding.0, binding.1, passes, t);
    }
    st
}

fn binding_shape_step<S>(
    st: Result<(), Rejection>,
    p: &Program<S>,
    g: ImplicitId,
    a: TermId,
    passes: &[Option<DefId>],
    t: TermId,
) -> Result<(), Rejection> {
    st?;
    let pass = passes[g];
    match pass {
        Some(rd) => match &p.terms[a] {
            Term::Apply { def, .. } => {
                if *def == rd {
                    Ok(())
                } else {
                    reject(Site::Term(t), Reason::PassThroughShape)
                }
            }
            _ => reject(Site::Term(t), Reason::PassThroughShape),
        },
        None => Ok(()),
    }
}

fn shapes<S>(p: &Program<S>, passes: &[Option<DefId>]) -> Result<(), Rejection> {
    let mut st = Ok(());
    let mut d = 0;
    while d < p.defs.len() {
        st = match st {
            Ok(()) => binding_shape(p, &p.defs[d].providers, passes, 0),
            Err(e) => Err(e),
        };
        d += 1;
    }
    let mut t = 0;
    while t < p.terms.len() {
        st = match st {
            Ok(()) => term_shape(p, t, passes),
            Err(e) => Err(e),
        };
        t += 1;
    }
    st
}

fn term_shape<S>(p: &Program<S>, t: TermId, passes: &[Option<DefId>]) -> Result<(), Rejection> {
    match &p.terms[t] {
        Term::Apply { provides, .. } => binding_shape(p, provides, passes, t),
        _ => Ok(()),
    }
}

/* ---------------------------------------------------------------- heights */

fn aheight_kids(acc: usize, kids: &[(TermId, Option<usize>)], aheights: &[usize]) -> usize {
    let mut acc = acc;
    for kid in kids {
        acc = larger(acc, aheights[kid.0]);
    }
    acc
}

/// The height a term needs (`LemmaCore.Bnd`'s `α`): above the height of every
/// definition it applies.
fn aheight_term<S>(
    term: &Term<S>,
    t: TermId,
    aheights: &[usize],
    heights: &[usize],
) -> Result<usize, Rejection> {
    let kids = children(term, t)?;
    let below = aheight_kids(0, &kids, aheights);
    match term {
        Term::Apply { def, .. } => Ok(larger(below, succ(heights[*def], t)?)),
        _ => Ok(below),
    }
}

fn aheight_step<S>(
    st: Result<Vec<usize>, Rejection>,
    p: &Program<S>,
    t: TermId,
    heights: &[usize],
) -> Result<Vec<usize>, Rejection> {
    let mut aheights = st?;
    let a = aheight_term(&p.terms[t], t, &aheights, heights)?;
    aheights.push(a);
    Ok(aheights)
}

fn aheights_of<S>(p: &Program<S>, heights: &[usize]) -> Result<Vec<usize>, Rejection> {
    let mut st = Ok(Vec::new());
    let mut t = 0;
    while t < p.terms.len() {
        st = aheight_step(st, p, t, heights);
        t += 1;
    }
    st
}

/// Raising the heights of definitions to the heights their terms need. `failed` is
/// the first definition whose current height is below one.
struct Lift {
    next: Vec<usize>,
    failed: Option<DefId>,
}

fn lift_height(st: Lift, d: DefId, need: usize, heights: &[usize]) -> Lift {
    let mut st = st;
    st.next[d] = larger(st.next[d], need);
    st.failed = match st.failed {
        Some(first) => Some(first),
        None => {
            if need <= heights[d] {
                None
            } else {
                Some(d)
            }
        }
    };
    st
}

fn lift_terms(st: Lift, d: DefId, ts: &[TermId], aheights: &[usize], heights: &[usize]) -> Lift {
    let mut st = st;
    for a in ts {
        st = lift_height(st, d, aheights[*a], heights);
    }
    st
}

fn lift_preds(st: Lift, d: DefId, preds: &[Pred], aheights: &[usize], heights: &[usize]) -> Lift {
    let mut st = st;
    for pred in preds {
        st = match pred {
            Pred::Minimum(a) | Pred::Maximum(a) => lift_height(st, d, aheights[*a], heights),
            Pred::Options(ts) => lift_terms(st, d, ts, aheights, heights),
        };
    }
    st
}

fn lift_params(
    st: Lift,
    d: DefId,
    params: &[ParamDecl],
    aheights: &[usize],
    heights: &[usize],
) -> Lift {
    let mut st = st;
    for decl in params {
        if let Some(a) = decl.default {
            st = lift_height(st, d, aheights[a], heights);
        }
        st = lift_preds(st, d, &decl.preds, aheights, heights);
        if let Some(a) = decl.origin {
            st = lift_height(st, d, aheights[a], heights);
        }
    }
    st
}

/// Raises the owner `d` of a family to the heights its scale terms need.
fn lift_scales<S>(
    st: Lift,
    d: DefId,
    units: &[Scale<S>],
    aheights: &[usize],
    heights: &[usize],
) -> Lift {
    let mut st = st;
    for scale in units {
        if let Scale::Term(a) = scale {
            st = lift_height(st, d, aheights[*a], heights);
        }
    }
    st
}

fn lift_results(
    st: Lift,
    d: DefId,
    results: &[ResultDecl],
    aheights: &[usize],
    heights: &[usize],
) -> Lift {
    let mut st = st;
    for r in results {
        st = lift_height(st, d, aheights[r.body], heights);
    }
    st
}

fn lift_providers(
    st: Lift,
    d: DefId,
    providers: &[(ImplicitId, TermId)],
    aheights: &[usize],
    heights: &[usize],
) -> Lift {
    let mut st = st;
    for provider in providers {
        st = lift_height(st, d, aheights[provider.1], heights);
    }
    st
}

fn lift_all<S>(p: &Program<S>, aheights: &[usize], heights: &[usize]) -> Lift {
    let mut st = Lift {
        next: zeros(p.defs.len()),
        failed: None,
    };
    let mut d = 0;
    while d < p.defs.len() {
        st = lift_params(st, d, &p.defs[d].params, aheights, heights);
        st = lift_results(st, d, &p.defs[d].results, aheights, heights);
        st = lift_providers(st, d, &p.defs[d].providers, aheights, heights);
        d += 1;
    }
    let mut f = 0;
    while f < p.families.len() {
        st = lift_scales(
            st,
            p.families[f].owner,
            &p.families[f].units,
            aheights,
            heights,
        );
        f += 1;
    }
    st
}

/// How far the heights have come: heights to try, or the outcome.
enum Heighting {
    Trying(Vec<usize>),
    Done(Result<(Vec<usize>, Vec<usize>), Rejection>),
}

fn height_step<S>(st: Heighting, p: &Program<S>) -> Heighting {
    match st {
        Heighting::Done(outcome) => Heighting::Done(outcome),
        Heighting::Trying(heights) => match aheights_of(p, &heights) {
            Err(e) => Heighting::Done(Err(e)),
            Ok(aheights) => {
                let lifted = lift_all(p, &aheights, &heights);
                match lifted.failed {
                    None => Heighting::Done(Ok((aheights, heights))),
                    Some(_) => Heighting::Trying(lifted.next),
                }
            }
        },
    }
}

/// The heights of the definitions: every application goes to a lower height
/// (`LemmaCore.Ranked.heights`). A cycle of applications raises a height on every
/// pass and is rejected.
fn heights_of<S>(p: &Program<S>) -> Result<(Vec<usize>, Vec<usize>), Rejection> {
    let mut st = Heighting::Trying(zeros(p.defs.len()));
    let mut pass = 0;
    while pass < p.defs.len() {
        st = height_step(st, p);
        pass += 1;
    }
    match st {
        Heighting::Done(outcome) => outcome,
        Heighting::Trying(heights) => {
            let aheights = aheights_of(p, &heights)?;
            let lifted = lift_all(p, &aheights, &heights);
            match lifted.failed {
                None => Ok((aheights, heights)),
                Some(d) => reject(Site::Def(d), Reason::Cycle),
            }
        }
    }
}

/* ---------------------------------------------------------------- raising */

/// Raising the ranks to the bounds of the terms that bind each member. `failed` is
/// the first member whose current rank is below such a bound.
struct Raise {
    next: Ranks,
    failed: Option<Site>,
}

fn note(st: Raise, holds: bool, site: Site) -> Raise {
    let mut st = st;
    st.failed = match st.failed {
        Some(first) => Some(first),
        None => {
            if holds {
                None
            } else {
                Some(site)
            }
        }
    };
    st
}

fn raise_param(st: Raise, d: DefId, i: usize, need: usize, ranks: &Ranks) -> Raise {
    let mut st = st;
    st.next.params[d][i] = larger(st.next.params[d][i], need);
    note(st, need <= ranks.params[d][i], Site::Param(d, i))
}

fn raise_result(st: Raise, d: DefId, i: usize, need: usize, ranks: &Ranks) -> Raise {
    let mut st = st;
    st.next.results[d][i] = larger(st.next.results[d][i], need);
    note(st, need <= ranks.results[d][i], Site::Result(d, i))
}

fn raise_scale(st: Raise, f: FamilyId, u: usize, need: usize, ranks: &Ranks) -> Raise {
    let mut st = st;
    st.next.scales[f][u] = larger(st.next.scales[f][u], need);
    note(st, need <= ranks.scales[f][u], Site::Scale(f, u))
}

/// Raises parameter `i` of `d` above rank `r`; a rank that has no successor fails.
fn raise_above(st: Raise, d: DefId, i: usize, r: usize, ranks: &Ranks) -> Raise {
    if r < usize::MAX {
        raise_param(st, d, i, r + 1, ranks)
    } else {
        note(st, false, Site::Param(d, i))
    }
}

/// A measure parameter is above the scales of its family's units
/// (`LemmaCore.Ranked.measParams`): a request value, and a literal it binds, read them.
fn raise_measure<S>(st: Raise, p: &Program<S>, d: DefId, i: usize, ranks: &Ranks) -> Raise {
    match measure_of(&p.defs[d].params[i].ty) {
        Some((f, _)) => {
            let mut st = st;
            let mut u = 0;
            while u < p.families[f].units.len() {
                if dynamic_unit(&p.families[f], u) {
                    st = raise_above(st, d, i, ranks.scales[f][u], ranks);
                }
                u += 1;
            }
            st
        }
        None => st,
    }
}

fn raise_unit<S>(
    st: Raise,
    scale: &Scale<S>,
    f: FamilyId,
    u: usize,
    needs: &[usize],
    ranks: &Ranks,
) -> Raise {
    match scale {
        Scale::Term(a) => raise_scale(st, f, u, needs[*a], ranks),
        Scale::Lit(_) => st,
    }
}

/// Raises each scale term's rank to its bound.
fn raise_family<S>(
    st: Raise,
    p: &Program<S>,
    f: FamilyId,
    needs: &[usize],
    ranks: &Ranks,
) -> Raise {
    let mut st = st;
    let mut u = 0;
    while u < p.families[f].units.len() {
        st = raise_unit(st, &p.families[f].units[u], f, u, needs, ranks);
        u += 1;
    }
    st
}

fn raise_implicit(st: Raise, g: ImplicitId, need: usize, ranks: &Ranks) -> Raise {
    let mut st = st;
    st.next.implicits[g] = larger(st.next.implicits[g], need);
    note(st, need <= ranks.implicits[g], Site::Implicit(g))
}

fn raise_param_terms(
    st: Raise,
    d: DefId,
    i: usize,
    ts: &[TermId],
    needs: &[usize],
    ranks: &Ranks,
) -> Raise {
    let mut st = st;
    for a in ts {
        st = raise_param(st, d, i, needs[*a], ranks);
    }
    st
}

fn raise_preds(
    st: Raise,
    d: DefId,
    i: usize,
    preds: &[Pred],
    needs: &[usize],
    ranks: &Ranks,
) -> Raise {
    let mut st = st;
    for pred in preds {
        st = match pred {
            Pred::Minimum(a) | Pred::Maximum(a) => raise_param(st, d, i, needs[*a], ranks),
            Pred::Options(ts) => raise_param_terms(st, d, i, ts, needs, ranks),
        };
    }
    st
}

fn raise_params<S>(st: Raise, p: &Program<S>, d: DefId, needs: &[usize], ranks: &Ranks) -> Raise {
    let mut st = st;
    let mut i = 0;
    while i < p.defs[d].params.len() {
        let decl = &p.defs[d].params[i];
        if let Some(a) = decl.default {
            st = raise_param(st, d, i, needs[a], ranks);
        }
        st = raise_preds(st, d, i, &decl.preds, needs, ranks);
        if let Some(a) = decl.origin {
            st = raise_param(st, d, i, needs[a], ranks);
        }
        st = raise_measure(st, p, d, i, ranks);
        i += 1;
    }
    st
}

fn raise_results<S>(st: Raise, p: &Program<S>, d: DefId, needs: &[usize], ranks: &Ranks) -> Raise {
    let mut st = st;
    let mut i = 0;
    while i < p.defs[d].results.len() {
        st = raise_result(st, d, i, needs[p.defs[d].results[i].body], ranks);
        i += 1;
    }
    st
}

/// The bounds of context `c`: the strict bounds, or those of a pass-through global.
fn ctx_needs<'a>(
    needs: &'a [usize],
    pass_needs: &'a [Vec<usize>],
    c: Option<ImplicitId>,
) -> &'a [usize] {
    match c {
        Some(g) => &pass_needs[g],
        None => needs,
    }
}

/// Raises each implicit to the bound of its binding, in the binding's context.
fn raise_bindings(
    st: Raise,
    bindings: &[(ImplicitId, TermId)],
    passes: &[Option<DefId>],
    needs: &[usize],
    pass_needs: &[Vec<usize>],
    ranks: &Ranks,
) -> Raise {
    let mut st = st;
    for binding in bindings {
        let bounds = ctx_needs(needs, pass_needs, ctx_of(passes, binding.0));
        st = raise_implicit(st, binding.0, bounds[binding.1], ranks);
    }
    st
}

fn raise_args(
    st: Raise,
    d: DefId,
    args: &[(usize, TermId)],
    needs: &[usize],
    ranks: &Ranks,
) -> Raise {
    let mut st = st;
    for arg in args {
        st = raise_param(st, d, arg.0, needs[arg.1], ranks);
    }
    st
}

/// Raises the parameters application `t` binds, in the context of pass-through
/// global `g` if it reaches `t`.
fn raise_pass_arg<S>(
    st: Raise,
    p: &Program<S>,
    t: TermId,
    g: ImplicitId,
    bounds: &Bounds,
    reaches: &Reaches,
    ranks: &Ranks,
) -> Raise {
    let reached = if reaches.pass_reach[g].is_empty() {
        false
    } else {
        reaches.pass_reach[g][t]
    };
    if reached {
        match &p.terms[t] {
            Term::Apply { def, args, .. } => {
                raise_args(st, *def, args, &bounds.pass_needs[g], ranks)
            }
            _ => panic!("BUG: pass-through arguments of an application"),
        }
    } else {
        st
    }
}

/// Raises the parameters application `t` binds, in every pass-through context that
/// reaches it.
fn raise_pass_args<S>(
    st: Raise,
    p: &Program<S>,
    t: TermId,
    bounds: &Bounds,
    reaches: &Reaches,
    ranks: &Ranks,
) -> Raise {
    let mut st = st;
    let mut g = 0;
    while g < p.implicits.len() {
        st = raise_pass_arg(st, p, t, g, bounds, reaches, ranks);
        g += 1;
    }
    st
}

/// The contexts' bounds and reaches, which `raise_all` reads.
struct Bounds {
    needs: Vec<usize>,
    pass_needs: Vec<Vec<usize>>,
}

struct Reaches {
    reach: Vec<bool>,
    pass_reach: Vec<Vec<bool>>,
}

fn raise_all<S>(p: &Program<S>, facts: &Facts, bounds: &Bounds, ranks: &Ranks) -> Raise {
    let passes: &[Option<DefId>] = &facts.passes;
    let reaches = &facts.reaches;
    let needs: &[usize] = &bounds.needs;
    let pass_needs: &[Vec<usize>] = &bounds.pass_needs;
    let mut st = Raise {
        next: zero_ranks(p),
        failed: None,
    };
    let mut d = 0;
    while d < p.defs.len() {
        st = raise_params(st, p, d, needs, ranks);
        st = raise_results(st, p, d, needs, ranks);
        st = raise_bindings(st, &p.defs[d].providers, passes, needs, pass_needs, ranks);
        d += 1;
    }
    let mut f = 0;
    while f < p.families.len() {
        st = raise_family(st, p, f, needs, ranks);
        f += 1;
    }
    let mut g = 0;
    while g < p.implicits.len() {
        if let RootBinding::Global(a) = p.implicits[g].root {
            st = raise_implicit(st, g, needs[a], ranks);
        }
        g += 1;
    }
    let mut t = 0;
    while t < p.terms.len() {
        if let Term::Apply {
            def,
            args,
            provides,
            ..
        } = &p.terms[t]
        {
            if reaches.reach[t] {
                st = raise_args(st, *def, args, needs, ranks);
            }
            st = raise_pass_args(st, p, t, bounds, reaches, ranks);
            st = raise_bindings(st, provides, passes, needs, pass_needs, ranks);
        }
        t += 1;
    }
    st
}

/// The bound term `t` needs in context `c`. In the strict context the strict bounds
/// are the ones being computed.
fn need_step<S>(
    needs: Result<Vec<usize>, Rejection>,
    p: &Program<S>,
    facts: &Facts,
    c: Option<ImplicitId>,
    t: TermId,
    strict: &[usize],
    ranks: &Ranks,
) -> Result<Vec<usize>, Rejection> {
    let mut needs = needs?;
    let n = match c {
        None => need_term(p, facts, c, t, &needs, &needs, ranks)?,
        Some(_) => need_term(p, facts, c, t, &needs, strict, ranks)?,
    };
    needs.push(n);
    Ok(needs)
}

/// The bound every term needs in context `c`, with the strict bounds `strict` of a
/// pass-through context (unread in the strict context).
fn needs_of<S>(
    p: &Program<S>,
    facts: &Facts,
    c: Option<ImplicitId>,
    strict: &[usize],
    ranks: &Ranks,
) -> Result<Vec<usize>, Rejection> {
    let mut needs = Ok(Vec::new());
    let mut t = 0;
    while t < p.terms.len() {
        needs = need_step(needs, p, facts, c, t, strict, ranks);
        t += 1;
    }
    needs
}

fn pass_needs_step<S>(
    out: Result<Vec<Vec<usize>>, Rejection>,
    p: &Program<S>,
    facts: &Facts,
    g: ImplicitId,
    strict: &[usize],
    ranks: &Ranks,
) -> Result<Vec<Vec<usize>>, Rejection> {
    let mut out = out?;
    let pass = facts.passes[g];
    match pass {
        Some(_) => out.push(needs_of(p, facts, Some(g), strict, ranks)?),
        None => out.push(Vec::new()),
    }
    Ok(out)
}

/// The bounds of every context: strict, and per pass-through global.
fn bounds_of<S>(p: &Program<S>, facts: &Facts, ranks: &Ranks) -> Result<Bounds, Rejection> {
    let unread: Vec<usize> = Vec::new();
    let needs = needs_of(p, facts, None, &unread, ranks)?;
    let mut pass_needs = Ok(Vec::new());
    let mut g = 0;
    while g < p.implicits.len() {
        pass_needs = pass_needs_step(pass_needs, p, facts, g, &needs, ranks);
        g += 1;
    }
    Ok(Bounds {
        needs,
        pass_needs: pass_needs?,
    })
}

/// How far ranking has come: ranks to try, or the outcome.
enum Ranking {
    Trying(Ranks),
    Done(Result<(Bounds, Ranks), Rejection>),
}

fn rank_step<S>(st: Ranking, p: &Program<S>, facts: &Facts) -> Ranking {
    match st {
        Ranking::Done(outcome) => Ranking::Done(outcome),
        Ranking::Trying(ranks) => match bounds_of(p, facts, &ranks) {
            Err(e) => Ranking::Done(Err(e)),
            Ok(bounds) => {
                let raised = raise_all(p, facts, &bounds, &ranks);
                match raised.failed {
                    None => Ranking::Done(Ok((bounds, ranks))),
                    Some(_) => Ranking::Trying(raised.next),
                }
            }
        },
    }
}

/// `a + b`, or `usize::MAX` if it has no machine size.
fn add_or_max(a: usize, b: usize) -> usize {
    if a <= usize::MAX - b {
        a + b
    } else {
        usize::MAX
    }
}

/// The number of members (parameters, results, implicits, unit scales). A pass sets
/// every rank to the largest bound over the members it reads, each read at its rank or
/// one above. Without a cycle that raises a rank, a member's least rank is reached
/// along a chain of distinct members, which has at most this many, and pass `k` has
/// the ranks of every chain of `k` members. A member reads another through a term, and
/// a measure parameter reads its family's scales through none, so the number of terms
/// does not bound a chain.
fn member_count<S>(p: &Program<S>) -> usize {
    let mut n = p.implicits.len();
    let defs: &[Def] = &p.defs;
    for def in defs {
        n = add_or_max(n, add_or_max(def.params.len(), def.results.len()));
    }
    let families: &[Family<S>] = &p.families;
    for fam in families {
        n = add_or_max(n, fam.units.len());
    }
    n
}

/// The bounds and the ranks: a pass computes the bounds from the ranks and raises
/// the ranks to them, until no rank is below a bound. Without a cycle the ranks are
/// fixed after as many passes as there are members.
fn rank<S>(p: &Program<S>, facts: &Facts) -> Result<(Bounds, Ranks), Rejection> {
    let mut st = Ranking::Trying(zero_ranks(p));
    let passes = member_count(p);
    let mut pass = 0;
    while pass < passes {
        st = rank_step(st, p, facts);
        pass += 1;
    }
    match st {
        Ranking::Done(outcome) => outcome,
        Ranking::Trying(ranks) => {
            let bounds = bounds_of(p, facts, &ranks)?;
            let raised = raise_all(p, facts, &bounds, &ranks);
            match raised.failed {
                None => Ok((bounds, ranks)),
                Some(site) => reject(site, Reason::Cycle),
            }
        }
    }
}

/* ---------------------------------------------------------------- origins */

/// What a path's base term reads: a parameter or a result, the bases of the paths a
/// declared origin may name (`LemmaCore.Path`), an implicit parameter, an element binder,
/// or another term. A node of each of the first four is the same term wherever it is.
#[derive(Clone, Copy)]
pub enum Root {
    ParamOf(DefId, usize),
    ResultOf(DefId, usize),
    ImplicitOf(ImplicitId),
    BoundOf(usize),
    Other,
}

/// A term as a chain of projections: its base, a term that is not a projection, the
/// member the base reads, and the fields projected from it, outermost last. Two paths
/// are the same term when their bases and fields are.
#[derive(Clone)]
pub struct Path {
    pub base: TermId,
    pub root: Root,
    pub fields: Vec<NameId>,
}

/// `π` of `one(π)` (`LemmaCore.Pi`): the instance evaluating the term, or the instance
/// a path evaluates to.
#[derive(Clone)]
pub enum Sizer {
    Frame,
    Path(Path),
}

/// The origin of a term (`CORE.md` 6.3, `LemmaCore.Og`). The origin of a measure term
/// is `·`, `one(π)` or `several`; a list term has the origin of its elements. A term of
/// an instance type has the definitions of its type ([`Origin::Inst`]), which a
/// projection reads to lift its field's origin.
#[derive(Clone)]
pub enum Origin {
    /// Every origin: a term with no measure value of its own (a literal, a veto, an
    /// operator on scalars).
    Any,
    /// `·`: a static family.
    Static,
    /// `one(π)`.
    One(Sizer),
    /// `several`: no single instance is known, of a value, an instance or a list.
    Several,
    /// `several`, where every value has no owner and is in a literal unit, or vetoes
    /// (`CORE.md` 6.3, 7.10): the result of a loose operation (a measure operation or a
    /// fold with a `loose` result), a join or a conversion of such, or a term of every
    /// origin read outside it.
    Loose,
    /// An instance, or a list of them, of the definitions of the term's type.
    Inst,
}

fn root_of<S>(term: &Term<S>) -> Root {
    match term {
        Term::Param(d, i) => Root::ParamOf(*d, *i),
        Term::Result(d, i) => Root::ResultOf(*d, *i),
        Term::Implicit(g) => Root::ImplicitOf(*g),
        Term::Bound(b) => Root::BoundOf(*b),
        _ => Root::Other,
    }
}

/// `xs` followed by `more`.
fn extend_step(
    out: Result<Vec<usize>, Rejection>,
    x: usize,
    t: TermId,
) -> Result<Vec<usize>, Rejection> {
    push_checked(out?, x, t)
}

fn extend_ids(xs: Vec<usize>, more: &[usize], t: TermId) -> Result<Vec<usize>, Rejection> {
    let mut out = Ok(xs);
    for x in more {
        out = extend_step(out, *x, t);
    }
    out
}

/// The path of term `t`: the path of its record with one more field for a projection,
/// else the term itself.
fn path_of<S>(term: &Term<S>, t: TermId, paths: &[Path]) -> Result<Path, Rejection> {
    let root = root_of(term);
    match term {
        Term::Project(r, f) => {
            let record = &paths[*r];
            let fields = push_checked(record.fields.clone(), *f, t)?;
            Ok(Path {
                base: record.base,
                root: record.root,
                fields,
            })
        }
        _ => Ok(Path {
            base: t,
            root,
            fields: Vec::new(),
        }),
    }
}

fn path_step<S>(
    st: Result<Vec<Path>, Rejection>,
    p: &Program<S>,
    t: TermId,
) -> Result<Vec<Path>, Rejection> {
    let paths = st?;
    let path = path_of(&p.terms[t], t, &paths)?;
    push_checked(paths, path, t)
}

/// The path of every term, in id order.
fn paths_of<S>(p: &Program<S>) -> Result<Vec<Path>, Rejection> {
    let mut st = Ok(Vec::new());
    let mut t = 0;
    while t < p.terms.len() {
        st = path_step(st, p, t);
        t += 1;
    }
    st
}

/// Whether two paths are the same term (`LemmaCore.Term` equality): a parameter, a
/// result, an implicit parameter or an element binder is the same term wherever its node
/// is, so two paths from one are compared by what they read; any other base is compared
/// by its id, which is sound because one id is one term, and only weaker for two equal
/// compound terms that are not shared.
fn same_path(a: &Path, b: &Path) -> bool {
    same_root(a, b) && same_ids(&a.fields, &b.fields)
}

fn same_root(a: &Path, b: &Path) -> bool {
    match a.root {
        Root::ParamOf(d, i) => match b.root {
            Root::ParamOf(e, j) => d == e && i == j,
            Root::ResultOf(_, _) | Root::ImplicitOf(_) | Root::BoundOf(_) | Root::Other => false,
        },
        Root::ResultOf(d, i) => match b.root {
            Root::ResultOf(e, j) => d == e && i == j,
            Root::ParamOf(_, _) | Root::ImplicitOf(_) | Root::BoundOf(_) | Root::Other => false,
        },
        Root::ImplicitOf(g) => match b.root {
            Root::ImplicitOf(h) => g == h,
            Root::ParamOf(_, _) | Root::ResultOf(_, _) | Root::BoundOf(_) | Root::Other => false,
        },
        Root::BoundOf(x) => match b.root {
            Root::BoundOf(y) => x == y,
            Root::ParamOf(_, _) | Root::ResultOf(_, _) | Root::ImplicitOf(_) | Root::Other => false,
        },
        Root::Other => match b.root {
            Root::Other => a.base == b.base,
            Root::ParamOf(_, _) | Root::ResultOf(_, _) | Root::ImplicitOf(_) | Root::BoundOf(_) => {
                false
            }
        },
    }
}

fn same_sizer(a: &Sizer, b: &Sizer) -> bool {
    match a {
        Sizer::Frame => matches!(b, Sizer::Frame),
        Sizer::Path(x) => match b {
            Sizer::Path(y) => same_path(x, y),
            Sizer::Frame => false,
        },
    }
}

/// Whether two origins are the same: origins are equal when they are the same term.
fn same_origin(a: &Origin, b: &Origin) -> bool {
    match a {
        Origin::Any => matches!(b, Origin::Any),
        Origin::Static => matches!(b, Origin::Static),
        Origin::Several => matches!(b, Origin::Several),
        Origin::Loose => matches!(b, Origin::Loose),
        Origin::Inst => matches!(b, Origin::Inst),
        Origin::One(x) => match b {
            Origin::One(y) => same_sizer(x, y),
            Origin::Any | Origin::Static | Origin::Several | Origin::Loose | Origin::Inst => false,
        },
    }
}

fn is_any_origin(o: &Origin) -> bool {
    matches!(o, Origin::Any)
}

/// `several`, with or without the knowledge that its values are loose.
fn is_several(o: &Origin) -> bool {
    matches!(o, Origin::Several | Origin::Loose)
}

/// `several`, where a value may keep an owner and a dynamic unit.
fn is_owned_several(o: &Origin) -> bool {
    matches!(o, Origin::Several)
}

fn is_inst_origin(o: &Origin) -> bool {
    matches!(o, Origin::Inst)
}

/// The join of two origins: equal origins keep it, a term of every origin adds nothing,
/// two different origins without an owner (`·` and loose `several`) give loose `several`,
/// and any other two different ones give `several`.
fn join_origin(a: Origin, b: &Origin) -> Origin {
    if is_any_origin(&a) {
        return b.clone();
    }
    if is_any_origin(b) || same_origin(&a, b) {
        return a;
    }
    if is_unowned(&a) && is_unowned(b) {
        return Origin::Loose;
    }
    Origin::Several
}

/// Whether a term of origin `a` may stand where origin `b` is required: it has every
/// origin, `b` makes no claim (`several` whose values may keep an owner), `a` and `b`
/// have no owner (`·` or loose `several` where loose `several` is required), or they are
/// the same.
fn fits_origin(a: &Origin, b: &Origin) -> bool {
    is_any_origin(a) || is_owned_several(b) || (is_loose(b) && is_unowned(a)) || same_origin(a, b)
}

fn is_loose(o: &Origin) -> bool {
    matches!(o, Origin::Loose)
}

/// `·` or loose `several`: a value without an owner.
fn is_unowned(o: &Origin) -> bool {
    matches!(o, Origin::Static | Origin::Loose)
}

fn is_member_root(r: Root) -> bool {
    match r {
        Root::ParamOf(_, _) | Root::ResultOf(_, _) => true,
        Root::ImplicitOf(_) | Root::BoundOf(_) | Root::Other => false,
    }
}

/// The origin as it is read outside the term (`LemmaCore.OTy.Local`): an origin
/// whose instance is a path from a parameter or a result keeps it, any other path gives
/// `several`, and a term of every origin is `several` with loose values (it vetoes or
/// has no measure value).
fn outside(o: &Origin) -> Origin {
    match o {
        Origin::Several => Origin::Several,
        Origin::Any | Origin::Loose => Origin::Loose,
        Origin::Static => Origin::Static,
        Origin::Inst => Origin::Inst,
        Origin::One(s) => match s {
            Sizer::Frame => Origin::One(Sizer::Frame),
            Sizer::Path(pa) => {
                if is_member_root(pa.root) {
                    Origin::One(Sizer::Path(pa.clone()))
                } else {
                    Origin::Several
                }
            }
        },
    }
}

/// The origin of a measure value: `·` or `one(π)`, else `several`, loose for a term
/// of every origin (a veto) or of loose values.
fn leaf(o: &Origin) -> Origin {
    match o {
        Origin::Static => Origin::Static,
        Origin::One(s) => Origin::One(s.clone()),
        Origin::Any | Origin::Loose => Origin::Loose,
        Origin::Several | Origin::Inst => Origin::Several,
    }
}

/// The declared origin of a parameter (`CORE.md` 6.3, `LemmaCore.reqOrig`): an instance's
/// definitions for an instance type, or a list of instances; for a measure, or a list of
/// them, its origin term, else `·` in a static family and `self` in a family its definition
/// owns; no claim otherwise (a parameter without measures).
fn decl_origin<S>(p: &Program<S>, decl: &ParamDecl, paths: &[Path]) -> Origin {
    match &decl.ty.base {
        Base::Inst(_) => Origin::Inst,
        Base::Measure(f, _) => match decl.origin {
            Some(o) => Origin::One(Sizer::Path(paths[o].clone())),
            None => {
                if is_static(&p.families[*f]) {
                    Origin::Static
                } else {
                    Origin::One(Sizer::Frame)
                }
            }
        },
        Base::Bool | Base::Scalar(_) => Origin::Several,
    }
}

fn param_origin<S>(p: &Program<S>, d: DefId, i: usize, paths: &[Path]) -> Origin {
    decl_origin(p, &p.defs[d].params[i], paths)
}

/// The origin of a result: its body's, as read outside it. The origin passes read it
/// from the origins so far: this pass's for a body before the read, the previous pass's
/// for one after it (a result read before its body, or a projection of a row of the
/// definition it is in), until no pass changes an origin.
fn result_origin<S>(p: &Program<S>, d: DefId, i: usize, origs: &[Origin]) -> Origin {
    outside(&origs[p.defs[d].results[i].body])
}

fn is_veto_term<S>(term: &Term<S>) -> bool {
    matches!(term, Term::Veto(_))
}

/// A read of a result: a result whose body is a veto has every origin
/// (`LemmaCore.Og.resultFlat`: a veto satisfies every claim), any other its body's.
fn read_origin<S>(p: &Program<S>, d: DefId, i: usize, origs: &[Origin]) -> Origin {
    if is_veto_term(&p.terms[p.defs[d].results[i].body]) {
        return Origin::Any;
    }
    result_origin(p, d, i, origs)
}

/// The origin of field `f` of definition `d`, in `d`.
fn field_origin<S>(
    p: &Program<S>,
    d: DefId,
    f: NameId,
    paths: &[Path],
    origs: &[Origin],
) -> Origin {
    match field_of(&p.defs[d], f) {
        Some(Field::Param(i)) => param_origin(p, d, i, paths),
        Some(Field::Result(i)) => result_origin(p, d, i, origs),
        None => panic!("BUG: typing found the field in every definition of the record"),
    }
}

fn is_param_field(field: Option<Field>, i: usize) -> bool {
    match field {
        Some(Field::Param(j)) => j == i,
        Some(Field::Result(_)) | None => false,
    }
}

fn is_result_field(field: Option<Field>, i: usize) -> bool {
    match field {
        Some(Field::Result(j)) => j == i,
        Some(Field::Param(_)) | None => false,
    }
}

/// `record`, then `name`, then `fields`.
fn under(record: &Path, name: NameId, fields: &[NameId]) -> Result<Path, Rejection> {
    let t = record.base;
    let mut out = push_checked(record.fields.clone(), name, t)?;
    out = extend_ids(out, fields, t)?;
    Ok(Path {
        base: record.base,
        root: record.root,
        fields: out,
    })
}

/// The name of the field `root` reads in definition `d`, if it is a field of `d` that
/// its name finds (`LemmaCore.LiftP.field`).
fn field_name<S>(p: &Program<S>, root: Root, d: DefId) -> Option<NameId> {
    match root {
        Root::ParamOf(e, i) => {
            if e != d {
                return None;
            }
            let name = p.defs[d].params[i].name;
            if is_param_field(field_of(&p.defs[d], name), i) {
                Some(name)
            } else {
                None
            }
        }
        Root::ResultOf(e, i) => {
            if e != d {
                return None;
            }
            let name = p.defs[d].results[i].name;
            if is_result_field(field_of(&p.defs[d], name), i) {
                Some(name)
            } else {
                None
            }
        }
        Root::ImplicitOf(_) | Root::BoundOf(_) | Root::Other => None,
    }
}

/// A field's origin in definition `d`, read in the caller of a projection whose record
/// has path `record` (`LemmaCore.Lift`): `self` becomes the record, a path from a field
/// of `d` becomes the same path under the record, and any other path gives `several`.
fn lift_origin<S>(
    p: &Program<S>,
    fo: Origin,
    record: &Path,
    d: DefId,
) -> Result<Origin, Rejection> {
    match fo {
        Origin::Any => panic!("BUG: a field has a declared or a computed origin"),
        Origin::Static => Ok(Origin::Static),
        Origin::Several => Ok(Origin::Several),
        Origin::Loose => Ok(Origin::Loose),
        Origin::Inst => Ok(Origin::Inst),
        Origin::One(s) => match s {
            Sizer::Frame => Ok(Origin::One(Sizer::Path(record.clone()))),
            Sizer::Path(pa) => match field_name(p, pa.root, d) {
                Some(name) => Ok(Origin::One(Sizer::Path(under(record, name, &pa.fields)?))),
                None => Ok(Origin::Several),
            },
        },
    }
}

/// Whether field `f` of definition `d` is a result whose body is a veto: its value has
/// every origin (`LemmaCore.FlatField`).
fn is_flat_field<S>(p: &Program<S>, d: DefId, f: NameId) -> bool {
    match field_of(&p.defs[d], f) {
        Some(Field::Result(i)) => is_veto_term(&p.terms[p.defs[d].results[i].body]),
        Some(Field::Param(_)) | None => false,
    }
}

/// The join so far with the lifted origin of field `f` of definition `d`; a field whose
/// value has every origin adds nothing.
fn project_origin_step<S>(
    acc: Result<Origin, Rejection>,
    p: &Program<S>,
    d: DefId,
    f: NameId,
    record: &Path,
    paths: &[Path],
    origs: &[Origin],
) -> Result<Origin, Rejection> {
    let acc = acc?;
    if is_flat_field(p, d, f) {
        return Ok(acc);
    }
    let lifted = lift_origin(p, field_origin(p, d, f, paths, origs), record, d)?;
    Ok(join_origin(acc, &lifted))
}

/// A projection (`LemmaCore.Og.projectT`): the join, over the definitions of the
/// record's type, of the lifted field origins, where a result whose body is a veto has
/// every origin. A record of every origin (a veto) is an instance of no definition, so
/// its projection has every origin; one with no instance origin gives `several`
/// (`LemmaCore.Og.project`).
fn project_origin<S>(
    p: &Program<S>,
    r: TermId,
    f: NameId,
    syns: &[Syn],
    paths: &[Path],
    origs: &[Origin],
) -> Result<Origin, Rejection> {
    if is_any_origin(&origs[r]) {
        return Ok(Origin::Any);
    }
    if !is_inst_origin(&origs[r]) {
        return Ok(Origin::Several);
    }
    let ds = match inst_defs(&syns[r]) {
        Some(ds) => ds,
        None => panic!("BUG: typing found the record's definitions"),
    };
    let defs: &[DefId] = &ds;
    let mut acc = Ok(Origin::Any);
    for d in defs {
        acc = project_origin_step(acc, p, *d, f, &paths[r], paths, origs);
    }
    acc
}

/// The first argument of parameter `k`.
fn arg_of_step(found: Option<TermId>, arg: (usize, TermId), k: usize) -> Option<TermId> {
    match found {
        Some(a) => Some(a),
        None => {
            if arg.0 == k {
                Some(arg.1)
            } else {
                None
            }
        }
    }
}

fn arg_of(args: &[(usize, TermId)], k: usize) -> Option<TermId> {
    let mut found = None;
    for arg in args {
        found = arg_of_step(found, *arg, k);
    }
    found
}

fn is_rows_kind(kind: &ParamKind) -> bool {
    matches!(kind, ParamKind::Rows(_))
}

/// A path from parameter `k` of the callee `e`, read in the caller as the same path
/// from the argument bound to `k` (`LemmaCore.BindP`): only for a parameter without
/// predicates (a failed predicate vetoes the parameter, not its argument) that is not a
/// rows parameter (which reads the request).
fn bound_path<S>(
    p: &Program<S>,
    e: DefId,
    args: &[(usize, TermId)],
    pa: &Path,
    paths: &[Path],
) -> Result<Option<Path>, Rejection> {
    match pa.root {
        Root::ParamOf(e2, k) => {
            if e2 != e {
                return Ok(None);
            }
            let decl = &p.defs[e].params[k];
            if !decl.preds.is_empty() || is_rows_kind(&decl.kind) {
                return Ok(None);
            }
            match arg_of(args, k) {
                Some(a) => {
                    let record = &paths[a];
                    let fields = extend_ids(record.fields.clone(), &pa.fields, a)?;
                    Ok(Some(Path {
                        base: record.base,
                        root: record.root,
                        fields,
                    }))
                }
                None => Ok(None),
            }
        }
        Root::ResultOf(_, _) | Root::ImplicitOf(_) | Root::BoundOf(_) | Root::Other => Ok(None),
    }
}

/// Whether an argument of origin `oa` binds a parameter of origin `po` of the callee `e`
/// (`LemmaCore.BindL`): any argument a parameter without a claim; one of every origin or
/// of the same one a static or an instance parameter; for a parameter sized by
/// a path from a parameter of `e`, an argument of the same path from that parameter's
/// argument. Nothing but a literal sized by the instance it binds binds a parameter of
/// origin `self`.
fn binds<S>(
    p: &Program<S>,
    e: DefId,
    args: &[(usize, TermId)],
    oa: &Origin,
    po: &Origin,
    paths: &[Path],
) -> Result<bool, Rejection> {
    match po {
        Origin::Several => Ok(true),
        Origin::Any | Origin::Loose => panic!("BUG: a parameter has a declared origin"),
        Origin::Static => Ok(is_any_origin(oa) || matches!(oa, Origin::Static)),
        Origin::Inst => Ok(is_any_origin(oa) || is_inst_origin(oa)),
        Origin::One(s) => match s {
            Sizer::Frame => Ok(false),
            Sizer::Path(pa) => match bound_path(p, e, args, pa, paths)? {
                Some(expected) => {
                    Ok(is_any_origin(oa) || same_origin(oa, &Origin::One(Sizer::Path(expected))))
                }
                None => Ok(false),
            },
        },
    }
}

fn bind_step<S>(
    st: Result<(), Rejection>,
    p: &Program<S>,
    e: DefId,
    args: &[(usize, TermId)],
    arg: (usize, TermId),
    paths: &[Path],
    origs: &[Origin],
) -> Result<(), Rejection> {
    st?;
    if is_veto_term(&p.terms[arg.1]) {
        return Ok(());
    }
    let po = param_origin(p, e, arg.0, paths);
    if binds(p, e, args, &origs[arg.1], &po, paths)? {
        Ok(())
    } else {
        reject(Site::Term(arg.1), Reason::OriginMismatch)
    }
}

/// Every argument has the origin of the parameter it binds (`CORE.md` 6.3), or is a veto,
/// which binds every parameter (`LemmaCore.Og.apply`: a veto satisfies every claim).
fn bind_args<S>(
    p: &Program<S>,
    e: DefId,
    args: &[(usize, TermId)],
    paths: &[Path],
    origs: &[Origin],
) -> Result<(), Rejection> {
    let mut st = Ok(());
    for arg in args {
        st = bind_step(st, p, e, args, *arg, paths, origs);
    }
    st
}

/// Whether a literal sized by the instance it binds may bind a parameter of origin `o`:
/// only one of origin `self`, which the bound instance sizes.
fn callee_fits(o: &Origin) -> bool {
    match o {
        Origin::One(s) => matches!(s, Sizer::Frame),
        Origin::Any | Origin::Static | Origin::Several | Origin::Loose | Origin::Inst => false,
    }
}

fn callee_origin_step<S>(
    st: Result<(), Rejection>,
    p: &Program<S>,
    e: DefId,
    c: &CalleeLit<S>,
    t: TermId,
    paths: &[Path],
) -> Result<(), Rejection> {
    st?;
    if callee_fits(&param_origin(p, e, c.param, paths)) {
        Ok(())
    } else {
        reject(Site::Term(t), Reason::OriginMismatch)
    }
}

/// A literal sized by the instance it binds is for a parameter of origin `self`
/// (`LemmaCore.Og.apply`): not for one sized by a path or of a static family.
fn bind_callees<S>(
    p: &Program<S>,
    e: DefId,
    callees: &[CalleeLit<S>],
    t: TermId,
    paths: &[Path],
) -> Result<(), Rejection> {
    let mut st = Ok(());
    for c in callees {
        st = callee_origin_step(st, p, e, c, t, paths);
    }
    st
}

/// The origin of implicit `g` (`LemmaCore.Og.implicit`, `LemmaCore.implOT`), which its
/// bindings must have: the definitions of an instance type, or a list of instances; no
/// owner for a measure, or a list of them (`·` in a static family, loose `several`
/// otherwise: its value is not sized by an instance of the scope); no claim otherwise.
fn implicit_origin<S>(p: &Program<S>, g: ImplicitId) -> Origin {
    match &p.implicits[g].ty.base {
        Base::Inst(_) => Origin::Inst,
        Base::Measure(f, _) => {
            if is_static(&p.families[*f]) {
                Origin::Static
            } else {
                Origin::Loose
            }
        }
        Base::Bool | Base::Scalar(_) => Origin::Several,
    }
}

/// Whether a binding of origin `o` fits implicit `g`.
fn provide_fits<S>(p: &Program<S>, g: ImplicitId, o: &Origin) -> bool {
    fits_origin(o, &implicit_origin(p, g))
}

fn provide_origin_step<S>(
    st: Result<(), Rejection>,
    p: &Program<S>,
    provide: (ImplicitId, TermId),
    origs: &[Origin],
) -> Result<(), Rejection> {
    st?;
    if provide_fits(p, provide.0, &origs[provide.1]) {
        Ok(())
    } else {
        reject(Site::Term(provide.1), Reason::OriginMismatch)
    }
}

/// Every binding an application provides has its implicit's origin.
fn bind_provides<S>(
    p: &Program<S>,
    provides: &[(ImplicitId, TermId)],
    origs: &[Origin],
) -> Result<(), Rejection> {
    let mut st = Ok(());
    for provide in provides {
        st = provide_origin_step(st, p, *provide, origs);
    }
    st
}

fn join_step_origin(acc: Origin, c: TermId, origs: &[Origin]) -> Origin {
    join_origin(acc, &origs[c])
}

fn join_ids(ts: &[TermId], origs: &[Origin]) -> Origin {
    let mut acc = Origin::Any;
    for c in ts {
        acc = join_step_origin(acc, *c, origs);
    }
    acc
}

fn join_candidates<S>(candidates: &[(Option<S>, TermId)], origs: &[Origin]) -> Origin {
    let mut acc = Origin::Any;
    for candidate in candidates {
        acc = join_step_origin(acc, candidate.1, origs);
    }
    acc
}

fn join_branches(acc: Origin, branches: &[(TermId, TermId)], origs: &[Origin]) -> Origin {
    let mut acc = acc;
    for branch in branches {
        acc = join_step_origin(acc, branch.1, origs);
    }
    acc
}

/// The origin of a list literal: its elements' join, `several` with loose values when
/// no element has a measure value of its own.
fn some_origin(o: Origin) -> Origin {
    if is_any_origin(&o) {
        Origin::Loose
    } else {
        o
    }
}

fn is_rounding(o: Op) -> bool {
    matches!(o, Op::Round | Op::Floor | Op::Ceil)
}

/// The family of a term that has exactly a measure type.
fn syn_family(s: &Syn) -> Option<FamilyId> {
    if s.lists != 0 {
        return None;
    }
    match &s.flex {
        Flex::Exact(Base::Measure(f, _)) => Some(*f),
        Flex::Exact(Base::Bool)
        | Flex::Exact(Base::Scalar(_))
        | Flex::Exact(Base::Inst(_))
        | Flex::AtLeast(_)
        | Flex::Any => None,
    }
}

fn literal_step_term<S>(p: &Program<S>, term: &Term<S>) -> bool {
    match term {
        Term::MeasLit { family, unit, .. } => !dynamic_unit(&p.families[*family], *unit),
        _ => false,
    }
}

/// Whether operand `c` of a rounding is a literal in a unit with a literal scale.
fn literal_step<S>(p: &Program<S>, c: TermId) -> bool {
    literal_step_term(p, &p.terms[c])
}

/// An operand of a measure operation that keeps operand `k` of origin `ko`: in a dynamic
/// family it has the same origin (`CORE.md` 6.3: operands of different origins give
/// `several`, which has no owner and a literal unit, a `loose` result), except a rounding
/// step in a unit with a literal scale, which sizes nothing.
fn keep_step<S>(
    st: Result<(), Rejection>,
    p: &Program<S>,
    o: Op,
    ko: &Origin,
    c: TermId,
    syns: &[Syn],
    origs: &[Origin],
) -> Result<(), Rejection> {
    st?;
    let f = match syn_family(&syns[c]) {
        Some(f) => f,
        None => return Ok(()),
    };
    if is_static(family_of(p, f, c)?) {
        return Ok(());
    }
    if is_rounding(o) && literal_step(p, c) {
        return Ok(());
    }
    let oc = &origs[c];
    if is_any_origin(oc) || is_any_origin(ko) || same_origin(oc, ko) {
        Ok(())
    } else {
        reject(Site::Term(c), Reason::OriginMismatch)
    }
}

/// A measure operation that keeps operand `k` (`LemmaCore.Og.keep`): its origin. The
/// other operands are checked against operand `k`'s origin, which is every origin for
/// a veto.
fn keep_origin<S>(
    p: &Program<S>,
    o: Op,
    ts: &[TermId],
    k: usize,
    syns: &[Syn],
    origs: &[Origin],
    t: TermId,
) -> Result<Origin, Rejection> {
    let ko = &origs[ts[k]];
    let mut st = Ok(());
    for c in ts {
        st = keep_step(st, p, o, ko, *c, syns, origs);
    }
    st?;
    if is_any_origin(ko) {
        return Ok(Origin::Static);
    }
    let kept = leaf(ko);
    if is_several(&kept) {
        kept_several(t)?;
    }
    Ok(kept)
}

/// A measure operation that keeps an operand of origin `several` (`LemmaCore.Og.keep`):
/// a kept operand never yields a value of origin `several` (`CORE.md` 6.3: values of
/// several origins are combined by a `loose` result).
fn kept_several(t: TermId) -> Result<(), Rejection> {
    reject(Site::Term(t), Reason::KeptSeveral)
}

/// The origin of a literal or a fresh result sized by its owner (`LemmaCore.Og.litStatic`,
/// `litSelf`, `litTerm`, `freshStatic`, `freshSelf`, `freshTerm`).
fn owner_origin(own: OwnKind, owner: &Option<TermId>, paths: &[Path]) -> Origin {
    match own {
        OwnKind::Static => Origin::Static,
        OwnKind::Frame => Origin::One(Sizer::Frame),
        OwnKind::Term => match owner {
            Some(c) => Origin::One(Sizer::Path(paths[*c].clone())),
            None => panic!("BUG: typing found the owner term"),
        },
    }
}

/// The origin of a literal: its owner's, loose `several` without an owner in a dynamic
/// family (`LemmaCore.Typed.measLitLoose`).
fn lit_origin<S>(
    p: &Program<S>,
    f: FamilyId,
    own: OwnKind,
    owner: &Option<TermId>,
    paths: &[Path],
) -> Origin {
    let o = owner_origin(own, owner, paths);
    if matches!(o, Origin::Static) && !is_static(&p.families[f]) {
        Origin::Loose
    } else {
        o
    }
}

/// A conversion keeps its operand's origin (`LemmaCore.Og.conv`); `in` gives a number.
/// A conversion to a dynamic unit of a value of origin `several` is rejected (`CORE.md`
/// 6.3).
fn conv_origin<S>(
    p: &Program<S>,
    e: TermId,
    f: FamilyId,
    u: usize,
    to_num: bool,
    t: TermId,
    origs: &[Origin],
) -> Result<Origin, Rejection> {
    let oe = &origs[e];
    if dynamic_unit(&p.families[f], u) && (is_several(oe) || is_inst_origin(oe)) {
        return reject(Site::Term(t), Reason::Unsized);
    }
    if to_num {
        Ok(Origin::Any)
    } else {
        Ok(leaf(oe))
    }
}

/// The origin a fold that keeps an element's owner has when its body vetoes: its zero's,
/// as read outside it, or `·` (a value it never has).
fn veto_fold_origin(zero: &Option<TermId>, origs: &[Origin]) -> Origin {
    match zero {
        Some(z) => {
            if is_any_origin(&origs[*z]) {
                Origin::Static
            } else {
                leaf(&outside(&origs[*z]))
            }
        }
        None => Origin::Static,
    }
}

/// A fold over measures (`LemmaCore.Og.mfoldKeep`, `mfoldLoose`): `keep` has its body's
/// origin as read outside it, which the zero of an empty sum must have, and which is not
/// `several` (`CORE.md` 6.3: values of several origins are summed or picked by a `loose`
/// result); `loose` is `several`, with loose values, and the zero of an empty sum, the
/// value it stands for, has no owner (typing puts it in the family's fallback unit, a
/// literal unit since the loose unit is one).
fn mfold_origin(
    res: &MRes,
    body: TermId,
    zero: &Option<TermId>,
    origs: &[Origin],
    t: TermId,
) -> Result<Origin, Rejection> {
    match res {
        MRes::Keep(_) => {
            let o = if is_any_origin(&origs[body]) {
                veto_fold_origin(zero, origs)
            } else {
                leaf(&outside(&origs[body]))
            };
            if is_several(&o) {
                return reject(Site::Term(t), Reason::KeptSeveral);
            }
            if let Some(z) = zero {
                if !fits_origin(&origs[*z], &o) {
                    return reject(Site::Term(*z), Reason::OriginMismatch);
                }
            }
            Ok(o)
        }
        MRes::Loose(_) => {
            if let Some(z) = zero {
                if !fits_origin(&origs[*z], &Origin::Loose) {
                    return reject(Site::Term(*z), Reason::OriginMismatch);
                }
            }
            Ok(Origin::Loose)
        }
        MRes::Plain | MRes::Fresh(_, _, _) => panic!("BUG: typing admits a keep or a loose fold"),
    }
}

/// An element binder: its list's element origin, as read outside the list.
fn bound_origin(b: usize, lists: &[Option<TermId>], origs: &[Origin]) -> Origin {
    let entry = lists[b];
    match entry {
        Some(l) => outside(&origs[l]),
        None => panic!("BUG: typing found the binder's list"),
    }
}

/// The origin of term `t` (`LemmaCore.Og`), from its children's, with the checks that
/// need it.
fn origin_term<S>(
    p: &Program<S>,
    term: &Term<S>,
    t: TermId,
    syns: &[Syn],
    lists: &[Option<TermId>],
    paths: &[Path],
    origs: &[Origin],
) -> Result<Origin, Rejection> {
    match term {
        Term::Lit(_) | Term::Veto(_) | Term::Op(_, _) | Term::IsVeto(_) | Term::EmptyList => {
            Ok(Origin::Any)
        }
        Term::Param(d, i) | Term::Rows(d, i) => Ok(param_origin(p, *d, *i, paths)),
        Term::Result(d, i) => Ok(read_origin(p, *d, *i, origs)),
        Term::Bound(b) => Ok(bound_origin(*b, lists, origs)),
        Term::Implicit(g) => Ok(implicit_origin(p, *g)),
        Term::And(_) | Term::Or(_) | Term::Fold { .. } => Ok(Origin::Several),
        Term::Project(r, f) => project_origin(p, *r, *f, syns, paths, origs),
        Term::Apply {
            def,
            args,
            provides,
            callees,
            ..
        } => {
            bind_args(p, *def, args, paths, origs)?;
            bind_callees(p, *def, callees, t, paths)?;
            bind_provides(p, provides, origs)?;
            Ok(Origin::Inst)
        }
        Term::Select { candidates, .. } => Ok(join_candidates(candidates, origs)),
        Term::Choose { default, branches } => {
            Ok(join_branches(origs[*default].clone(), branches, origs))
        }
        Term::ListLit(ts) => Ok(some_origin(join_ids(ts, origs))),
        Term::Map { body, .. } => Ok(outside(&origs[*body])),
        Term::Filter { list, .. }
        | Term::Sort { list, .. }
        | Term::Top { list, .. }
        | Term::Find { list, .. }
        | Term::First(list)
        | Term::Last(list) => Ok(origs[*list].clone()),
        Term::Append { left, right } => Ok(join_origin(origs[*left].clone(), &origs[*right])),
        Term::MeasLit {
            family, own, owner, ..
        } => Ok(lit_origin(p, *family, *own, owner, paths)),
        Term::Conv {
            operand,
            family,
            unit,
            to_num,
        } => conv_origin(p, *operand, *family, *unit, *to_num, t, origs),
        // A measure operation (`LemmaCore.Og.keep`, `loose`, `freshStatic`,
        // `freshSelf`, `freshTerm`; a plain result is flat).
        Term::Mop {
            op,
            operands,
            res,
            owner,
        } => match res {
            MRes::Plain => Ok(Origin::Any),
            MRes::Keep(k) => keep_origin(p, *op, operands, *k, syns, origs, t),
            MRes::Loose(_) => Ok(Origin::Loose),
            MRes::Fresh(_, _, own) => Ok(owner_origin(*own, owner, paths)),
        },
        Term::Mfold {
            body, res, zero, ..
        } => mfold_origin(res, *body, zero, origs, t),
    }
}

fn has_literal_unit<S>(fam: &Family<S>) -> bool {
    let mut found = false;
    let units: &[Scale<S>] = &fam.units;
    for scale in units {
        if !is_term_scale(scale) {
            found = true;
        }
    }
    found
}

/// The family of the measures of a term's type, under its list constructors.
fn syn_elem_family(s: &Syn) -> Option<FamilyId> {
    match &s.flex {
        Flex::Exact(Base::Measure(f, _)) => Some(*f),
        Flex::Exact(Base::Bool)
        | Flex::Exact(Base::Scalar(_))
        | Flex::Exact(Base::Inst(_))
        | Flex::AtLeast(_)
        | Flex::Any => None,
    }
}

/// A measure, or a list of measures, of origin `several`: its family has a literal unit to
/// show it in, and its values keep no owner ([`Origin::Loose`]) (`CORE.md` 6.3, 7.10: a
/// value of origin several has no owner and is shown in a literal unit, so values of
/// several origins are combined by a `loose` result).
fn several_ok<S>(p: &Program<S>, o: &Origin, s: &Syn, t: TermId) -> Result<(), Rejection> {
    if !is_several(o) {
        return Ok(());
    }
    match syn_elem_family(s) {
        Some(f) => {
            let fam = family_of(p, f, t)?;
            if !has_literal_unit(fam) {
                reject(Site::Term(t), Reason::NoLiteralUnit)
            } else if is_owned_several(o) {
                reject(Site::Term(t), Reason::OwnedSeveral)
            } else {
                Ok(())
            }
        }
        None => Ok(()),
    }
}

/// The state of an origin pass: the origin of every term so far, the first term whose
/// origin the pass changed, and the pass's first rejection.
struct Pass {
    origs: Vec<Origin>,
    changed: Option<TermId>,
    failed: Option<Rejection>,
}

/// The origin of term `t`, with the checks that need it.
fn checked_origin<S>(
    p: &Program<S>,
    t: TermId,
    syns: &[Syn],
    lists: &[Option<TermId>],
    paths: &[Path],
    origs: &[Origin],
) -> Result<Origin, Rejection> {
    let o = origin_term(p, &p.terms[t], t, syns, lists, paths, origs)?;
    several_ok(p, &o, &syns[t], t)?;
    Ok(o)
}

/// Term `t` takes its origin `o`, unless it has it.
fn settle(st: Pass, o: Origin, t: TermId) -> Pass {
    let Pass {
        origs,
        changed,
        failed,
    } = st;
    if same_origin(&o, &origs[t]) {
        return Pass {
            origs,
            changed,
            failed,
        };
    }
    let mut origs = origs;
    origs[t] = o;
    let changed = match changed {
        Some(c) => Some(c),
        None => Some(t),
    };
    Pass {
        origs,
        changed,
        failed,
    }
}

/// The pass keeps its first rejection.
fn fail(st: Pass, e: Rejection) -> Pass {
    let Pass {
        origs,
        changed,
        failed,
    } = st;
    let failed = match failed {
        Some(f) => Some(f),
        None => Some(e),
    };
    Pass {
        origs,
        changed,
        failed,
    }
}

fn origin_step<S>(
    st: Pass,
    p: &Program<S>,
    t: TermId,
    syns: &[Syn],
    lists: &[Option<TermId>],
    paths: &[Path],
) -> Pass {
    let found = checked_origin(p, t, syns, lists, paths, &st.origs);
    match found {
        Ok(o) => settle(st, o, t),
        Err(e) => fail(st, e),
    }
}

/// One pass: the origin of every term, in id order, from the origins so far (`CORE.md`
/// 6.3). A term reads its children's from this pass and a result's body's from this
/// pass or, for a body after it, the previous one.
fn origin_pass<S>(
    p: &Program<S>,
    syns: &[Syn],
    lists: &[Option<TermId>],
    paths: &[Path],
    origs: Vec<Origin>,
) -> Pass {
    let mut st = Pass {
        origs,
        changed: None,
        failed: None,
    };
    let mut t = 0;
    while t < p.terms.len() {
        st = origin_step(st, p, t, syns, lists, paths);
        t += 1;
    }
    st
}

/// Whether another pass is due: the last one changed an origin, and fewer than `n` have
/// run since the first two.
fn again(pass: usize, n: usize, st: &Pass) -> bool {
    pass < n && st.changed.is_some()
}

/// The origin of every term: passes in id order until one changes nothing, so that the
/// origin of a result is its body's in dependency order (`LemmaCore.Og.result`). Each
/// pass settles the results whose bodies read only settled ones, so a program whose
/// results do not read each other in a cycle settles within a pass per term; one that
/// does not settle by then is rejected. The rejections of the pass that changes nothing
/// are the program's.
fn origins_of<S>(
    p: &Program<S>,
    syns: &[Syn],
    lists: &[Option<TermId>],
    paths: &[Path],
) -> Result<Vec<Origin>, Rejection> {
    let first = origin_pass(p, syns, lists, paths, vec![Origin::Any; p.terms.len()]);
    let mut st = origin_pass(p, syns, lists, paths, first.origs);
    let mut pass = 0;
    while again(pass, p.terms.len(), &st) {
        st = origin_pass(p, syns, lists, paths, st.origs);
        pass += 1;
    }
    match st.changed {
        Some(t) => reject(Site::Term(t), Reason::Cycle),
        None => match st.failed {
            Some(e) => Err(e),
            None => Ok(st.origs),
        },
    }
}

/// A parameter's origin term is a path from a parameter or a result (`LemmaCore.Path`),
/// and its default has its origin (`CORE.md` 6.3).
fn origin_param<S>(
    p: &Program<S>,
    d: DefId,
    i: usize,
    paths: &[Path],
    origs: &[Origin],
) -> Result<(), Rejection> {
    let decl = &p.defs[d].params[i];
    if let Some(o) = decl.origin {
        if !is_member_root(paths[o].root) {
            return reject(Site::Param(d, i), Reason::OriginNotLocal);
        }
    }
    if let Some(a) = decl.default {
        if !fits_origin(&origs[a], &decl_origin(p, decl, paths)) {
            return reject(Site::Param(d, i), Reason::OriginMismatch);
        }
    }
    Ok(())
}

fn origin_params<S>(
    p: &Program<S>,
    d: DefId,
    paths: &[Path],
    origs: &[Origin],
) -> Result<(), Rejection> {
    let mut st = Ok(());
    let mut i = 0;
    while i < p.defs[d].params.len() {
        st = match st {
            Ok(()) => origin_param(p, d, i, paths, origs),
            Err(e) => Err(e),
        };
        i += 1;
    }
    st
}

/// A provider of definition `d` has its implicit's origin.
fn origin_provider<S>(
    p: &Program<S>,
    d: DefId,
    k: usize,
    origs: &[Origin],
) -> Result<(), Rejection> {
    let provider = p.defs[d].providers[k];
    if provide_fits(p, provider.0, &origs[provider.1]) {
        Ok(())
    } else {
        reject(Site::Provider(d, k), Reason::OriginMismatch)
    }
}

fn origin_providers<S>(p: &Program<S>, d: DefId, origs: &[Origin]) -> Result<(), Rejection> {
    let mut st = Ok(());
    let mut k = 0;
    while k < p.defs[d].providers.len() {
        st = match st {
            Ok(()) => origin_provider(p, d, k, origs),
            Err(e) => Err(e),
        };
        k += 1;
    }
    st
}

/// A result of a measure type, or a list of them, has an origin whose values keep no
/// owner of several instances (`LemmaCore.OrigOK.res_measured`): its body's, as read
/// outside it, is not `several` with owners (a body sized by a path that is not local).
fn origin_result<S>(p: &Program<S>, d: DefId, i: usize, origs: &[Origin]) -> Result<(), Rejection> {
    let r = &p.defs[d].results[i];
    match r.ty.base {
        Base::Measure(_, _) => {
            if is_owned_several(&outside(&origs[r.body])) {
                reject(Site::Result(d, i), Reason::OwnedSeveral)
            } else {
                Ok(())
            }
        }
        Base::Bool | Base::Scalar(_) | Base::Inst(_) => Ok(()),
    }
}

fn origin_results<S>(p: &Program<S>, d: DefId, origs: &[Origin]) -> Result<(), Rejection> {
    let mut st = Ok(());
    let mut i = 0;
    while i < p.defs[d].results.len() {
        st = match st {
            Ok(()) => origin_result(p, d, i, origs),
            Err(e) => Err(e),
        };
        i += 1;
    }
    st
}

fn origin_def<S>(
    p: &Program<S>,
    d: DefId,
    paths: &[Path],
    origs: &[Origin],
) -> Result<(), Rejection> {
    origin_params(p, d, paths, origs)?;
    origin_results(p, d, origs)?;
    origin_providers(p, d, origs)
}

fn origin_defs<S>(p: &Program<S>, paths: &[Path], origs: &[Origin]) -> Result<(), Rejection> {
    let mut st = Ok(());
    let mut d = 0;
    while d < p.defs.len() {
        st = match st {
            Ok(()) => origin_def(p, d, paths, origs),
            Err(e) => Err(e),
        };
        d += 1;
    }
    st
}

/// The root binding of a global has its implicit's origin.
fn origin_global<S>(p: &Program<S>, g: ImplicitId, origs: &[Origin]) -> Result<(), Rejection> {
    match &p.implicits[g].root {
        RootBinding::Global(a) => {
            if provide_fits(p, g, &origs[*a]) {
                Ok(())
            } else {
                reject(Site::Implicit(g), Reason::OriginMismatch)
            }
        }
        RootBinding::Now | RootBinding::Effective => Ok(()),
    }
}

fn origin_globals<S>(p: &Program<S>, origs: &[Origin]) -> Result<(), Rejection> {
    let mut st = Ok(());
    let mut g = 0;
    while g < p.implicits.len() {
        st = match st {
            Ok(()) => origin_global(p, g, origs),
            Err(e) => Err(e),
        };
        g += 1;
    }
    st
}

/* ---------------------------------------------------------------- check */

/// The scope and the type of term `t`.
fn term_step<S: Scalar>(
    st: Result<(Vec<Scope>, Vec<Syn>), Rejection>,
    p: &Program<S>,
    t: TermId,
    lists: &[Option<TermId>],
) -> Result<(Vec<Scope>, Vec<Syn>), Rejection> {
    let (mut scopes, mut syns) = st?;
    let term = &p.terms[t];
    let scope = scope_term(p, term, t, &scopes)?;
    let syn = type_term(p, term, t, &syns, lists)?;
    scopes.push(scope);
    syns.push(syn);
    Ok((scopes, syns))
}

/// Checks a program: [`Checked`], or the first rejection.
pub fn check<S: Scalar>(p: &Program<S>) -> Result<Checked, Rejection> {
    let lists = binder_lists(p);
    let mut st = Ok((Vec::new(), Vec::new()));
    let mut t = 0;
    while t < p.terms.len() {
        st = term_step(st, p, t, &lists);
        t += 1;
    }
    let (scopes, syns) = st?;
    check_members(p, &scopes, &syns)?;
    let paths = paths_of(p)?;
    let origins = origins_of(p, &syns, &lists, &paths)?;
    origin_defs(p, &paths, &origins)?;
    origin_globals(p, &origins)?;
    let passes = passes_of(p);
    shapes(p, &passes)?;
    let (aheights, heights) = heights_of(p)?;
    let reaches = Reaches {
        reach: reach_of(p, &passes, None)?,
        pass_reach: pass_reaches(p, &passes)?,
    };
    let facts = Facts {
        lists,
        passes,
        insts: insts_of(&syns),
        reaches,
    };
    let (bounds, ranks) = rank(p, &facts)?;
    Ok(Checked {
        syns,
        needs: bounds.needs,
        ranks,
        heights,
        aheights,
        paths,
        origins,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::{Implicit, Lit, ParamDecl, ResultDecl};

    /// Scalars as their kinds: the checker reads nothing else of a literal.
    enum Int {
        Number,
        /// The number 1.
        One,
        Date,
    }

    impl Scalar for Int {
        fn kind(&self) -> ScalarKind {
            match self {
                Int::Number | Int::One => ScalarKind::Number,
                Int::Date => ScalarKind::Date,
            }
        }

        fn is_one(&self) -> bool {
            matches!(self, Int::One)
        }

        fn op_type(op: Op, args: &[Ty]) -> Option<Ty> {
            let numbers = args.len() == 2
                && args
                    .iter()
                    .all(|a| a.lists == 0 && matches!(a.base, Base::Scalar(ScalarKind::Number)));
            match op {
                Op::Add | Op::Mul | Op::Round if numbers => Some(scalar_ty(ScalarKind::Number)),
                Op::Gt if numbers => Some(bool_ty()),
                _ => None,
            }
        }
    }

    fn number() -> Ty {
        scalar_ty(ScalarKind::Number)
    }

    fn param(name: NameId, kind: ParamKind, ty: Ty) -> ParamDecl {
        ParamDecl {
            name,
            kind,
            ty,
            default: None,
            preds: Vec::new(),
            origin: None,
        }
    }

    fn result(name: NameId, ty: Ty, body: TermId) -> ResultDecl {
        ResultDecl { name, ty, body }
    }

    fn def(name: NameId, params: Vec<ParamDecl>, results: Vec<ResultDecl>) -> Def {
        Def {
            name,
            params,
            results,
            providers: Vec::new(),
        }
    }

    fn names(ns: &[&str]) -> Vec<String> {
        ns.iter().map(|n| n.to_string()).collect()
    }

    /// `price`: a parameter `x` and `r = x + 1 > 0`; `order`: `s = price(x = 2).r`.
    fn price_and_order() -> Program<Int> {
        Program {
            terms: vec![
                Term::Param(0, 0),
                Term::Lit(Lit::Scalar(Int::Number)),
                Term::Op(Op::Add, vec![0, 1]),
                Term::Lit(Lit::Scalar(Int::Number)),
                Term::Op(Op::Gt, vec![2, 3]),
                Term::Lit(Lit::Scalar(Int::Number)),
                Term::Apply {
                    def: 0,
                    name: 4,
                    args: vec![(0, 5)],
                    provides: Vec::new(),
                    callees: Vec::new(),
                },
                Term::Project(6, 2),
            ],
            defs: vec![
                def(
                    0,
                    vec![param(1, ParamKind::Scalar, number())],
                    vec![result(2, bool_ty(), 4)],
                ),
                def(3, Vec::new(), vec![result(5, bool_ty(), 7)]),
            ],
            implicits: Vec::new(),
            binders: Vec::new(),
            names: names(&["price", "x", "r", "order", "p", "s"]),
            families: Vec::new(),
        }
    }

    fn rejection(p: &Program<Int>) -> Rejection {
        match check(p) {
            Ok(_) => panic!("expected a rejection"),
            Err(rejection) => rejection,
        }
    }

    #[test]
    fn a_projection_of_an_application_is_ranked_above_its_field() {
        let checked = match check(&price_and_order()) {
            Ok(checked) => checked,
            Err(_) => panic!("the program checks"),
        };
        // x ↦ 0, r ↦ 1 (reads x), s ↦ 2 (reads r through the projection); the
        // argument `2` is bounded by the rank of `x`.
        assert_eq!(checked.ranks.params, vec![vec![0], Vec::new()]);
        assert_eq!(checked.ranks.results, vec![vec![1], vec![2]]);
        assert_eq!(checked.needs, vec![1, 0, 1, 0, 1, 0, 0, 2]);
    }

    /// `rows`: a list parameter `xs` of instances of `row`, with `n = count(xs)`,
    /// `total = sum(xs, y. y.v)` and `big = filter(xs, y. y.v > 0)`.
    #[test]
    fn list_operators_over_rows_are_accepted() {
        let row_list = Ty {
            lists: 1,
            base: Base::Inst(vec![1]),
        };
        let p: Program<Int> = Program {
            terms: vec![
                Term::Rows(0, 0),
                Term::Bound(0),
                Term::Fold {
                    kind: FoldKind::Count,
                    list: 0,
                    binder: 0,
                    body: 1,
                    zero: None,
                },
                Term::Bound(1),
                Term::Project(3, 4),
                Term::Fold {
                    kind: FoldKind::Sum,
                    list: 0,
                    binder: 1,
                    body: 4,
                    zero: Some(Int::Number),
                },
                Term::Bound(2),
                Term::Project(6, 4),
                Term::Lit(Lit::Scalar(Int::Number)),
                Term::Op(Op::Gt, vec![7, 8]),
                Term::Filter {
                    list: 0,
                    binder: 2,
                    body: 9,
                },
                Term::Veto(None),
            ],
            defs: vec![
                def(
                    0,
                    vec![param(1, ParamKind::Rows(1), row_list.clone())],
                    vec![
                        result(2, number(), 2),
                        result(3, number(), 5),
                        result(6, row_list, 10),
                    ],
                ),
                def(5, vec![param(4, ParamKind::Scalar, number())], Vec::new()),
            ],
            implicits: Vec::new(),
            binders: vec![7, 7, 7],
            names: names(&["rows", "xs", "n", "total", "v", "row", "big", "y"]),
            families: Vec::new(),
        };
        let checked = match check(&p) {
            Ok(checked) => checked,
            Err(_) => panic!("the program checks"),
        };
        // xs ↦ 0, row.v ↦ 0; the lists are bounded by 1, the folds need 2.
        assert_eq!(checked.needs[2], 2);
        assert_eq!(checked.needs[5], 2);
        assert_eq!(checked.ranks.results, vec![vec![2, 2, 2], Vec::new()]);
    }

    /// `part`: `cost = own + sum(rows(components), c. c.cost)`. A component is a request
    /// row one level down, so its `cost` may have the reader's rank.
    #[test]
    fn a_part_reads_its_components_cost_at_its_own_rank() {
        let parts = Ty {
            lists: 1,
            base: Base::Inst(vec![0]),
        };
        let p: Program<Int> = Program {
            terms: vec![
                Term::Param(0, 1),
                Term::Rows(0, 0),
                Term::Bound(0),
                Term::Project(2, 3),
                Term::Fold {
                    kind: FoldKind::Sum,
                    list: 1,
                    binder: 0,
                    body: 3,
                    zero: Some(Int::Number),
                },
                Term::Op(Op::Add, vec![0, 4]),
            ],
            defs: vec![def(
                0,
                vec![
                    param(1, ParamKind::Rows(0), parts),
                    param(2, ParamKind::Scalar, number()),
                ],
                vec![result(3, number(), 5)],
            )],
            implicits: Vec::new(),
            binders: vec![4],
            names: names(&["part", "components", "own", "cost", "c"]),
            families: Vec::new(),
        };
        let checked = match check(&p) {
            Ok(checked) => checked,
            Err(_) => panic!("the program checks"),
        };
        assert_eq!(checked.ranks.params, vec![vec![0, 0]]);
        assert_eq!(checked.ranks.results, vec![vec![2]]);
    }

    /// The global `?g` of `R(h)` is provided by `root` as `R(h = body)`, where `body`
    /// reads the outer binding's `h`, and `root.r = (?g).h`.
    fn pass_through(body: Vec<Term<Int>>) -> Program<Int> {
        let mut terms = vec![
            Term::Apply {
                def: 1,
                name: 4,
                args: Vec::new(),
                provides: Vec::new(),
                callees: Vec::new(),
            },
            Term::Implicit(0),
            Term::Project(1, 3),
        ];
        terms.extend(body);
        let arg = terms.len() - 1;
        terms.push(Term::Apply {
            def: 1,
            name: 5,
            args: vec![(0, arg)],
            provides: Vec::new(),
            callees: Vec::new(),
        });
        let provider = terms.len() - 1;
        let inst = Ty {
            lists: 0,
            base: Base::Inst(vec![1]),
        };
        Program {
            terms,
            defs: vec![
                Def {
                    name: 0,
                    params: Vec::new(),
                    results: vec![result(2, number(), 2)],
                    providers: vec![(0, provider)],
                },
                def(1, vec![param(3, ParamKind::Scalar, number())], Vec::new()),
            ],
            implicits: vec![Implicit {
                root: RootBinding::Global(0),
                ty: inst,
            }],
            binders: Vec::new(),
            names: names(&["root", "R", "r", "h", "global", "provided"]),
            families: Vec::new(),
        }
    }

    #[test]
    fn a_provider_passes_the_outer_bindings_field_through() {
        let p = pass_through(Vec::new());
        let checked = match check(&p) {
            Ok(checked) => checked,
            Err(_) => panic!("the program checks"),
        };
        // ?g ↦ 0, R.h ↦ 1 (above ?g, read at its own rank), r ↦ 2.
        assert_eq!(checked.ranks.implicits, vec![0]);
        assert_eq!(checked.ranks.params, vec![Vec::new(), vec![1]]);
        assert_eq!(checked.ranks.results, vec![vec![2], Vec::new()]);
        assert_eq!(checked.heights, vec![1, 0]);
    }

    #[test]
    fn a_provider_computes_with_the_outer_bindings_field() {
        let p = pass_through(vec![
            Term::Lit(Lit::Scalar(Int::Number)),
            Term::Op(Op::Add, vec![2, 3]),
        ]);
        assert!(check(&p).is_ok());
    }

    #[test]
    fn a_binding_of_a_pass_through_global_must_apply_its_definition() {
        let mut p = pass_through(Vec::new());
        p.defs[0].providers = vec![(0, 1)];
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::PassThroughShape));
    }

    /// `R` has `b`, `items = [b]` and `a`; the global `?g` of `R()`. `root.r` maps
    /// `x` over `(?g).items` to `R()` with `?g` provided as `R(a = x)`. The binder `x`
    /// is bound by the map, in the strict context, by the strict bound of
    /// `(?g).items` (2); the provider reads it in the context of `?g`, so `R.a` is
    /// above that bound.
    #[test]
    fn a_binder_read_by_a_pass_through_provider_keeps_its_strict_bound() {
        let numbers = Ty {
            lists: 1,
            base: Base::Scalar(ScalarKind::Number),
        };
        let inst = Ty {
            lists: 0,
            base: Base::Inst(vec![1]),
        };
        let insts = Ty {
            lists: 1,
            base: Base::Inst(vec![1]),
        };
        let mut items = param(4, ParamKind::List, numbers);
        items.default = Some(1);
        let p: Program<Int> = Program {
            terms: vec![
                Term::Param(1, 0),
                Term::ListLit(vec![0]),
                Term::Apply {
                    def: 1,
                    name: 6,
                    args: Vec::new(),
                    provides: Vec::new(),
                    callees: Vec::new(),
                },
                Term::Implicit(0),
                Term::Project(3, 4),
                Term::Bound(0),
                Term::Apply {
                    def: 1,
                    name: 6,
                    args: vec![(2, 5)],
                    provides: Vec::new(),
                    callees: Vec::new(),
                },
                Term::Apply {
                    def: 1,
                    name: 6,
                    args: Vec::new(),
                    provides: vec![(0, 6)],
                    callees: Vec::new(),
                },
                Term::Map {
                    list: 4,
                    binder: 0,
                    body: 7,
                },
            ],
            defs: vec![
                def(0, Vec::new(), vec![result(2, insts, 8)]),
                def(
                    1,
                    vec![
                        param(3, ParamKind::Scalar, number()),
                        items,
                        param(5, ParamKind::Scalar, number()),
                    ],
                    Vec::new(),
                ),
            ],
            implicits: vec![Implicit {
                root: RootBinding::Global(2),
                ty: inst,
            }],
            binders: vec![7],
            names: names(&["root", "R", "r", "b", "items", "a", "global", "x"]),
            families: Vec::new(),
        };
        let checked = match check(&p) {
            Ok(checked) => checked,
            Err(_) => panic!("the program checks"),
        };
        assert_eq!(checked.needs[4], 2);
        assert_eq!(checked.ranks.params, vec![Vec::new(), vec![0, 1, 3]]);
    }

    #[test]
    fn a_definition_that_applies_itself_is_a_cycle() {
        let inst = Ty {
            lists: 0,
            base: Base::Inst(vec![0]),
        };
        let p: Program<Int> = Program {
            terms: vec![Term::Apply {
                def: 0,
                name: 2,
                args: Vec::new(),
                provides: Vec::new(),
                callees: Vec::new(),
            }],
            defs: vec![def(0, Vec::new(), vec![result(1, inst, 0)])],
            implicits: Vec::new(),
            binders: Vec::new(),
            names: names(&["d", "again", "a"]),
            families: Vec::new(),
        };
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::Cycle));
        assert!(matches!(rejection.site, Site::Def(0)));
    }

    /// `r = veto + veto`: both operands have every type, so the operator vetoes and
    /// has every type, here number.
    #[test]
    fn an_operator_over_vetoes_has_every_type() {
        let p: Program<Int> = Program {
            terms: vec![Term::Veto(None), Term::Op(Op::Add, vec![0, 0])],
            defs: vec![def(0, Vec::new(), vec![result(1, number(), 1)])],
            implicits: Vec::new(),
            binders: Vec::new(),
            names: names(&["d", "r"]),
            families: Vec::new(),
        };
        assert!(check(&p).is_ok());
    }

    #[test]
    fn a_veto_has_every_type() {
        let p: Program<Int> = Program {
            terms: vec![Term::Veto(None)],
            defs: vec![def(0, Vec::new(), vec![result(1, bool_ty(), 0)])],
            implicits: vec![Implicit {
                root: RootBinding::Now,
                ty: scalar_ty(ScalarKind::Date),
            }],
            binders: Vec::new(),
            names: names(&["d", "r"]),
            families: Vec::new(),
        };
        assert!(check(&p).is_ok());
    }

    #[test]
    fn two_results_that_read_each_other_are_a_cycle() {
        let p: Program<Int> = Program {
            terms: vec![Term::Result(0, 1), Term::Result(0, 0)],
            defs: vec![def(
                0,
                Vec::new(),
                vec![result(1, number(), 0), result(2, number(), 1)],
            )],
            implicits: Vec::new(),
            binders: Vec::new(),
            names: names(&["d", "a", "b"]),
            families: Vec::new(),
        };
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::Cycle));
        assert!(matches!(rejection.site, Site::Result(0, _)));
    }

    #[test]
    fn an_argument_of_the_wrong_type_is_rejected() {
        let mut p = price_and_order();
        p.terms[5] = Term::Lit(Lit::Bool(true));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::TypeMismatch));
        assert!(matches!(rejection.site, Site::Term(5)));
    }

    #[test]
    fn a_result_of_the_wrong_type_is_rejected() {
        let mut p = price_and_order();
        p.defs[0].results[0].ty = number();
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::TypeMismatch));
        assert!(matches!(rejection.site, Site::Result(0, 0)));
    }

    #[test]
    fn a_child_must_come_before_its_parent() {
        let mut p = price_and_order();
        p.terms[2] = Term::Op(Op::Add, vec![0, 3]);
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::ChildNotBefore));
        assert!(matches!(rejection.site, Site::Term(2)));
    }

    #[test]
    fn a_binder_outside_its_list_operator_is_unscoped() {
        let p: Program<Int> = Program {
            terms: vec![
                Term::EmptyList,
                Term::Bound(0),
                Term::Map {
                    list: 0,
                    binder: 0,
                    body: 1,
                },
            ],
            defs: vec![def(0, Vec::new(), vec![result(1, bool_ty(), 1)])],
            implicits: Vec::new(),
            binders: vec![2],
            names: names(&["d", "r", "y"]),
            families: Vec::new(),
        };
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::Unscoped));
    }

    #[test]
    fn a_projection_of_a_field_the_definition_lacks_is_rejected() {
        let mut p = price_and_order();
        p.terms[7] = Term::Project(6, 5);
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::NoField));
    }

    fn measure(f: FamilyId, sized: bool) -> Ty {
        measure_ty(f, sized)
    }

    /// `d` owns family 0, whose unit 0 has scale 1 and unit 1 the scale `x`; `d.m` is a
    /// measure of that family and `r = 5 unit1` is sized by `d`'s own instance. `e.s`
    /// applies `d` with `m = 5 unit1`, a literal sized by the instance it binds, and
    /// reads its `r`.
    fn scaled() -> Program<Int> {
        let lit = Term::MeasLit {
            n: Int::Number,
            family: 0,
            unit: 1,
            own: OwnKind::Frame,
            owner: None,
        };
        Program {
            terms: vec![
                Term::Param(0, 0),
                lit,
                Term::Apply {
                    def: 0,
                    name: 6,
                    args: Vec::new(),
                    provides: Vec::new(),
                    callees: vec![CalleeLit {
                        param: 1,
                        n: Int::Number,
                        family: 0,
                        unit: 1,
                    }],
                },
                Term::Project(2, 1),
            ],
            defs: vec![
                def(
                    0,
                    vec![
                        param(1, ParamKind::Scalar, number()),
                        param(5, ParamKind::Scalar, measure(0, true)),
                    ],
                    vec![result(2, measure(0, true), 1)],
                ),
                def(3, Vec::new(), vec![result(4, number(), 3)]),
            ],
            implicits: Vec::new(),
            binders: Vec::new(),
            names: names(&["d", "x", "r", "e", "s", "m", "p"]),
            families: vec![Family {
                owner: 0,
                units: vec![Scale::Lit(Int::Number), Scale::Term(0)],
            }],
        }
    }

    #[test]
    fn a_literal_in_a_dynamic_unit_is_ranked_above_its_scale() {
        let checked = match check(&scaled()) {
            Ok(checked) => checked,
            Err(_) => panic!("the program checks"),
        };
        // x ↦ 0, the scale of unit 1 ↦ 1 (reads x), r ↦ 2 (reads the scale); m and the
        // literal it binds read the scale, so m ↦ 2; s = d(...).x ↦ 1.
        assert_eq!(checked.ranks.scales, vec![vec![0, 1]]);
        assert_eq!(checked.ranks.params, vec![vec![0, 2], Vec::new()]);
        assert_eq!(checked.ranks.results, vec![vec![2], vec![1]]);
    }

    #[test]
    fn a_literal_sized_by_the_instance_it_binds_needs_a_family_the_callee_owns() {
        let mut p = scaled();
        p.families.push(Family {
            owner: 1,
            units: vec![Scale::Lit(Int::Number)],
        });
        p.terms[2] = Term::Apply {
            def: 0,
            name: 6,
            args: Vec::new(),
            provides: Vec::new(),
            callees: vec![CalleeLit {
                param: 1,
                n: Int::Number,
                family: 1,
                unit: 0,
            }],
        };
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::CalleeMismatch));
    }

    #[test]
    fn a_literal_of_a_family_another_definition_owns_needs_an_owner() {
        let mut p = scaled();
        p.defs[1].results[0].body = 1;
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::WrongOwner));
        assert!(matches!(rejection.site, Site::Result(1, 0)));
    }

    #[test]
    fn a_conversion_to_a_dynamic_unit_needs_a_sized_value() {
        let mut p = scaled();
        p.defs[0]
            .params
            .push(param(5, ParamKind::Scalar, measure(0, false)));
        p.terms.push(Term::Param(0, 2));
        p.terms.push(Term::Conv {
            operand: 4,
            family: 0,
            unit: 1,
            to_num: true,
        });
        p.defs[0].results.push(result(4, number(), 5));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::Unsized));
        assert!(matches!(rejection.site, Site::Term(5)));
    }

    #[test]
    fn a_sum_of_measures_of_two_families_is_rejected() {
        let mut p = scaled();
        p.families.push(Family {
            owner: 0,
            units: vec![Scale::Lit(Int::Number)],
        });
        p.terms.push(Term::MeasLit {
            n: Int::Number,
            family: 1,
            unit: 0,
            own: OwnKind::Static,
            owner: None,
        });
        p.terms.push(Term::Mop {
            op: Op::Add,
            operands: vec![1, 4],
            res: MRes::Keep(0),
            owner: None,
        });
        p.defs[0].results.push(result(4, measure(0, true), 5));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::MeasureMismatch));
    }

    #[test]
    fn a_sum_of_measures_of_one_family_keeps_its_operand() {
        let mut p = scaled();
        p.terms.push(Term::Mop {
            op: Op::Add,
            operands: vec![1, 1],
            res: MRes::Keep(0),
            owner: None,
        });
        p.defs[0].results.push(result(4, measure(0, true), 4));
        assert!(check(&p).is_ok());
    }

    /// `d.ms` is a list of measures of the static family 1; `t = sum(ms, y. y)` with the
    /// zero literal of an empty sum.
    fn summed(res: MRes) -> Program<Int> {
        let mut p = scaled();
        p.families.push(Family {
            owner: 0,
            units: vec![Scale::Lit(Int::Number)],
        });
        let list = Ty {
            lists: 1,
            base: Base::Measure(1, true),
        };
        p.defs[0].params.push(param(5, ParamKind::List, list));
        p.terms.push(Term::Param(0, 2));
        p.terms.push(Term::Bound(0));
        p.terms.push(Term::MeasLit {
            n: Int::Number,
            family: 1,
            unit: 0,
            own: OwnKind::Static,
            owner: None,
        });
        p.terms.push(Term::Mfold {
            kind: FoldKind::Sum,
            list: 4,
            binder: 0,
            body: 5,
            res,
            zero: Some(6),
        });
        p.binders.push(6);
        p
    }

    #[test]
    fn a_sum_of_measures_keeps_the_elements_family() {
        let p = fold_result(
            folded(0, true, FoldKind::Sum, MRes::Keep(0), true),
            measure(0, true),
        );
        let checked = checked(&p);
        assert!(matches!(
            checked.syns[7].flex,
            Flex::Exact(Base::Measure(0, true))
        ));
        assert!(matches!(checked.origins[7], Origin::One(Sizer::Frame)));
    }

    /// A parameter of a static family, and so an element of a list parameter of one, has
    /// origin `·` (`CORE.md` 6.3), so a fold over them that keeps an element's owner has
    /// origin `·`.
    #[test]
    fn a_kept_sum_over_measures_of_a_static_family_has_no_owner() {
        let mut p = summed(MRes::Keep(0));
        p.defs[0].results.push(result(4, measure(1, true), 7));
        let checked = checked(&p);
        assert!(matches!(checked.origins[5], Origin::Static));
        assert!(matches!(checked.origins[7], Origin::Static));
    }

    /// The body of a fold is ranked at its own type (`LemmaCore.Bnd.mfold`): a loose sum
    /// of sized elements, of origin several, is accepted and ranked above its list. The
    /// list `ms` (rank 0) is bounded at 1, so the sum `s` has rank 2; `m` is raised above
    /// the scale `x` of its family's unit 1, and `r = 5 unit1` reads `x`.
    #[test]
    fn a_loose_sum_of_sized_measures_is_accepted_and_ranked() {
        let mut p = summed(MRes::Loose(0));
        p.defs[0].results.push(result(4, measure(1, false), 7));
        let checked = checked(&p);
        assert_eq!(checked.ranks.params[0], vec![0, 2, 0]);
        assert_eq!(checked.ranks.results[0], vec![2, 2]);
    }

    /// A sum whose body vetoes is a measure of its zero's family: `t = sum(ms, y. veto)`,
    /// kept and loose.
    #[test]
    fn a_sum_whose_body_vetoes_has_its_zeros_family() {
        for (res, sized) in [(MRes::Keep(0), true), (MRes::Loose(0), false)] {
            let mut p = summed(res);
            p.terms[5] = Term::Veto(None);
            p.defs[0].results.push(result(4, measure(1, sized), 7));
            let checked = checked(&p);
            assert!(matches!(
                checked.syns[7].flex,
                Flex::Exact(Base::Measure(1, _))
            ));
        }
    }

    /// The zero of an empty sum is the literal in the family's fallback unit (`CORE.md`
    /// 7.10): `summed` in a family whose units have the literal scales of a number other
    /// than 1 and of 1, so its fallback unit is unit 1, the one whose literal scale is 1.
    #[test]
    fn the_zero_of_an_empty_sum_is_in_the_fallback_unit() {
        let mut p = summed(MRes::Keep(0));
        p.families[1].units = vec![Scale::Lit(Int::Number), Scale::Lit(Int::One)];
        p.defs[0].results.push(result(4, measure(1, true), 7));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::ZeroUnit));
        assert!(matches!(rejection.site, Site::Term(6)));
        p.terms[6] = Term::MeasLit {
            n: Int::Number,
            family: 1,
            unit: 1,
            own: OwnKind::Static,
            owner: None,
        };
        checked(&p);
    }

    /// Without a unit whose literal scale is 1, the fallback unit is the first unit with a
    /// literal scale: in a family whose units have the scale `x` and the literal scale of a
    /// number other than 1 it is unit 1, so a zero sized by `d` in the dynamic unit 0 is
    /// rejected.
    #[test]
    fn without_a_unit_of_scale_one_the_fallback_unit_is_the_first_literal_unit() {
        let mut p = summed(MRes::Keep(0));
        p.families[1].units = vec![Scale::Term(0), Scale::Lit(Int::Number)];
        p.terms[6] = Term::MeasLit {
            n: Int::Number,
            family: 1,
            unit: 0,
            own: OwnKind::Frame,
            owner: None,
        };
        p.defs[0].results.push(result(4, measure(1, true), 7));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::ZeroUnit));
        assert!(matches!(rejection.site, Site::Term(6)));
    }

    /// `summed`, with the sum replaced by a `min` or `max` with no zero.
    fn picked(kind: FoldKind, res: MRes) -> Program<Int> {
        let mut p = summed(res);
        p.terms[7] = Term::Mfold {
            kind,
            list: 4,
            binder: 0,
            body: 5,
            res,
            zero: None,
        };
        p
    }

    #[test]
    fn a_max_of_measures_keeps_the_picked_elements_type() {
        let p = fold_result(
            folded(0, true, FoldKind::Max, MRes::Keep(0), false),
            measure(0, true),
        );
        let checked = checked(&p);
        assert!(matches!(
            checked.syns[7].flex,
            Flex::Exact(Base::Measure(0, true))
        ));
    }

    /// A `min` over values of origin several is loose, like `sum` and `avg`: no owner, in
    /// a literal unit, so not sized.
    #[test]
    fn a_loose_min_of_measures_has_no_owner() {
        let mut p = picked(FoldKind::Min, MRes::Loose(0));
        p.defs[0].results.push(result(4, measure(1, false), 7));
        let checked = checked(&p);
        assert_eq!(checked.ranks.results[0], vec![2, 2]);
    }

    #[test]
    fn a_loose_min_of_measures_is_not_sized() {
        let mut p = picked(FoldKind::Min, MRes::Loose(0));
        p.defs[0].results.push(result(4, measure(1, true), 7));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::TypeMismatch));
        assert!(matches!(rejection.site, Site::Result(0, 1)));
    }

    /// A loose result has no owner, so its unit must be literal: unit 1 of family 0 is
    /// scaled by a term.
    #[test]
    fn a_loose_max_in_a_dynamic_unit_is_rejected() {
        let mut p = picked(FoldKind::Max, MRes::Loose(1));
        let list = Ty {
            lists: 1,
            base: Base::Measure(0, true),
        };
        p.defs[0].params[2].ty = list;
        p.defs[0].results.push(result(4, measure(0, false), 7));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::Unsized));
        assert!(matches!(rejection.site, Site::Term(7)));
    }

    #[test]
    fn a_plain_min_of_measures_is_rejected() {
        let mut p = picked(FoldKind::Min, MRes::Plain);
        p.defs[0].results.push(result(4, number(), 7));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::FoldType));
        assert!(matches!(rejection.site, Site::Term(7)));
    }

    #[test]
    fn a_range_of_measures_of_two_families_is_rejected() {
        let mut p = summed(MRes::Keep(0));
        p.terms.push(Term::Mop {
            op: Op::RangeOf,
            operands: vec![1, 6],
            res: MRes::Plain,
            owner: None,
        });
        p.defs[0].results.push(result(4, bool_ty(), 8));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::MeasureMismatch));
        assert!(matches!(rejection.site, Site::Term(8)));
    }

    /// `d.xs` is a list of numbers; term 2 is `t` below, a list operator over `xs` with
    /// binder `y` and body term 1.
    fn over_numbers(body: Term<Int>, t: Term<Int>, ty: Ty) -> Program<Int> {
        let list = Ty {
            lists: 1,
            base: Base::Scalar(ScalarKind::Number),
        };
        Program {
            terms: vec![Term::Param(0, 0), body, t],
            defs: vec![def(
                0,
                vec![param(1, ParamKind::List, list)],
                vec![result(2, ty, 2)],
            )],
            implicits: Vec::new(),
            binders: vec![3],
            names: names(&["d", "xs", "r", "y"]),
            families: Vec::new(),
        }
    }

    fn sorted_by(key: Term<Int>) -> Program<Int> {
        let ty = Ty {
            lists: 1,
            base: Base::Scalar(ScalarKind::Number),
        };
        let sort = Term::Sort {
            list: 0,
            binder: 0,
            body: 1,
            descending: false,
        };
        over_numbers(key, sort, ty)
    }

    fn min_of(body: Term<Int>, ty: Ty) -> Program<Int> {
        let fold = Term::Fold {
            kind: FoldKind::Min,
            list: 0,
            binder: 0,
            body: 1,
            zero: None,
        };
        over_numbers(body, fold, ty)
    }

    #[test]
    fn a_sort_by_a_number_is_accepted() {
        assert!(check(&sorted_by(Term::Bound(0))).is_ok());
    }

    #[test]
    fn a_sort_by_a_veto_is_accepted() {
        assert!(check(&sorted_by(Term::Veto(None))).is_ok());
    }

    #[test]
    fn a_sort_by_a_boolean_is_rejected() {
        let rejection = rejection(&sorted_by(Term::Lit(Lit::Bool(true))));
        assert!(matches!(rejection.reason, Reason::Unordered));
        assert!(matches!(rejection.site, Site::Term(1)));
    }

    #[test]
    fn a_min_of_numbers_is_accepted() {
        assert!(check(&min_of(Term::Bound(0), number())).is_ok());
    }

    #[test]
    fn a_min_of_booleans_is_rejected() {
        let rejection = rejection(&min_of(Term::Lit(Lit::Bool(true)), bool_ty()));
        assert!(matches!(rejection.reason, Reason::Unordered));
        assert!(matches!(rejection.site, Site::Term(1)));
    }

    /// A `min` of vetoes would have every type, ordered or not: its type is not defined.
    #[test]
    fn a_min_of_vetoes_is_rejected() {
        let rejection = rejection(&min_of(Term::Veto(None), number()));
        assert!(matches!(rejection.reason, Reason::Unordered));
        assert!(matches!(rejection.site, Site::Term(1)));
    }

    #[test]
    fn numbers_ratios_dates_and_measures_are_ordered() {
        assert!(ordered_ty(&scalar_ty(ScalarKind::Number)));
        assert!(ordered_ty(&scalar_ty(ScalarKind::Ratio)));
        assert!(ordered_ty(&scalar_ty(ScalarKind::Date)));
        assert!(ordered_ty(&measure(0, false)));
        assert!(!ordered_ty(&scalar_ty(ScalarKind::Time)));
        assert!(!ordered_ty(&scalar_ty(ScalarKind::Text)));
        assert!(!ordered_ty(&scalar_ty(ScalarKind::NumberRange)));
        assert!(!ordered_ty(&bool_ty()));
        assert!(!ordered_ty(&Ty {
            lists: 1,
            base: Base::Scalar(ScalarKind::Number),
        }));
    }

    #[test]
    fn a_conversion_across_families_is_rejected() {
        let mut p = scaled();
        p.families.push(Family {
            owner: 0,
            units: vec![Scale::Lit(Int::Number)],
        });
        p.terms.push(Term::Conv {
            operand: 1,
            family: 1,
            unit: 0,
            to_num: false,
        });
        p.defs[0].results.push(result(4, measure(1, true), 4));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::MeasureMismatch));
    }

    #[test]
    fn an_operator_outside_its_typing_is_rejected() {
        let mut p = price_and_order();
        p.terms[1] = Term::Lit(Lit::Scalar(Int::Date));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OperatorType));
        assert!(matches!(rejection.site, Site::Term(2)));
    }

    fn checked(p: &Program<Int>) -> Checked {
        match check(p) {
            Ok(checked) => checked,
            Err(_) => panic!("the program checks"),
        }
    }

    fn number_lit() -> Term<Int> {
        Term::Lit(Lit::Scalar(Int::Number))
    }

    fn inst(d: DefId) -> Ty {
        Ty {
            lists: 0,
            base: Base::Inst(vec![d]),
        }
    }

    /// `scaled` with a static family 1 owned by `d`, whose one unit has a literal scale.
    fn with_static_family() -> Program<Int> {
        let mut p = scaled();
        p.families.push(Family {
            owner: 0,
            units: vec![Scale::Lit(Int::Number)],
        });
        p
    }

    /* ---------------------------------------------------------- origins */

    fn static_lit() -> Term<Int> {
        Term::MeasLit {
            n: Int::Number,
            family: 1,
            unit: 0,
            own: OwnKind::Static,
            owner: None,
        }
    }

    /// `with_static_family` with `d.k` (parameter 2) a measure of the static family 1, and
    /// in `e` the loose value `v = (5 unit0) * 2` of family 1 (term 6).
    fn static_param() -> Program<Int> {
        let mut p = with_static_family();
        p.defs[0]
            .params
            .push(param(6, ParamKind::Scalar, measure(1, true)));
        p.terms.push(static_lit());
        p.terms.push(number_lit());
        p.terms.push(Term::Mop {
            op: Op::Mul,
            operands: vec![4, 5],
            res: MRes::Loose(0),
            owner: None,
        });
        p
    }

    /// A parameter of a static family has origin `·` (`CORE.md` 6.3).
    #[test]
    fn a_parameter_of_a_static_family_has_no_owner() {
        let mut p = static_param();
        p.terms.push(Term::Param(0, 2));
        p.defs[0].results.push(result(6, measure(1, true), 7));
        let checked = checked(&p);
        assert!(matches!(checked.origins[7], Origin::Static));
    }

    #[test]
    fn a_static_argument_binds_a_parameter_of_a_static_family() {
        let mut p = static_param();
        p.terms.push(Term::Apply {
            def: 0,
            name: 6,
            args: vec![(2, 4)],
            provides: Vec::new(),
            callees: Vec::new(),
        });
        p.defs[1].results.push(result(1, inst(0), 7));
        assert!(check(&p).is_ok());
    }

    /// A loose argument has origin `several`, which a parameter of origin `·` does not
    /// take (`LemmaCore.BindL`): a value of a static family is static.
    #[test]
    fn a_loose_argument_of_a_parameter_of_a_static_family_is_rejected() {
        let mut p = static_param();
        p.defs[0].params[2].ty = measure(1, false);
        p.terms.push(Term::Apply {
            def: 0,
            name: 6,
            args: vec![(2, 6)],
            provides: Vec::new(),
            callees: Vec::new(),
        });
        p.defs[1].results.push(result(1, inst(0), 7));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OriginMismatch));
        assert!(matches!(rejection.site, Site::Term(6)));
    }

    /// A plain veto binds every parameter (`LemmaCore.Og.apply`): here `m` of origin
    /// `self`, in `e.s = d(m = veto).x`.
    #[test]
    fn a_veto_argument_binds_a_parameter_of_origin_self() {
        let mut p = scaled();
        p.terms[2] = Term::Veto(None);
        p.terms[3] = Term::Apply {
            def: 0,
            name: 6,
            args: vec![(1, 2)],
            provides: Vec::new(),
            callees: Vec::new(),
        };
        p.terms.push(Term::Project(3, 1));
        p.defs[1].results[0].body = 4;
        assert!(check(&p).is_ok());
    }

    /// A read of a result whose body is a veto has every origin (`LemmaCore.Og.resultFlat`),
    /// so it is not `several` in a family without a literal unit: `d.s = veto`, `d.t = d.s`.
    #[test]
    fn a_read_of_a_vetoing_result_has_every_origin() {
        let mut p = scaled();
        p.families.push(Family {
            owner: 0,
            units: vec![Scale::Term(0)],
        });
        p.terms.push(Term::Veto(None));
        p.terms.push(Term::Result(0, 1));
        p.defs[0].results.push(result(4, measure(1, true), 4));
        p.defs[0].results.push(result(5, measure(1, true), 5));
        let checked = checked(&p);
        assert!(matches!(checked.origins[5], Origin::Any));
    }

    /// A projection of a result whose body is a veto has every origin too (a veto
    /// satisfies every claim), so it is not `several` in a family without a literal unit:
    /// `d.s = veto`, `e.t = d(...).s`.
    #[test]
    fn a_projection_of_a_vetoing_result_has_every_origin() {
        let mut p = scaled();
        p.families.push(Family {
            owner: 0,
            units: vec![Scale::Term(0)],
        });
        p.names.push("t".to_string());
        p.terms.push(Term::Veto(None));
        p.terms.push(Term::Project(2, 4));
        p.defs[0].results.push(result(4, measure(1, true), 4));
        p.defs[1].results.push(result(7, measure(1, true), 5));
        let checked = checked(&p);
        assert!(matches!(checked.origins[5], Origin::Any));
    }

    /// A list of a parameter of a static family and a loose value of that family joins
    /// two origins without an owner: loose `several` (`LemmaCore.OWeak.dotSeveral`).
    #[test]
    fn a_join_of_a_static_and_a_loose_value_is_loose() {
        let mut p = static_param();
        p.terms.push(Term::Param(0, 2));
        p.terms.push(Term::ListLit(vec![6, 7]));
        let list = Ty {
            lists: 1,
            base: Base::Measure(1, false),
        };
        p.defs[0].params[2].ty = measure(1, false);
        p.defs[0].results.push(result(6, list, 8));
        let checked = checked(&p);
        assert!(matches!(checked.origins[8], Origin::Loose));
    }

    /// A literal sized by the instance it binds is for a parameter of origin `self`, not
    /// for one of a static family, whose literal has no owner.
    #[test]
    fn a_literal_sized_by_its_callee_for_a_parameter_of_a_static_family_is_rejected() {
        let mut p = static_param();
        p.terms.push(Term::Apply {
            def: 0,
            name: 6,
            args: Vec::new(),
            provides: Vec::new(),
            callees: vec![CalleeLit {
                param: 2,
                n: Int::Number,
                family: 1,
                unit: 0,
            }],
        });
        p.defs[1].results.push(result(1, inst(0), 7));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OriginMismatch));
        assert!(matches!(rejection.site, Site::Term(7)));
    }

    /// A kept operation on a loose operand would yield a value of origin `several` in
    /// every family, a static one included.
    #[test]
    fn a_kept_operation_on_a_loose_operand_of_a_static_family_is_rejected() {
        let mut p = static_param();
        p.terms.push(Term::Mop {
            op: Op::Add,
            operands: vec![6, 6],
            res: MRes::Keep(0),
            owner: None,
        });
        p.defs[1].results.push(result(1, measure(1, false), 7));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::KeptSeveral));
        assert!(matches!(rejection.site, Site::Term(7)));
    }

    /// A choice between a literal sized by `d`'s own instance and one without an owner
    /// has origin `several` with an owner, in a static family too.
    #[test]
    fn an_owned_measure_of_several_origins_of_a_static_family_is_rejected() {
        let mut p = with_static_family();
        p.terms.push(static_lit());
        p.terms.push(Term::MeasLit {
            n: Int::Number,
            family: 1,
            unit: 0,
            own: OwnKind::Frame,
            owner: None,
        });
        p.terms.push(Term::Lit(Lit::Bool(true)));
        p.terms.push(Term::Choose {
            default: 4,
            branches: vec![(6, 5)],
        });
        p.defs[0].results.push(result(6, measure(1, true), 7));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OwnedSeveral));
        assert!(matches!(rejection.site, Site::Term(7)));
    }

    /// A literal without an owner in a unit with a literal scale of a dynamic family is
    /// unsized and loose (`LemmaCore.Typed.measLitLoose`).
    #[test]
    fn a_literal_without_an_owner_of_a_dynamic_family_is_loose() {
        let mut p = scaled();
        p.terms.push(Term::MeasLit {
            n: Int::Number,
            family: 0,
            unit: 0,
            own: OwnKind::Static,
            owner: None,
        });
        p.defs[1].results.push(result(1, measure(0, false), 4));
        let checked = checked(&p);
        assert!(matches!(
            checked.syns[4].flex,
            Flex::Exact(Base::Measure(0, false))
        ));
        assert!(matches!(checked.origins[4], Origin::Loose));
    }

    #[test]
    fn a_literal_without_an_owner_in_a_dynamic_unit_is_rejected() {
        let mut p = scaled();
        p.terms.push(Term::MeasLit {
            n: Int::Number,
            family: 0,
            unit: 1,
            own: OwnKind::Static,
            owner: None,
        });
        p.defs[1].results.push(result(1, measure(0, false), 4));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OwnerMismatch));
        assert!(matches!(rejection.site, Site::Term(4)));
    }

    /// The global `?k` of a measure of the static family 1 is read at `·`, so its
    /// binding has no owner: a literal sized by an application of `d` does not bind it.
    #[test]
    fn a_global_measure_of_a_static_family_bound_to_an_owned_value_is_rejected() {
        let mut p = with_static_family();
        p.terms.push(Term::Apply {
            def: 0,
            name: 6,
            args: Vec::new(),
            provides: Vec::new(),
            callees: Vec::new(),
        });
        p.terms.push(Term::MeasLit {
            n: Int::Number,
            family: 1,
            unit: 0,
            own: OwnKind::Term,
            owner: Some(4),
        });
        p.implicits.push(Implicit {
            root: RootBinding::Global(5),
            ty: measure(1, true),
        });
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OriginMismatch));
        assert!(matches!(rejection.site, Site::Implicit(0)));
    }

    #[test]
    fn a_measure_parameter_of_a_family_another_definition_owns_needs_an_origin() {
        let mut p = scaled();
        p.defs[1]
            .params
            .push(param(6, ParamKind::Scalar, measure(0, true)));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OwnerMismatch));
        assert!(matches!(rejection.site, Site::Param(1, 0)));
    }

    #[test]
    fn a_parameter_that_is_not_a_measure_has_no_origin() {
        let mut p = scaled();
        p.defs[0].params[0].origin = Some(2);
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OwnerMismatch));
        assert!(matches!(rejection.site, Site::Param(0, 0)));
    }

    #[test]
    fn an_origin_must_be_an_instance_of_the_familys_owner() {
        let mut p = with_static_family();
        p.terms.push(number_lit());
        let mut q = param(6, ParamKind::Scalar, measure(1, true));
        q.origin = Some(4);
        p.defs[1].params.push(q);
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::TypeMismatch));
        assert!(matches!(rejection.site, Site::Param(1, 0)));
    }

    /// `e` has `w`, an instance of `d`, and `q`, a measure of `d`'s static family 1
    /// whose origin is `w`: `q` is ranked above its origin (`LemmaCore.Ranked.origins`).
    #[test]
    fn a_measure_parameter_is_ranked_above_its_origin() {
        let mut p = with_static_family();
        p.terms.push(Term::Param(1, 0));
        let mut q = param(6, ParamKind::Scalar, measure(1, true));
        q.origin = Some(4);
        p.defs[1].params.push(param(5, ParamKind::Scalar, inst(0)));
        p.defs[1].params.push(q);
        let checked = checked(&p);
        assert_eq!(checked.ranks.params[1], vec![0, 1]);
        assert_eq!(checked.needs[4], 1);
    }

    #[test]
    fn a_measure_parameter_of_an_unknown_family_is_rejected() {
        let mut p = scaled();
        p.defs[1]
            .params
            .push(param(6, ParamKind::Scalar, measure(7, true)));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::UnknownFamily));
        assert!(matches!(rejection.site, Site::Param(1, 0)));
    }

    /* ---------------------------------------------------------- fresh results */

    /// `d.f = (5 unit1) * 2` into `family`'s `unit`, with an owner of kind `own`.
    fn fresh_in_d(
        family: FamilyId,
        unit: usize,
        own: OwnKind,
        owner: Option<TermId>,
    ) -> Program<Int> {
        let mut p = with_static_family();
        p.terms.push(number_lit());
        p.terms.push(Term::Mop {
            op: Op::Mul,
            operands: vec![1, 4],
            res: MRes::Fresh(family, unit, own),
            owner,
        });
        p.defs[0].results.push(result(6, measure(family, true), 5));
        p
    }

    /// `e.f = (2 * 2 into unit 1 of d's family 0, sized by the instance owner) in unit0`:
    /// a number, since a result sized by the application is not sized by a member of `e`.
    fn fresh_in_e(own: OwnKind, owner: Option<TermId>) -> Program<Int> {
        let mut p = scaled();
        p.terms.push(number_lit());
        p.terms.push(Term::Mop {
            op: Op::Mul,
            operands: vec![4, 4],
            res: MRes::Fresh(0, 1, own),
            owner,
        });
        p.terms.push(Term::Conv {
            operand: 5,
            family: 0,
            unit: 0,
            to_num: true,
        });
        p.defs[1].results.push(result(6, number(), 6));
        p
    }

    #[test]
    fn a_product_into_a_static_family_has_no_owner() {
        let checked = checked(&fresh_in_d(1, 0, OwnKind::Static, None));
        assert!(matches!(
            checked.syns[5].flex,
            Flex::Exact(Base::Measure(1, true))
        ));
    }

    #[test]
    fn a_static_owner_of_a_dynamic_family_is_rejected() {
        let rejection = rejection(&fresh_in_d(0, 1, OwnKind::Static, None));
        assert!(matches!(rejection.reason, Reason::OwnerMismatch));
        assert!(matches!(rejection.site, Site::Term(5)));
    }

    #[test]
    fn a_static_owner_has_no_owner_term() {
        let rejection = rejection(&fresh_in_d(1, 0, OwnKind::Static, Some(4)));
        assert!(matches!(rejection.reason, Reason::OwnerMismatch));
        assert!(matches!(rejection.site, Site::Term(5)));
    }

    #[test]
    fn a_product_sized_by_the_frame_is_ranked_above_its_scale() {
        let checked = checked(&fresh_in_d(0, 1, OwnKind::Frame, None));
        assert!(matches!(
            checked.syns[5].flex,
            Flex::Exact(Base::Measure(0, true))
        ));
        // The operand `5 unit1` reads the scale of unit 1, ranked 1.
        assert_eq!(checked.needs[5], 2);
        assert_eq!(checked.ranks.results[0][1], 2);
    }

    #[test]
    fn a_frame_owner_has_no_owner_term() {
        let rejection = rejection(&fresh_in_d(0, 1, OwnKind::Frame, Some(4)));
        assert!(matches!(rejection.reason, Reason::OwnerMismatch));
        assert!(matches!(rejection.site, Site::Term(5)));
    }

    #[test]
    fn a_product_sized_by_the_frame_reads_the_familys_owner() {
        let rejection = rejection(&fresh_in_e(OwnKind::Frame, None));
        assert!(matches!(rejection.reason, Reason::WrongOwner));
        assert!(matches!(rejection.site, Site::Result(1, 1)));
    }

    #[test]
    fn a_product_sized_by_a_term_of_the_familys_owner_is_accepted() {
        let checked = checked(&fresh_in_e(OwnKind::Term, Some(2)));
        assert!(matches!(
            checked.syns[5].flex,
            Flex::Exact(Base::Measure(0, true))
        ));
    }

    #[test]
    fn a_product_sized_by_a_term_needs_the_term() {
        let rejection = rejection(&fresh_in_e(OwnKind::Term, None));
        assert!(matches!(rejection.reason, Reason::OwnerMismatch));
        assert!(matches!(rejection.site, Site::Term(5)));
    }

    #[test]
    fn a_product_sized_by_a_term_needs_an_instance_of_the_familys_owner() {
        let rejection = rejection(&fresh_in_e(OwnKind::Term, Some(4)));
        assert!(matches!(rejection.reason, Reason::TypeMismatch));
        assert!(matches!(rejection.site, Site::Term(4)));
    }

    /* ---------------------------------------------------------- folds */

    /// `d.ms` is a list of measures of `family` (sized or not); `fold(ms, y. y)` of
    /// `kind` with `res`, and the zero `0 unit0` of the family if `with_zero`.
    fn folded(
        family: FamilyId,
        sized: bool,
        kind: FoldKind,
        res: MRes,
        with_zero: bool,
    ) -> Program<Int> {
        let mut p = with_static_family();
        let list = Ty {
            lists: 1,
            base: Base::Measure(family, sized),
        };
        p.defs[0].params.push(param(6, ParamKind::List, list));
        p.terms.push(Term::Param(0, 2));
        p.terms.push(Term::Bound(0));
        let own = if family == 1 || matches!(res, MRes::Loose(_)) {
            OwnKind::Static
        } else {
            OwnKind::Frame
        };
        p.terms.push(Term::MeasLit {
            n: Int::Number,
            family,
            unit: 0,
            own,
            owner: None,
        });
        p.terms.push(Term::Mfold {
            kind,
            list: 4,
            binder: 0,
            body: 5,
            res,
            zero: if with_zero { Some(6) } else { None },
        });
        p.binders.push(6);
        p
    }

    fn fold_result(mut p: Program<Int>, ty: Ty) -> Program<Int> {
        p.defs[0].results.push(result(4, ty, 7));
        p
    }

    #[test]
    fn min_max_and_avg_of_measures_keep_the_elements_family() {
        for kind in [FoldKind::Min, FoldKind::Max, FoldKind::Avg] {
            let p = fold_result(
                folded(0, true, kind, MRes::Keep(0), false),
                measure(0, true),
            );
            let checked = checked(&p);
            assert!(matches!(
                checked.syns[7].flex,
                Flex::Exact(Base::Measure(0, true))
            ));
        }
    }

    #[test]
    fn min_max_and_avg_of_measures_have_no_zero() {
        for kind in [FoldKind::Min, FoldKind::Max, FoldKind::Avg] {
            let p = fold_result(folded(1, true, kind, MRes::Keep(0), true), measure(1, true));
            let rejection = rejection(&p);
            assert!(matches!(rejection.reason, Reason::FoldType));
            assert!(matches!(rejection.site, Site::Term(7)));
        }
    }

    #[test]
    fn a_sum_of_measures_needs_its_zero() {
        let p = fold_result(
            folded(1, true, FoldKind::Sum, MRes::Keep(0), false),
            measure(1, true),
        );
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::FoldType));
        assert!(matches!(rejection.site, Site::Term(7)));
    }

    #[test]
    fn a_loose_sum_and_avg_are_in_a_literal_unit() {
        for (kind, zero) in [(FoldKind::Sum, true), (FoldKind::Avg, false)] {
            let p = fold_result(
                folded(0, false, kind, MRes::Loose(0), zero),
                measure(0, false),
            );
            let checked = checked(&p);
            assert!(matches!(
                checked.syns[7].flex,
                Flex::Exact(Base::Measure(0, false))
            ));
        }
    }

    #[test]
    fn a_loose_sum_or_avg_in_a_dynamic_unit_is_rejected() {
        for (kind, zero) in [(FoldKind::Sum, true), (FoldKind::Avg, false)] {
            let p = fold_result(
                folded(0, false, kind, MRes::Loose(1), zero),
                measure(0, false),
            );
            let rejection = rejection(&p);
            assert!(matches!(rejection.reason, Reason::Unsized));
            assert!(matches!(rejection.site, Site::Term(7)));
        }
    }

    /// `d.a` and `d.b` are measures of family 0 that may have no owner; `a + b` with
    /// `res`.
    fn loose_sum(res: MRes) -> Program<Int> {
        let mut p = scaled();
        p.defs[0]
            .params
            .push(param(6, ParamKind::Scalar, measure(0, false)));
        p.terms.push(Term::Param(0, 2));
        p.terms.push(Term::Mop {
            op: Op::Add,
            operands: vec![4, 4],
            res,
            owner: None,
        });
        p.defs[0].results.push(result(4, measure(0, false), 5));
        p
    }

    #[test]
    fn a_loose_sum_of_two_measures_is_in_a_literal_unit() {
        let checked = checked(&loose_sum(MRes::Loose(0)));
        assert!(matches!(
            checked.syns[5].flex,
            Flex::Exact(Base::Measure(0, false))
        ));
    }

    #[test]
    fn a_loose_sum_of_two_measures_in_a_dynamic_unit_is_rejected() {
        let rejection = rejection(&loose_sum(MRes::Loose(1)));
        assert!(matches!(rejection.reason, Reason::Unsized));
        assert!(matches!(rejection.site, Site::Term(5)));
    }

    /* ---------------------------------------------------------- measure ranks */

    #[test]
    fn a_measure_parameter_is_raised_above_its_dynamic_scales() {
        let p = scaled();
        let mut ranks = zero_ranks(&p);
        ranks.scales[0][1] = 3;
        let st = Raise {
            next: zero_ranks(&p),
            failed: None,
        };
        let raised = raise_measure(st, &p, 0, 1, &ranks);
        assert_eq!(raised.next.params[0][1], 4);
        assert!(matches!(raised.failed, Some(Site::Param(0, 1))));
        // Unit 0 has a literal scale; the number parameter reads no scale.
        let st = Raise {
            next: zero_ranks(&p),
            failed: None,
        };
        let raised = raise_measure(st, &p, 0, 0, &ranks);
        assert_eq!(raised.next.params[0], vec![0, 0]);
        assert!(raised.failed.is_none());
    }

    #[test]
    fn a_measure_parameter_above_the_largest_rank_fails() {
        let p = scaled();
        let mut ranks = zero_ranks(&p);
        ranks.scales[0][1] = usize::MAX;
        ranks.params[0][1] = usize::MAX;
        let st = Raise {
            next: zero_ranks(&p),
            failed: None,
        };
        let raised = raise_measure(st, &p, 0, 1, &ranks);
        assert_eq!(raised.next.params[0][1], 0);
        assert!(matches!(raised.failed, Some(Site::Param(0, 1))));
        let st = Raise {
            next: zero_ranks(&p),
            failed: None,
        };
        let raised = raise_above(st, 0, 1, usize::MAX - 1, &ranks);
        assert_eq!(raised.next.params[0][1], usize::MAX);
        assert!(raised.failed.is_none());
    }

    /// `d.n` a number, `d.m1` a measure of family 0 whose one unit has the scale `n`;
    /// family `k` (from 1) has the scale `m_k in unit0` and `d.m_(k+1)` is a measure of
    /// it. Each scale is above the measure it reads and each measure above its scale,
    /// with no term between a scale and the measure of its family: the chain has
    /// `2 * links + 2` members and `2 * links + 1` terms.
    fn scale_chain(links: usize) -> Program<Int> {
        let mut terms = vec![Term::Param(0, 0)];
        let mut params = vec![
            param(1, ParamKind::Scalar, number()),
            param(2, ParamKind::Scalar, measure(0, true)),
        ];
        let mut families = vec![Family {
            owner: 0,
            units: vec![Scale::Term(0)],
        }];
        let mut k = 0;
        while k < links {
            terms.push(Term::Param(0, k + 1));
            terms.push(Term::Conv {
                operand: terms.len() - 1,
                family: k,
                unit: 0,
                to_num: true,
            });
            families.push(Family {
                owner: 0,
                units: vec![Scale::Term(terms.len() - 1)],
            });
            params.push(param(2, ParamKind::Scalar, measure(k + 1, true)));
            k += 1;
        }
        Program {
            terms,
            defs: vec![def(0, params, Vec::new())],
            implicits: Vec::new(),
            binders: Vec::new(),
            names: names(&["d", "n", "m"]),
            families,
        }
    }

    #[test]
    fn a_measure_parameter_of_a_family_scaled_by_a_parameter_is_ranked() {
        let p = scale_chain(0);
        assert_eq!(p.terms.len(), 1);
        let checked = checked(&p);
        assert_eq!(checked.ranks.params, vec![vec![0, 2]]);
        assert_eq!(checked.ranks.scales, vec![vec![1]]);
    }

    #[test]
    fn a_chain_of_scales_longer_than_the_terms_is_ranked() {
        let p = scale_chain(2);
        assert_eq!(p.terms.len(), 5);
        let checked = checked(&p);
        assert_eq!(checked.ranks.params, vec![vec![0, 2, 4, 6]]);
        assert_eq!(checked.ranks.scales, vec![vec![1], vec![3], vec![5]]);
    }

    /* ---------------------------------------------------------- unknown and not a number */

    fn lit_in(family: FamilyId, unit: usize, n: Int) -> Program<Int> {
        let mut p = scaled();
        p.terms.push(Term::MeasLit {
            n,
            family,
            unit,
            own: OwnKind::Frame,
            owner: None,
        });
        p.defs[0].results.push(result(6, measure(0, true), 4));
        p
    }

    #[test]
    fn a_literal_of_an_unknown_family_is_rejected() {
        let rejection = rejection(&lit_in(5, 0, Int::Number));
        assert!(matches!(rejection.reason, Reason::UnknownFamily));
        assert!(matches!(rejection.site, Site::Term(4)));
    }

    #[test]
    fn a_literal_in_an_unknown_unit_is_rejected() {
        let rejection = rejection(&lit_in(0, 2, Int::Number));
        assert!(matches!(rejection.reason, Reason::UnknownUnit));
        assert!(matches!(rejection.site, Site::Term(4)));
    }

    #[test]
    fn a_measure_literal_that_is_not_a_number_is_rejected() {
        let rejection = rejection(&lit_in(0, 0, Int::Date));
        assert!(matches!(rejection.reason, Reason::NotANumber));
        assert!(matches!(rejection.site, Site::Term(4)));
    }

    #[test]
    fn a_literal_scale_that_is_not_a_number_is_rejected() {
        let mut p = scaled();
        p.families[0].units[0] = Scale::Lit(Int::Date);
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::NotANumber));
        assert!(matches!(rejection.site, Site::Scale(0, 0)));
    }

    /* ---------------------------------------------------------- origin checks */

    /// A literal of family 0 in `unit`, sized by the instance the term `owner` evaluates to.
    fn owned_lit(unit: usize, owner: TermId) -> Term<Int> {
        Term::MeasLit {
            n: Int::Number,
            family: 0,
            unit,
            own: OwnKind::Term,
            owner: Some(owner),
        }
    }

    fn is_path(o: &Origin, base: TermId, fields: &[NameId]) -> bool {
        match o {
            Origin::One(Sizer::Path(pa)) => pa.base == base && pa.fields == fields,
            Origin::Any
            | Origin::Static
            | Origin::One(Sizer::Frame)
            | Origin::Several
            | Origin::Loose
            | Origin::Inst => false,
        }
    }

    /// `scaled`, where `e` has the instances `w` and `v` of `d` (terms 4 and 5), and the
    /// literals `5 unit1` and `5 unit0` sized by `w` (terms 6 and 7) and `5 unit1` sized
    /// by `v` (term 8). `g` has the instance `k` (term 9) and `q`, a measure of `d`'s
    /// family sized by `k`.
    fn sized_by_paths() -> Program<Int> {
        let mut p = scaled();
        p.defs[1].params.push(param(6, ParamKind::Scalar, inst(0)));
        p.defs[1].params.push(param(1, ParamKind::Scalar, inst(0)));
        p.terms.push(Term::Param(1, 0));
        p.terms.push(Term::Param(1, 1));
        p.terms.push(owned_lit(1, 4));
        p.terms.push(owned_lit(0, 4));
        p.terms.push(owned_lit(1, 5));
        p.terms.push(Term::Param(2, 0));
        let mut q = param(5, ParamKind::Scalar, measure(0, true));
        q.origin = Some(9);
        p.defs.push(def(
            4,
            vec![param(6, ParamKind::Scalar, inst(0)), q],
            Vec::new(),
        ));
        p
    }

    /// `g(k = w, q = arg)` in `e`.
    fn apply_g(mut p: Program<Int>, arg: TermId) -> Program<Int> {
        p.terms.push(Term::Apply {
            def: 2,
            name: 4,
            args: vec![(0, 4), (1, arg)],
            provides: Vec::new(),
            callees: Vec::new(),
        });
        p
    }

    #[test]
    fn a_projection_lifts_the_fields_own_instance_to_the_record() {
        let mut p = scaled();
        p.terms.push(Term::Project(2, 2));
        p.terms.push(Term::Conv {
            operand: 4,
            family: 0,
            unit: 0,
            to_num: true,
        });
        p.defs[1].results.push(result(1, number(), 5));
        let checked = checked(&p);
        // `e.x = d(...).r in unit0`: `r` is sized by `d`'s own instance, so `d(...).r` by
        // the application.
        assert!(matches!(checked.origins[1], Origin::One(Sizer::Frame)));
        assert!(is_path(&checked.origins[4], 2, &[]));
    }

    /// `e.s = d(...).r`: a result sized by the application, which is not a member of
    /// `e`, keeps an owner no member names (`LemmaCore.OrigOK.res_measured`).
    #[test]
    fn a_result_sized_by_a_term_that_is_not_a_member_is_rejected() {
        let mut p = scaled();
        p.terms.push(Term::Project(2, 2));
        p.defs[1].results.push(result(1, measure(0, true), 4));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OwnedSeveral));
        assert!(matches!(rejection.site, Site::Result(1, 1)));
    }

    #[test]
    fn an_argument_sized_by_the_parameter_it_reads_is_accepted() {
        let p = apply_g(sized_by_paths(), 6);
        let checked = checked(&p);
        assert!(is_path(&checked.origins[6], 4, &[]));
        assert!(matches!(checked.origins[10], Origin::Inst));
    }

    /// `g(k = w, q = 5 unit1)` with the literal sized by another node (term 10) of `e`'s
    /// parameter `w`: the same term, so the same origin.
    #[test]
    fn an_argument_sized_by_another_node_of_the_same_parameter_is_accepted() {
        let mut p = sized_by_paths();
        p.terms.push(Term::Param(1, 0));
        p.terms.push(owned_lit(1, 10));
        let checked = checked(&apply_g(p, 11));
        assert!(is_path(&checked.origins[11], 10, &[]));
    }

    #[test]
    fn an_argument_of_another_origin_than_its_parameter_is_rejected() {
        let p = apply_g(sized_by_paths(), 8);
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OriginMismatch));
        assert!(matches!(rejection.site, Site::Term(8)));
    }

    #[test]
    fn an_argument_of_a_parameter_sized_by_its_definition_is_rejected() {
        let mut p = sized_by_paths();
        p.terms.push(Term::Apply {
            def: 0,
            name: 6,
            args: vec![(1, 6)],
            provides: Vec::new(),
            callees: Vec::new(),
        });
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OriginMismatch));
        assert!(matches!(rejection.site, Site::Term(6)));
    }

    #[test]
    fn a_literal_sized_by_the_instance_it_binds_needs_a_parameter_of_its_own_family() {
        let mut p = sized_by_paths();
        p.defs[0].params.push(param(6, ParamKind::Scalar, inst(0)));
        p.terms.push(Term::Param(0, 2));
        p.defs[0].params[1].origin = Some(10);
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OriginMismatch));
        assert!(matches!(rejection.site, Site::Term(2)));
    }

    /// `g.q` defaults to a literal sized by `g`'s instance `k` (term 9), or by `g`'s
    /// other instance `j` (term 10).
    fn defaulted(owner: TermId) -> Program<Int> {
        let mut p = sized_by_paths();
        p.defs[2].params.push(param(1, ParamKind::Scalar, inst(0)));
        p.terms.push(Term::Param(2, 2));
        p.terms.push(owned_lit(1, owner));
        p.defs[2].params[1].default = Some(11);
        p
    }

    #[test]
    fn a_default_of_its_parameters_origin_is_accepted() {
        assert!(check(&defaulted(9)).is_ok());
    }

    #[test]
    fn a_default_of_another_origin_than_its_parameter_is_rejected() {
        let rejection = rejection(&defaulted(10));
        assert!(matches!(rejection.reason, Reason::OriginMismatch));
        assert!(matches!(rejection.site, Site::Param(2, 1)));
    }

    #[test]
    fn an_origin_that_is_not_a_member_is_rejected() {
        let mut p = sized_by_paths();
        p.terms.push(Term::Apply {
            def: 0,
            name: 6,
            args: Vec::new(),
            provides: Vec::new(),
            callees: Vec::new(),
        });
        p.defs[2].params[1].origin = Some(10);
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OriginNotLocal));
        assert!(matches!(rejection.site, Site::Param(2, 1)));
    }

    /// `scaled` with the global `?m` (term 4 its root, term 5 its read) of a measure of
    /// `family`, and `d.u = ?m` (or `?m` as `unit` of family 0 when `conv`).
    fn read_global(family: FamilyId, conv: Option<usize>) -> Program<Int> {
        let mut p = scaled();
        p.terms.push(Term::Veto(None));
        p.terms.push(Term::Implicit(0));
        p.implicits.push(Implicit {
            root: RootBinding::Global(4),
            ty: measure(family, true),
        });
        match conv {
            Some(unit) => {
                p.terms.push(Term::Conv {
                    operand: 5,
                    family: 0,
                    unit,
                    to_num: false,
                });
                p.defs[0].results.push(result(6, measure(0, true), 6));
            }
            None => p.defs[0].results.push(result(6, measure(family, true), 5)),
        }
        p
    }

    #[test]
    fn a_measure_of_several_origins_in_a_family_without_a_literal_unit_is_rejected() {
        let mut p = read_global(1, None);
        p.families.push(Family {
            owner: 0,
            units: vec![Scale::Term(0)],
        });
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::NoLiteralUnit));
        assert!(matches!(rejection.site, Site::Term(5)));
    }

    /// A global measure of a dynamic family is not sized by an instance of the scope: it
    /// is read loose (`LemmaCore.implOT`), and its binding must have no owner.
    #[test]
    fn a_global_measure_of_a_dynamic_family_is_read_loose() {
        let checked = checked(&read_global(0, None));
        assert!(matches!(checked.origins[5], Origin::Loose));
    }

    #[test]
    fn a_global_measure_of_a_dynamic_family_bound_to_an_owned_value_is_rejected() {
        let mut p = read_global(0, None);
        p.terms.push(Term::Apply {
            def: 0,
            name: 6,
            args: Vec::new(),
            provides: Vec::new(),
            callees: Vec::new(),
        });
        p.terms.push(owned_lit(1, 6));
        p.implicits[0].root = RootBinding::Global(7);
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OriginMismatch));
        assert!(matches!(rejection.site, Site::Implicit(0)));
    }

    #[test]
    fn a_global_measure_of_a_static_family_is_accepted() {
        let mut p = read_global(1, None);
        p.families.push(Family {
            owner: 0,
            units: vec![Scale::Lit(Int::Number)],
        });
        let checked = checked(&p);
        assert!(matches!(checked.origins[5], Origin::Static));
    }

    #[test]
    fn a_loose_measure_of_several_origins_is_accepted() {
        let checked = checked(&loose_sum(MRes::Loose(0)));
        assert!(matches!(checked.origins[5], Origin::Loose));
    }

    #[test]
    fn a_conversion_of_several_origins_to_a_dynamic_unit_is_rejected() {
        let mut p = loose_sum(MRes::Loose(0));
        p.terms.push(Term::Conv {
            operand: 5,
            family: 0,
            unit: 1,
            to_num: false,
        });
        p.defs[0].results.push(result(4, measure(0, true), 6));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::Unsized));
        assert!(matches!(rejection.site, Site::Term(6)));
    }

    #[test]
    fn a_conversion_of_a_loose_measure_to_a_literal_unit_is_accepted() {
        let mut p = loose_sum(MRes::Loose(0));
        p.terms.push(Term::Conv {
            operand: 5,
            family: 0,
            unit: 0,
            to_num: false,
        });
        p.defs[0].results.push(result(4, measure(0, false), 6));
        let checked = checked(&p);
        assert!(matches!(checked.origins[6], Origin::Loose));
    }

    #[test]
    fn a_conversion_of_a_global_measure_to_a_literal_unit_is_loose() {
        let checked = checked(&read_global(0, Some(0)));
        assert!(matches!(checked.origins[6], Origin::Loose));
    }

    #[test]
    fn a_conversion_of_a_global_measure_to_a_dynamic_unit_is_rejected() {
        let rejection = rejection(&read_global(0, Some(1)));
        assert!(matches!(rejection.reason, Reason::Unsized));
        assert!(matches!(rejection.site, Site::Term(6)));
    }

    /// `d` has the instance `w` (term 4) and `f = op(5 unit1, step)` keeping the first
    /// operand, with `step` a literal in `unit` sized by `w` (term 5).
    fn kept(op: Op, unit: usize) -> Program<Int> {
        let mut p = scaled();
        p.defs[0].params.push(param(6, ParamKind::Scalar, inst(0)));
        p.terms.push(Term::Param(0, 2));
        p.terms.push(owned_lit(unit, 4));
        p.terms.push(Term::Mop {
            op,
            operands: vec![1, 5],
            res: MRes::Keep(0),
            owner: None,
        });
        p.defs[0].results.push(result(6, measure(0, true), 6));
        p
    }

    #[test]
    fn a_rounding_step_in_a_dynamic_unit_of_another_origin_is_rejected() {
        let rejection = rejection(&kept(Op::Round, 1));
        assert!(matches!(rejection.reason, Reason::OriginMismatch));
        assert!(matches!(rejection.site, Site::Term(5)));
    }

    #[test]
    fn a_rounding_step_in_a_literal_unit_needs_no_origin() {
        let checked = checked(&kept(Op::Round, 0));
        assert!(matches!(checked.origins[6], Origin::One(Sizer::Frame)));
    }

    #[test]
    fn a_kept_sum_of_two_origins_is_rejected() {
        let rejection = rejection(&kept(Op::Add, 0));
        assert!(matches!(rejection.reason, Reason::OriginMismatch));
        assert!(matches!(rejection.site, Site::Term(5)));
    }

    /// `d` has the instance `w` (term 4) and `t = sum([5 unit1], y. y)` keeping the
    /// element's owner, with the zero of an empty sum `zero`.
    fn kept_sum(zero: Term<Int>) -> Program<Int> {
        let mut p = scaled();
        p.defs[0].params.push(param(6, ParamKind::Scalar, inst(0)));
        p.terms.push(Term::Param(0, 2));
        p.terms.push(Term::ListLit(vec![1]));
        p.terms.push(Term::Bound(0));
        p.terms.push(zero);
        p.terms.push(Term::Mfold {
            kind: FoldKind::Sum,
            list: 5,
            binder: 0,
            body: 6,
            res: MRes::Keep(0),
            zero: Some(7),
        });
        p.binders.push(6);
        p.defs[0].results.push(result(6, measure(0, true), 8));
        p
    }

    #[test]
    fn an_empty_sum_of_the_elements_origin_is_accepted() {
        let checked = checked(&kept_sum(Term::MeasLit {
            n: Int::Number,
            family: 0,
            unit: 0,
            own: OwnKind::Frame,
            owner: None,
        }));
        assert!(matches!(checked.origins[6], Origin::One(Sizer::Frame)));
        assert!(matches!(checked.origins[8], Origin::One(Sizer::Frame)));
    }

    #[test]
    fn an_empty_sum_of_another_origin_than_its_elements_is_rejected() {
        let rejection = rejection(&kept_sum(owned_lit(0, 4)));
        assert!(matches!(rejection.reason, Reason::OriginMismatch));
        assert!(matches!(rejection.site, Site::Term(7)));
    }

    /// `sized_by_paths` with the global `?w` of an instance of `d`, bound to `d()` (term
    /// 10) and read at term 11.
    fn global_instance() -> Program<Int> {
        let mut p = sized_by_paths();
        p.terms.push(Term::Apply {
            def: 0,
            name: 6,
            args: Vec::new(),
            provides: Vec::new(),
            callees: Vec::new(),
        });
        p.terms.push(Term::Implicit(0));
        p.implicits.push(Implicit {
            root: RootBinding::Global(10),
            ty: inst(0),
        });
        p
    }

    /// `g(k = ?w)` in `e`.
    #[test]
    fn an_implicit_instance_binds_an_instance_parameter() {
        let mut p = global_instance();
        p.terms.push(Term::Apply {
            def: 2,
            name: 4,
            args: vec![(0, 11)],
            provides: Vec::new(),
            callees: Vec::new(),
        });
        let checked = checked(&p);
        assert!(matches!(checked.origins[11], Origin::Inst));
    }

    /// `g.k` defaults to `?w`.
    #[test]
    fn an_implicit_instance_is_the_default_of_an_instance_parameter() {
        let mut p = global_instance();
        p.defs[2].params[0].default = Some(11);
        assert!(check(&p).is_ok());
    }

    /// `e.s = ((?w).r + (?w).r) in unit0`, where the two reads of `?w` are distinct nodes
    /// (terms 11 and 12): an implicit parameter is the same term wherever its node is, so
    /// both operands are sized by `(?w)` and the kept sum by it.
    #[test]
    fn two_nodes_of_one_implicit_size_a_kept_operation_alike() {
        let mut p = global_instance();
        p.terms.push(Term::Implicit(0));
        p.terms.push(Term::Project(11, 2));
        p.terms.push(Term::Project(12, 2));
        p.terms.push(Term::Mop {
            op: Op::Add,
            operands: vec![13, 14],
            res: MRes::Keep(0),
            owner: None,
        });
        p.terms.push(Term::Conv {
            operand: 15,
            family: 0,
            unit: 0,
            to_num: true,
        });
        p.defs[1].results.push(result(1, number(), 16));
        let checked = checked(&p);
        assert!(is_path(&checked.origins[15], 11, &[]));
    }

    /// `e.s = map([w], y. (y.r + y.r) in unit0)`, where the two reads of `y` are distinct
    /// nodes (terms 11 and 12): an element binder is the same term wherever its node is.
    #[test]
    fn two_nodes_of_one_binder_size_a_kept_operation_alike() {
        let mut p = sized_by_paths();
        let b = p.binders.len();
        p.binders.push(1);
        p.terms.push(Term::ListLit(vec![4]));
        p.terms.push(Term::Bound(b));
        p.terms.push(Term::Bound(b));
        p.terms.push(Term::Project(11, 2));
        p.terms.push(Term::Project(12, 2));
        p.terms.push(Term::Mop {
            op: Op::Add,
            operands: vec![13, 14],
            res: MRes::Keep(0),
            owner: None,
        });
        p.terms.push(Term::Conv {
            operand: 15,
            family: 0,
            unit: 0,
            to_num: true,
        });
        p.terms.push(Term::Map {
            list: 10,
            binder: b,
            body: 16,
        });
        let numbers = Ty {
            lists: 1,
            base: number().base,
        };
        p.defs[1].results.push(result(1, numbers, 17));
        let checked = checked(&p);
        assert!(is_path(&checked.origins[15], 11, &[]));
    }

    /// `sized_by_paths` with `first(map([w], y. veto))` in `e` (term 13), a record of
    /// origin several: no instance is known of the values it may have, and an instance
    /// of `d`, `d()` (term 14).
    fn several_instance() -> Program<Int> {
        let mut p = sized_by_paths();
        p.terms.push(Term::ListLit(vec![4]));
        p.terms.push(Term::Veto(None));
        p.terms.push(Term::Map {
            list: 10,
            binder: 0,
            body: 11,
        });
        p.binders.push(6);
        p.terms.push(Term::First(12));
        p.terms.push(Term::Apply {
            def: 0,
            name: 6,
            args: Vec::new(),
            provides: Vec::new(),
            callees: Vec::new(),
        });
        p
    }

    #[test]
    fn an_argument_of_an_instance_parameter_without_an_instance_origin_is_rejected() {
        let mut p = several_instance();
        p.terms.push(Term::Apply {
            def: 2,
            name: 4,
            args: vec![(0, 13)],
            provides: Vec::new(),
            callees: Vec::new(),
        });
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OriginMismatch));
        assert!(matches!(rejection.site, Site::Term(13)));
    }

    /// `several_instance` with the implicit `?w` of an instance of `d`, bound at the root
    /// to `d()` (term 14).
    fn with_global_instance(mut p: Program<Int>) -> Program<Int> {
        p.implicits.push(Implicit {
            root: RootBinding::Global(14),
            ty: inst(0),
        });
        p
    }

    #[test]
    fn a_binding_an_application_provides_has_its_implicits_origin() {
        let mut p = with_global_instance(several_instance());
        p.terms.push(Term::Apply {
            def: 0,
            name: 6,
            args: Vec::new(),
            provides: vec![(0, 13)],
            callees: Vec::new(),
        });
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OriginMismatch));
        assert!(matches!(rejection.site, Site::Term(13)));
    }

    #[test]
    fn a_binding_a_definition_provides_has_its_implicits_origin() {
        let mut p = with_global_instance(several_instance());
        p.defs[1].providers.push((0, 13));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OriginMismatch));
        assert!(matches!(rejection.site, Site::Provider(1, 0)));
    }

    #[test]
    fn a_binding_of_an_instance_a_definition_provides_is_accepted() {
        let mut p = with_global_instance(several_instance());
        p.defs[1].providers.push((0, 14));
        assert!(check(&p).is_ok());
    }

    /// The global `?w` of an instance of `d` bound to `first(map([d()], y. veto))`
    /// (term 14), of origin several.
    #[test]
    fn a_global_bound_to_another_origin_than_its_implicits_is_rejected() {
        let mut p = sized_by_paths();
        p.terms.push(Term::Apply {
            def: 0,
            name: 6,
            args: Vec::new(),
            provides: Vec::new(),
            callees: Vec::new(),
        });
        p.terms.push(Term::ListLit(vec![10]));
        p.terms.push(Term::Veto(None));
        p.terms.push(Term::Map {
            list: 11,
            binder: 0,
            body: 12,
        });
        p.binders.push(6);
        p.terms.push(Term::First(13));
        p.implicits.push(Implicit {
            root: RootBinding::Global(14),
            ty: inst(0),
        });
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OriginMismatch));
        assert!(matches!(rejection.site, Site::Implicit(0)));
    }

    /// The value vetoes, so it has no owner: `·`.
    #[test]
    fn a_kept_operand_that_vetoes_fits_every_origin() {
        let mut p = kept(Op::Add, 1);
        p.terms[1] = Term::Veto(None);
        let checked = checked(&p);
        assert!(matches!(checked.origins[6], Origin::Static));
    }

    /// `d.c = 5 unit0` of `family` (term 5), read at term 4 before its body and at term
    /// 6 after it.
    fn result_read_around_its_body(family: FamilyId) -> Program<Int> {
        let mut p = with_static_family();
        p.terms.push(Term::Result(0, 1));
        p.terms.push(Term::MeasLit {
            n: Int::Number,
            family,
            unit: 0,
            own: if family == 1 {
                OwnKind::Static
            } else {
                OwnKind::Frame
            },
            owner: None,
        });
        p.defs[0].results.push(result(6, measure(family, true), 5));
        p.terms.push(Term::Result(0, 1));
        p
    }

    #[test]
    fn a_result_read_before_its_body_has_its_bodys_origin() {
        let checked = checked(&result_read_around_its_body(1));
        assert!(matches!(checked.origins[4], Origin::Static));
        assert!(matches!(checked.origins[6], Origin::Static));
    }

    #[test]
    fn a_result_of_a_dynamic_family_read_before_its_body_has_its_bodys_origin() {
        let checked = checked(&result_read_around_its_body(0));
        assert!(matches!(checked.origins[4], Origin::One(Sizer::Frame)));
        assert!(matches!(checked.origins[6], Origin::One(Sizer::Frame)));
    }

    /// `e.x = d(...).p in unit0` (term 4 the projection), with `d.p = 5 unit0` sized by
    /// `d`'s own instance (term 5) after it: the projection lifts the result's origin, read
    /// in dependency order.
    #[test]
    fn a_projection_of_a_result_whose_body_comes_later_lifts_its_origin() {
        let mut p = scaled();
        p.terms.push(Term::Project(2, 6));
        p.terms.push(Term::MeasLit {
            n: Int::Number,
            family: 0,
            unit: 0,
            own: OwnKind::Frame,
            owner: None,
        });
        p.terms.push(Term::Conv {
            operand: 4,
            family: 0,
            unit: 0,
            to_num: true,
        });
        p.defs[0].results.push(result(6, measure(0, true), 5));
        p.defs[1].results.push(result(1, number(), 6));
        let checked = checked(&p);
        assert!(is_path(&checked.origins[4], 2, &[]));
    }

    /* ---------------------------------------------------------- loose values */

    /// `scaled` with `e.t = fold(res, [d(m = 5 unit1)], y. y.r)` (term 7) of type `ty`.
    fn picked_by_binder(kind: FoldKind, res: MRes, ty: Ty) -> Program<Int> {
        let mut p = scaled();
        p.terms.push(Term::ListLit(vec![2]));
        p.terms.push(Term::Bound(0));
        p.terms.push(Term::Project(5, 2));
        p.terms.push(Term::Mfold {
            kind,
            list: 4,
            binder: 0,
            body: 6,
            res,
            zero: None,
        });
        p.binders.push(6);
        p.defs[1].results.push(result(6, ty, 7));
        p
    }

    #[test]
    fn a_kept_max_over_a_body_that_reads_its_binder_is_rejected() {
        for kind in [FoldKind::Max, FoldKind::Min, FoldKind::Avg] {
            let rejection = rejection(&picked_by_binder(kind, MRes::Keep(0), measure(0, true)));
            assert!(matches!(rejection.reason, Reason::KeptSeveral));
            assert!(matches!(rejection.site, Site::Term(7)));
        }
    }

    #[test]
    fn a_loose_max_over_a_body_that_reads_its_binder_is_accepted() {
        for kind in [FoldKind::Max, FoldKind::Min, FoldKind::Avg] {
            let checked = checked(&picked_by_binder(kind, MRes::Loose(0), measure(0, false)));
            assert!(is_path(&checked.origins[6], 5, &[]));
            assert!(matches!(checked.origins[7], Origin::Loose));
        }
    }

    /// `sized_by_paths` with `x * 1` loose in unit 0 for `x` the literals sized by `w`
    /// (term 11) and by `v` (term 12); term 10 is the number `1`.
    fn loosened() -> Program<Int> {
        let mut p = sized_by_paths();
        p.terms.push(number_lit());
        for x in [6, 8] {
            p.terms.push(Term::Mop {
                op: Op::Mul,
                operands: vec![x, 10],
                res: MRes::Loose(0),
                owner: None,
            });
        }
        p
    }

    /// `loosened` with `term` (the last term) as a result of `e` of type `ty`.
    fn e_result(mut p: Program<Int>, term: Term<Int>, ty: Ty) -> Program<Int> {
        p.terms.push(term);
        let body = p.terms.len() - 1;
        p.defs[1].results.push(result(6, ty, body));
        p
    }

    fn bool_lit() -> Term<Int> {
        Term::Lit(Lit::Bool(true))
    }

    fn measures(sized: bool) -> Ty {
        Ty {
            lists: 1,
            base: Base::Measure(0, sized),
        }
    }

    #[test]
    fn a_choice_between_two_origins_is_rejected() {
        let mut p = loosened();
        p.terms.push(bool_lit());
        let p = e_result(
            p,
            Term::Choose {
                default: 6,
                branches: vec![(13, 8)],
            },
            measure(0, true),
        );
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OwnedSeveral));
        assert!(matches!(rejection.site, Site::Term(14)));
    }

    #[test]
    fn a_choice_between_loose_measures_is_accepted() {
        let mut p = loosened();
        p.terms.push(bool_lit());
        let p = e_result(
            p,
            Term::Choose {
                default: 11,
                branches: vec![(13, 12)],
            },
            measure(0, false),
        );
        let checked = checked(&p);
        assert!(matches!(checked.origins[14], Origin::Loose));
    }

    #[test]
    fn a_choice_of_one_origin_keeps_it() {
        let mut p = loosened();
        p.terms.push(bool_lit());
        let p = e_result(
            p,
            Term::Choose {
                default: 6,
                branches: vec![(13, 6)],
            },
            measure(0, true),
        );
        let checked = checked(&p);
        assert!(is_path(&checked.origins[14], 4, &[]));
    }

    #[test]
    fn a_selection_between_two_origins_is_rejected() {
        let mut p = loosened();
        p.terms.push(number_lit());
        let p = e_result(
            p,
            Term::Select {
                key: 13,
                candidates: vec![(Some(Int::Number), 6), (None, 8)],
            },
            measure(0, true),
        );
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OwnedSeveral));
        assert!(matches!(rejection.site, Site::Term(14)));
    }

    #[test]
    fn a_list_of_two_origins_is_rejected() {
        let p = e_result(loosened(), Term::ListLit(vec![6, 8]), measures(true));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OwnedSeveral));
        assert!(matches!(rejection.site, Site::Term(13)));
    }

    #[test]
    fn a_list_of_loose_measures_is_accepted() {
        let p = e_result(loosened(), Term::ListLit(vec![11, 12]), measures(false));
        let checked = checked(&p);
        assert!(matches!(checked.origins[13], Origin::Loose));
    }

    #[test]
    fn an_append_of_two_origins_is_rejected() {
        let mut p = loosened();
        p.terms.push(Term::ListLit(vec![6]));
        p.terms.push(Term::ListLit(vec![8]));
        let p = e_result(
            p,
            Term::Append {
                left: 13,
                right: 14,
            },
            measures(true),
        );
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OwnedSeveral));
        assert!(matches!(rejection.site, Site::Term(15)));
    }

    #[test]
    fn a_kept_operand_of_origin_several_is_rejected() {
        let p = e_result(
            loosened(),
            Term::Mop {
                op: Op::Add,
                operands: vec![11, 12],
                res: MRes::Keep(0),
                owner: None,
            },
            measure(0, false),
        );
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::KeptSeveral));
        assert!(matches!(rejection.site, Site::Term(13)));
    }

    #[test]
    fn a_loose_sum_of_loose_measures_is_accepted() {
        let p = e_result(
            loosened(),
            Term::Mop {
                op: Op::Add,
                operands: vec![11, 12],
                res: MRes::Loose(0),
                owner: None,
            },
            measure(0, false),
        );
        let checked = checked(&p);
        assert!(matches!(checked.origins[13], Origin::Loose));
    }

    /// `e.t = map([w, v], y. body)`: the list of `e`'s instances of `d` (term 10) and
    /// the binder (term 11).
    fn mapped(body: Vec<Term<Int>>, ty: Ty) -> Program<Int> {
        let mut p = sized_by_paths();
        p.terms.push(Term::ListLit(vec![4, 5]));
        p.terms.push(Term::Bound(0));
        for term in body {
            p.terms.push(term);
        }
        let body = p.terms.len() - 1;
        p.terms.push(Term::Map {
            list: 10,
            binder: 0,
            body,
        });
        p.binders.push(6);
        let map = p.terms.len() - 1;
        p.defs[1].results.push(result(6, ty, map));
        p
    }

    #[test]
    fn a_map_to_each_elements_own_measures_is_rejected() {
        let p = mapped(vec![Term::Project(11, 2)], measures(true));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OwnedSeveral));
        assert!(matches!(rejection.site, Site::Term(13)));
    }

    #[test]
    fn a_map_to_loose_measures_is_accepted() {
        let p = mapped(
            vec![
                Term::Project(11, 2),
                number_lit(),
                Term::Mop {
                    op: Op::Mul,
                    operands: vec![12, 13],
                    res: MRes::Loose(0),
                    owner: None,
                },
            ],
            measures(false),
        );
        let checked = checked(&p);
        assert!(matches!(checked.origins[15], Origin::Loose));
    }

    /// The zero of an empty loose sum is the value of a fold of origin `several`: it has
    /// no owner.
    #[test]
    fn an_owned_zero_of_a_loose_sum_is_rejected() {
        let mut p = fold_result(
            folded(0, false, FoldKind::Sum, MRes::Loose(0), true),
            measure(0, false),
        );
        p.terms[6] = Term::MeasLit {
            n: Int::Number,
            family: 0,
            unit: 0,
            own: OwnKind::Frame,
            owner: None,
        };
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::OriginMismatch));
        assert!(matches!(rejection.site, Site::Term(6)));
    }

    #[test]
    fn the_zero_of_a_loose_sum_is_in_a_literal_unit() {
        let mut p = fold_result(
            folded(0, false, FoldKind::Sum, MRes::Loose(0), true),
            measure(0, false),
        );
        p.terms[6] = Term::MeasLit {
            n: Int::Number,
            family: 0,
            unit: 1,
            own: OwnKind::Frame,
            owner: None,
        };
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::ZeroUnit));
        assert!(matches!(rejection.site, Site::Term(6)));
    }

    /* ---------------------------------------------------------- lists of measures */

    /// `sized_by_paths` with `g.qs`, a list of measures of `d`'s family sized by `origin`.
    fn listed(origin: Option<TermId>) -> Program<Int> {
        let mut p = sized_by_paths();
        let mut qs = param(2, ParamKind::List, measures(true));
        qs.origin = origin;
        p.defs[2].params.push(qs);
        p
    }

    #[test]
    fn a_list_of_measures_of_a_family_another_definition_owns_needs_an_origin() {
        let rejection = rejection(&listed(None));
        assert!(matches!(rejection.reason, Reason::OwnerMismatch));
        assert!(matches!(rejection.site, Site::Param(2, 2)));
    }

    #[test]
    fn a_list_of_measures_has_the_origin_of_its_declaration() {
        let mut p = listed(Some(9));
        p.terms.push(Term::Param(2, 2));
        let checked = checked(&p);
        assert!(is_path(&checked.origins[10], 9, &[]));
    }

    /// `g(k = w, qs = [x])` in `e`.
    fn apply_listed(x: TermId) -> Program<Int> {
        let mut p = listed(Some(9));
        p.terms.push(Term::ListLit(vec![x]));
        p.terms.push(Term::Apply {
            def: 2,
            name: 4,
            args: vec![(0, 4), (2, 10)],
            provides: Vec::new(),
            callees: Vec::new(),
        });
        p
    }

    #[test]
    fn a_list_argument_of_its_parameters_origin_is_accepted() {
        assert!(check(&apply_listed(6)).is_ok());
    }

    #[test]
    fn a_list_argument_of_another_origin_than_its_parameter_is_rejected() {
        let rejection = rejection(&apply_listed(8));
        assert!(matches!(rejection.reason, Reason::OriginMismatch));
        assert!(matches!(rejection.site, Site::Term(10)));
    }

    /// `g.qs` defaults to a list of a literal sized by `owner`: `k` (term 9) or `j`
    /// (term 10).
    fn listed_default(owner: TermId) -> Program<Int> {
        let mut p = listed(Some(9));
        p.defs[2].params.push(param(1, ParamKind::Scalar, inst(0)));
        p.terms.push(Term::Param(2, 3));
        p.terms.push(owned_lit(1, owner));
        p.terms.push(Term::ListLit(vec![11]));
        p.defs[2].params[2].default = Some(12);
        p
    }

    #[test]
    fn a_list_default_of_its_parameters_origin_is_accepted() {
        assert!(check(&listed_default(9)).is_ok());
    }

    #[test]
    fn a_list_default_of_another_origin_than_its_parameter_is_rejected() {
        let rejection = rejection(&listed_default(10));
        assert!(matches!(rejection.reason, Reason::OriginMismatch));
        assert!(matches!(rejection.site, Site::Param(2, 2)));
    }

    #[test]
    fn a_list_of_measures_of_an_unknown_family_is_rejected() {
        let mut p = sized_by_paths();
        p.defs[2].params.push(param(
            2,
            ParamKind::List,
            Ty {
                lists: 1,
                base: Base::Measure(7, true),
            },
        ));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::UnknownFamily));
        assert!(matches!(rejection.site, Site::Param(2, 2)));
    }

    /* ---------------------------------------------------------- declared families */

    #[test]
    fn a_result_of_an_unknown_family_is_rejected() {
        let mut p = scaled();
        p.terms.push(Term::Veto(None));
        p.defs[0].results.push(result(6, measure(7, true), 4));
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::UnknownFamily));
        assert!(matches!(rejection.site, Site::Result(0, 1)));
    }

    #[test]
    fn an_implicit_of_an_unknown_family_is_rejected() {
        let mut p = scaled();
        p.terms.push(Term::Veto(None));
        p.implicits.push(Implicit {
            root: RootBinding::Global(4),
            ty: measure(7, true),
        });
        let rejection = rejection(&p);
        assert!(matches!(rejection.reason, Reason::UnknownFamily));
        assert!(matches!(rejection.site, Site::Implicit(0)));
    }
}
