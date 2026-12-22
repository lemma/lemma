//! Types of the IR as `plan` decides them (`Typing.lean`): subsumption, well-formed types and
//! the types of the primitives.
//!
//! A set of definitions is a sorted `Vec` without duplicates and a dimension a `Vec` sorted by
//! measure with no exponent 0 (`ir/syntax.rs`); every function here relies on that and makes
//! the sets and dimensions it builds the same way.
//!
//! A dimension of a type in the Rust has `i64` exponents. A type that the Lean builds with an
//! exponent that `i64` does not hold has an exponent beyond 1,024, which `Ty.WF` rejects; the
//! functions that build one (`mul_type` and the others) give none, and each is used only where
//! `Ty.WF` of its result is required (`prim`, `unit`).

use crate::ir::program::{Definition, MeasureDecl, Program};
use crate::ir::syntax::{
    same_dimension, same_elem, same_key_parts, same_meas, Elem, KeyPart, Meas, Op, Part, RangeOf,
    Ty,
};
use crate::math::rationals::{self, Rational};
use crate::plan::measures::find_member;

use crate::eval::storage::Stop;
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;

pub(crate) fn copied<T>(result: Result<T, Stop>) -> T {
    match result {
        Ok(value) => value,
        Err(_) => panic!("BUG: direct storage cannot refuse an allocation"),
    }
}

pub(crate) fn copy_slice<T: Copy, M: TableBuffer<T>>(
    source: &[T],
    host: &mut M,
) -> Result<Vec<T>, Stop> {
    let mut out = host.fresh(source.len())?;
    let mut i = 0;
    while i < source.len() {
        out.push(source[i]);
        i += 1;
    }
    Ok(out)
}

pub(super) fn try_meas<M: TableBuffer<(usize, i64)>>(m: &Meas, host: &mut M) -> Result<Meas, Stop> {
    match m {
        Meas::Ratio => Ok(Meas::Ratio),
        Meas::Dimension(d) => Ok(Meas::Dimension(copy_slice(d, host)?)),
    }
}

pub fn clone_meas(m: &Meas) -> Meas {
    copied(try_meas(m, &mut Direct))
}

fn try_part<M: TableBuffer<(usize, i64)>>(p: &Part, host: &mut M) -> Result<Part, Stop> {
    match p {
        Part::Boolean => Ok(Part::Boolean),
        Part::Number => Ok(Part::Number),
        Part::Text => Ok(Part::Text),
        Part::Measure(m) => Ok(Part::Measure(try_meas(m, host)?)),
    }
}

fn try_key_part<M: TableBuffer<(usize, i64)>>(p: &KeyPart, host: &mut M) -> Result<KeyPart, Stop> {
    match p {
        KeyPart::Plain(h) => Ok(KeyPart::Plain(try_part(h, host)?)),
        KeyPart::Range(h) => Ok(KeyPart::Range(try_part(h, host)?)),
    }
}

/// A copy of a type that there may be none of.
pub(super) fn try_cloned_ty<
    M: TableBuffer<usize> + TableBuffer<(usize, i64)> + TableBuffer<KeyPart>,
>(
    t: &Option<Ty>,
    host: &mut M,
) -> Result<Option<Ty>, Stop> {
    match t {
        Some(ty) => try_inferred(Some(ty), host),
        None => Ok(None),
    }
}

/// A rule borrows its candidate from a declaration, binder or annotation.
/// Only a successful check needs to own the nested buffers.
pub(super) fn try_inferred<
    M: TableBuffer<usize> + TableBuffer<(usize, i64)> + TableBuffer<KeyPart>,
>(
    t: Option<&Ty>,
    host: &mut M,
) -> Result<Option<Ty>, Stop> {
    match t {
        Some(ty) => Ok(Some(try_ty(ty, host)?)),
        None => Ok(None),
    }
}

fn try_key_parts<M: TableBuffer<KeyPart> + TableBuffer<(usize, i64)>>(
    ps: &[KeyPart],
    host: &mut M,
) -> Result<Vec<KeyPart>, Stop> {
    let mut out = host.fresh(ps.len())?;
    let mut i = 0;
    while i < ps.len() {
        out.push(try_key_part(&ps[i], host)?);
        i += 1;
    }
    Ok(out)
}

pub fn clone_key_parts(ps: &[KeyPart]) -> Vec<KeyPart> {
    copied(try_key_parts(ps, &mut Direct))
}

pub(super) fn try_elem<M: TableBuffer<usize> + TableBuffer<(usize, i64)>>(
    e: &Elem,
    host: &mut M,
) -> Result<Elem, Stop> {
    match e {
        Elem::Boolean => Ok(Elem::Boolean),
        Elem::Number => Ok(Elem::Number),
        Elem::Text => Ok(Elem::Text),
        Elem::Measure(m) => Ok(Elem::Measure(try_meas(m, host)?)),
        Elem::Range(RangeOf::Number) => Ok(Elem::Range(RangeOf::Number)),
        Elem::Range(RangeOf::Measure(m)) => Ok(Elem::Range(RangeOf::Measure(try_meas(m, host)?))),
        Elem::Inst(s) => Ok(Elem::Inst(copy_slice(s, host)?)),
        Elem::Row(d) => Ok(Elem::Row(*d)),
    }
}

pub fn clone_elem(e: &Elem) -> Elem {
    copied(try_elem(e, &mut Direct))
}

pub(crate) fn try_ty<M: TableBuffer<usize> + TableBuffer<(usize, i64)> + TableBuffer<KeyPart>>(
    t: &Ty,
    host: &mut M,
) -> Result<Ty, Stop> {
    match t {
        Ty::Elem(e) => Ok(Ty::Elem(try_elem(e, host)?)),
        Ty::List(e) => Ok(Ty::List(try_elem(e, host)?)),
        Ty::Keyed(s, ps) => Ok(Ty::Keyed(copy_slice(s, host)?, try_key_parts(ps, host)?)),
    }
}

pub fn clone_ty(t: &Ty) -> Ty {
    copied(try_ty(t, &mut Direct))
}

/// Whether a whole number is an `i64`.
pub fn fits_i64(x: i128) -> bool {
    if x < -9223372036854775808 {
        false
    } else {
        x <= 9223372036854775807
    }
}

/// The set of one definition.
pub fn single(d: usize) -> Vec<usize> {
    let mut out = Vec::new();
    out.extend_from_slice(&[d]);
    out
}

/// `a ⊆ b` for sets of definitions.
pub fn is_subset(a: &[usize], b: &[usize]) -> bool {
    let mut all = true;
    let mut i = 0;
    while all && i < a.len() {
        all = contains(b, a[i]);
        i += 1;
    }
    all
}

/// `x ∈ s`.
pub fn contains(s: &[usize], x: usize) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < s.len() {
        found = s[i] == x;
        i += 1;
    }
    found
}

/// `a ∪ b` for sets of definitions: sorted, without duplicates.
pub fn union_sets(a: &[usize], b: &[usize]) -> Vec<usize> {
    merge_sets(a, b, Vec::new())
}

pub(super) fn merge_sets(a: &[usize], b: &[usize], mut out: Vec<usize>) -> Vec<usize> {
    let mut i = 0;
    let mut j = 0;
    while i < a.len() || j < b.len() {
        if j >= b.len() || (i < a.len() && a[i] < b[j]) {
            out.push(a[i]);
            i += 1;
        } else if i >= a.len() || b[j] < a[i] {
            out.push(b[j]);
            j += 1;
        } else {
            out.push(a[i]);
            i += 1;
            j += 1;
        }
    }
    out
}

/// `Elem.Sub`: `refl`, `inst` (a subset), `row` (a row is below the instances of definitions that
/// have its definition).
pub fn elem_sub(a: &Elem, b: &Elem) -> bool {
    match (a, b) {
        (Elem::Inst(x), Elem::Inst(y)) => is_subset(x, y),
        (Elem::Row(d), Elem::Inst(y)) => contains(y, *d),
        _ => same_elem(a, b),
    }
}

/// `Ty.Sub`: `refl`, `elem`, `list`, `keyed`, and `keyedList` (a table is below the list of its
/// rows, whose element type is above the instances of its definitions).
pub fn ty_sub(a: &Ty, b: &Ty) -> bool {
    match (a, b) {
        (Ty::Elem(x), Ty::Elem(y)) => elem_sub(x, y),
        (Ty::List(x), Ty::List(y)) => elem_sub(x, y),
        (Ty::Keyed(x, ps), Ty::Keyed(y, qs)) => same_key_parts(ps, qs) && is_subset(x, y),
        (Ty::Keyed(x, _), Ty::List(Elem::Inst(y))) => is_subset(x, y),
        _ => false,
    }
}

/// `Meas.WF`: a dimension is not empty, of measures of the program with a dimension of their
/// own, with exponents from -1,024 to 1,024.
pub fn meas_wf(program: &Program, m: &Meas) -> bool {
    match m {
        Meas::Ratio => true,
        Meas::Dimension(d) => {
            let mut ok = !d.is_empty();
            let mut i = 0;
            while ok && i < d.len() {
                ok = d[i].0 < program.measures.len()
                    && matches!(program.measures[d[i].0], MeasureDecl::Own)
                    && -1024 <= d[i].1
                    && d[i].1 <= 1024;
                i += 1;
            }
            ok
        }
    }
}

/// `RangeOf.WF`.
pub fn range_of_wf(program: &Program, r: &RangeOf) -> bool {
    match r {
        RangeOf::Number => true,
        RangeOf::Measure(m) => meas_wf(program, m),
    }
}

/// `Part.WF`.
pub fn part_wf(program: &Program, p: &Part) -> bool {
    match p {
        Part::Measure(m) => meas_wf(program, m),
        _ => true,
    }
}

/// `KeyPart.WF`: a range is of numbers or of amounts of a measure.
pub fn key_part_wf(program: &Program, p: &KeyPart) -> bool {
    match p {
        KeyPart::Plain(h) => part_wf(program, h),
        KeyPart::Range(Part::Number) => true,
        KeyPart::Range(Part::Measure(m)) => meas_wf(program, m),
        KeyPart::Range(_) => false,
    }
}

/// `KeyPart.IsRange`.
pub fn is_range(p: &KeyPart) -> bool {
    matches!(p, KeyPart::Range(_))
}

/// Every definition of a set is a definition of the program.
fn all_defined(program: &Program, s: &[usize]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < s.len() {
        ok = s[i] < program.definitions.len();
        i += 1;
    }
    ok
}

/// A lookup operand has the scalar type of a key component.
pub(super) fn matches_part(t: &Ty, part: &Part) -> bool {
    match part {
        Part::Boolean => matches!(t, Ty::Elem(Elem::Boolean)),
        Part::Number => matches!(t, Ty::Elem(Elem::Number)),
        Part::Text => matches!(t, Ty::Elem(Elem::Text)),
        Part::Measure(m) => match t {
            Ty::Elem(Elem::Measure(n)) => same_meas(n, m),
            _ => false,
        },
    }
}

/// A declaration must also agree on whether a component is a range.
fn matches_declaration(t: &Ty, key: &KeyPart) -> bool {
    match key {
        KeyPart::Plain(p) => matches_part(t, p),
        KeyPart::Range(p) => match p {
            Part::Number => matches!(t, Ty::Elem(Elem::Range(RangeOf::Number))),
            Part::Measure(m) => match t {
                Ty::Elem(Elem::Range(RangeOf::Measure(n))) => same_meas(n, m),
                _ => false,
            },
            _ => false,
        },
    }
}

fn declares_part(def: &Definition, label: usize, part: &KeyPart) -> bool {
    match find_member(def, label) {
        Some(i) => matches_declaration(&def.members[i].ty, part),
        None => false,
    }
}

/// A definition declares a key whose parts are `ps`.
fn declares_key(def: &Definition, ps: &[KeyPart]) -> bool {
    let mut ok = false;
    if !def.key.is_empty() && def.key.len() == ps.len() {
        ok = true;
    }
    let mut i = 0;
    while ok && i < ps.len() {
        ok = declares_part(def, def.key[i], &ps[i]);
        i += 1;
    }
    ok
}

/// Every definition of a set is a definition of the program that declares a key whose parts are
/// `ps` (`KeyParts` but for the set not being empty).
pub(super) fn all_keyed_by(program: &Program, s: &[usize], ps: &[KeyPart]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < s.len() {
        ok = s[i] < program.definitions.len() && declares_key(&program.definitions[s[i]], ps);
        i += 1;
    }
    ok
}

/// `Elem.WF` in a scope whose definition is `definition`.
pub fn elem_wf(program: &Program, definition: usize, e: &Elem) -> bool {
    match e {
        Elem::Measure(m) => meas_wf(program, m),
        Elem::Range(r) => range_of_wf(program, r),
        Elem::Inst(s) => !s.is_empty() && all_defined(program, s),
        Elem::Row(d) => *d == definition && *d < program.definitions.len(),
        _ => true,
    }
}

/// `Ty.WF` in a scope whose definition is `definition`.
pub fn ty_wf(program: &Program, definition: usize, t: &Ty) -> bool {
    match t {
        Ty::Elem(e) => elem_wf(program, definition, e),
        Ty::List(e) => elem_wf(program, definition, e),
        Ty::Keyed(s, ps) => {
            let mut ok = !s.is_empty() && all_keyed_by(program, s, ps);
            let mut i = 0;
            while ok && i < ps.len() {
                ok = key_part_wf(program, &ps[i]);
                if i + 1 < ps.len() {
                    ok = ok && !is_range(&ps[i]);
                }
                i += 1;
            }
            ok
        }
    }
}

/// What an arithmetic operand is (`Kind`): the ratio, or a number or an amount of a dimension
/// (the dimension of a number is empty).
enum Kind<'a> {
    Ratio,
    Dim(&'a [(usize, i64)]),
}

/// `Elem.kind?`.
fn kind_of(e: &Elem) -> Option<Kind<'_>> {
    match e {
        Elem::Number => Some(Kind::Dim(&[])),
        Elem::Measure(Meas::Dimension(d)) => Some(Kind::Dim(d)),
        Elem::Measure(Meas::Ratio) => Some(Kind::Ratio),
        _ => None,
    }
}

/// `Elem.ofDim`: a number when the dimension is empty.
pub fn of_dim(d: Vec<(usize, i64)>) -> Elem {
    if d.is_empty() {
        Elem::Number
    } else {
        Elem::Measure(Meas::Dimension(d))
    }
}

/// `Elem.Ordered`.
pub fn is_ordered(e: &Elem) -> bool {
    matches!(e, Elem::Number | Elem::Measure(_))
}

/// `RangeOf.elem`.
pub fn range_elem(r: &RangeOf) -> Elem {
    match r {
        RangeOf::Number => Elem::Number,
        RangeOf::Measure(m) => Elem::Measure(clone_meas(m)),
    }
}

/// `Part.elem`.
pub fn part_elem(p: &Part) -> Elem {
    match p {
        Part::Boolean => Elem::Boolean,
        Part::Number => Elem::Number,
        Part::Text => Elem::Text,
        Part::Measure(m) => Elem::Measure(clone_meas(m)),
    }
}

/// `KeyPart.elem`.
pub fn key_part_elem(p: &KeyPart) -> Elem {
    match p {
        KeyPart::Plain(h) => part_elem(h),
        KeyPart::Range(h) => part_elem(h),
    }
}

/// `Elem.keyPart?`: the part of a key that a member type is.
pub fn key_part_of(e: &Elem) -> Option<KeyPart> {
    copied(try_key_part_of(e, &mut Direct))
}

pub(super) fn try_key_part_of<M: TableBuffer<(usize, i64)>>(
    e: &Elem,
    host: &mut M,
) -> Result<Option<KeyPart>, Stop> {
    Ok(match e {
        Elem::Boolean => Some(KeyPart::Plain(Part::Boolean)),
        Elem::Number => Some(KeyPart::Plain(Part::Number)),
        Elem::Text => Some(KeyPart::Plain(Part::Text)),
        Elem::Measure(m) => Some(KeyPart::Plain(Part::Measure(try_meas(m, host)?))),
        Elem::Range(RangeOf::Number) => Some(KeyPart::Range(Part::Number)),
        Elem::Range(RangeOf::Measure(m)) => Some(KeyPart::Range(Part::Measure(try_meas(m, host)?))),
        _ => None,
    })
}

/// A row or an instance set supplies a definition scope.
pub(super) fn is_instance(e: &Elem) -> bool {
    matches!(e, Elem::Inst(_) | Elem::Row(_))
}

/// Keep the inferred set or the single row definition without allocating.
pub enum InstanceDefs {
    Many(Vec<usize>),
    Row([usize; 1]),
}

impl InstanceDefs {
    pub fn as_slice(&self) -> &[usize] {
        match self {
            Self::Many(ids) => ids,
            Self::Row(ids) => ids,
        }
    }
}

pub fn inst_defs(e: Elem) -> Option<InstanceDefs> {
    match e {
        Elem::Inst(s) => Some(InstanceDefs::Many(s)),
        Elem::Row(d) => Some(InstanceDefs::Row([d])),
        _ => None,
    }
}

/// `Ty.callee`: how a type reads in a callee, `row(D)` as `inst([D])`.
pub fn callee(t: &Ty) -> Ty {
    match t {
        Ty::Elem(Elem::Row(d)) => Ty::Elem(Elem::Inst(single(*d))),
        Ty::List(Elem::Row(d)) => Ty::List(Elem::Inst(single(*d))),
        _ => clone_ty(t),
    }
}

/// A projected row becomes a singleton instance. Its instance supertypes
/// are unchanged, but it no longer has the local row type.
pub fn callee_sub(have: &Ty, want: &Ty) -> bool {
    match want {
        Ty::Elem(Elem::Row(_)) | Ty::List(Elem::Row(_)) => false,
        _ => ty_sub(have, want),
    }
}

/// `Elem.IsArgument`: a boolean, number, text, amount or range.
pub fn is_argument(e: &Elem) -> bool {
    !matches!(e, Elem::Inst(_) | Elem::Row(_))
}

/// The sum `a + b` of two dimensions, or `a - b` when `sign` is `-1`, with every exponent in an
/// `i64`; none when one is not.
fn dim_combine(
    a: &[(usize, i64)],
    b: &[(usize, i64)],
    sign: i128,
    mut out: Vec<(usize, i64)>,
) -> Option<Vec<(usize, i64)>> {
    let mut fits = true;
    let mut i = 0;
    let mut j = 0;
    while fits && (i < a.len() || j < b.len()) {
        let from_a = j >= b.len() || (i < a.len() && a[i].0 <= b[j].0);
        let from_b = i >= a.len() || (j < b.len() && b[j].0 <= a[i].0);
        let measure = if from_a { a[i].0 } else { b[j].0 };
        let mut sum: i128 = 0;
        if from_a {
            sum += a[i].1 as i128;
            i += 1;
        }
        if from_b {
            sum += sign * (b[j].1 as i128);
            j += 1;
        }
        if sum != 0 {
            if fits_i64(sum) {
                out.push((measure, sum as i64));
            } else {
                fits = false;
            }
        }
    }
    if fits {
        Some(out)
    } else {
        None
    }
}

/// `k • d` for a dimension, or none when an exponent is not in an `i64`.
fn dim_scale(d: &[(usize, i64)], k: i128, mut out: Vec<(usize, i64)>) -> Option<Vec<(usize, i64)>> {
    let mut fits = true;
    let mut i = 0;
    while fits && i < d.len() {
        let x = k * (d[i].1 as i128);
        if x != 0 {
            if fits_i64(x) {
                out.push((d[i].0, x as i64));
            } else {
                fits = false;
            }
        }
        i += 1;
    }
    if fits {
        Some(out)
    } else {
        None
    }
}

/// What `powType` reads of an operand that may be a number literal: its value when it is a whole
/// number that an `i64` holds, or that it is a whole number beyond that, or a fraction.
pub enum Literal {
    NotLiteral,
    Whole(i128),
    Huge,
    Fraction,
}

/// The `Literal` of a number literal.
pub fn literal_of(q: &Rational) -> Literal {
    if !rationals::is_integer(q) {
        Literal::Fraction
    } else {
        match rationals::small_integer(q) {
            Some(n) => {
                if n > -18446744073709551616 && n < 18446744073709551616 {
                    Literal::Whole(n)
                } else {
                    Literal::Huge
                }
            }
            None => Literal::Huge,
        }
    }
}

/// `of_dim` of a dimension that may not be built.
fn of_dim_opt(d: Option<Vec<(usize, i64)>>) -> Option<Elem> {
    let mut out = None;
    if let Some(x) = d {
        out = Some(of_dim(x));
    }
    out
}

/// `addType`.
fn add_type<M: TableBuffer<(usize, i64)>>(
    a: &Elem,
    b: &Elem,
    host: &mut M,
) -> Result<Option<Elem>, Stop> {
    if matches!(a, Elem::Measure(Meas::Ratio)) && matches!(b, Elem::Measure(Meas::Ratio)) {
        return Ok(Some(Elem::Measure(Meas::Ratio)));
    }
    Ok(match (kind_of(a), kind_of(b)) {
        (Some(Kind::Dim(d)), Some(Kind::Dim(e))) => {
            if same_dimension(d, e) {
                Some(of_dim(copy_slice(d, host)?))
            } else {
                None
            }
        }
        _ => None,
    })
}

/// `mulType`.
fn mul_type<M: TableBuffer<(usize, i64)>>(
    a: &Elem,
    b: &Elem,
    host: &mut M,
) -> Result<Option<Elem>, Stop> {
    Ok(match (kind_of(a), kind_of(b)) {
        (Some(Kind::Ratio), Some(Kind::Ratio)) => Some(Elem::Measure(Meas::Ratio)),
        (Some(Kind::Ratio), Some(Kind::Dim(d))) => Some(of_dim(copy_slice(d, host)?)),
        (Some(Kind::Dim(d)), Some(Kind::Ratio)) => Some(of_dim(copy_slice(d, host)?)),
        (Some(Kind::Dim(d)), Some(Kind::Dim(e))) => {
            of_dim_opt(dim_combine(d, e, 1, host.fresh(d.len() + e.len())?))
        }
        _ => None,
    })
}

/// `divType`: a ratio is not divided by a measure of a dimension.
fn div_type<M: TableBuffer<(usize, i64)>>(
    a: &Elem,
    b: &Elem,
    host: &mut M,
) -> Result<Option<Elem>, Stop> {
    Ok(match (kind_of(a), kind_of(b)) {
        (Some(Kind::Ratio), Some(Kind::Ratio)) => Some(Elem::Measure(Meas::Ratio)),
        (Some(Kind::Dim(d)), Some(Kind::Ratio)) => Some(of_dim(copy_slice(d, host)?)),
        (Some(Kind::Ratio), Some(Kind::Dim(e))) => {
            if e.is_empty() {
                Some(Elem::Measure(Meas::Ratio))
            } else {
                None
            }
        }
        (Some(Kind::Dim(d)), Some(Kind::Dim(e))) => {
            of_dim_opt(dim_combine(d, e, -1, host.fresh(d.len() + e.len())?))
        }
        _ => None,
    })
}

/// `powType`: an amount of a dimension takes a literal whole exponent. A literal beyond an `i64`
/// scales a dimension beyond 1,024, which is no well formed type: none.
fn pow_type<M: TableBuffer<(usize, i64)>>(
    a: &Elem,
    b: &Elem,
    lit: &Literal,
    host: &mut M,
) -> Result<Option<Elem>, Stop> {
    Ok(match (kind_of(a), kind_of(b)) {
        (Some(Kind::Dim(d)), Some(Kind::Dim(e))) => {
            if !e.is_empty() {
                None
            } else if d.is_empty() {
                Some(Elem::Number)
            } else {
                match lit {
                    Literal::Whole(k) => of_dim_opt(dim_scale(d, *k, host.fresh(d.len())?)),
                    _ => None,
                }
            }
        }
        (Some(Kind::Dim(d)), Some(Kind::Ratio)) => {
            if d.is_empty() {
                Some(Elem::Number)
            } else {
                None
            }
        }
        (Some(Kind::Ratio), Some(Kind::Dim(e))) => {
            if e.is_empty() {
                Some(Elem::Measure(Meas::Ratio))
            } else {
                None
            }
        }
        (Some(Kind::Ratio), Some(Kind::Ratio)) => Some(Elem::Measure(Meas::Ratio)),
        _ => None,
    })
}

/// `roundType`: the kind of the operands of a rounding, with or without a step.
fn round_type<M: TableBuffer<(usize, i64)>>(
    args: &[Elem],
    host: &mut M,
) -> Result<Option<Elem>, Stop> {
    Ok(if args.len() == 1 {
        match kind_of(&args[0]) {
            Some(Kind::Ratio) => Some(Elem::Measure(Meas::Ratio)),
            Some(Kind::Dim(d)) => Some(of_dim(copy_slice(d, host)?)),
            None => None,
        }
    } else if args.len() == 2 {
        match (kind_of(&args[0]), kind_of(&args[1])) {
            (Some(Kind::Ratio), Some(Kind::Ratio)) => Some(Elem::Measure(Meas::Ratio)),
            (Some(Kind::Dim(d)), Some(Kind::Dim(e))) => {
                if same_dimension(d, e) {
                    Some(of_dim(copy_slice(d, host)?))
                } else {
                    None
                }
            }
            _ => None,
        }
    } else {
        None
    })
}

/// Whether an element type is a number.
fn is_number(e: &Elem) -> bool {
    matches!(e, Elem::Number)
}

/// Whether an element type is a boolean.
fn is_boolean(e: &Elem) -> bool {
    matches!(e, Elem::Boolean)
}

/// Whether an element type is a text.
fn is_text(e: &Elem) -> bool {
    matches!(e, Elem::Text)
}

/// Whether an element type is the ratio.
fn is_ratio(e: &Elem) -> bool {
    matches!(e, Elem::Measure(Meas::Ratio))
}

/// `Some(t)` when a condition holds.
fn when(c: bool, t: Elem) -> Option<Elem> {
    if c {
        Some(t)
    } else {
        None
    }
}

/// `opType`: the type of a primitive on operands of these types, with the literal of each.
pub fn op_type(op: Op, elems: &[Elem], lits: &[Literal]) -> Option<Elem> {
    copied(try_op_type(op, elems, lits, &mut Direct))
}

pub(super) fn try_op_type<M: TableBuffer<(usize, i64)>>(
    op: Op,
    elems: &[Elem],
    lits: &[Literal],
    host: &mut M,
) -> Result<Option<Elem>, Stop> {
    let n = elems.len();
    Ok(match op {
        Op::Add | Op::Sub => {
            if n == 2 {
                add_type(&elems[0], &elems[1], host)?
            } else {
                None
            }
        }
        Op::Mod => when(
            n == 2 && is_number(&elems[0]) && is_number(&elems[1]),
            Elem::Number,
        ),
        Op::Mul => {
            if n == 2 {
                mul_type(&elems[0], &elems[1], host)?
            } else {
                None
            }
        }
        Op::Div => {
            if n == 2 {
                div_type(&elems[0], &elems[1], host)?
            } else {
                None
            }
        }
        Op::Pow => {
            if n == 2 && lits.len() == 2 {
                pow_type(&elems[0], &elems[1], &lits[1], host)?
            } else {
                None
            }
        }
        Op::Abs => {
            if n == 1 {
                round_type(elems, host)?
            } else {
                None
            }
        }
        Op::Round | Op::Floor | Op::Ceil => round_type(elems, host)?,
        Op::Sqrt
        | Op::Sin
        | Op::Cos
        | Op::Tan
        | Op::Asin
        | Op::Acos
        | Op::Atan
        | Op::Log
        | Op::Exp => when(n == 1 && is_number(&elems[0]), Elem::Number),
        Op::Lt | Op::Le | Op::Gt | Op::Ge => when(
            n == 2 && same_elem(&elems[0], &elems[1]) && is_ordered(&elems[0]),
            Elem::Boolean,
        ),
        Op::Is => when(
            n == 2
                && same_elem(&elems[0], &elems[1])
                && (is_boolean(&elems[0]) || is_text(&elems[0]) || is_ordered(&elems[0])),
            Elem::Boolean,
        ),
        Op::Not => when(n == 1 && is_boolean(&elems[0]), Elem::Boolean),
        Op::ToNumber => when(n == 1 && is_ratio(&elems[0]), Elem::Number),
        Op::ToRatio => when(n == 1 && is_number(&elems[0]), Elem::Measure(Meas::Ratio)),
        Op::TextLength => when(n == 1 && is_text(&elems[0]), Elem::Number),
    })
}

#[cfg(test)]
mod tests;
