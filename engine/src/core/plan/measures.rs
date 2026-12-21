//! Measures, dimensions and the shape of a definition as `plan` decides them (`Static.lean`,
//! `Typing.lean`, `Rules.lean`): `Program.dim`, `Program.MeasureOk`, `Program.Linked`,
//! `Program.ShapeOk`, and the lookups of members, sizes and keys.

use crate::eval::storage::Stop;
use crate::eval::table::KeyTable;
use crate::ir::program::{same_rational, Definition, MeasureDecl, Node, Program};
use crate::ir::syntax::{Elem, KeyPart, Ty};
use crate::math::naturals::{self, Natural};
use crate::math::orders::Order;
use crate::math::rationals;
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;
use crate::plan::reports::{MeasureBuffer, ReportBuffer};
use crate::plan::types::{contains, fits_i64, try_key_part_of};

/// `Definition.member`: the index of the first member with a label.
pub fn find_member(def: &Definition, label: usize) -> Option<usize> {
    let mut found = None;
    let mut i = 0;
    while found.is_none() && i < def.members.len() {
        if def.members[i].label == label {
            found = Some(i);
        }
        i += 1;
    }
    found
}

/// `Program.memberTy`: the declared type of the first member of a definition with a label.
pub fn member_ty(program: &Program, d: usize, label: usize) -> Option<&Ty> {
    if d < program.definitions.len() {
        match find_member(&program.definitions[d], label) {
            Some(i) => Some(&program.definitions[d].members[i].ty),
            None => None,
        }
    } else {
        None
    }
}

/// First declaration at a valid definition, with or without the planner's index.
pub(super) fn declaration(
    index: Option<&KeyTable>,
    program: &Program,
    d: usize,
    label: usize,
) -> Option<usize> {
    match index {
        Some(table) => table.get((d, label, 0)),
        None => find_member(&program.definitions[d], label),
    }
}

/// The first declared type, borrowed so checks can reject it without a copy.
pub(super) fn indexed_member_ty<'a>(
    index: Option<&KeyTable>,
    program: &'a Program,
    d: usize,
    label: usize,
) -> Option<&'a Ty> {
    let mut out = None;
    if d < program.definitions.len() {
        if let Some(i) = declaration(index, program, d, label) {
            out = Some(&program.definitions[d].members[i].ty);
        }
    }
    out
}

/// `Definition.size`: the expression of the size of the unit `u` in the first table of the
/// measure `m` that a definition holds, in the first row with the name.
pub fn find_size(def: &Definition, m: usize, u: usize) -> Option<usize> {
    let mut table = None;
    let mut i = 0;
    while table.is_none() && i < def.tables.len() {
        if def.tables[i].measure == m {
            table = Some(i);
        }
        i += 1;
    }
    match table {
        None => None,
        Some(t) => {
            let mut found = None;
            let mut j = 0;
            while found.is_none() && j < def.tables[t].rows.len() {
                if def.tables[t].rows[j].name == u {
                    found = Some(def.tables[t].rows[j].size);
                }
                j += 1;
            }
            found
        }
    }
}

/// `Definition.constSize` is some: the size of the unit is a number literal.
pub fn has_const_size(program: &Program, d: usize, m: usize, u: usize) -> bool {
    let mut out = false;
    if let Some(e) = find_size(&program.definitions[d], m, u) {
        out = matches!(program.exprs.nodes[e], Node::Number(_));
    }
    out
}

/// `Definition.constSize` is the same number in two definitions.
pub fn same_const_size(program: &Program, d: usize, e: usize, m: usize, u: usize) -> bool {
    let mut out = false;
    if let (Some(x), Some(y)) = (
        find_size(&program.definitions[d], m, u),
        find_size(&program.definitions[e], m, u),
    ) {
        out = same_number(program, x, y);
    }
    out
}

/// Two expressions are number literals that are equal.
fn same_number(program: &Program, x: usize, y: usize) -> bool {
    match (&program.exprs.nodes[x], &program.exprs.nodes[y]) {
        (Node::Number(p), Node::Number(q)) => same_rational(p, q),
        _ => false,
    }
}

/// Select the first member for the label before constructing its key part.
fn key_part_of_label<M: TableBuffer<(usize, i64)>>(
    def: &Definition,
    label: usize,
    host: &mut M,
) -> Result<Option<KeyPart>, Stop> {
    if let Some(m) = find_member(def, label) {
        if let Ty::Elem(e) = &def.members[m].ty {
            return try_key_part_of(e, host);
        }
    }
    Ok(None)
}

/// `Definition.keyParts`: construct the parts in declaration order.
pub(super) fn key_parts<M: TableBuffer<KeyPart> + TableBuffer<(usize, i64)>>(
    def: &Definition,
    host: &mut M,
) -> Result<Option<Vec<KeyPart>>, Stop> {
    let mut parts = host.fresh(def.key.len())?;
    let mut i = 0;
    let mut valid = true;
    while valid && i < def.key.len() {
        match key_part_of_label(def, def.key[i], host)? {
            Some(part) => parts.push(part),
            None => valid = false,
        }
        i += 1;
    }
    if valid {
        Ok(Some(parts))
    } else {
        Ok(None)
    }
}

/// A whole number of any size, with its sign: the exponents of a dimension while it is computed,
/// which no machine word bounds (`Dimension` of the Lean is `Nat →₀ Int`).
#[derive(Clone)]
pub struct Wide {
    pub negative: bool,
    pub magnitude: Natural,
}

/// A machine integer as a `Wide`.
pub fn wide_of(x: i64) -> Wide {
    match try_wide_of(&mut Direct, x) {
        Ok(value) => value,
        Err(_) => panic!("BUG: a machine integer fits in two limbs"),
    }
}

fn try_wide_of<M: MeasureBuffer>(host: &mut M, x: i64) -> Result<Wide, Stop> {
    Ok(Wide {
        negative: x < 0,
        magnitude: naturals::try_from_u64(host, rationals::magnitude(x))?,
    })
}

/// Whether a `Wide` is zero.
pub fn wide_is_zero(a: &Wide) -> bool {
    naturals::is_zero(&a.magnitude)
}

/// The sum of two `Wide`.
fn wide_add<M: MeasureBuffer>(host: &mut M, a: &Wide, b: &Wide) -> Result<Wide, Stop> {
    if a.negative == b.negative {
        Ok(Wide {
            negative: a.negative,
            magnitude: naturals::try_add(host, &a.magnitude, &b.magnitude)?,
        })
    } else {
        match naturals::compare(&a.magnitude, &b.magnitude) {
            Order::Equal => Ok(Wide {
                negative: false,
                magnitude: naturals::zero(),
            }),
            Order::Greater => Ok(Wide {
                negative: a.negative,
                magnitude: naturals::try_subtract(host, &a.magnitude, &b.magnitude)?,
            }),
            Order::Less => Ok(Wide {
                negative: b.negative,
                magnitude: naturals::try_subtract(host, &b.magnitude, &a.magnitude)?,
            }),
        }
    }
}

/// The product of two `Wide`.
fn wide_mul<M: MeasureBuffer>(host: &mut M, a: &Wide, b: &Wide) -> Result<Wide, Stop> {
    let magnitude = naturals::try_multiply(host, &a.magnitude, &b.magnitude)?;
    Ok(Wide {
        negative: a.negative != b.negative && !naturals::is_zero(&magnitude),
        magnitude,
    })
}

/// Two `Wide` are equal.
pub fn wide_same(a: &Wide, b: &Wide) -> bool {
    a.negative == b.negative && naturals::same(&a.magnitude, &b.magnitude)
}

/// A `Wide` as an `i64`, when it is one.
pub fn wide_to_i64(a: &Wide) -> Option<i64> {
    if naturals::bit_length(&a.magnitude) > 64 {
        None
    } else {
        let m = naturals::low_u64(&a.magnitude) as i128;
        let x = if a.negative { -m } else { m };
        if fits_i64(x) {
            Some(x as i64)
        } else {
            None
        }
    }
}

/// A dimension with exponents of any size: sorted by measure, no exponent 0.
pub type WideDim = Vec<(usize, Wide)>;

/// `d + k • e` for dimensions.
pub fn wide_dim_axpy(d: &[(usize, Wide)], k: &Wide, e: &[(usize, Wide)]) -> WideDim {
    match try_wide_dim_axpy(&mut Direct, d, k, e) {
        Ok(result) => result,
        Err(_) => panic!("BUG: direct dimension arithmetic requires representable limb counts"),
    }
}

fn try_wide_dim_axpy<M: MeasureBuffer>(
    host: &mut M,
    d: &[(usize, Wide)],
    k: &Wide,
    e: &[(usize, Wide)],
) -> Result<WideDim, Stop> {
    let mut out: WideDim = Vec::new();
    let mut i = 0;
    let mut j = 0;
    while i < d.len() || j < e.len() {
        let from_d = j >= e.len() || (i < d.len() && d[i].0 <= e[j].0);
        let from_e = i >= d.len() || (j < e.len() && e[j].0 <= d[i].0);
        let measure = if from_d { d[i].0 } else { e[j].0 };
        let mut sum = Wide {
            negative: false,
            magnitude: naturals::zero(),
        };
        if from_d {
            sum = wide_add(host, &sum, &d[i].1)?;
            i += 1;
        }
        if from_e {
            let product = wide_mul(host, k, &e[j].1)?;
            sum = wide_add(host, &sum, &product)?;
            j += 1;
        }
        if !wide_is_zero(&sum) {
            out = host.term(out, (measure, sum))?;
        }
    }
    Ok(out)
}

/// Two dimensions with exponents of any size are equal.
fn wide_dim_same(a: &[(usize, Wide)], b: &[(usize, Wide)]) -> bool {
    let mut same = a.len() == b.len();
    let mut i = 0;
    while same && i < a.len() {
        same = a[i].0 == b[i].0 && wide_same(&a[i].1, &b[i].1);
        i += 1;
    }
    same
}

/// The number of factors of a measure that is declared from others, zero for another.
pub(super) fn factor_count(program: &Program, m: usize) -> usize {
    let mut n = 0;
    if m < program.measures.len() {
        if let MeasureDecl::Derived(fs) = &program.measures[m] {
            n = fs.len();
        }
    }
    n
}

/// The measure of the `j`th factor of a derived measure.
pub(super) fn factor_measure(program: &Program, m: usize, j: usize) -> usize {
    match &program.measures[m] {
        MeasureDecl::Derived(fs) => fs[j].0,
        MeasureDecl::Own => panic!("BUG: an own measure has no factors"),
    }
}

/// The exponent of the `j`th factor of a derived measure.
pub(super) fn factor_exponent(program: &Program, m: usize, j: usize) -> i64 {
    match &program.measures[m] {
        MeasureDecl::Derived(fs) => fs[j].1,
        MeasureDecl::Own => panic!("BUG: an own measure has no factors"),
    }
}

/// Whether a measure is declared with a dimension of its own.
pub(super) fn is_own(program: &Program, m: usize) -> bool {
    m < program.measures.len() && matches!(program.measures[m], MeasureDecl::Own)
}

/// Visit each declared factor once, recording cycles through the starting
/// measure. Diagnostics also need the dimension of a cyclic declaration.
pub(super) fn reachable_measures<M: MeasureBuffer>(
    host: &mut M,
    program: &Program,
    m: usize,
    complete: bool,
) -> Result<(Vec<usize>, bool), Stop> {
    let mut seen = host.word(Vec::new(), m)?;
    let mut cycle = false;
    let mut i = 0;
    let mut j = 0;
    while i < seen.len() && (complete || !cycle) {
        if j < factor_count(program, seen[i]) {
            let f = factor_measure(program, seen[i], j);
            if f == m {
                cycle = true;
            } else if f < program.measures.len() && !contains(&seen, f) {
                seen = host.word(seen, f)?;
            }
            j += 1;
        } else {
            i += 1;
            j = 0;
        }
    }
    Ok((seen, cycle))
}

/// The position of a measure in a list of measures.
fn position(ids: &[usize], m: usize) -> Option<usize> {
    let mut found = None;
    let mut i = 0;
    while found.is_none() && i < ids.len() {
        if ids[i] == m {
            found = Some(i);
        }
        i += 1;
    }
    found
}

/// The dimension of one measure with one more fuel than `cur` has for the measures `ids`.
fn dim_of_step<M: MeasureBuffer>(
    host: &mut M,
    program: &Program,
    ids: &[usize],
    cur: &[WideDim],
    i: usize,
) -> Result<WideDim, Stop> {
    let mut d: WideDim = Vec::new();
    if is_own(program, ids[i]) {
        let own = try_wide_of(host, 1)?;
        d = host.term(d, (ids[i], own))?;
    } else {
        let mut j = 0;
        while j < factor_count(program, ids[i]) {
            if let Some(p) = position(ids, factor_measure(program, ids[i], j)) {
                let factor = try_wide_of(host, factor_exponent(program, ids[i], j))?;
                d = try_wide_dim_axpy(host, &d, &factor, &cur[p])?;
            }
            j += 1;
        }
    }
    Ok(d)
}

/// One step of `Program.dimFuel`: the dimensions of the measures `ids` with one more fuel than
/// `cur` has. A measure that is not in `ids` is not one of the program, and has dimension 0.
fn dim_step<M: MeasureBuffer>(
    host: &mut M,
    program: &Program,
    ids: &[usize],
    cur: &[WideDim],
    mut next: Vec<WideDim>,
) -> Result<Vec<WideDim>, Stop> {
    let mut i = 0;
    while i < ids.len() {
        next[i] = dim_of_step(host, program, ids, cur, i)?;
        i += 1;
    }
    Ok(next)
}

/// `Program.dim` with exponents of any size: `dimFuel` with the fuel of the number of measures.
/// The fuel gives the same result as more once a step changes nothing, so the steps stop there.
pub fn dim_wide(program: &Program, m: usize) -> WideDim {
    match try_dim_wide(&mut Direct, program, m) {
        Ok(value) => value,
        Err(_) => panic!("BUG: direct dimension construction cannot refuse storage"),
    }
}

fn try_dim_wide<M: TableBuffer<WideDim> + MeasureBuffer>(
    host: &mut M,
    program: &Program,
    m: usize,
) -> Result<WideDim, Stop> {
    if m >= program.measures.len() {
        return Ok(Vec::new());
    }
    if is_own(program, m) {
        let own = try_wide_of(host, 1)?;
        return host.term(Vec::new(), (m, own));
    }
    let (ids, _) = reachable_measures(host, program, m, true)?;
    dimension_from(host, program, m, ids)
}

fn empty_dimensions(mut rows: Vec<WideDim>, count: usize) -> Vec<WideDim> {
    let mut i = 0;
    while i < count {
        rows.push(Vec::new());
        i += 1;
    }
    rows
}

/// Each round reads only the preceding round. Reuse the two tables until
/// the dimensions stabilise or the program's measure count is reached.
pub(super) fn dimension_from<M: TableBuffer<WideDim> + MeasureBuffer>(
    host: &mut M,
    program: &Program,
    m: usize,
    ids: Vec<usize>,
) -> Result<WideDim, Stop> {
    let cur = host.fresh(ids.len())?;
    let spare = host.fresh(ids.len())?;
    let mut result = dimension_rounds(host, program, &ids, cur, spare)?;
    match position(&ids, m) {
        Some(p) => {
            let mut dimension = Vec::new();
            core::mem::swap(&mut dimension, &mut result[p]);
            Ok(dimension)
        }
        None => panic!("BUG: a measure is reachable from itself"),
    }
}

fn dimensions_stable(cur: &[WideDim], next: &[WideDim]) -> bool {
    let mut stable = true;
    let mut k = 0;
    while stable && k < next.len() {
        stable = wide_dim_same(&next[k], &cur[k]);
        k += 1;
    }
    stable
}

fn dimension_rounds<M: MeasureBuffer>(
    host: &mut M,
    program: &Program,
    ids: &[usize],
    current: Vec<WideDim>,
    scratch: Vec<WideDim>,
) -> Result<Vec<WideDim>, Stop> {
    let mut cur = empty_dimensions(current, ids.len());
    let mut spare = empty_dimensions(scratch, ids.len());
    let mut fuel = 0;
    let mut stable = false;
    while !stable && fuel < program.measures.len() {
        let next = dim_step(host, program, ids, &cur, spare)?;
        stable = dimensions_stable(&cur, &next);
        spare = cur;
        cur = next;
        fuel += 1;
    }
    Ok(cur)
}

/// A dimension whose exponents are `i64`, when they are.
pub fn narrow_dim(d: &[(usize, Wide)]) -> Option<Vec<(usize, i64)>> {
    narrow_into(d, Vec::new())
}

fn narrow_into(d: &[(usize, Wide)], mut out: Vec<(usize, i64)>) -> Option<Vec<(usize, i64)>> {
    let mut ok = true;
    let mut i = 0;
    while ok && i < d.len() {
        match wide_to_i64(&d[i].1) {
            Some(x) => out.push((d[i].0, x)),
            None => ok = false,
        }
        i += 1;
    }
    if ok {
        Some(out)
    } else {
        None
    }
}

/// `Program.dim`, when its exponents are `i64`: otherwise some exponent is beyond 1,024 and no
/// type of the Rust has the dimension.
pub fn dim(program: &Program, m: usize) -> Option<Vec<(usize, i64)>> {
    match try_dim(&mut Direct, program, m) {
        Ok(value) => value,
        Err(_) => panic!("BUG: direct dimension construction cannot refuse storage"),
    }
}

pub(crate) fn try_dim<M: TableBuffer<WideDim> + MeasureBuffer + TableBuffer<(usize, i64)>>(
    host: &mut M,
    program: &Program,
    m: usize,
) -> Result<Option<Vec<(usize, i64)>>, Stop> {
    let wide = try_dim_wide(host, program, m)?;
    let result = host.fresh(wide.len())?;
    Ok(narrow_into(&wide, result))
}

/// `Program.combDim` with exponents of any size: the sum of the dimensions of the measures, each
/// to its exponent.
pub fn comb_dim_wide(program: &Program, fs: &[(usize, i64)]) -> WideDim {
    match try_comb_dim_wide(&mut Direct, program, fs) {
        Ok(value) => value,
        Err(_) => panic!("BUG: direct dimension construction cannot refuse storage"),
    }
}

fn try_comb_dim_wide<M: TableBuffer<WideDim> + MeasureBuffer>(
    host: &mut M,
    program: &Program,
    fs: &[(usize, i64)],
) -> Result<WideDim, Stop> {
    let mut acc = Vec::new();
    let mut i = 0;
    while i < fs.len() {
        let factor = try_wide_of(host, fs[i].1)?;
        let dimension = try_dim_wide(host, program, fs[i].0)?;
        acc = try_wide_dim_axpy(host, &acc, &factor, &dimension)?;
        i += 1;
    }
    Ok(acc)
}

/// `Program.combDim`, when its exponents are `i64`.
pub fn comb_dim(program: &Program, fs: &[(usize, i64)]) -> Option<Vec<(usize, i64)>> {
    match try_comb_dim(&mut Direct, program, fs) {
        Ok(value) => value,
        Err(_) => panic!("BUG: direct dimension construction cannot refuse storage"),
    }
}

pub(super) fn try_comb_dim<M: TableBuffer<WideDim> + MeasureBuffer + TableBuffer<(usize, i64)>>(
    host: &mut M,
    program: &Program,
    fs: &[(usize, i64)],
) -> Result<Option<Vec<(usize, i64)>>, Stop> {
    let wide = try_comb_dim_wide(host, program, fs)?;
    let result = host.fresh(wide.len())?;
    Ok(narrow_into(&wide, result))
}

/// `P.holders m`: the definitions that hold a table of the measure.
fn holders<M: ReportBuffer>(host: &mut M, program: &Program, m: usize) -> Result<Vec<usize>, Stop> {
    let mut out = Vec::new();
    let mut d = 0;
    while d < program.definitions.len() {
        let mut held = false;
        let mut t = 0;
        while !held && t < program.definitions[d].tables.len() {
            held = program.definitions[d].tables[t].measure == m;
            t += 1;
        }
        if held {
            out = host.word(out, d)?;
        }
        d += 1;
    }
    Ok(out)
}

/// `Program.Shares m d e`: two definitions have a unit of one name and one constant size in their
/// tables of the measure.
fn shares(program: &Program, m: usize, d: usize, e: usize) -> bool {
    let mut found = false;
    let mut t = 0;
    while !found && t < program.definitions[d].tables.len() {
        if program.definitions[d].tables[t].measure == m {
            let mut r = 0;
            while !found && r < program.definitions[d].tables[t].rows.len() {
                let u = program.definitions[d].tables[t].rows[r].name;
                found = same_const_size(program, d, e, m, u);
                r += 1;
            }
        }
        t += 1;
    }
    found
}

/// Whether a definition has a unit of constant size in its table of the measure.
fn defines_constant_unit(program: &Program, d: usize, m: usize) -> bool {
    let mut found = false;
    let mut t = 0;
    while !found && t < program.definitions[d].tables.len() {
        if program.definitions[d].tables[t].measure == m {
            let mut r = 0;
            while !found && r < program.definitions[d].tables[t].rows.len() {
                let u = program.definitions[d].tables[t].rows[r].name;
                found = has_const_size(program, d, m, u);
                r += 1;
            }
        }
        t += 1;
    }
    found
}

/// Whether some definition has a unit of constant size in its table of the measure.
fn has_constant_unit(program: &Program, m: usize) -> bool {
    let mut found = false;
    let mut d = 0;
    while !found && d < program.definitions.len() {
        found = defines_constant_unit(program, d, m);
        d += 1;
    }
    found
}

/// Each definition enters the search at most once. The caller reserves one
/// slot per holder before the first insertion.
fn connected(program: &Program, m: usize, hs: &[usize], mut seen: Vec<usize>) -> bool {
    seen.push(hs[0]);
    let mut q = 0;
    while q < seen.len() {
        let mut k = 0;
        while k < hs.len() {
            if !contains(&seen, hs[k]) && shares(program, m, seen[q], hs[k]) {
                seen.push(hs[k]);
            }
            k += 1;
        }
        q += 1;
    }
    seen.len() == hs.len()
}

/// `Program.Linked`: all holders share a chain of constant units.
pub(super) fn linked<M: ReportBuffer>(
    host: &mut M,
    program: &Program,
    m: usize,
) -> Result<bool, Stop> {
    let hs = holders(host, program, m)?;
    if hs.is_empty() {
        Ok(true)
    } else {
        let seen = host.words(hs.len())?;
        Ok(connected(program, m, &hs, seen) && has_constant_unit(program, m))
    }
}

/// The factors of a derived measure are measures of the program with exponents other than zero.
fn factors_ok(program: &Program, m: usize) -> bool {
    let mut ok = true;
    let mut j = 0;
    while ok && j < factor_count(program, m) {
        ok = factor_measure(program, m, j) < program.measures.len()
            && factor_exponent(program, m, j) != 0;
        j += 1;
    }
    ok
}

/// Whether every exponent of a dimension has an absolute value of at most `bound`.
pub fn wide_within(d: &[(usize, Wide)], bound: i64) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < d.len() {
        ok = match wide_to_i64(&d[i].1) {
            Some(x) => -bound <= x && x <= bound,
            None => false,
        };
        i += 1;
    }
    ok
}

/// The dimension of a measure is not empty and has exponents from -1,024 to 1,024.
fn dimension_ok(d: WideDim) -> bool {
    !d.is_empty() && wide_within(&d, 1024)
}

/// `Program.MeasureOk`: a derived measure is declared from measures of the program with exponents
/// other than zero, none of them itself and none made of it, and its dimension is not empty and has
/// exponents from -1,024 to 1,024;
/// the tables of one that has a dimension of its own are linked. A measure that is not one of
/// the program has no premise.
pub(super) fn try_measure_ok<M: ReportBuffer>(
    host: &mut M,
    program: &Program,
    i: usize,
) -> Result<bool, Stop> {
    if i >= program.measures.len() {
        Ok(true)
    } else if is_own(program, i) {
        linked(host, program, i)
    } else if factors_ok(program, i) {
        let (ids, cycle) = reachable_measures(host, program, i, false)?;
        if cycle {
            Ok(false)
        } else {
            let dimension = dimension_from(host, program, i, ids)?;
            Ok(dimension_ok(dimension))
        }
    } else {
        Ok(false)
    }
}

pub fn measure_ok(program: &Program, i: usize) -> bool {
    match try_measure_ok(&mut Direct, program, i) {
        Ok(valid) => valid,
        Err(_) => panic!("BUG: direct measure validation cannot refuse storage"),
    }
}

/// `KeyOk` and the rest of `Program.ShapeOk` for the labels of the members, the measures of the
/// tables and the names of the units: no label or name twice.
pub(super) fn distinct_labels(
    members: &crate::eval::table::KeyTable,
    d: usize,
    def: &Definition,
) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < def.members.len() {
        ok = super::is_first_member(members, d, def.members[i].label, i);
        i += 1;
    }
    ok
}

/// No measure is held by two tables of a definition.
pub(super) fn distinct_tables(def: &Definition) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < def.tables.len() {
        let mut j = i + 1;
        while ok && j < def.tables.len() {
            ok = def.tables[i].measure != def.tables[j].measure;
            j += 1;
        }
        i += 1;
    }
    ok
}

/// `Program.TableOk`: the table is of a measure of the program, with distinct unit names.
fn table_ok(program: &Program, d: usize, t: usize) -> bool {
    let mut ok = program.definitions[d].tables[t].measure < program.measures.len();
    let n = program.definitions[d].tables[t].rows.len();
    let mut i = 0;
    while ok && i < n {
        let mut j = i + 1;
        while ok && j < n {
            ok = program.definitions[d].tables[t].rows[i].name
                != program.definitions[d].tables[t].rows[j].name;
            j += 1;
        }
        i += 1;
    }
    ok
}

/// Classify a key member without copying its dimension.
fn key_range(members: &KeyTable, d: usize, def: &Definition, label: usize) -> Option<bool> {
    match members.get((d, label, 0)) {
        Some(slot) => match &def.members[slot].ty {
            Ty::Elem(Elem::Range(_)) => Some(true),
            Ty::Elem(Elem::Boolean | Elem::Text | Elem::Number | Elem::Measure(_)) => Some(false),
            _ => None,
        },
        None => None,
    }
}

/// Check every part even after a misplaced range. An unusable part takes precedence.
pub(super) fn key_shape(members: &KeyTable, d: usize, def: &Definition) -> Option<bool> {
    let mut valid = true;
    let mut i = 0;
    while i < def.key.len() {
        match key_range(members, d, def, def.key[i]) {
            Some(true) => {
                if i + 1 < def.key.len() {
                    valid = false;
                }
            }
            Some(false) => {}
            None => return None,
        }
        i += 1;
    }
    Some(valid)
}

/// The key of the definition `d` has no label twice.
pub(super) fn key_distinct(program: &Program, d: usize) -> bool {
    let key = &program.definitions[d].key;
    let mut ok = true;
    let mut i = 0;
    while ok && i < key.len() {
        let mut j = i + 1;
        while ok && j < key.len() {
            ok = key[i] != key[j];
            j += 1;
        }
        i += 1;
    }
    ok
}

/// The key names distinct members whose types form a valid key.
fn key_ok(members: &KeyTable, program: &Program, d: usize) -> bool {
    key_distinct(program, d) && matches!(key_shape(members, d, &program.definitions[d]), Some(true))
}

/// `Program.ShapeOk` of the definition `d`: distinct labels, tables of distinct measures that are
/// well formed, and a well formed key. A definition that is not one of the program has no premise.
pub fn shape_ok(members: &crate::eval::table::KeyTable, program: &Program, d: usize) -> bool {
    if d >= program.definitions.len() {
        return true;
    }
    let mut ok = distinct_labels(members, d, &program.definitions[d])
        && distinct_tables(&program.definitions[d]);
    let mut t = 0;
    while ok && t < program.definitions[d].tables.len() {
        ok = table_ok(program, d, t);
        t += 1;
    }
    ok && key_ok(members, program, d)
}

#[cfg(test)]
mod tests;
