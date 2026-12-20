//! Measures, dimensions and the shape of a definition as `plan` decides them (`Static.lean`,
//! `Typing.lean`, `Rules.lean`): `Program.dim`, `Program.MeasureOk`, `Program.Linked`,
//! `Program.ShapeOk`, and the lookups of members, sizes and keys.

use crate::ir::program::{same_rational, Definition, MeasureDecl, Node, Program};
use crate::ir::syntax::{KeyPart, Ty};
use crate::math::naturals::{self, Natural};
use crate::math::orders::Order;
use crate::math::rationals;
use crate::plan::types::{clone_ty, contains, fits_i64, is_range, key_part_of, single};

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

/// `Program.memberTy`, as a copy.
pub fn member_ty_copy(program: &Program, d: usize, label: usize) -> Option<Ty> {
    let mut out = None;
    if d < program.definitions.len() {
        if let Some(i) = find_member(&program.definitions[d], label) {
            out = Some(clone_ty(&program.definitions[d].members[i].ty));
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

/// The part of a key that the member with a label is, if it is one.
fn key_part_of_label(def: &Definition, label: usize) -> Option<KeyPart> {
    let mut out = None;
    if let Some(m) = find_member(def, label) {
        if let Ty::Elem(e) = &def.members[m].ty {
            out = key_part_of(e);
        }
    }
    out
}

/// `Definition.keyParts`: the parts of the key of a definition, each the type of a member that is
/// a part of a key.
pub fn key_parts(def: &Definition) -> Option<Vec<KeyPart>> {
    let mut parts = Vec::new();
    let mut ok = true;
    let mut i = 0;
    while ok && i < def.key.len() {
        match key_part_of_label(def, def.key[i]) {
            Some(p) => parts.push(p),
            None => ok = false,
        }
        i += 1;
    }
    let mut out = None;
    if ok {
        out = Some(parts);
    }
    out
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
    Wide {
        negative: x < 0,
        magnitude: naturals::from_u64(rationals::magnitude(x)),
    }
}

/// Whether a `Wide` is zero.
pub fn wide_is_zero(a: &Wide) -> bool {
    naturals::is_zero(&a.magnitude)
}

/// The sum of two `Wide`.
pub fn wide_add(a: &Wide, b: &Wide) -> Wide {
    if a.negative == b.negative {
        Wide {
            negative: a.negative,
            magnitude: naturals::add(&a.magnitude, &b.magnitude),
        }
    } else {
        match naturals::compare(&a.magnitude, &b.magnitude) {
            Order::Equal => Wide {
                negative: false,
                magnitude: naturals::zero(),
            },
            Order::Greater => Wide {
                negative: a.negative,
                magnitude: naturals::subtract(&a.magnitude, &b.magnitude),
            },
            Order::Less => Wide {
                negative: b.negative,
                magnitude: naturals::subtract(&b.magnitude, &a.magnitude),
            },
        }
    }
}

/// The product of two `Wide`.
pub fn wide_mul(a: &Wide, b: &Wide) -> Wide {
    let magnitude = naturals::multiply(&a.magnitude, &b.magnitude);
    Wide {
        negative: a.negative != b.negative && !naturals::is_zero(&magnitude),
        magnitude,
    }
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
            sum = wide_add(&sum, &d[i].1);
            i += 1;
        }
        if from_e {
            sum = wide_add(&sum, &wide_mul(k, &e[j].1));
            j += 1;
        }
        if !wide_is_zero(&sum) {
            out.push((measure, sum));
        }
    }
    out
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

/// The measures a measure is declared from, directly or through others, and itself, in the order
/// found; a measure that is not one of the program is not followed.
fn reachable_measures(program: &Program, m: usize) -> Vec<usize> {
    let mut seen = single(m);
    let mut i = 0;
    while i < seen.len() {
        let mut j = 0;
        while j < factor_count(program, seen[i]) {
            let f = factor_measure(program, seen[i], j);
            if f < program.measures.len() && !contains(&seen, f) {
                seen.push(f);
            }
            j += 1;
        }
        i += 1;
    }
    seen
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
fn dim_of_step(program: &Program, ids: &[usize], cur: &[WideDim], i: usize) -> WideDim {
    let mut d: WideDim = Vec::new();
    if is_own(program, ids[i]) {
        d.push((ids[i], wide_of(1)));
    } else {
        let mut j = 0;
        while j < factor_count(program, ids[i]) {
            if let Some(p) = position(ids, factor_measure(program, ids[i], j)) {
                d = wide_dim_axpy(&d, &wide_of(factor_exponent(program, ids[i], j)), &cur[p]);
            }
            j += 1;
        }
    }
    d
}

/// One step of `Program.dimFuel`: the dimensions of the measures `ids` with one more fuel than
/// `cur` has. A measure that is not in `ids` is not one of the program, and has dimension 0.
fn dim_step(program: &Program, ids: &[usize], cur: &[WideDim]) -> Vec<WideDim> {
    let mut next = Vec::new();
    let mut i = 0;
    while i < ids.len() {
        next.push(dim_of_step(program, ids, cur, i));
        i += 1;
    }
    next
}

/// `Program.dim` with exponents of any size: `dimFuel` with the fuel of the number of measures.
/// The fuel gives the same result as more once a step changes nothing, so the steps stop there.
pub fn dim_wide(program: &Program, m: usize) -> WideDim {
    let mut direct = Vec::new();
    if m >= program.measures.len() {
        return direct;
    }
    if is_own(program, m) {
        direct.push((m, wide_of(1)));
        return direct;
    }
    let ids = reachable_measures(program, m);
    let mut cur: Vec<WideDim> = Vec::new();
    let mut i = 0;
    while i < ids.len() {
        cur.push(Vec::new());
        i += 1;
    }
    let mut fuel = 0;
    let mut stable = false;
    while !stable && fuel < program.measures.len() {
        let next = dim_step(program, &ids, &cur);
        stable = true;
        let mut k = 0;
        while stable && k < next.len() {
            stable = wide_dim_same(&next[k], &cur[k]);
            k += 1;
        }
        cur = next;
        fuel += 1;
    }
    match position(&ids, m) {
        Some(p) => wide_dim_axpy(&[], &wide_of(1), &cur[p]),
        None => panic!("BUG: a measure is reachable from itself"),
    }
}

/// A dimension whose exponents are `i64`, when they are.
pub fn narrow_dim(d: &[(usize, Wide)]) -> Option<Vec<(usize, i64)>> {
    let mut out = Vec::new();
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
    narrow_dim(&dim_wide(program, m))
}

/// `Program.combDim` with exponents of any size: the sum of the dimensions of the measures, each
/// to its exponent.
pub fn comb_dim_wide(program: &Program, fs: &[(usize, i64)]) -> WideDim {
    let mut acc: WideDim = Vec::new();
    let mut i = 0;
    while i < fs.len() {
        acc = wide_dim_axpy(&acc, &wide_of(fs[i].1), &dim_wide(program, fs[i].0));
        i += 1;
    }
    acc
}

/// `Program.combDim`, when its exponents are `i64`.
pub fn comb_dim(program: &Program, fs: &[(usize, i64)]) -> Option<Vec<(usize, i64)>> {
    narrow_dim(&comb_dim_wide(program, fs))
}

/// `Relation.TransGen P.MadeOf i i`: a measure is declared from itself through others. A name that no
/// measure of the program has is made of nothing, so the queue holds measures of the program only.
pub(super) fn made_of_itself(program: &Program, i: usize) -> bool {
    let mut seen: Vec<usize> = Vec::new();
    let mut queue = single(i);
    let mut q = 0;
    let mut found = false;
    while !found && q < queue.len() {
        let mut j = 0;
        while !found && j < factor_count(program, queue[q]) {
            let f = factor_measure(program, queue[q], j);
            if f == i {
                found = true;
            } else if f < program.measures.len() && !contains(&seen, f) {
                seen.push(f);
                queue.push(f);
            }
            j += 1;
        }
        q += 1;
    }
    found
}

/// `P.holders m`: the definitions that hold a table of the measure.
pub fn holders(program: &Program, m: usize) -> Vec<usize> {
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
            out.push(d);
        }
        d += 1;
    }
    out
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

/// `Program.Linked`: the tables of the measure are linked by units of one name and one constant
/// size, and the measure has a unit of constant size.
pub fn linked(program: &Program, m: usize) -> bool {
    let hs = holders(program, m);
    let mut connected = true;
    if !hs.is_empty() {
        let mut seen = single(hs[0]);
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
        connected = seen.len() == hs.len();
    }
    connected && (hs.is_empty() || has_constant_unit(program, m))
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
pub fn dimension_ok(program: &Program, i: usize) -> bool {
    let d = dim_wide(program, i);
    !d.is_empty() && wide_within(&d, 1024)
}

/// `Program.MeasureOk`: a derived measure is declared from measures of the program with exponents
/// other than zero, none of them itself and none made of it, and its dimension is not empty and has
/// exponents from -1,024 to 1,024;
/// the tables of one that has a dimension of its own are linked. A measure that is not one of
/// the program has no premise.
pub fn measure_ok(program: &Program, i: usize) -> bool {
    if i >= program.measures.len() {
        true
    } else if is_own(program, i) {
        linked(program, i)
    } else {
        factors_ok(program, i) && !made_of_itself(program, i) && dimension_ok(program, i)
    }
}

/// `KeyOk` and the rest of `Program.ShapeOk` for the labels of the members, the measures of the
/// tables and the names of the units: no label or name twice.
pub(super) fn distinct_labels(def: &Definition) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < def.members.len() {
        let mut j = i + 1;
        while ok && j < def.members.len() {
            ok = def.members[i].label != def.members[j].label;
            j += 1;
        }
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

/// Of key parts only the last is a range.
pub(super) fn only_last_range(ps: &[KeyPart]) -> bool {
    let mut ok = true;
    let mut k = 0;
    while ok && k + 1 < ps.len() {
        ok = !is_range(&ps[k]);
        k += 1;
    }
    ok
}

/// `Program.KeyOk`: the key has no label twice, names members, and when it is not empty its parts
/// are those of types of a key of which only the last is a range.
fn key_ok(def: &Definition) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < def.key.len() {
        ok = find_member(def, def.key[i]).is_some();
        let mut j = i + 1;
        while ok && j < def.key.len() {
            ok = def.key[i] != def.key[j];
            j += 1;
        }
        i += 1;
    }
    if ok && !def.key.is_empty() {
        ok = match key_parts(def) {
            Some(ps) => only_last_range(&ps),
            None => false,
        };
    }
    ok
}

/// `Program.ShapeOk` of the definition `d`: distinct labels, tables of distinct measures that are
/// well formed, and a well formed key. A definition that is not one of the program has no premise.
pub fn shape_ok(program: &Program, d: usize) -> bool {
    if d >= program.definitions.len() {
        return true;
    }
    let mut ok =
        distinct_labels(&program.definitions[d]) && distinct_tables(&program.definitions[d]);
    let mut t = 0;
    while ok && t < program.definitions[d].tables.len() {
        ok = table_ok(program, d, t);
        t += 1;
    }
    ok && key_ok(&program.definitions[d])
}

#[cfg(test)]
mod tests;
