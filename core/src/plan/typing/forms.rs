//! The least type of each form of expression from the least types of its parts (`Typed`).
//!
//! The argument for each form is that the types of `Typed` of the form are the types of its
//! rule, and that these are the least type and the types above it that are well formed (or the
//! least type itself). A rule that gives a type that its expression carries (`project`,
//! `choose`, `violate`, `list`, `sum`, `given`, `name`) gives that one. A rule that needs a part
//! at a type, `Typed P Γ p T`, holds exactly when `check(least p, T)`. Where a rule picks an
//! element type `E` that the operand only needs to be typed at (`list_base`), the parts that
//! depend on `E` are typed with `E` the least one, since a part typed with a binder of a larger
//! type is typed with a binder of a smaller one.

use super::Typer;
use crate::ir::program::{Argument, Branch, Factor, Node, Program};
use crate::ir::syntax::{same_elem, same_key_parts, Elem, KeyPart, Meas, Op, RangeOf, Ty};
use crate::math::rationals::{self, Rational};
use crate::plan::measures::{comb_dim, find_member, find_size, key_parts, member_ty_copy};
use crate::plan::types::{
    callee, clone_elem, clone_key_parts, clone_meas, clone_ty, inst_defs, is_argument, is_ordered,
    key_part_elem, literal_of, op_type, range_elem, single, ty_sub, union_sets, Literal,
};

/// Whether a type is the element type given by a test on elements.
fn is_elem_boolean(t: &Ty) -> bool {
    match t {
        Ty::Elem(e) => matches!(e, Elem::Boolean),
        _ => false,
    }
}

/// The element type of a type that is an element type.
fn elem_of(t: &Ty) -> Option<Elem> {
    let mut out = None;
    if let Ty::Elem(e) = t {
        out = Some(clone_elem(e));
    }
    out
}

/// Whether the points of a text are code points that are no surrogates.
fn valid_points(points: &[u32]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < points.len() {
        let x = points[i];
        ok = x < 0xD800 || (0xDFFF < x && x < 0x110000);
        i += 1;
    }
    ok
}

/// Every type from a position on is a boolean.
fn all_boolean(kids: &[Ty]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < kids.len() {
        ok = is_elem_boolean(&kids[i]);
        i += 1;
    }
    ok
}

/// The first member of a definition with a label has a `given` as its expression.
fn is_given(program: &Program, d: usize, label: usize) -> bool {
    let mut out = false;
    if d < program.definitions.len() {
        if let Some(i) = find_member(&program.definitions[d], label) {
            let e = program.definitions[d].members[i].expr;
            out = matches!(program.exprs.nodes[e], Node::Given(_, _));
        }
    }
    out
}

/// The literal that an expression is, if it is a number literal.
fn literal_at(program: &Program, e: usize) -> Literal {
    let mut out = Literal::NotLiteral;
    if let Node::Number(q) = &program.exprs.nodes[e] {
        out = literal_of(q);
    }
    out
}

/// Whether an expression is a number literal that fits the exact arithmetic.
fn number_fits(q: &Rational) -> bool {
    rationals::fits(q)
}

/// `KeyParts P s ps` for the one `ps` it holds with: the set is not empty, and every definition of
/// it declares a key and has these key parts.
pub fn keys_of_definitions(program: &Program, s: &[usize]) -> Option<Vec<KeyPart>> {
    let mut common: Option<Vec<KeyPart>> = None;
    let mut ok = !s.is_empty();
    let mut i = 0;
    while ok && i < s.len() {
        ok = s[i] < program.definitions.len() && !program.definitions[s[i]].key.is_empty();
        if ok {
            let ps = key_parts(&program.definitions[s[i]]);
            ok = merge_key_parts(&mut common, ps);
        }
        i += 1;
    }
    let mut out = None;
    if ok {
        if let Some(c) = &common {
            out = Some(clone_key_parts(c));
        }
    }
    out
}

/// Add the key parts of one definition to those the definitions before it have, and whether they
/// are the same.
fn merge_key_parts(common: &mut Option<Vec<KeyPart>>, ps: Option<Vec<KeyPart>>) -> bool {
    match ps {
        None => false,
        Some(p) => match common {
            None => {
                *common = Some(p);
                true
            }
            Some(c) => same_key_parts(c, &p),
        },
    }
}

impl Typer {
    /// The least type of an expression from the least types of its parts, in order.
    pub(super) fn combine(
        &self,
        program: &Program,
        expr: usize,
        scope: usize,
        kids: &[Ty],
    ) -> Option<Ty> {
        match &program.exprs.nodes[expr] {
            Node::Boolean(_) => Some(Ty::Elem(Elem::Boolean)),
            Node::Number(q) => {
                if number_fits(q) {
                    Some(Ty::Elem(Elem::Number))
                } else {
                    None
                }
            }
            Node::Text(points) => {
                if valid_points(points) {
                    Some(Ty::Elem(Elem::Text))
                } else {
                    None
                }
            }
            Node::Given(l, fb) => self.given_type(program, *l, fb.is_some(), kids),
            Node::SelfInstance => {
                let t = Ty::Elem(Elem::Inst(single(self.definition)));
                if self.wf(program, &t) {
                    Some(t)
                } else {
                    None
                }
            }
            Node::Name(l) => self.declared_type(program, *l),
            Node::Binder(k) => self.binder(scope, *k),
            Node::Project(_, l, s, t) => self.project_type(program, &kids[0], *l, s, t),
            Node::Apply(f, _, args) => self.apply_type(program, *f, args, kids),
            Node::Unit(fs) => self.unit_type(program, fs, kids),
            Node::Prim(op, es) => self.prim_type(program, *op, es, kids),
            Node::Range(_, _) => range_type(&kids[0], &kids[1]),
            Node::Lower(_) | Node::Upper(_) => lower_type(&kids[0]),
            Node::Member(_, _) => member_type(&kids[0], &kids[1]),
            Node::And(_) | Node::Or(_) => {
                if all_boolean(kids) {
                    Some(Ty::Elem(Elem::Boolean))
                } else {
                    None
                }
            }
            Node::Choose(_, bs, t) => self.choose_type(program, bs, t, kids),
            Node::Violate(_, _, t) => self.violate_type(program, t, kids),
            Node::List(_, e) => self.list_type(program, e, kids),
            Node::Append(_, _) => self.append_type(program, &kids[0], &kids[1]),
            Node::Map(_, _) => self.map_type(program, &kids[0], &kids[1]),
            Node::Filter(_, _) => self.with_list(program, &kids[0], &kids[1], 0),
            Node::Sort(_, _, _) => self.sort_type(program, &kids[0], &kids[1]),
            Node::Find(_, _) => self.with_list(program, &kids[0], &kids[1], 1),
            Node::Any(_, _) | Node::All(_, _) => self.with_list(program, &kids[0], &kids[1], 2),
            Node::Sum(_, _, t) => self.sum_type(program, t, &kids[0], &kids[1]),
            Node::Product(_, _) => self.product_type(program, &kids[0], &kids[1]),
            Node::Top(_, _) => self.top_type(program, &kids[0], &kids[1]),
            Node::First(_) | Node::Last(_) => self.first_type(program, &kids[0]),
            Node::Unique(_) => self.unique_type(program, &kids[0], false),
            Node::Index(_) => self.unique_type(program, &kids[0], true),
            Node::Lookup(_, _) => self.lookup_type(program, kids),
            Node::SizeOf(_, _) => None,
        }
    }

    /// `Typed.given`: the declared type of the member, and the fallback has it.
    fn given_type(&self, program: &Program, l: usize, fallback: bool, kids: &[Ty]) -> Option<Ty> {
        let mut out = None;
        if let Some(t) = self.declared_type(program, l) {
            if !fallback || self.check(program, &kids[0], &t) {
                out = Some(t);
            }
        }
        out
    }

    /// The declared type of the member of the definition with a label, when it is well formed.
    fn declared_type(&self, program: &Program, l: usize) -> Option<Ty> {
        let mut out = None;
        if let Some(t) = member_ty_copy(program, self.definition, l) {
            if self.wf(program, &t) {
                out = Some(t);
            }
        }
        out
    }

    /// Whether a member `l` of the definition `d` has a type that reads below `t` in a callee.
    fn member_below(&self, program: &Program, d: usize, l: usize, t: &Ty) -> bool {
        match member_ty_copy(program, d, l) {
            Some(m) => ty_sub(&callee(&m), t),
            None => false,
        }
    }

    /// `Typed.project`.
    fn project_type(&self, program: &Program, e: &Ty, l: usize, s: &[usize], t: &Ty) -> Option<Ty> {
        let mut ok = self.check(program, e, &Ty::Elem(Elem::Inst(s.to_vec())));
        let mut i = 0;
        while ok && i < s.len() {
            ok = self.member_below(program, s[i], l, t);
            i += 1;
        }
        let mut out = None;
        if ok && self.wf(program, t) {
            out = Some(clone_ty(t));
        }
        out
    }

    /// An argument binds a member with a `given`, and has its declared type.
    fn argument_ok(&self, program: &Program, f: usize, label: usize, kid: &Ty) -> bool {
        match member_ty_copy(program, f, label) {
            Some(t) => self.check(program, kid, &t) && is_given(program, f, label),
            None => false,
        }
    }

    /// `Typed.apply`.
    fn apply_type(
        &self,
        program: &Program,
        f: usize,
        args: &[Argument],
        kids: &[Ty],
    ) -> Option<Ty> {
        let mut ok = true;
        let mut i = 0;
        while ok && i < args.len() {
            ok = self.argument_ok(program, f, args[i].label, &kids[i]);
            i += 1;
        }
        let t = Ty::Elem(Elem::Inst(single(f)));
        let mut out = None;
        if ok && self.wf(program, &t) {
            out = Some(t);
        }
        out
    }

    /// `Typed.prim`: the operands have element types and `opType` gives a well formed one.
    fn prim_type(&self, program: &Program, op: Op, es: &[usize], kids: &[Ty]) -> Option<Ty> {
        let mut elems = Vec::new();
        let mut lits = Vec::new();
        let mut ok = true;
        let mut i = 0;
        while ok && i < kids.len() {
            match elem_of(&kids[i]) {
                Some(e) => {
                    elems.push(e);
                    lits.push(literal_at(program, es[i]));
                }
                None => ok = false,
            }
            i += 1;
        }
        let mut out = None;
        if ok {
            if let Some(e) = op_type(op, &elems, &lits) {
                if self.wf_elem(program, &e) {
                    out = Some(Ty::Elem(e));
                }
            }
        }
        out
    }

    /// `Typed.choose`.
    fn choose_type(&self, program: &Program, bs: &[Branch], t: &Ty, kids: &[Ty]) -> Option<Ty> {
        let mut ok = self.check(program, &kids[0], t);
        let boolean = Ty::Elem(Elem::Boolean);
        let mut i = 0;
        while ok && i < bs.len() {
            ok = self.check(program, &kids[1 + 2 * i], &boolean)
                && self.check(program, &kids[2 + 2 * i], t);
            i += 1;
        }
        let mut out = None;
        if ok && self.wf(program, t) {
            out = Some(clone_ty(t));
        }
        out
    }

    /// `Typed.violate`.
    fn violate_type(&self, program: &Program, t: &Ty, kids: &[Ty]) -> Option<Ty> {
        let mut ok = true;
        let mut i = 0;
        while ok && i < kids.len() {
            ok = match elem_of(&kids[i]) {
                Some(e) => is_argument(&e),
                None => false,
            };
            i += 1;
        }
        let mut out = None;
        if ok && self.wf(program, t) {
            out = Some(clone_ty(t));
        }
        out
    }

    /// `Typed.list`.
    fn list_type(&self, program: &Program, e: &Elem, kids: &[Ty]) -> Option<Ty> {
        let want = Ty::Elem(clone_elem(e));
        let mut ok = true;
        let mut i = 0;
        while ok && i < kids.len() {
            ok = self.check(program, &kids[i], &want);
            i += 1;
        }
        let t = Ty::List(clone_elem(e));
        let mut out = None;
        if ok && self.wf(program, &t) {
            out = Some(t);
        }
        out
    }

    /// `Typed.map`: a list of the type of the body.
    fn map_type(&self, program: &Program, l: &Ty, body: &Ty) -> Option<Ty> {
        let mut out = None;
        if self.list_base(program, l).is_some() {
            if let Some(e) = elem_of(body) {
                out = Some(Ty::List(e));
            }
        }
        out
    }

    /// `Typed.filter`, `find`, `any`, `all`: the body is a boolean. `kind` 0 gives the list type,
    /// 1 the element type, 2 a boolean.
    fn with_list(&self, program: &Program, l: &Ty, body: &Ty, kind: usize) -> Option<Ty> {
        let mut out = None;
        if let Some(e0) = self.list_base(program, l) {
            if self.check(program, body, &Ty::Elem(Elem::Boolean)) {
                if kind == 0 {
                    out = Some(Ty::List(e0));
                } else if kind == 1 {
                    out = Some(Ty::Elem(e0));
                } else {
                    out = Some(Ty::Elem(Elem::Boolean));
                }
            }
        }
        out
    }

    /// `Typed.sort`: the key is ordered.
    fn sort_type(&self, program: &Program, l: &Ty, key: &Ty) -> Option<Ty> {
        let mut out = None;
        if let Some(e0) = self.list_base(program, l) {
            if let Some(k) = elem_of(key) {
                if is_ordered(&k) {
                    out = Some(Ty::List(e0));
                }
            }
        }
        out
    }

    /// `Typed.sum`: the body has the type the sum stands for, a number or a measure.
    fn sum_type(&self, program: &Program, t: &Elem, l: &Ty, body: &Ty) -> Option<Ty> {
        let want = Ty::Elem(clone_elem(t));
        let numeric = matches!(t, Elem::Number | Elem::Measure(_));
        let mut out = None;
        if self.list_base(program, l).is_some()
            && numeric
            && self.check(program, body, &want)
            && self.wf(program, &want)
        {
            out = Some(want);
        }
        out
    }

    /// `Typed.product`: the body is a number or a ratio.
    fn product_type(&self, program: &Program, l: &Ty, body: &Ty) -> Option<Ty> {
        let mut out = None;
        if self.list_base(program, l).is_some() {
            if let Some(e) = elem_of(body) {
                if matches!(e, Elem::Number | Elem::Measure(Meas::Ratio)) {
                    out = Some(Ty::Elem(e));
                }
            }
        }
        out
    }

    /// `Typed.top`: the count is a number.
    fn top_type(&self, program: &Program, l: &Ty, count: &Ty) -> Option<Ty> {
        let mut out = None;
        if let Some(e0) = self.list_base(program, l) {
            if self.check(program, count, &Ty::Elem(Elem::Number)) {
                out = Some(Ty::List(e0));
            }
        }
        out
    }

    /// `Typed.first`, `last`.
    fn first_type(&self, program: &Program, l: &Ty) -> Option<Ty> {
        let mut out = None;
        if let Some(e0) = self.list_base(program, l) {
            out = Some(Ty::Elem(e0));
        }
        out
    }

    /// The common key parts of the definitions an instance type is of (`KeyParts`).
    fn keyed_parts_of(&self, program: &Program, e: &Elem) -> Option<Vec<KeyPart>> {
        match inst_defs(e) {
            Some(s) => keys_of_definitions(program, &s),
            None => None,
        }
    }

    /// `Typed.unique` (a boolean) and `Typed.index` (the table with keys, `index` true).
    fn unique_type(&self, program: &Program, l: &Ty, index: bool) -> Option<Ty> {
        let mut out = None;
        if let Some(e0) = self.list_base(program, l) {
            if let (Some(s), Some(ps)) = (inst_defs(&e0), self.keyed_parts_of(program, &e0)) {
                if !index {
                    out = Some(Ty::Elem(Elem::Boolean));
                } else {
                    let t = Ty::Keyed(s, ps);
                    if self.wf(program, &t) {
                        out = Some(t);
                    }
                }
            }
        }
        out
    }

    /// The keys of a lookup have the types of the parts of the key of the table.
    fn keys_ok(&self, program: &Program, ps: &[KeyPart], kids: &[Ty]) -> bool {
        let mut ok = keys_count_ok(kids.len(), ps.len());
        let mut i = 0;
        while ok && i < ps.len() {
            ok = self.check(program, &kids[1 + i], &Ty::Elem(key_part_elem(&ps[i])));
            i += 1;
        }
        ok
    }

    /// `Typed.lookup`.
    fn lookup_type(&self, program: &Program, kids: &[Ty]) -> Option<Ty> {
        let mut out = None;
        if let Ty::Keyed(s, ps) = &kids[0] {
            let t = Ty::Elem(Elem::Inst(s.to_vec()));
            if self.keys_ok(program, ps, kids) && self.wf(program, &t) {
                out = Some(t);
            }
        }
        out
    }

    /// The type of `append a b` from the least types of `a` and `b`: `list E` for the least `E`
    /// that both operands are typed at, with `list E` well formed. Both operands are lists (or
    /// tables) with element types `Ea` and `Eb` (`list_base`). When both are of one kind that is
    /// no instance type, `E` is that type. When both are instance types, `E` is the instances of
    /// the union of their definitions, or the row of the one definition when both are the row
    /// of it and that is well formed: it is below the instances of the definition.
    fn append_type(&self, program: &Program, a: &Ty, b: &Ty) -> Option<Ty> {
        let mut out = None;
        if let (Some(ea), Some(eb)) = (self.list_base(program, a), self.list_base(program, b)) {
            if let Some(e) = self.join_elems(program, &ea, &eb) {
                if self.wf_elem(program, &e) {
                    out = Some(Ty::List(e));
                }
            }
        }
        out
    }

    /// The least element type that two element types are below, before its well formedness is
    /// asked of it (the row, when both are one row and it is well formed).
    fn join_elems(&self, program: &Program, ea: &Elem, eb: &Elem) -> Option<Elem> {
        let mut out = None;
        match (inst_defs(ea), inst_defs(eb)) {
            (None, None) => {
                if same_elem(ea, eb) {
                    out = Some(clone_elem(ea));
                }
            }
            (Some(x), Some(y)) => {
                let both_row = match (ea, eb) {
                    (Elem::Row(d), Elem::Row(e)) => d == e,
                    _ => false,
                };
                if both_row && self.wf_elem(program, ea) {
                    out = Some(clone_elem(ea));
                } else {
                    let u = union_sets(&x, &y);
                    if !u.is_empty() {
                        out = Some(Elem::Inst(u));
                    }
                }
            }
            _ => {}
        }
        out
    }

    /// The smallest `ss` that an instance expression of the least type `t` is typed `inst ss` at:
    /// the instance type itself, or `{d}` for a row of the definition `d` when that is well formed.
    fn instance_set(&self, program: &Program, t: &Ty) -> Option<Vec<usize>> {
        let mut out = None;
        if let Some(e) = elem_of(t) {
            match &e {
                Elem::Inst(s) => out = Some(s.to_vec()),
                Elem::Row(d) => {
                    if self.wf_elem(program, &Elem::Inst(single(*d))) {
                        out = Some(single(*d));
                    }
                }
                _ => {}
            }
        }
        out
    }

    /// Every definition of a set has the unit in its table of the measure.
    fn all_have_unit(program: &Program, s: &[usize], measure: usize, unit: usize) -> bool {
        let mut all = true;
        let mut k = 0;
        while all && k < s.len() {
            all = s[k] < program.definitions.len()
                && find_size(&program.definitions[s[k]], measure, unit).is_some();
            k += 1;
        }
        all
    }

    /// One factor of a unit is well formed: a measure of the program, an exponent that is not zero,
    /// and an instance expression typed at instances that all have the unit.
    fn factor_ok(&self, program: &Program, f: &Factor, kid: &Ty) -> bool {
        if f.measure >= program.measures.len() || f.exponent == 0 {
            return false;
        }
        match self.instance_set(program, kid) {
            Some(s) => Typer::all_have_unit(program, &s, f.measure, f.unit),
            None => false,
        }
    }

    /// The factors of one measure name one instance.
    fn one_instance_per_measure(fs: &[Factor]) -> bool {
        let mut ok = true;
        let mut j = 0;
        while ok && j < fs.len() {
            let mut k = 0;
            while ok && k < fs.len() {
                if fs[j].measure == fs[k].measure {
                    ok = fs[j].instance == fs[k].instance;
                }
                k += 1;
            }
            j += 1;
        }
        ok
    }

    /// The type of `unit fs` from the least types of the instance expressions of its factors: each
    /// factor needs an instance expression typed at `inst ss` for some `ss` whose definitions all
    /// have the unit in their table of the measure; the smallest `ss` serves best (the instance
    /// type itself, or `{d}` for a row of the definition `d`, which needs `{d}` to be well formed).
    fn unit_type(&self, program: &Program, fs: &[Factor], kids: &[Ty]) -> Option<Ty> {
        let mut ok = !fs.is_empty();
        let mut i = 0;
        while ok && i < fs.len() {
            ok = self.factor_ok(program, &fs[i], &kids[i]);
            i += 1;
        }
        ok = ok && Typer::one_instance_per_measure(fs);
        let mut out = None;
        if ok {
            let mut pairs = Vec::new();
            let mut p = 0;
            while p < fs.len() {
                pairs.push((fs[p].measure, fs[p].exponent));
                p += 1;
            }
            if let Some(d) = comb_dim(program, &pairs) {
                let t = Ty::Elem(Elem::Measure(Meas::Dimension(d)));
                if self.wf(program, &t) {
                    out = Some(t);
                }
            }
        }
        out
    }
}

/// `Typed.range`: both ends have one type, a number or a measure.
fn range_type(lo: &Ty, hi: &Ty) -> Option<Ty> {
    let mut out = None;
    if let (Some(a), Some(b)) = (elem_of(lo), elem_of(hi)) {
        if same_elem(&a, &b) {
            match &a {
                Elem::Number => out = Some(Ty::Elem(Elem::Range(RangeOf::Number))),
                Elem::Measure(m) => {
                    out = Some(Ty::Elem(Elem::Range(RangeOf::Measure(clone_meas(m)))));
                }
                _ => {}
            }
        }
    }
    out
}

/// `Typed.lower`, `upper`: the type of an end of a range.
fn lower_type(r: &Ty) -> Option<Ty> {
    let mut out = None;
    if let Some(Elem::Range(x)) = elem_of(r) {
        out = Some(Ty::Elem(range_elem(&x)));
    }
    out
}

/// `Typed.member`: a value of the type of the ends of a range.
fn member_type(x: &Ty, r: &Ty) -> Option<Ty> {
    let mut out = None;
    if let (Some(a), Some(Elem::Range(rr))) = (elem_of(x), elem_of(r)) {
        if same_elem(&a, &range_elem(&rr)) {
            out = Some(Ty::Elem(Elem::Boolean));
        }
    }
    out
}

/// A lookup has the table and one key for every part of the key of the table.
fn keys_count_ok(kids: usize, parts: usize) -> bool {
    let mut ok = false;
    if kids != 0 && kids - 1 == parts {
        ok = true;
    }
    ok
}
