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

use super::{InferenceBuffer, Typer};
use crate::eval::storage::Stop;
use crate::eval::table::KeyTable;
use crate::ir::program::{Argument, Branch, Factor, Node, Program};
use crate::ir::syntax::{same_elem, same_meas, Elem, KeyPart, Meas, Op, RangeOf, Ty};
use crate::math::rationals::{self, Rational};
use crate::plan::measures::{declaration, find_size, indexed_member_ty, key_parts, try_comb_dim};
use crate::plan::premises::TableBuffer;
use crate::plan::types::{
    all_keyed_by, callee_sub, copy_slice, is_argument, is_ordered, literal_of, matches_part,
    merge_sets, try_elem, try_inferred, try_meas, try_op_type, Literal,
};

/// Whether a type is the element type given by a test on elements.
fn is_elem_boolean(t: &Ty) -> bool {
    match t {
        Ty::Elem(e) => matches!(e, Elem::Boolean),
        _ => false,
    }
}

/// The element type of a type that is an element type.
fn elem_of(t: &Ty) -> Option<&Elem> {
    let mut out = None;
    if let Ty::Elem(e) = t {
        out = Some(e);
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
fn is_given(index: Option<&KeyTable>, program: &Program, d: usize, label: usize) -> bool {
    let mut out = false;
    if d < program.definitions.len() {
        if let Some(i) = declaration(index, program, d, label) {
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

/// A common key must be the first definition's key. Only that one needs storage.
fn keys_of_definitions<M: TableBuffer<KeyPart> + TableBuffer<(usize, i64)>>(
    program: &Program,
    s: &[usize],
    host: &mut M,
) -> Result<Option<Vec<KeyPart>>, Stop> {
    if !s.is_empty() && s[0] < program.definitions.len() {
        let first = &program.definitions[s[0]];
        if !first.key.is_empty() {
            if let Some(parts) = key_parts(first, host)? {
                if all_keyed_by(program, s, &parts) {
                    return Ok(Some(parts));
                }
            }
        }
    }
    Ok(None)
}

impl Typer {
    /// The least type of an expression from the least types of its parts, in order.
    pub(super) fn try_combine<
        M: InferenceBuffer + TableBuffer<usize> + TableBuffer<(usize, i64)> + TableBuffer<KeyPart>,
    >(
        &self,
        index: Option<&KeyTable>,
        program: &Program,
        expr: usize,
        scope: usize,
        kids: &[Ty],
        host: &mut M,
    ) -> Result<Option<Ty>, Stop> {
        Ok(match &program.exprs.nodes[expr] {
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
            Node::Given(l, fb) => try_inferred(
                self.given_type(index, program, *l, fb.is_some(), kids),
                host,
            )?,
            Node::SelfInstance => {
                let t = Ty::Elem(Elem::Inst(copy_slice(&[self.definition], host)?));
                if self.wf(program, &t) {
                    Some(t)
                } else {
                    None
                }
            }
            Node::Name(l) => try_inferred(self.declared_type(index, program, *l), host)?,
            Node::Binder(k) => try_inferred(self.binder(scope, *k), host)?,
            Node::Project(_, l, s, t) => {
                let receiver = Ty::Elem(Elem::Inst(copy_slice(s, host)?));
                let accepted = self.check(program, &kids[0], &receiver);
                try_inferred(self.project_type(index, program, accepted, *l, s, t), host)?
            }
            Node::Apply(f, _, args) => {
                let instance = Ty::Elem(Elem::Inst(copy_slice(&[*f], host)?));
                self.apply_type(index, program, *f, args, kids, instance)
            }
            Node::Unit(fs) => self.unit_type(program, fs, kids, host)?,
            Node::Prim(op, es) => self.prim_type(program, *op, es, kids, host)?,
            Node::Range(_, _) => match common_endpoint(&kids[0], &kids[1]) {
                Some(Elem::Number) => Some(Ty::Elem(Elem::Range(RangeOf::Number))),
                Some(Elem::Measure(m)) => {
                    Some(Ty::Elem(Elem::Range(RangeOf::Measure(try_meas(m, host)?))))
                }
                _ => None,
            },
            Node::Lower(_) | Node::Upper(_) => match elem_of(&kids[0]) {
                Some(Elem::Range(RangeOf::Number)) => Some(Ty::Elem(Elem::Number)),
                Some(Elem::Range(RangeOf::Measure(m))) => {
                    Some(Ty::Elem(Elem::Measure(try_meas(m, host)?)))
                }
                _ => None,
            },
            Node::Member(_, _) => member_type(&kids[0], &kids[1]),
            Node::And(_) | Node::Or(_) => {
                if all_boolean(kids) {
                    Some(Ty::Elem(Elem::Boolean))
                } else {
                    None
                }
            }
            Node::Choose(_, bs, t) => try_inferred(self.choose_type(program, bs, t, kids), host)?,
            Node::Violate(_, _, t) => try_inferred(self.violate_type(program, t, kids), host)?,
            Node::List(_, e) => self.list_type(program, try_elem(e, host)?, kids),
            Node::Append(_, _) => self.append_type(program, &kids[0], &kids[1], host)?,
            Node::Map(_, _) => {
                let base = self.try_list_base(program, &kids[0], host)?;
                match Self::map_type(base, &kids[1]) {
                    Some(e) => Some(Ty::List(try_elem(e, host)?)),
                    None => None,
                }
            }
            Node::Filter(_, _) => self.with_list(
                program,
                self.try_list_base(program, &kids[0], host)?,
                &kids[1],
                0,
            ),
            Node::Sort(_, _, _) => {
                Self::sort_type(self.try_list_base(program, &kids[0], host)?, &kids[1])
            }
            Node::Find(_, _) => self.with_list(
                program,
                self.try_list_base(program, &kids[0], host)?,
                &kids[1],
                1,
            ),
            Node::Any(_, _) | Node::All(_, _) => self.with_list(
                program,
                self.try_list_base(program, &kids[0], host)?,
                &kids[1],
                2,
            ),
            Node::Sum(_, _, t) => {
                let want = try_elem(t, host)?;
                let base = self.try_list_base(program, &kids[0], host)?;
                self.sum_type(program, want, base, &kids[1])
            }
            Node::Product(_, _) => {
                Self::product_type(self.try_list_base(program, &kids[0], host)?, &kids[1])
            }
            Node::Top(_, _) => self.top_type(
                program,
                self.try_list_base(program, &kids[0], host)?,
                &kids[1],
            ),
            Node::First(_) | Node::Last(_) => {
                Self::first_type(self.try_list_base(program, &kids[0], host)?)
            }
            Node::Unique(_) => self.unique_type(program, &kids[0], false, host)?,
            Node::Index(_) => self.unique_type(program, &kids[0], true, host)?,
            Node::Lookup(_, _) => {
                let table = &kids[0];
                if Self::lookup_keys(table, kids) {
                    Self::first_type(self.try_list_base(program, table, host)?)
                } else {
                    None
                }
            }
            Node::SizeOf(_, _) => None,
            Node::IsVeto(_) => Some(Ty::Elem(Elem::Boolean)),
        })
    }

    /// `Typed.given`: the declared type of the member, and the fallback has it.
    fn given_type<'a>(
        &self,
        index: Option<&KeyTable>,
        program: &'a Program,
        l: usize,
        fallback: bool,
        kids: &[Ty],
    ) -> Option<&'a Ty> {
        let mut out = None;
        if let Some(t) = self.declared_type(index, program, l) {
            if !fallback || self.check(program, &kids[0], t) {
                out = Some(t);
            }
        }
        out
    }

    /// The declared type of the member of the definition with a label, when it is well formed.
    fn declared_type<'a>(
        &self,
        index: Option<&KeyTable>,
        program: &'a Program,
        l: usize,
    ) -> Option<&'a Ty> {
        let mut out = None;
        if let Some(t) = indexed_member_ty(index, program, self.definition, l) {
            if self.wf(program, t) {
                out = Some(t);
            }
        }
        out
    }

    /// Whether a member `l` of the definition `d` has a type that reads below `t` in a callee.
    fn member_below(
        &self,
        index: Option<&KeyTable>,
        program: &Program,
        d: usize,
        l: usize,
        t: &Ty,
    ) -> bool {
        match indexed_member_ty(index, program, d, l) {
            Some(m) => callee_sub(m, t),
            None => false,
        }
    }

    /// `Typed.project`.
    fn project_type<'a>(
        &self,
        index: Option<&KeyTable>,
        program: &Program,
        mut ok: bool,
        l: usize,
        s: &[usize],
        t: &'a Ty,
    ) -> Option<&'a Ty> {
        let mut i = 0;
        while ok && i < s.len() {
            ok = self.member_below(index, program, s[i], l, t);
            i += 1;
        }
        let mut out = None;
        if ok && self.wf(program, t) {
            out = Some(t);
        }
        out
    }

    /// An argument binds a member with a `given`, and has its declared type.
    fn argument_ok(
        &self,
        index: Option<&KeyTable>,
        program: &Program,
        f: usize,
        label: usize,
        kid: &Ty,
    ) -> bool {
        match indexed_member_ty(index, program, f, label) {
            Some(t) => self.check(program, kid, t) && is_given(index, program, f, label),
            None => false,
        }
    }

    /// `Typed.apply`.
    fn apply_type(
        &self,
        index: Option<&KeyTable>,
        program: &Program,
        f: usize,
        args: &[Argument],
        kids: &[Ty],
        instance: Ty,
    ) -> Option<Ty> {
        let mut ok = true;
        let mut i = 0;
        while ok && i < args.len() {
            ok = self.argument_ok(index, program, f, args[i].label, &kids[i]);
            i += 1;
        }
        let mut out = None;
        if ok && self.wf(program, &instance) {
            out = Some(instance);
        }
        out
    }

    /// Each primitive takes one or two elements. Check their kinds before
    /// requesting storage for any nested dimensions or instance IDs.
    fn prim_type<M: TableBuffer<usize> + TableBuffer<(usize, i64)>>(
        &self,
        program: &Program,
        op: Op,
        es: &[usize],
        kids: &[Ty],
        host: &mut M,
    ) -> Result<Option<Ty>, Stop> {
        let result = if kids.len() == 1 {
            match elem_of(&kids[0]) {
                Some(a) => try_op_type(
                    op,
                    &[try_elem(a, host)?],
                    &[literal_at(program, es[0])],
                    host,
                )?,
                None => None,
            }
        } else if kids.len() == 2 {
            match (elem_of(&kids[0]), elem_of(&kids[1])) {
                (Some(a), Some(b)) => try_op_type(
                    op,
                    &[try_elem(a, host)?, try_elem(b, host)?],
                    &[literal_at(program, es[0]), literal_at(program, es[1])],
                    host,
                )?,
                _ => None,
            }
        } else {
            None
        };
        if let Some(e) = result {
            if self.wf_elem(program, &e) {
                return Ok(Some(Ty::Elem(e)));
            }
        }
        Ok(None)
    }

    /// `Typed.choose`.
    fn choose_type<'a>(
        &self,
        program: &Program,
        bs: &[Branch],
        t: &'a Ty,
        kids: &[Ty],
    ) -> Option<&'a Ty> {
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
            out = Some(t);
        }
        out
    }

    /// `Typed.violate`.
    fn violate_type<'a>(&self, program: &Program, t: &'a Ty, kids: &[Ty]) -> Option<&'a Ty> {
        let mut ok = true;
        let mut i = 0;
        while ok && i < kids.len() {
            ok = match &kids[i] {
                Ty::Elem(e) => is_argument(e),
                _ => false,
            };
            i += 1;
        }
        let mut out = None;
        if ok && self.wf(program, t) {
            out = Some(t);
        }
        out
    }

    /// `Typed.list`.
    fn list_type(&self, program: &Program, e: Elem, kids: &[Ty]) -> Option<Ty> {
        let want = Ty::Elem(e);
        let mut ok = true;
        let mut i = 0;
        while ok && i < kids.len() {
            ok = self.check(program, &kids[i], &want);
            i += 1;
        }
        let Ty::Elem(element) = want else {
            unreachable!("BUG: list operands are checked against an element type")
        };
        let t = Ty::List(element);
        let mut out = None;
        if ok && self.wf(program, &t) {
            out = Some(t);
        }
        out
    }

    /// `Typed.map`: a list of the type of the body.
    fn map_type(base: Option<Elem>, body: &Ty) -> Option<&Elem> {
        if base.is_some() {
            elem_of(body)
        } else {
            None
        }
    }

    /// `Typed.filter`, `find`, `any`, `all`: the body is a boolean. `kind` 0 gives the list type,
    /// 1 the element type, 2 a boolean.
    fn with_list(
        &self,
        program: &Program,
        base: Option<Elem>,
        body: &Ty,
        kind: usize,
    ) -> Option<Ty> {
        let mut out = None;
        if let Some(e0) = base {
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
    fn sort_type(base: Option<Elem>, key: &Ty) -> Option<Ty> {
        let mut out = None;
        if let Some(e0) = base {
            if let Some(k) = elem_of(key) {
                if is_ordered(k) {
                    out = Some(Ty::List(e0));
                }
            }
        }
        out
    }

    /// `Typed.sum`: the body has the type the sum stands for, a number or a measure.
    fn sum_type(&self, program: &Program, t: Elem, base: Option<Elem>, body: &Ty) -> Option<Ty> {
        let numeric = matches!(t, Elem::Number | Elem::Measure(_));
        let want = Ty::Elem(t);
        let mut out = None;
        if base.is_some() && numeric && self.check(program, body, &want) && self.wf(program, &want)
        {
            out = Some(want);
        }
        out
    }

    /// `Typed.product`: the body is a number or a ratio.
    fn product_type(base: Option<Elem>, body: &Ty) -> Option<Ty> {
        let mut out = None;
        if base.is_some() {
            if let Some(e) = elem_of(body) {
                match e {
                    Elem::Number => out = Some(Ty::Elem(Elem::Number)),
                    Elem::Measure(Meas::Ratio) => out = Some(Ty::Elem(Elem::Measure(Meas::Ratio))),
                    _ => {}
                }
            }
        }
        out
    }

    /// `Typed.top`: the count is a number.
    fn top_type(&self, program: &Program, base: Option<Elem>, count: &Ty) -> Option<Ty> {
        let mut out = None;
        if let Some(e0) = base {
            if self.check(program, count, &Ty::Elem(Elem::Number)) {
                out = Some(Ty::List(e0));
            }
        }
        out
    }

    /// `Typed.first`, `last`.
    fn first_type(base: Option<Elem>) -> Option<Ty> {
        let mut out = None;
        if let Some(e0) = base {
            out = Some(Ty::Elem(e0));
        }
        out
    }

    /// Reuse the instance set from the checked list base. A local row
    /// contributes the singleton containing its definition.
    fn unique_type<M: TableBuffer<usize> + TableBuffer<(usize, i64)> + TableBuffer<KeyPart>>(
        &self,
        program: &Program,
        l: &Ty,
        index: bool,
        host: &mut M,
    ) -> Result<Option<Ty>, Stop> {
        let ids = match self.try_list_base(program, l, host)? {
            Some(Elem::Inst(s)) => s,
            Some(Elem::Row(d)) => copy_slice(&[d], host)?,
            _ => return Ok(None),
        };
        if let Some(parts) = keys_of_definitions(program, &ids, host)? {
            if !index {
                return Ok(Some(Ty::Elem(Elem::Boolean)));
            }
            let t = Ty::Keyed(ids, parts);
            if self.wf(program, &t) {
                return Ok(Some(t));
            }
        }
        Ok(None)
    }

    /// Each key operand must have exactly the scalar type of its key part.
    fn keys_ok(ps: &[KeyPart], kids: &[Ty]) -> bool {
        let mut ok = keys_count_ok(kids.len(), ps.len());
        let mut i = 0;
        while ok && i < ps.len() {
            ok = matches_key(&kids[1 + i], &ps[i]);
            i += 1;
        }
        ok
    }

    fn lookup_keys(table: &Ty, kids: &[Ty]) -> bool {
        match table {
            Ty::Keyed(_, ps) => Self::keys_ok(ps, kids),
            _ => false,
        }
    }

    /// The type of `append a b` from the least types of `a` and `b`: `list E` for the least `E`
    /// that both operands are typed at, with `list E` well formed. Both operands are lists (or
    /// tables) with element types `Ea` and `Eb` (`list_base`). When both are of one kind that is
    /// no instance type, `E` is that type. When both are instance types, `E` is the instances of
    /// the union of their definitions, or the row of the one definition when both are the row
    /// of it and that is well formed: it is below the instances of the definition.
    fn append_type<M: TableBuffer<usize> + TableBuffer<(usize, i64)>>(
        &self,
        program: &Program,
        a: &Ty,
        b: &Ty,
        host: &mut M,
    ) -> Result<Option<Ty>, Stop> {
        let left = self.try_list_base(program, a, host)?;
        let right = self.try_list_base(program, b, host)?;
        if let (Some(ea), Some(eb)) = (left, right) {
            if let Some(e) = self.join_elems(program, ea, eb, host)? {
                if self.wf_elem(program, &e) {
                    return Ok(Some(Ty::List(e)));
                }
            }
        }
        Ok(None)
    }

    /// The sorted merge writes at most one element per consumed definition.
    fn joined_instances<M: TableBuffer<usize>>(
        x: &[usize],
        y: &[usize],
        host: &mut M,
    ) -> Result<Option<Elem>, Stop> {
        let space = host.fresh(x.len() + y.len())?;
        let ids = merge_sets(x, y, space);
        if ids.is_empty() {
            Ok(None)
        } else {
            Ok(Some(Elem::Inst(ids)))
        }
    }

    /// Two equal local rows retain their row type when it is well formed.
    fn join_elems<M: TableBuffer<usize>>(
        &self,
        program: &Program,
        ea: Elem,
        eb: Elem,
        host: &mut M,
    ) -> Result<Option<Elem>, Stop> {
        match (ea, eb) {
            (Elem::Inst(x), Elem::Inst(y)) => Self::joined_instances(&x, &y, host),
            (Elem::Inst(x), Elem::Row(d)) => Self::joined_instances(&x, &[d], host),
            (Elem::Row(d), Elem::Inst(y)) => Self::joined_instances(&[d], &y, host),
            (Elem::Row(d), Elem::Row(e)) => {
                if d == e && self.wf_elem(program, &Elem::Row(d)) {
                    Ok(Some(Elem::Row(d)))
                } else {
                    Self::joined_instances(&[d], &[e], host)
                }
            }
            (x, y) => {
                if same_elem(&x, &y) {
                    Ok(Some(x))
                } else {
                    Ok(None)
                }
            }
        }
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
        match elem_of(kid) {
            Some(Elem::Inst(ids)) => Typer::all_have_unit(program, ids, f.measure, f.unit),
            Some(Elem::Row(d)) => Typer::all_have_unit(program, &[*d], f.measure, f.unit),
            _ => false,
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
    fn unit_type<M: InferenceBuffer + TableBuffer<(usize, i64)>>(
        &self,
        program: &Program,
        fs: &[Factor],
        kids: &[Ty],
        host: &mut M,
    ) -> Result<Option<Ty>, Stop> {
        let mut ok = !fs.is_empty();
        let mut i = 0;
        while ok && i < fs.len() {
            ok = self.factor_ok(program, &fs[i], &kids[i]);
            i += 1;
        }
        ok = ok && Typer::one_instance_per_measure(fs);
        let mut out = None;
        if ok {
            let mut pairs = host.fresh(fs.len())?;
            let mut p = 0;
            while p < fs.len() {
                pairs.push((fs[p].measure, fs[p].exponent));
                p += 1;
            }
            if let Some(d) = try_comb_dim(host, program, &pairs)? {
                let t = Ty::Elem(Elem::Measure(Meas::Dimension(d)));
                if self.wf(program, &t) {
                    out = Some(t);
                }
            }
        }
        Ok(out)
    }
}

/// The common element type, before checking that it can bound a range.
fn common_endpoint<'a>(lo: &'a Ty, hi: &Ty) -> Option<&'a Elem> {
    if let (Some(a), Some(b)) = (elem_of(lo), elem_of(hi)) {
        if same_elem(a, b) {
            return Some(a);
        }
    }
    None
}

fn matches_endpoint(a: &Elem, r: &RangeOf) -> bool {
    match r {
        RangeOf::Number => matches!(a, Elem::Number),
        RangeOf::Measure(m) => match a {
            Elem::Measure(n) => same_meas(n, m),
            _ => false,
        },
    }
}

/// `Typed.member`: compare the operand to the endpoint without copying the dimension.
fn member_type(x: &Ty, r: &Ty) -> Option<Ty> {
    let mut out = None;
    if let (Some(a), Some(Elem::Range(rr))) = (elem_of(x), elem_of(r)) {
        if matches_endpoint(a, rr) {
            out = Some(Ty::Elem(Elem::Boolean));
        }
    }
    out
}

fn matches_key(t: &Ty, key: &KeyPart) -> bool {
    match key {
        KeyPart::Plain(p) | KeyPart::Range(p) => matches_part(t, p),
    }
}

/// A lookup has the table and one key for every part of the key of the table.
fn keys_count_ok(kids: usize, parts: usize) -> bool {
    let mut ok = false;
    if kids != 0 && kids - 1 == parts {
        ok = true;
    }
    ok
}
