//! The context of an evaluation (Lean `Ctx`, `Evidence`): the program, the annotations of the
//! plan, the request, and what follows from them: the ranks, the application with a name in a
//! definition, the definition of the instance at a path, and the dimension of a measure.

use crate::eval::cells::path_segments;
use crate::eval::heap::{Cell, Heap, Seg};
use crate::eval::outcome::Place;
use crate::eval::request::Request;
use crate::eval::stacks::IdStack;
use crate::ir::annotations::Annotations;
use crate::ir::program::{Definition, Member, Node, Program};
use crate::ir::syntax::{Elem, Ty};

/// What evaluation is of: a program, the annotations of its plan and a request.
pub struct Ctx {
    pub program: Program,
    pub annotations: Annotations,
    pub request: Request,
}

impl Ctx {
    /// A context. The places of the sizes of units have an expression of their own, `sizeOf`,
    /// which is no part of a program: the table of expressions gets one for every unit of every
    /// table.
    pub fn new(program: Program, annotations: Annotations, request: Request) -> Ctx {
        let mut program = program;
        let mut d = 0;
        while d < program.definitions.len() {
            let mut sizes = Vec::new();
            let mut t = 0;
            while t < program.definitions[d].tables.len() {
                let table = &program.definitions[d].tables[t];
                let mut r = 0;
                while r < table.rows.len() {
                    sizes.push((table.measure, table.rows[r].name));
                    r += 1;
                }
                t += 1;
            }
            let mut s = 0;
            while s < sizes.len() {
                program.exprs.intern(Node::SizeOf(sizes[s].0, sizes[s].1));
                s += 1;
            }
            d += 1;
        }
        Ctx {
            program,
            annotations,
            request,
        }
    }

    /// The definition with a number: Lean `P.definitions[d]?`.
    pub fn definition(&self, d: usize) -> Option<&Definition> {
        if d < self.program.definitions.len() {
            Some(&self.program.definitions[d])
        } else {
            None
        }
    }

    /// The position of the member of a definition with a label.
    pub fn member_index(&self, d: usize, label: usize) -> Option<usize> {
        if d >= self.program.definitions.len() {
            return None;
        }
        let mut found = None;
        let mut i = 0;
        while found.is_none() && i < self.program.definitions[d].members.len() {
            if self.program.definitions[d].members[i].label == label {
                found = Some(i);
            }
            i += 1;
        }
        found
    }

    /// The member of a definition with a label: Lean `Definition.member`.
    pub fn member(&self, d: usize, label: usize) -> Option<&Member> {
        match self.member_index(d, label) {
            Some(k) => Some(&self.program.definitions[d].members[k]),
            None => None,
        }
    }

    /// The expression of the member of a definition with a label.
    pub fn member_expr(&self, d: usize, label: usize) -> Option<usize> {
        match self.member_index(d, label) {
            Some(k) => {
                let e = self.program.definitions[d].members[k].expr;
                Some(e)
            }
            None => None,
        }
    }

    /// The member that a member is about: Lean `Ctx.about`, for the member of a definition.
    pub fn about(&self, d: usize, label: usize) -> Option<usize> {
        match self.member_index(d, label) {
            Some(k) => {
                let a = self.program.definitions[d].members[k].about;
                Some(a)
            }
            None => None,
        }
    }

    /// The expression of the size of a unit in the table of a measure of a definition: Lean
    /// `Definition.size`.
    pub fn size_row(&self, d: usize, measure: usize, unit: usize) -> Option<usize> {
        match self.definition(d) {
            None => None,
            Some(definition) => {
                let mut table = None;
                let mut t = 0;
                while table.is_none() && t < definition.tables.len() {
                    if definition.tables[t].measure == measure {
                        table = Some(&definition.tables[t]);
                    }
                    t += 1;
                }
                match table {
                    None => None,
                    Some(table) => {
                        let mut found = None;
                        let mut r = 0;
                        while found.is_none() && r < table.rows.len() {
                            if table.rows[r].name == unit {
                                found = Some(table.rows[r].size);
                            }
                            r += 1;
                        }
                        found
                    }
                }
            }
        }
    }

    /// The expression `sizeOf measure unit`.
    pub fn size_of_expr(&self, measure: usize, unit: usize) -> usize {
        match self.program.exprs.find(&Node::SizeOf(measure, unit)) {
            Some(id) => id,
            None => panic!("BUG: every unit of a table has its sizeOf expression (Ctx::new)"),
        }
    }

    /// The rank of the `given` of a member: Lean `Evidence.member`; a spot with no entry has the
    /// default tree, of rank 0 (`AnnRep`).
    pub fn member_rank(&self, d: usize, label: usize) -> usize {
        let mut found = false;
        let mut rank = 0;
        let mut i = 0;
        while !found && i < self.annotations.members.len() {
            let m = &self.annotations.members[i];
            if m.definition == d && m.label == label {
                found = true;
                rank = self.annotations.nodes[m.root].rank;
            }
            i += 1;
        }
        rank
    }

    /// The rank of a unit: Lean `Evidence.unit`; a spot with no entry has rank 0 (`AnnRep`).
    pub fn unit_rank(&self, d: usize, measure: usize, unit: usize) -> usize {
        let mut found = false;
        let mut rank = 0;
        let mut i = 0;
        while !found && i < self.annotations.unit_ranks.len() {
            let u = &self.annotations.unit_ranks[i];
            if u.definition == d && u.measure == measure && u.unit == unit {
                found = true;
                rank = u.rank;
            }
            i += 1;
        }
        rank
    }

    /// The places of the members of the root definition at the root instance: Lean
    /// `Ctx.RootPlace`. The root instance has no path and no argument.
    pub fn root_places(&self, heap: &mut Heap) -> Vec<Place> {
        let root = self.program.root;
        let instance = crate::eval::cells::make_instance(heap, root, 0, Vec::new());
        let mut places = Vec::new();
        match self.definition(root) {
            None => panic!("BUG: the root of a program is one of its definitions"),
            Some(definition) => {
                let mut i = 0;
                while i < definition.members.len() {
                    places.push(crate::eval::cells::member_place(
                        heap,
                        instance,
                        definition.members[i].label,
                        definition.members[i].expr,
                    ));
                    i += 1;
                }
            }
        }
        places
    }
}

/// The exponent `a + k * b` of a dimension, in `i128`: the exponents of a dimension of a measure
/// are of an `i64`, the exponent `k` of a unit is below `2^31`, and a sum has fewer than `2^32`
/// terms, so a sum is below `2^127` (an overflow is a panic: `overflow-checks` is on).
fn exponent_sum(a: i128, k: i64, b: i128) -> i128 {
    a + (k as i128) * b
}

/// Whether some entry of either dimension has not been merged.
fn unmerged(a: &[(usize, i128)], i: usize, b: &[(usize, i128)], j: usize) -> bool {
    i < a.len() || j < b.len()
}

/// The entry of a measure for the exponent `a + k * b`, unless that is 0.
fn push_exponent(out: &mut Vec<(usize, i128)>, measure: usize, a: i128, k: i64, b: i128) {
    let sum = exponent_sum(a, k, b);
    if sum != 0 {
        out.push((measure, sum));
    }
}

/// A sum `a + k * b` of dimensions, each sorted by measure with no exponent 0.
pub fn dimension_plus_multiple(
    a: &[(usize, i128)],
    b: &[(usize, i128)],
    k: i64,
) -> Vec<(usize, i128)> {
    let mut out = Vec::new();
    let mut i = 0;
    let mut j = 0;
    while unmerged(a, i, b, j) {
        if i >= a.len() {
            push_exponent(&mut out, b[j].0, 0, k, b[j].1);
            j += 1;
        } else if j >= b.len() {
            out.push(a[i]);
            i += 1;
        } else if b[j].0 < a[i].0 {
            push_exponent(&mut out, b[j].0, 0, k, b[j].1);
            j += 1;
        } else if a[i].0 < b[j].0 {
            out.push(a[i]);
            i += 1;
        } else {
            push_exponent(&mut out, a[i].0, a[i].1, k, b[j].1);
            i += 1;
            j += 1;
        }
    }
    out
}

/// A dimension in `i128` as one of `i64`: the dimension of a unit that a program or a request of
/// the shape of a member names fits.
fn narrow_dimension(d: &[(usize, i128)]) -> Vec<(usize, i64)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < d.len() {
        if d[i].1 < (i64::MIN as i128) || d[i].1 > (i64::MAX as i128) {
            panic!("BUG: the dimension of a unit of the program has exponents of an i64");
        }
        out.push((d[i].0, d[i].1 as i64));
        i += 1;
    }
    out
}

/// Whether a dimension in `i128` is a dimension of `i64`.
pub fn same_wide_dimension(wide: &[(usize, i128)], d: &[(usize, i64)]) -> bool {
    let mut same = wide.len() == d.len();
    let mut i = 0;
    while same && i < d.len() {
        same = wide[i].0 == d[i].0 && wide[i].1 == (d[i].1 as i128);
        i += 1;
    }
    same
}

impl Ctx {
    /// The dimension of a measure of the program: Lean `Program.dim`, which the plan decides
    /// (`plan::measures::dim`, exponents of any size, narrowed): the exponents of a measure of a
    /// representable program are of an `i64`.
    fn dimension_of_measure(&self, measure: usize) -> Vec<(usize, i128)> {
        match crate::plan::measures::dim(&self.program, measure) {
            Some(d) => {
                let mut wide = Vec::new();
                let mut i = 0;
                while i < d.len() {
                    wide.push((d[i].0, d[i].1 as i128));
                    i += 1;
                }
                wide
            }
            None => {
                panic!("BUG: the dimension of a measure of the program has exponents of an i64")
            }
        }
    }

    /// The dimension of the units of factors, each a measure and an exponent: Lean
    /// `Program.factorsDim`, in `i128`.
    pub fn factors_dimension(&self, factors: &[(usize, i64)]) -> Vec<(usize, i128)> {
        let mut sum: Vec<(usize, i128)> = Vec::new();
        let mut i = 0;
        while i < factors.len() {
            let d = self.dimension_of_measure(factors[i].0);
            sum = dimension_plus_multiple(&sum, &d, factors[i].1);
            i += 1;
        }
        sum
    }

    /// The dimension of the units of factors that a dimension of a type is (it fits an `i64`).
    pub fn factors_dimension_narrow(&self, factors: &[(usize, i64)]) -> Vec<(usize, i64)> {
        narrow_dimension(&self.factors_dimension(factors))
    }
}

/// The expressions that an expression has outside the bodies of list operators, in the order of
/// its parts: Lean `Expr.parts`, without the body of a list operator with a body (`Expr.bodyOp?`).
pub fn parts_outside_bodies(node: &Node) -> Vec<usize> {
    let mut parts = Vec::new();
    match node {
        Node::Given(_, fallback) => {
            if let Some(e) = fallback {
                parts.push(*e);
            }
        }
        Node::Project(e, _, _, _) => parts.push(*e),
        Node::Apply(_, _, args) => {
            let mut i = 0;
            while i < args.len() {
                parts.push(args[i].expr);
                i += 1;
            }
        }
        Node::Unit(factors) => {
            let mut i = 0;
            while i < factors.len() {
                parts.push(factors[i].instance);
                i += 1;
            }
        }
        Node::Prim(_, es)
        | Node::And(es)
        | Node::Or(es)
        | Node::Violate(_, es, _)
        | Node::List(es, _) => {
            let mut i = 0;
            while i < es.len() {
                parts.push(es[i]);
                i += 1;
            }
        }
        Node::Range(a, b) | Node::Member(a, b) | Node::Append(a, b) | Node::Top(a, b) => {
            parts.push(*a);
            parts.push(*b);
        }
        Node::Lower(e) | Node::Upper(e) | Node::First(e) | Node::Last(e) | Node::Unique(e) => {
            parts.push(*e)
        }
        Node::Index(e) => parts.push(*e),
        Node::Choose(default, branches, _) => {
            parts.push(*default);
            let mut i = 0;
            while i < branches.len() {
                parts.push(branches[i].condition);
                parts.push(branches[i].value);
                i += 1;
            }
        }
        Node::Map(l, _)
        | Node::Filter(l, _)
        | Node::Sort(l, _, _)
        | Node::Find(l, _)
        | Node::Any(l, _)
        | Node::All(l, _)
        | Node::Sum(l, _, _)
        | Node::Product(l, _) => parts.push(*l),
        Node::Lookup(t, keys) => {
            parts.push(*t);
            let mut i = 0;
            while i < keys.len() {
                parts.push(keys[i]);
                i += 1;
            }
        }
        Node::Boolean(_)
        | Node::Number(_)
        | Node::Text(_)
        | Node::SelfInstance
        | Node::Name(_)
        | Node::Binder(_)
        | Node::SizeOf(_, _) => {}
    }
    parts
}

/// Whether an expression is an application with a name.
fn is_application_named(node: &Node, name: usize) -> bool {
    match node {
        Node::Apply(_, n, _) => *n == name,
        _ => false,
    }
}

impl Ctx {
    /// The first application with a name in the expression of a root: the application that no
    /// list operator's body holds, found from the root by an explicit stack.
    fn application_in(&self, root: usize, name: usize) -> Option<usize> {
        let mut seen: Vec<bool> = Vec::new();
        let mut k = 0;
        while k < self.program.exprs.nodes.len() {
            seen.push(false);
            k += 1;
        }
        let mut stack = IdStack::new();
        stack.push(root);
        let mut found = None;
        while found.is_none() && !stack.is_empty() {
            let id = stack.pop();
            if !seen[id] {
                seen[id] = true;
                let node = &self.program.exprs.nodes[id];
                let named = is_application_named(node, name);
                let parts = parts_outside_bodies(node);
                if named {
                    found = Some(id);
                }
                let mut i = parts.len();
                while i > 0 {
                    i -= 1;
                    stack.push(parts[i]);
                }
            }
        }
        found
    }

    /// The application with a name in the size of a unit of a table of a definition.
    fn application_in_table(
        &self,
        definition: &Definition,
        t: usize,
        name: usize,
    ) -> Option<(Option<usize>, usize)> {
        let mut found = None;
        let mut r = 0;
        while found.is_none() && r < definition.tables[t].rows.len() {
            if let Some(e) = self.application_in(definition.tables[t].rows[r].size, name) {
                found = Some((None, e));
            }
            r += 1;
        }
        found
    }

    /// The application with a name in a definition: the member whose expression it is in (none
    /// for the size of a unit), and the expression. Lean `Program.application`.
    pub fn application(&self, d: usize, name: usize) -> Option<(Option<usize>, usize)> {
        match self.definition(d) {
            None => None,
            Some(definition) => {
                let mut found = None;
                let mut i = 0;
                while found.is_none() && i < definition.members.len() {
                    if let Some(e) = self.application_in(definition.members[i].expr, name) {
                        found = Some((Some(definition.members[i].label), e));
                    }
                    i += 1;
                }
                let mut t = 0;
                while found.is_none() && t < definition.tables.len() {
                    found = self.application_in_table(definition, t, name);
                    t += 1;
                }
                found
            }
        }
    }

    /// The definition of the instance an application makes: the `f` of `apply f n args`.
    pub fn applied_definition(&self, d: usize, name: usize) -> Option<usize> {
        match self.application(d, name) {
            None => None,
            Some((_, e)) => match &self.program.exprs.nodes[e] {
                Node::Apply(f, _, _) => Some(*f),
                _ => panic!("BUG: an application is an apply expression"),
            },
        }
    }

    /// Whether a member is a `given`: Lean `Expr.IsGiven` of its expression.
    pub fn is_given(&self, member: &Member) -> bool {
        matches!(self.program.exprs.nodes[member.expr], Node::Given(_, _))
    }

    /// The definition of the instance that a member of a type makes of a row: the type is a list
    /// of the instances of the definition `f`, or of its rows.
    fn row_definition(ty: &Ty) -> Option<usize> {
        match ty {
            Ty::List(Elem::Inst(ds)) => {
                if ds.len() == 1 {
                    Some(ds[0])
                } else {
                    None
                }
            }
            Ty::List(Elem::Row(f)) => Some(*f),
            _ => None,
        }
    }

    /// The definition of the instance site at a path: Lean `Evidence.site`, by walking the
    /// path from the root.
    pub fn site(&self, heap: &Heap, path: usize) -> Option<usize> {
        let segs = path_segments(heap, path);
        let mut d = self.program.root;
        let mut i = 0;
        let mut ok = true;
        while ok && i < segs.len() {
            match segs[i] {
                Seg::Application(n) => match self.applied_definition(d, n) {
                    Some(f) => {
                        d = f;
                        i += 1;
                    }
                    None => ok = false,
                },
                Seg::Label(l) => {
                    let next = if i + 1 < segs.len() {
                        Some(segs[i + 1])
                    } else {
                        None
                    };
                    match next {
                        Some(Seg::Position(j)) if j >= 1 => match self.member(d, l) {
                            Some(m) => {
                                if self.is_given(m) {
                                    match Ctx::row_definition(&m.ty) {
                                        Some(f) => {
                                            d = f;
                                            i += 2;
                                        }
                                        None => ok = false,
                                    }
                                } else {
                                    ok = false;
                                }
                            }
                            None => ok = false,
                        },
                        _ => ok = false,
                    }
                }
                Seg::Position(_) => ok = false,
            }
        }
        if ok {
            Some(d)
        } else {
            None
        }
    }

    /// The member `label` of the instance at a path is bound by the application that makes it:
    /// Lean `Evidence.Sealed`.
    pub fn sealed(&self, heap: &Heap, path: usize, label: usize) -> bool {
        match &heap.cells[path] {
            Cell::PathPush(before, Seg::Application(n)) => match self.site(heap, *before) {
                None => false,
                Some(d) => match self.application(d, *n) {
                    None => false,
                    Some((_, e)) => match &self.program.exprs.nodes[e] {
                        Node::Apply(_, _, args) => {
                            let mut found = false;
                            let mut i = 0;
                            while !found && i < args.len() {
                                found = args[i].label == label;
                                i += 1;
                            }
                            found
                        }
                        _ => false,
                    },
                },
            },
            _ => false,
        }
    }
}
