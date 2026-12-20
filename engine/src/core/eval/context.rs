//! The context of an evaluation (Lean `Ctx`, `Evidence`): the program, the annotations of the
//! plan, the request, and what follows from them: the ranks, the application with a name in a
//! definition, the definition of the instance at a path, and the dimension of a measure.
//!
//! What depends on the program and the annotations alone is made once (`Prepared`) and shared by
//! the context of every request: the `sizeOf` expressions of the units, and tables (`Tables`) that
//! give each lookup of the program and the annotations the first match that a search in order
//! finds.

use crate::eval::cells::path_segments;
use crate::eval::heap::{Cell, Heap, Seg};
use crate::eval::outcome::Place;
use crate::eval::request::Request;
use crate::eval::stacks::IdStack;
use crate::eval::storage::{Stop, Storage};
use crate::eval::table::KeyTable;
use crate::ir::annotations::Annotations;
use crate::ir::program::{Definition, Exprs, Member, Node, Program, Table};
use crate::ir::syntax::{Elem, Ty};
use crate::plan::room::{room, try_room};

/// The application with a name in a definition: the label of the member whose expression holds
/// it (none for the size of a unit), and the expression.
#[derive(Clone, Copy)]
pub struct Application {
    pub owner: Option<usize>,
    pub expr: usize,
}

/// The lookups of a program and its annotations, each a table whose value for a key is the first
/// match in the order of the search it stands for. A key has 0 in the parts it lacks.
pub struct Tables {
    /// (definition, label, 0): the position of the first member of the definition with the label.
    pub members: KeyTable,
    /// (definition, measure, 0): the position of the first table of the definition of the measure.
    pub measure_tables: KeyTable,
    /// (definition, table, unit): the position of the first row of the table (a position in the
    /// tables of the definition) with the unit.
    pub unit_rows: KeyTable,
    /// (measure, unit, 0): the id of the first node `sizeOf measure unit` of the program.
    pub size_of: KeyTable,
    /// (definition, name, 0): the position in `applications` of the application with the name in
    /// the definition (`Ctx::application`).
    pub application_of: KeyTable,
    pub applications: Vec<Application>,
    /// (definition, label, 0): the position of the first annotation of the member.
    pub member_anns: KeyTable,
    /// (definition, measure, unit): the position of the first rank of the unit.
    pub unit_ranks: KeyTable,
}

/// What every context of a program shares: the program with its `sizeOf` expressions, the
/// annotations of its plan, and the tables of its lookups.
pub struct Prepared {
    pub program: Program,
    pub annotations: Annotations,
    pub tables: Tables,
}

/// What evaluation is of: a program, the annotations of its plan, the tables of their lookups, and
/// a request. It borrows them and is passed by value: Aeneas does not translate a loop that holds
/// a shared borrow of a value that holds borrows (`&Ctx`), and does translate one that holds
/// such a value.
#[derive(Clone, Copy)]
pub struct Ctx<'a> {
    pub program: &'a Program,
    pub annotations: &'a Annotations,
    pub tables: &'a Tables,
    pub request: &'a Request,
}

fn intern_rows(exprs: &mut Exprs, table: &Table) {
    let mut r = 0;
    while r < table.rows.len() {
        let name = table.rows[r].name;
        exprs.intern(Node::SizeOf(table.measure, name));
        r += 1;
    }
}

fn intern_tables(exprs: &mut Exprs, definition: &Definition) {
    let mut t = 0;
    while t < definition.tables.len() {
        intern_rows(exprs, &definition.tables[t]);
        t += 1;
    }
}

/// Each unit has a `sizeOf` expression. Intern in declaration order so that
/// repeated measure and unit pairs keep their first id.
fn intern_sizes(program: &mut Program) {
    let mut d = 0;
    while d < program.definitions.len() {
        intern_tables(&mut program.exprs, &program.definitions[d]);
        d += 1;
    }
}

/// The first member of each label of each definition.
pub(crate) fn member_table(program: &Program) -> KeyTable {
    index_declarations(program, KeyTable::new())
}

/// Count each declaration before repeated labels are merged.
pub(crate) fn declaration_count(program: &Program) -> usize {
    let mut count = 0;
    let mut d = 0;
    while d < program.definitions.len() {
        count += program.definitions[d].members.len();
        d += 1;
    }
    count
}

pub(crate) fn index_declarations(program: &Program, mut table: KeyTable) -> KeyTable {
    let mut d = 0;
    while d < program.definitions.len() {
        let members = &program.definitions[d].members;
        let mut i = 0;
        while i < members.len() {
            table.insert((d, members[i].label, 0), i);
            i += 1;
        }
        d += 1;
    }
    table
}

/// The first table of each measure of each definition.
fn measure_table(program: &Program) -> KeyTable {
    let mut table = KeyTable::new();
    let mut d = 0;
    while d < program.definitions.len() {
        let tables = &program.definitions[d].tables;
        let mut t = 0;
        while t < tables.len() {
            table.insert((d, tables[t].measure, 0), t);
            t += 1;
        }
        d += 1;
    }
    table
}

/// The first row of each unit of each table of each definition.
fn unit_row_table(program: &Program) -> KeyTable {
    let mut table = KeyTable::new();
    let mut d = 0;
    while d < program.definitions.len() {
        let tables = &program.definitions[d].tables;
        let mut t = 0;
        while t < tables.len() {
            let rows = &tables[t].rows;
            let mut r = 0;
            while r < rows.len() {
                table.insert((d, t, rows[r].name), r);
                r += 1;
            }
            t += 1;
        }
        d += 1;
    }
    table
}

/// The first `sizeOf` node of each measure and unit.
fn size_of_table(program: &Program) -> KeyTable {
    let mut table = KeyTable::new();
    let mut i = 0;
    while i < program.exprs.nodes.len() {
        if let Node::SizeOf(m, u) = program.exprs.nodes[i] {
            table.insert((m, u, 0), i);
        }
        i += 1;
    }
    table
}

/// The first annotation of each member.
pub(crate) fn member_ann_table(annotations: &Annotations) -> KeyTable {
    index_members(annotations, KeyTable::new())
}

pub(crate) fn index_members(annotations: &Annotations, mut table: KeyTable) -> KeyTable {
    let mut i = 0;
    while i < annotations.members.len() {
        let m = &annotations.members[i];
        table.insert((m.definition, m.label, 0), i);
        i += 1;
    }
    table
}

/// The first rank of each unit.
fn unit_rank_table(annotations: &Annotations) -> KeyTable {
    let mut table = KeyTable::new();
    let mut i = 0;
    while i < annotations.unit_ranks.len() {
        let u = &annotations.unit_ranks[i];
        table.insert((u.definition, u.measure, u.unit), i);
        i += 1;
    }
    table
}

/// The search for the applications of the definitions: a walk from each root of a definition (the
/// expressions of its members, then the sizes of the units of its tables, in order) through the
/// parts outside the bodies of list operators, depth first with an explicit stack, the parts of a
/// node in their order. The application of a name is the first one this search meets. A node is
/// walked once per definition (`seen` holds the number of the definition plus one of its last
/// walk): every node it reaches was reached by an earlier root, which found its applications
/// first.
struct ApplicationSearch {
    table: KeyTable,
    applications: Vec<Application>,
    seen: Vec<usize>,
    stack: IdStack,
}

impl ApplicationSearch {
    /// Walk from a root of the definition `d`: every application with a name that the definition
    /// has none of yet is the application of that name.
    fn walk(&mut self, nodes: &[Node], d: usize, owner: Option<usize>, root: usize) {
        let stamp = d + 1;
        self.stack.push(root);
        while !self.stack.is_empty() {
            let id = self.stack.pop();
            if self.seen[id] != stamp {
                self.seen[id] = stamp;
                let node = &nodes[id];
                let named = match node {
                    Node::Apply(_, name, _) => Some(*name),
                    _ => None,
                };
                let parts = parts_outside_bodies(node);
                if let Some(name) = named {
                    if self.table.insert((d, name, 0), self.applications.len()) {
                        self.applications.push(Application { owner, expr: id });
                    }
                }
                let mut i = parts.len();
                while i > 0 {
                    i -= 1;
                    self.stack.push(parts[i]);
                }
            }
        }
    }
}

/// The application with each name in each definition.
fn application_table(program: &Program) -> (KeyTable, Vec<Application>) {
    let nodes = &program.exprs.nodes;
    let mut search = ApplicationSearch {
        table: KeyTable::new(),
        applications: Vec::new(),
        seen: vec![0; nodes.len()],
        stack: IdStack::new(),
    };
    let mut d = 0;
    while d < program.definitions.len() {
        let definition = &program.definitions[d];
        let mut i = 0;
        while i < definition.members.len() {
            let m = &definition.members[i];
            search.walk(nodes, d, Some(m.label), m.expr);
            i += 1;
        }
        let mut t = 0;
        while t < definition.tables.len() {
            let rows = &definition.tables[t].rows;
            let mut r = 0;
            while r < rows.len() {
                search.walk(nodes, d, None, rows[r].size);
                r += 1;
            }
            t += 1;
        }
        d += 1;
    }
    (search.table, search.applications)
}

/// The tables of the lookups of a program and its annotations. The planner makes them of the
/// program it plans (`plan::missing_list_fallback`), which has no `sizeOf` expressions; `Prepared::new` of the program
/// with them.
pub fn tables_of(program: &Program, annotations: &Annotations) -> Tables {
    let (application_of, applications) = application_table(program);
    Tables {
        members: member_table(program),
        measure_tables: measure_table(program),
        unit_rows: unit_row_table(program),
        size_of: size_of_table(program),
        application_of,
        applications,
        member_anns: member_ann_table(annotations),
        unit_ranks: unit_rank_table(annotations),
    }
}

impl Prepared {
    /// What the contexts of a program share: the `sizeOf` expressions are added to its table of
    /// expressions, and the tables of its lookups are made. It stops when the machine has no room
    /// for the program (`room`).
    pub fn new(program: Program, annotations: Annotations) -> Result<Prepared, Stop> {
        room(&program, &annotations)?;
        Ok(Prepared::make(program, annotations))
    }

    /// Prepare a program after the host grants the scratch space for counting its evidence.
    pub fn try_new<M: Storage>(
        program: Program,
        annotations: Annotations,
        host: &mut M,
    ) -> Result<Prepared, Stop> {
        try_room(&program, &annotations, host)?;
        Ok(Prepared::make(program, annotations))
    }

    /// `new` on a machine that has room for the program.
    fn make(program: Program, annotations: Annotations) -> Prepared {
        let mut program = program;
        intern_sizes(&mut program);
        let tables = tables_of(&program, &annotations);
        Prepared {
            program,
            annotations,
            tables,
        }
    }
}

impl<'a> Ctx<'a> {
    /// The context of a request, which borrows what every context of the program shares.
    pub fn new(prepared: &'a Prepared, request: &'a Request) -> Ctx<'a> {
        Ctx {
            program: &prepared.program,
            annotations: &prepared.annotations,
            tables: &prepared.tables,
            request,
        }
    }
}

impl<'a> Ctx<'a> {
    /// The definition with a number: Lean `P.definitions[d]?`.
    pub fn definition(self, d: usize) -> Option<&'a Definition> {
        if d < self.program.definitions.len() {
            Some(&self.program.definitions[d])
        } else {
            None
        }
    }

    /// The position of the first member of a definition with a label.
    pub fn member_index(self, d: usize, label: usize) -> Option<usize> {
        self.tables.members.get((d, label, 0))
    }

    /// The member at the index `i` of a definition is the first with its label (the one
    /// `Definition.member` finds).
    pub fn is_first_member(self, d: usize, label: usize, i: usize) -> bool {
        match self.member_index(d, label) {
            Some(k) => k == i,
            None => false,
        }
    }

    /// The member of a definition with a label: Lean `Definition.member`.
    pub fn member(self, d: usize, label: usize) -> Option<&'a Member> {
        match self.member_index(d, label) {
            Some(k) => Some(&self.program.definitions[d].members[k]),
            None => None,
        }
    }

    /// The expression of the member of a definition with a label.
    pub fn member_expr(self, d: usize, label: usize) -> Option<usize> {
        match self.member_index(d, label) {
            Some(k) => {
                let e = self.program.definitions[d].members[k].expr;
                Some(e)
            }
            None => None,
        }
    }

    /// The member that a member is about: Lean `Ctx.about`, for the member of a definition.
    pub fn about(self, d: usize, label: usize) -> Option<usize> {
        match self.member_index(d, label) {
            Some(k) => {
                let a = self.program.definitions[d].members[k].about;
                Some(a)
            }
            None => None,
        }
    }

    /// The expression of the size of a unit in the table of a measure of a definition: Lean
    /// `Definition.size`: the first row with the unit in the first table of the measure.
    pub fn size_row(self, d: usize, measure: usize, unit: usize) -> Option<usize> {
        match self.tables.measure_tables.get((d, measure, 0)) {
            None => None,
            Some(t) => match self.tables.unit_rows.get((d, t, unit)) {
                None => None,
                Some(r) => {
                    let size = self.program.definitions[d].tables[t].rows[r].size;
                    Some(size)
                }
            },
        }
    }

    /// The expression `sizeOf measure unit`.
    pub fn size_of_expr(self, measure: usize, unit: usize) -> usize {
        match self.tables.size_of.get((measure, unit, 0)) {
            Some(id) => id,
            None => panic!("BUG: every unit of a table has its sizeOf expression (Prepared::new)"),
        }
    }

    /// The rank of the `given` of a member: Lean `Evidence.member`; a spot with no entry has the
    /// default tree, of rank 0 (`AnnRep`). The first entry of a spot counts.
    pub fn member_rank(self, d: usize, label: usize) -> usize {
        match self.tables.member_anns.get((d, label, 0)) {
            Some(i) => self.annotations.nodes[self.annotations.members[i].root].rank,
            None => 0,
        }
    }

    /// The rank of a unit: Lean `Evidence.unit`; a spot with no entry has rank 0 (`AnnRep`). The
    /// first entry of a spot counts.
    pub fn unit_rank(self, d: usize, measure: usize, unit: usize) -> usize {
        match self.tables.unit_ranks.get((d, measure, unit)) {
            Some(i) => self.annotations.unit_ranks[i].rank,
            None => 0,
        }
    }

    /// The places of the members of the root definition at the root instance: Lean
    /// `Ctx.RootPlace`. The root instance has no path and no argument.
    pub fn root_places(self, heap: &mut Heap) -> Vec<Place> {
        let root = self.program.root;
        let instance = crate::eval::cells::make_instance(heap, root, 0, Vec::new());
        match self.definition(root) {
            None => panic!("BUG: the root of a program is one of its definitions"),
            Some(definition) => {
                let mut places = Vec::with_capacity(definition.members.len());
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
                places
            }
        }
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

impl<'a> Ctx<'a> {
    /// The dimension of a measure of the program: Lean `Program.dim`, which the plan decides
    /// (`plan::measures::dim`, exponents of any size, narrowed): the exponents of a measure of a
    /// representable program are of an `i64`.
    fn dimension_of_measure(self, measure: usize) -> Vec<(usize, i128)> {
        match crate::plan::measures::dim(self.program, measure) {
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
    pub fn factors_dimension(self, factors: &[(usize, i64)]) -> Vec<(usize, i128)> {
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
    pub fn factors_dimension_narrow(self, factors: &[(usize, i64)]) -> Vec<(usize, i64)> {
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

impl<'a> Ctx<'a> {
    /// The application with a name in a definition: the member whose expression it is in (none
    /// for the size of a unit), and the expression. Lean `Program.application`. It is the first
    /// application with the name that the search of `application_table` meets.
    pub fn application(self, d: usize, name: usize) -> Option<(Option<usize>, usize)> {
        match self.tables.application_of.get((d, name, 0)) {
            None => None,
            Some(k) => {
                let a = self.tables.applications[k];
                Some((a.owner, a.expr))
            }
        }
    }

    /// The definition of the instance an application makes: the `f` of `apply f n args`.
    pub fn applied_definition(self, d: usize, name: usize) -> Option<usize> {
        match self.application(d, name) {
            None => None,
            Some((_, e)) => match &self.program.exprs.nodes[e] {
                Node::Apply(f, _, _) => Some(*f),
                _ => panic!("BUG: an application is an apply expression"),
            },
        }
    }

    /// Whether a member is a `given`: Lean `Expr.IsGiven` of its expression.
    pub fn is_given(self, member: &Member) -> bool {
        matches!(self.program.exprs.nodes[member.expr], Node::Given(_, _))
    }

    /// The definition of the instance that a member of a type makes of a row: the type is a list
    /// of the instances of the definition `f`, or of its rows.
    pub fn row_definition(ty: &Ty) -> Option<usize> {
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

    /// The definition of the sites at the rows of the member `l` of a site of the definition `d`:
    /// the member is a `given` list of rows.
    pub fn row_site(self, d: usize, l: usize) -> Option<usize> {
        match self.member(d, l) {
            Some(m) => {
                if self.is_given(m) {
                    Ctx::row_definition(&m.ty)
                } else {
                    None
                }
            }
            None => None,
        }
    }

    /// The definition of the instance site at a path: Lean `Evidence.site`, by walking the
    /// path from the root.
    pub fn site(self, heap: &Heap, path: usize) -> Option<usize> {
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
                        Some(Seg::Position(j)) if j >= 1 => match self.row_site(d, l) {
                            Some(f) => {
                                d = f;
                                i += 2;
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

    pub(crate) fn application_binds(self, d: usize, n: usize, label: usize) -> bool {
        match self.application(d, n) {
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
        }
    }

    /// The member `label` of the instance at a path is bound by the application that makes it:
    /// Lean `Evidence.Sealed`.
    pub fn sealed(self, heap: &Heap, path: usize, label: usize) -> bool {
        match &heap.cells[path] {
            Cell::PathPush(before, Seg::Application(n)) => match self.site(heap, *before) {
                None => false,
                Some(d) => self.application_binds(d, *n, label),
            },
            _ => false,
        }
    }
}
