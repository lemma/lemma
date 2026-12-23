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
use crate::eval::storage::{append, clear_slots, reserve, Stop, Storage};
use crate::eval::table::KeyTable;
use crate::ir::annotations::Annotations;
use crate::ir::program::{Definition, Exprs, Member, Node, Program, Table};
use crate::ir::syntax::{Elem, Ty};
use crate::plan::occurrences::{body_op, part, part_len, Direct};
use crate::plan::premises::TableBuffer;
use crate::plan::room::{room, try_index};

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

fn try_intern_rows<M: Storage>(exprs: &mut Exprs, table: &Table, host: &mut M) -> Result<(), Stop> {
    let mut r = 0;
    while r < table.rows.len() {
        let name = table.rows[r].name;
        exprs.try_intern(Node::SizeOf(table.measure, name), host)?;
        r += 1;
    }
    Ok(())
}

fn try_intern_tables<M: Storage>(
    exprs: &mut Exprs,
    definition: &Definition,
    host: &mut M,
) -> Result<(), Stop> {
    let mut t = 0;
    while t < definition.tables.len() {
        try_intern_rows(exprs, &definition.tables[t], host)?;
        t += 1;
    }
    Ok(())
}

fn try_intern_sizes<M: Storage>(program: &mut Program, host: &mut M) -> Result<(), Stop> {
    let mut d = 0;
    while d < program.definitions.len() {
        try_intern_tables(&mut program.exprs, &program.definitions[d], host)?;
        d += 1;
    }
    Ok(())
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

pub(crate) fn try_declarations<M: Storage>(
    program: &Program,
    host: &mut M,
) -> Result<KeyTable, Stop> {
    let table = KeyTable::try_empty(declaration_count(program), host)?;
    Ok(index_declarations(program, table))
}

/// The first table of each measure of each definition.
fn measure_table(program: &Program, mut table: KeyTable) -> KeyTable {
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
fn unit_row_table(program: &Program, mut table: KeyTable) -> KeyTable {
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
fn size_of_table(program: &Program, mut table: KeyTable) -> KeyTable {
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
fn unit_rank_table(annotations: &Annotations, mut table: KeyTable) -> KeyTable {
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

pub(super) trait SearchBuffer {
    fn push(&mut self, stack: &mut IdStack, id: usize) -> Result<(), Stop>;
    fn record(
        &mut self,
        table: &mut KeyTable,
        applications: &mut Vec<Application>,
        key: (usize, usize, usize),
        value: Application,
    ) -> Result<(), Stop>;
}

impl SearchBuffer for Direct {
    fn push(&mut self, stack: &mut IdStack, id: usize) -> Result<(), Stop> {
        stack.push(id);
        Ok(())
    }

    fn record(
        &mut self,
        table: &mut KeyTable,
        applications: &mut Vec<Application>,
        key: (usize, usize, usize),
        value: Application,
    ) -> Result<(), Stop> {
        if table.insert(key, applications.len()) {
            applications.push(value);
        }
        Ok(())
    }
}

impl<M: Storage> SearchBuffer for M {
    fn push(&mut self, stack: &mut IdStack, id: usize) -> Result<(), Stop> {
        stack.try_push(self, id)
    }

    fn record(
        &mut self,
        table: &mut KeyTable,
        applications: &mut Vec<Application>,
        key: (usize, usize, usize),
        value: Application,
    ) -> Result<(), Stop> {
        if table.try_insert(key, applications.len(), self)? {
            append(self, applications, value)?;
        }
        Ok(())
    }
}

impl ApplicationSearch {
    /// Walk from a root of the definition `d`: every application with a name that the definition
    /// has none of yet is the application of that name.
    fn walk<M: SearchBuffer>(
        &mut self,
        nodes: &[Node],
        d: usize,
        owner: Option<usize>,
        root: usize,
        host: &mut M,
    ) -> Result<(), Stop> {
        let stamp = d + 1;
        host.push(&mut self.stack, root)?;
        while !self.stack.is_empty() {
            let id = self.stack.pop();
            if self.seen[id] != stamp {
                self.seen[id] = stamp;
                self.visit(nodes, d, owner, id, host)?;
            }
        }
        Ok(())
    }

    fn visit<M: SearchBuffer>(
        &mut self,
        nodes: &[Node],
        d: usize,
        owner: Option<usize>,
        id: usize,
        host: &mut M,
    ) -> Result<(), Stop> {
        let node = &nodes[id];
        let named = match node {
            Node::Apply(_, name, _) => Some(*name),
            _ => None,
        };
        let count = outside_len(node);
        if let Some(name) = named {
            host.record(
                &mut self.table,
                &mut self.applications,
                (d, name, 0),
                Application { owner, expr: id },
            )?;
        }
        Self::push_parts(&mut self.stack, node, count, host)
    }

    fn push_parts<M: SearchBuffer>(
        stack: &mut IdStack,
        node: &Node,
        count: usize,
        host: &mut M,
    ) -> Result<(), Stop> {
        let mut i = count;
        while i > 0 {
            i -= 1;
            host.push(stack, part(node, i))?;
        }
        Ok(())
    }

    fn discover_members<M: SearchBuffer>(
        &mut self,
        nodes: &[Node],
        d: usize,
        definition: &Definition,
        host: &mut M,
    ) -> Result<(), Stop> {
        let mut i = 0;
        while i < definition.members.len() {
            let m = &definition.members[i];
            self.walk(nodes, d, Some(m.label), m.expr, host)?;
            i += 1;
        }
        Ok(())
    }

    fn discover_rows<M: SearchBuffer>(
        &mut self,
        nodes: &[Node],
        d: usize,
        table: &Table,
        host: &mut M,
    ) -> Result<(), Stop> {
        let mut r = 0;
        while r < table.rows.len() {
            self.walk(nodes, d, None, table.rows[r].size, host)?;
            r += 1;
        }
        Ok(())
    }

    fn discover_tables<M: SearchBuffer>(
        &mut self,
        nodes: &[Node],
        d: usize,
        tables: &[Table],
        host: &mut M,
    ) -> Result<(), Stop> {
        let mut t = 0;
        while t < tables.len() {
            self.discover_rows(nodes, d, &tables[t], host)?;
            t += 1;
        }
        Ok(())
    }
}

/// The application with each name in each definition.
fn application_table(program: &Program) -> (KeyTable, Vec<Application>) {
    let nodes = &program.exprs.nodes;
    let search = ApplicationSearch {
        table: KeyTable::new(),
        applications: Vec::new(),
        seen: vec![0; nodes.len()],
        stack: IdStack::new(),
    };
    match discover(program, search, &mut Direct) {
        Ok(result) => result,
        Err(_) => panic!("BUG: direct application discovery cannot refuse storage"),
    }
}

fn try_application_table<M: Storage>(
    program: &Program,
    host: &mut M,
) -> Result<(KeyTable, Vec<Application>), Stop> {
    let count = program.exprs.nodes.len();
    let table = KeyTable::try_new(host)?;
    let mut seen = Vec::new();
    reserve(host, &mut seen, count)?;
    let search = ApplicationSearch {
        table,
        applications: Vec::new(),
        seen: clear_slots(seen, count),
        stack: IdStack::new(),
    };
    discover(program, search, host)
}

fn discover<M: SearchBuffer>(
    program: &Program,
    mut search: ApplicationSearch,
    host: &mut M,
) -> Result<(KeyTable, Vec<Application>), Stop> {
    let nodes = &program.exprs.nodes;
    let mut d = 0;
    while d < program.definitions.len() {
        let definition = &program.definitions[d];
        search.discover_members(nodes, d, definition, host)?;
        search.discover_tables(nodes, d, &definition.tables, host)?;
        d += 1;
    }
    Ok((search.table, search.applications))
}

/// The tables of the lookups of a program and its annotations. The planner makes them of the
/// program it plans (`plan::missing_list_fallback`), which has no `sizeOf` expressions; `Prepared::new` of the program
/// with them.
pub fn tables_of(program: &Program, annotations: &Annotations) -> Tables {
    indexed_tables(
        program,
        annotations,
        member_table(program),
        member_ann_table(annotations),
    )
}

/// The counting pass has established room for both indexes.
pub(crate) fn counted_tables(program: &Program, annotations: &Annotations) -> Tables {
    let members = index_declarations(program, KeyTable::sized(declaration_count(program)));
    let roots = index_members(annotations, KeyTable::sized(annotations.members.len()));
    indexed_tables(program, annotations, members, roots)
}

/// The first two counts are over declarations. Only size nodes take
/// slots in the expression lookup, even for programs with many rules.
fn unit_counts(program: &Program) -> (usize, usize, usize) {
    let mut tables = 0;
    let mut rows = 0;
    let mut d = 0;
    while d < program.definitions.len() {
        let declared = &program.definitions[d].tables;
        tables += declared.len();
        let mut t = 0;
        while t < declared.len() {
            rows += declared[t].rows.len();
            t += 1;
        }
        d += 1;
    }
    let mut sizes = 0;
    let mut i = 0;
    while i < program.exprs.nodes.len() {
        if let Node::SizeOf(_, _) = program.exprs.nodes[i] {
            sizes += 1;
        }
        i += 1;
    }
    (tables, rows, sizes)
}

struct UnitIndexes {
    measures: KeyTable,
    rows: KeyTable,
    ranks: KeyTable,
    sizes: KeyTable,
}

fn indexed_tables(
    program: &Program,
    annotations: &Annotations,
    members: KeyTable,
    member_anns: KeyTable,
) -> Tables {
    let (tables, rows, sizes) = unit_counts(program);
    let units = UnitIndexes {
        measures: KeyTable::sized(tables),
        rows: KeyTable::sized(rows),
        ranks: KeyTable::sized(annotations.unit_ranks.len()),
        sizes: KeyTable::sized(sizes),
    };
    finish_tables(
        program,
        annotations,
        members,
        member_anns,
        units,
        application_table(program),
    )
}

pub(crate) fn try_indexed_tables<M: Storage>(
    program: &Program,
    annotations: &Annotations,
    members: KeyTable,
    member_anns: KeyTable,
    host: &mut M,
) -> Result<Tables, Stop> {
    let (tables, rows, sizes) = unit_counts(program);
    let units = UnitIndexes {
        measures: KeyTable::try_empty(tables, host)?,
        rows: KeyTable::try_empty(rows, host)?,
        ranks: KeyTable::try_empty(annotations.unit_ranks.len(), host)?,
        sizes: KeyTable::try_empty(sizes, host)?,
    };
    Ok(finish_tables(
        program,
        annotations,
        members,
        member_anns,
        units,
        try_application_table(program, host)?,
    ))
}

fn finish_tables(
    program: &Program,
    annotations: &Annotations,
    members: KeyTable,
    member_anns: KeyTable,
    units: UnitIndexes,
    names: (KeyTable, Vec<Application>),
) -> Tables {
    let (application_of, applications) = names;
    Tables {
        members,
        measure_tables: measure_table(program, units.measures),
        unit_rows: unit_row_table(program, units.rows),
        size_of: size_of_table(program, units.sizes),
        application_of,
        applications,
        member_anns,
        unit_ranks: unit_rank_table(annotations, units.ranks),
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
        let roots = try_index(&program, &annotations, host)?;
        let members = try_declarations(&program, host)?;
        let mut program = program;
        try_intern_sizes(&mut program, host)?;
        let tables = try_indexed_tables(&program, &annotations, members, roots, host)?;
        Ok(Prepared {
            program,
            annotations,
            tables,
        })
    }

    /// `new` on a machine that has room for the program.
    fn make(program: Program, annotations: Annotations) -> Prepared {
        let mut program = program;
        intern_sizes(&mut program);
        let tables = counted_tables(&program, &annotations);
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
        self.root_places_in(heap, Vec::with_capacity(self.root_count()))
    }

    pub(super) fn root_count(self) -> usize {
        self.program.definitions[self.program.root].members.len()
    }

    /// The caller reserves one place per member before any frame is interned.
    pub(super) fn root_places_in(self, heap: &mut Heap, mut places: Vec<Place>) -> Vec<Place> {
        let root = self.program.root;
        let instance = crate::eval::cells::make_instance(heap, root, 0, Vec::new());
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
    mut out: Vec<(usize, i128)>,
) -> Vec<(usize, i128)> {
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
fn narrow_dimension(d: &[(usize, i128)], mut out: Vec<(usize, i64)>) -> Vec<(usize, i64)> {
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

/// The planner derives each measure. Evaluation uses the same storage decision
/// for that derivation and the buffers holding the running sum.
pub(super) trait DimensionBuffer:
    TableBuffer<(usize, i128)> + TableBuffer<(usize, i64)>
{
    fn measure(&mut self, program: &Program, id: usize) -> Result<Option<Vec<(usize, i64)>>, Stop>;
}

impl DimensionBuffer for Direct {
    fn measure(&mut self, program: &Program, id: usize) -> Result<Option<Vec<(usize, i64)>>, Stop> {
        Ok(crate::plan::measures::dim(program, id))
    }
}

impl<M: Storage> DimensionBuffer for M {
    fn measure(&mut self, program: &Program, id: usize) -> Result<Option<Vec<(usize, i64)>>, Stop> {
        crate::plan::measures::try_dim(self, program, id)
    }
}

impl<'a> Ctx<'a> {
    /// The dimension of a measure of the program: Lean `Program.dim`, which the plan decides
    /// (`plan::measures::dim`, exponents of any size, narrowed): the exponents of a measure of a
    /// representable program are of an `i64`.
    fn dimension_of_measure<M: DimensionBuffer>(
        self,
        measure: usize,
        host: &mut M,
    ) -> Result<Vec<(usize, i128)>, Stop> {
        match host.measure(self.program, measure)? {
            Some(d) => {
                let mut wide = host.fresh(d.len())?;
                let mut i = 0;
                while i < d.len() {
                    wide.push((d[i].0, d[i].1 as i128));
                    i += 1;
                }
                Ok(wide)
            }
            None => {
                panic!("BUG: the dimension of a measure of the program has exponents of an i64")
            }
        }
    }

    /// The dimension of the units of factors, each a measure and an exponent: Lean
    /// `Program.factorsDim`, in `i128`.
    pub fn factors_dimension(self, factors: &[(usize, i64)]) -> Vec<(usize, i128)> {
        match self.try_factors_dimension(factors, &mut Direct) {
            Ok(d) => d,
            Err(_) => panic!("BUG: direct dimension construction cannot refuse storage"),
        }
    }

    pub(super) fn try_factors_dimension<M: DimensionBuffer>(
        self,
        factors: &[(usize, i64)],
        host: &mut M,
    ) -> Result<Vec<(usize, i128)>, Stop> {
        let mut sum: Vec<(usize, i128)> = Vec::new();
        let mut i = 0;
        while i < factors.len() {
            let d = self.dimension_of_measure(factors[i].0, host)?;
            let out = host.fresh(sum.len() + d.len())?;
            sum = dimension_plus_multiple(&sum, &d, factors[i].1, out);
            i += 1;
        }
        Ok(sum)
    }

    /// The dimension of the units of factors that a dimension of a type is (it fits an `i64`).
    pub fn factors_dimension_narrow(self, factors: &[(usize, i64)]) -> Vec<(usize, i64)> {
        match self.try_factors_dimension_narrow(factors, &mut Direct) {
            Ok(d) => d,
            Err(_) => panic!("BUG: direct dimension construction cannot refuse storage"),
        }
    }

    pub(super) fn try_factors_dimension_narrow<M: DimensionBuffer>(
        self,
        factors: &[(usize, i64)],
        host: &mut M,
    ) -> Result<Vec<(usize, i64)>, Stop> {
        let wide = self.try_factors_dimension(factors, host)?;
        let out = host.fresh(wide.len())?;
        Ok(narrow_dimension(&wide, out))
    }
}

/// A list operator's body runs in a new frame. All other operands form
/// the initial segment of the parts evaluated in the current frame.
pub(crate) fn outside_len(node: &Node) -> usize {
    if body_op(node).is_some() {
        1
    } else {
        part_len(node)
    }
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
        self.site_of(&path_segments(heap, path))
    }

    /// Resolve a path already held as segments without constructing another heap.
    pub(crate) fn site_of(self, segs: &[Seg]) -> Option<usize> {
        let mut d = self.program.root;
        let mut i = 0;
        let mut ok = true;
        while ok && i < segs.len() {
            let segment = segs[i];
            i += 1;
            let next = match segment {
                Seg::Application(n) => self.applied_definition(d, n),
                Seg::Label(l) => {
                    if i < segs.len() {
                        let position = segs[i];
                        i += 1;
                        match position {
                            Seg::Position(j) if j >= 1 => self.row_site(d, l),
                            _ => None,
                        }
                    } else {
                        None
                    }
                }
                Seg::Position(_) => None,
            };
            match next {
                Some(f) => d = f,
                None => ok = false,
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

    pub(crate) fn row_binds(self, definition: usize, list: usize, label: usize) -> bool {
        match self.member(definition, list) {
            Some(m) => m.binds_before(label, m.row_arguments.len()),
            None => false,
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
            Cell::PathPush(before, Seg::Position(_)) => match heap.cells[*before] {
                Cell::PathPush(owner, Seg::Label(list)) => match self.site(heap, owner) {
                    Some(d) => self.row_binds(d, list, label),
                    None => false,
                },
                _ => false,
            },
            _ => false,
        }
    }
}
