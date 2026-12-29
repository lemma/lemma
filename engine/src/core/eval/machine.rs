//! The depth-first stack machine: it runs `step` from a place, pushing the
//! place that a rule needs, and records an entry when a rule is done. The entries are in the
//! order they are completed, so every place a rule reads has an earlier entry. An entry keeps the
//! place and the outcome; the places a rule reads are given again by `step` on the memo, when an
//! explanation asks for them (`explain_place`). The machine for every place of the request
//! (`run_total`) keeps them beside the memo while it runs.

use crate::eval::cells::{list_len, FrameBuffer};
use crate::eval::context::{outside_len, Ctx, SearchBuffer};
use crate::eval::heap::{Cell, Heap};
use crate::eval::outcome::{same_place, Entry, Explained, Memo, Outcome, Place, Stepped};
use crate::eval::paths::NamedPaths;
use crate::eval::reads::copy_places;
use crate::eval::stacks::{IdStack, Pending, PlaceStack, WorkStack};
use crate::eval::storage::{self, Stop};
use crate::eval::table::{IndexBuffer, KeyTable};
use crate::ir::program::{Member, Node, Table};
use crate::plan::occurrences::{body_op, part, Direct};
use crate::plan::premises::TableBuffer;
use crate::plan::typing::Slot;

/// What the machine holds besides the heap, the memo and the stack.
pub(crate) struct Trail {
    /// What is found already of the paths that supplied values name.
    named: NamedPaths,
    /// Whether the places that the rule of each new entry reads are kept.
    keep: bool,
    /// When `keep`, for each entry of the memo the places that its rule reads (the memo keeps none).
    reads: Vec<Vec<Place>>,
    /// The most parts of a key of a definition.
    key: usize,
}

impl Trail {
    fn new(ctx: Ctx, keep: bool) -> Trail {
        let mut key = 0;
        let mut d = 0;
        while d < ctx.program.definitions.len() {
            if ctx.program.definitions[d].key.len() > key {
                key = ctx.program.definitions[d].key.len();
            }
            d += 1;
        }
        Trail {
            named: NamedPaths::new(ctx.program.root),
            keep,
            reads: Vec::new(),
            key,
        }
    }
}

/// Whether the rule of a place has room for what it adds. `unique` and `index` go through every part
/// of the key of every row.
fn place_room(ctx: Ctx, heap: &Heap, memo: &Memo, key: usize, p: Place) -> Result<(), Stop> {
    rule_room(ctx, heap, memo, p)?;
    match &ctx.program.exprs.nodes[p.expr] {
        Node::Unique(l) | Node::Index(l) => {
            let rows = Place {
                frame: p.frame,
                expr: *l,
            };
            if let Some(v) = value_of_place(memo, rows) {
                if let Some(n) = list_len(heap, v) {
                    storage::keys_room(n, key)?;
                }
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

/// The length of the list of parts that a node holds, 0 when it holds none. The parts of a node are
/// at most twice as many and one more: a branch has two, and a default or a table is one.
pub fn listed_parts(node: &Node) -> usize {
    match node {
        Node::Apply(_, _, args) => args.len(),
        Node::Unit(fs) => fs.len(),
        Node::Prim(_, es) => es.len(),
        Node::Violate(_, es, _) => es.len(),
        Node::And(es) => es.len(),
        Node::Or(es) => es.len(),
        Node::Choose(_, bs, _) => bs.len(),
        Node::List(es, _) => es.len(),
        Node::Lookup(_, ks) => ks.len(),
        _ => 0,
    }
}

/// Whether the rule of a place other than `unique` and `index` has room for what it adds.
pub fn rule_room(ctx: Ctx, heap: &Heap, memo: &Memo, p: Place) -> Result<(), Stop> {
    storage::room(heap.cells.len())?;
    storage::step_room(memo.entries.len())?;
    storage::step_room(listed_parts(&ctx.program.exprs.nodes[p.expr]))?;
    match &ctx.program.exprs.nodes[p.expr] {
        Node::Append(a, b) => {
            let first = operand_len(heap, memo, p.frame, *a);
            let second = operand_len(heap, memo, p.frame, *b);
            storage::step_room(first)?;
            storage::step_room(second)?;
            storage::step_room(first + second)
        }
        _ => Ok(()),
    }
}

/// The length of the list that an operand of a place has in the memo, 0 when it has none.
fn operand_len(heap: &Heap, memo: &Memo, frame: usize, expr: usize) -> usize {
    match value_of_place(memo, Place { frame, expr }) {
        Some(v) => list_len(heap, v).unwrap_or(0),
        None => 0,
    }
}

/// Run the machine from a place, until it has an entry. Every place pushed on the
/// way is a place that some rule on the stack reads. A place that needs another is pushed back
/// with the cursor its rule gave, and is stepped again with it. A rule stepped
/// again with its cursor gives what it gives with the cursor 0, so the reads of a `Done` are all
/// the reads of the rule.
pub fn run_place(ctx: Ctx, heap: &mut Heap, memo: &mut Memo, root: Place) -> Result<(), Stop> {
    run_place_on(ctx, heap, memo, &mut Trail::new(ctx, false), root)
}

/// A total visit owns the host until its work stack empties. The next
/// operation receives the state left by that visit, including memo hits.
pub(super) trait TotalHost:
    Sized + FrameBuffer + IndexBuffer + Slot<Place> + SearchBuffer + crate::eval::steps_lists::MapBuffer
{
    fn visit(
        self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &mut Memo,
        trail: &mut Trail,
        place: Place,
    ) -> Result<Self, Stop>;
}

impl TotalHost for Direct {
    fn visit(
        self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &mut Memo,
        trail: &mut Trail,
        place: Place,
    ) -> Result<Self, Stop> {
        run_place_on(ctx, heap, memo, trail, place)?;
        Ok(self)
    }
}

impl<M: storage::Storage> TotalHost for M {
    fn visit(
        self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &mut Memo,
        trail: &mut Trail,
        place: Place,
    ) -> Result<Self, Stop> {
        let mut stack = crate::eval::stacks::CheckedStack {
            stack: PlaceStack::new(),
            host: self,
        };
        run_on_stack(ctx, heap, memo, trail, place, &mut stack)?;
        Ok(stack.host)
    }
}

/// `run_place`, with what the run holds.
fn run_place_on(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &mut Memo,
    trail: &mut Trail,
    root: Place,
) -> Result<(), Stop> {
    run_on_stack(ctx, heap, memo, trail, root, &mut PlaceStack::new())
}

/// The stack is empty on entry, and on return unless the run stops. Its storage can serve the next
/// root.
fn run_on_stack<S: WorkStack>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &mut Memo,
    trail: &mut Trail,
    root: Place,
    stack: &mut S,
) -> Result<(), Stop> {
    if memo.index_of(root).is_some() {
        return Ok(());
    }
    stack.schedule(Pending {
        place: root,
        cursor: 0,
    })?;
    while !stack.is_idle() {
        let top = stack.take();
        let p = top.place;
        place_room(ctx, heap, memo, trail.key, p)?;
        // Roots and dependencies are checked before push. A suspended parent
        // stays unfinished until its step returns Done, when Memo::push checks it.
        match stack.step(ctx, heap, memo, &mut trail.named, top, trail.keep)? {
            Stepped::Done(reads, outcome) => {
                stack.record(memo, Entry { place: p, outcome })?;
                if trail.keep {
                    stack.store(&mut trail.reads, reads)?;
                }
            }
            Stepped::Need(q, cursor) => {
                if memo.index_of(q).is_some() || same_place(p, q) {
                    panic!("BUG: a rule needs a place that has an entry or is itself");
                }
                stack.schedule(Pending { place: p, cursor })?;
                stack.schedule(Pending {
                    place: q,
                    cursor: 0,
                })?;
            }
        }
    }
    Ok(())
}

/// The positions of a list of keys, ordered by their keys (no two are equal): a merge sort from
/// runs of one, without recursion.
fn order_by_keys(keys: &[usize], mut order: Vec<usize>, mut merged: Vec<usize>) -> Vec<usize> {
    let n = keys.len();
    let mut i = 0;
    while i < n {
        order.push(i);
        i += 1;
    }
    let mut width = 1;
    while width < n {
        let mut start = 0;
        while start < n {
            let mid = if n - start > width { start + width } else { n };
            let end = if n - mid > width { mid + width } else { n };
            let mut a = start;
            let mut b = mid;
            while a < mid || b < end {
                if b == end || (a < mid && keys[order[a]] < keys[order[b]]) {
                    merged.push(order[a]);
                    a += 1;
                } else {
                    merged.push(order[b]);
                    b += 1;
                }
            }
            start = end;
        }
        core::mem::swap(&mut order, &mut merged);
        crate::plan::scope::reset(&mut merged, 0);
        width = if width <= n / 2 { width * 2 } else { n };
    }
    order
}

/// The memo holds the places and outcomes. Only each visited index and
/// the reads produced by its replay need to survive the traversal.
pub(super) struct Trace {
    indices: Vec<usize>,
    reads: Vec<Vec<Place>>,
}

/// Each newly reached place is recorded before it is scheduled. A second
/// read of the same place keeps its original position.
fn schedule_reads<S: WorkStack>(
    memo: &Memo,
    seen: &mut Memo,
    stack: &mut S,
    reads: &[Place],
) -> Result<(), Stop> {
    let mut k = 0;
    while k < reads.len() {
        let r = reads[k];
        if seen.index_of(r).is_none() {
            match memo.index_of(r) {
                None => panic!("BUG: a place that a rule of the memo reads has an entry"),
                Some(j) => stack.record(seen, memo.entries[j])?,
            }
            stack.schedule(Pending {
                place: r,
                cursor: 0,
            })?;
        }
        k += 1;
    }
    Ok(())
}

pub(super) fn explain_place<S: WorkStack + Slot<usize>>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    root: Place,
    stack: &mut S,
) -> Result<Trace, Stop> {
    crate::eval::run_room(ctx)?;
    let mut trail = Trail::new(ctx, true);
    let mut seen = stack.memo(0)?;
    let mut indices: Vec<usize> = Vec::new();
    let mut reads_of: Vec<Vec<Place>> = Vec::new();
    match memo.index_of(root) {
        None => panic!("BUG: an explained place has an entry"),
        Some(i) => stack.record(&mut seen, memo.entries[i])?,
    }
    stack.schedule(Pending {
        place: root,
        cursor: 0,
    })?;
    loop {
        if stack.is_idle() {
            return Ok(Trace {
                indices,
                reads: reads_of,
            });
        }
        let p = stack.take().place;
        let i = match memo.index_of(p) {
            None => panic!("BUG: a place that an explanation reaches has an entry"),
            Some(i) => i,
        };
        place_room(ctx, heap, memo, trail.key, p)?;
        let reads = match stack.step(
            ctx,
            heap,
            memo,
            &mut trail.named,
            Pending {
                place: p,
                cursor: 0,
            },
            true,
        )? {
            Stepped::Done(reads, _) => reads,
            Stepped::Need(_, _) => panic!("BUG: a rule of a finished memo needs no place"),
        };
        schedule_reads(memo, &mut seen, stack, &reads)?;
        stack.store(&mut indices, i)?;
        stack.store(&mut reads_of, reads)?;
    }
}

/// Every index occurs once in the permutation. Transfer its reads to the
/// result so the caller owns the original vector, including spare capacity.
fn assemble(
    memo: &Memo,
    indices: &[usize],
    mut reads_of: Vec<Vec<Place>>,
    order: &[usize],
    mut explained: Vec<Explained>,
) -> Vec<Explained> {
    let mut k = 0;
    while k < order.len() {
        let at = order[k];
        let entry = memo.entries[indices[at]];
        let mut reads = Vec::new();
        core::mem::swap(&mut reads, &mut reads_of[at]);
        explained.push(Explained {
            place: entry.place,
            outcome: entry.outcome,
            reads,
        });
        k += 1;
    }
    explained
}

impl Trace {
    /// Restore memo order with two alternating buffers. A single entry
    /// already has its final position and needs no merge scratch.
    pub(super) fn finish<M: TableBuffer<usize> + TableBuffer<Explained>>(
        self,
        memo: &Memo,
        host: &mut M,
    ) -> Result<Vec<Explained>, Stop> {
        let n = self.indices.len();
        let order = host.fresh(n)?;
        let scratch = if n > 1 { host.fresh(n)? } else { Vec::new() };
        let permutation = order_by_keys(&self.indices, order, scratch);
        let explained = host.fresh(n)?;
        Ok(assemble(
            memo,
            &self.indices,
            self.reads,
            &permutation,
            explained,
        ))
    }
}

/// Places in the order they were added, each once: a table on (frame, expression) says whether a
/// place is there.
struct PlaceSet {
    places: Vec<Place>,
    index: KeyTable,
}

impl PlaceSet {
    fn try_new<M: IndexBuffer>(host: &mut M) -> Result<Self, Stop> {
        let index = host.index()?;
        Ok(PlaceSet {
            places: Vec::new(),
            index,
        })
    }

    fn try_add<M: IndexBuffer + Slot<Place>>(
        &mut self,
        p: Place,
        host: &mut M,
    ) -> Result<bool, Stop> {
        let added = host.remember(&mut self.index, (p.frame, p.expr, 0), 0)?;
        if added {
            host.store(&mut self.places, p)?;
        }
        Ok(added)
    }
}

/// The value that a place has, if its outcome is one.
fn value_of_place(memo: &Memo, p: Place) -> Option<usize> {
    match memo.index_of(p) {
        Some(i) => match memo.entries[i].outcome {
            Outcome::Val(v) => Some(v),
            Outcome::Violation(_) => None,
        },
        None => None,
    }
}

/// A walk over the ready values inside the value of a swept place: the places of the pending
/// elements and the instances found so far, each once, the values that the walk has reached, and
/// those it has not yet looked at (each reached value is on the stack once).
struct Scan {
    places: PlaceSet,
    instances: Vec<usize>,
    instance_index: KeyTable,
    seen: KeyTable,
    work: IdStack,
}

/// What a thunk is: pending (expression, frame) or ready (value).
#[derive(Clone, Copy)]
enum Element {
    Pending(usize, usize),
    Ready(usize),
}

/// The kind of a thunk of the heap.
fn element(heap: &Heap, t: usize) -> Element {
    match &heap.cells[t] {
        Cell::Pending(e, f) => Element::Pending(*e, *f),
        Cell::Ready(v) => Element::Ready(*v),
        _ => panic!("BUG: an element of a list is a thunk"),
    }
}

/// An element of a list added to the walk: the place of a pending one (for the value of the
/// swept place only), and a ready value that the walk has not reached.
fn add_element<M: IndexBuffer + Slot<Place> + SearchBuffer>(
    scan: &mut Scan,
    x: Element,
    of_place: bool,
    host: &mut M,
) -> Result<(), Stop> {
    match x {
        Element::Pending(e, f) => {
            if of_place {
                scan.places.try_add(Place { frame: f, expr: e }, host)?;
            }
        }
        Element::Ready(v) => {
            if host.remember(&mut scan.seen, (v, 0, 0), 0)? {
                host.push(&mut scan.work, v)?;
            }
        }
    }
    Ok(())
}

/// An instance added to the walk, unless it is there.
fn add_instance<M: IndexBuffer>(scan: &mut Scan, j: usize, host: &mut M) -> Result<(), Stop> {
    if host.remember(&mut scan.instance_index, (j, 0, 0), 0)? {
        host.store(&mut scan.instances, j)?;
    }
    Ok(())
}

fn scan_items<M: IndexBuffer + Slot<Place> + SearchBuffer>(
    heap: &Heap,
    scan: &mut Scan,
    items: &[usize],
    of_place: bool,
    host: &mut M,
) -> Result<(), Stop> {
    let mut i = 0;
    loop {
        if i >= items.len() {
            return Ok(());
        }
        let item = element(heap, items[i]);
        add_element(scan, item, of_place, host)?;
        i += 1;
    }
}

fn scan_rows<M: IndexBuffer>(
    scan: &mut Scan,
    rows: &[crate::eval::heap::Row],
    host: &mut M,
) -> Result<(), Stop> {
    let mut i = 0;
    loop {
        if i >= rows.len() {
            return Ok(());
        }
        let instance = rows[i].instance;
        add_instance(scan, instance, host)?;
        i += 1;
    }
}

/// What a value is made of (Lean `Swept`, `SweptValue`), read in place and added to the walk:
/// for a list, the places of its pending elements (for the value of the swept place only) and
/// its ready values that the walk has not reached; for an instance, the instance; for a table,
/// the instances of its rows.
fn absorb<M: IndexBuffer + Slot<Place> + SearchBuffer>(
    heap: &Heap,
    scan: &mut Scan,
    x: usize,
    of_place: bool,
    host: &mut M,
) -> Result<(), Stop> {
    match &heap.cells[x] {
        Cell::List(s) => scan_items(heap, scan, heap.ids_of(*s), of_place, host),
        Cell::Inst(j) => add_instance(scan, *j, host),
        Cell::Keyed(r, _) => scan_rows(scan, heap.rows_of(*r), host),
        _ => Ok(()),
    }
}

/// What the value of a swept place gives (Lean `FoundBy`): the value, and every ready value that
/// it holds, once each.
fn try_scan_value<M: IndexBuffer + Slot<Place> + SearchBuffer>(
    heap: &Heap,
    value: usize,
    host: &mut M,
) -> Result<Scan, Stop> {
    let places = PlaceSet::try_new(host)?;
    let instance_index = host.index()?;
    let seen = host.index()?;
    let mut scan = Scan {
        places,
        instances: Vec::new(),
        instance_index,
        seen,
        work: IdStack::new(),
    };
    host.remember(&mut scan.seen, (value, 0, 0), 0)?;
    absorb(heap, &mut scan, value, true, host)?;
    while !scan.work.is_empty() {
        let x = scan.work.pop();
        absorb(heap, &mut scan, x, false, host)?;
    }
    Ok(scan)
}

/// The places of the members of an instance added to the places found so far.
fn try_member_places<M: FrameBuffer + IndexBuffer + Slot<Place>>(
    ctx: Ctx,
    heap: &mut Heap,
    places: &mut PlaceSet,
    instance: usize,
    host: &mut M,
) -> Result<(), Stop> {
    let d = crate::eval::cells::instance_definition(heap, instance);
    let definition = match ctx.definition(d) {
        None => panic!("BUG: the definition of an instance is of the program"),
        Some(definition) => definition,
    };
    let mut m = 0;
    loop {
        if m >= definition.members.len() {
            return Ok(());
        }
        let member = &definition.members[m];
        let frame = host.frame(heap, instance, Some(member.label))?;
        places.try_add(
            Place {
                frame,
                expr: member.expr,
            },
            host,
        )?;
        m += 1;
    }
}

/// The places that a swept value gives (Lean `Swept`, `SweptValue`): for the value of a swept
/// place that is a list, each element that is an expression in a frame; for an instance, the
/// place of each member; for the ready values inside a list, and the rows of a table, the same.
/// The walk holds an index for each cell at most, so the heap has room first.
fn swept_by_value<M: FrameBuffer + IndexBuffer + Slot<Place> + SearchBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    value: usize,
    host: &mut M,
) -> Result<(Vec<Place>, Vec<usize>), Stop> {
    storage::room(heap.cells.len())?;
    let scan = try_scan_value(heap, value, host)?;
    let places = expand_members(ctx, heap, scan.places, &scan.instances, host)?;
    Ok((places, scan.instances))
}

fn expand_members<M: FrameBuffer + IndexBuffer + Slot<Place>>(
    ctx: Ctx,
    heap: &mut Heap,
    mut places: PlaceSet,
    instances: &[usize],
    host: &mut M,
) -> Result<Vec<Place>, Stop> {
    let mut i = 0;
    loop {
        if i >= instances.len() {
            return Ok(places.places);
        }
        storage::room(heap.cells.len())?;
        storage::room(places.places.len())?;
        try_member_places(ctx, heap, &mut places, instances[i], host)?;
        i += 1;
    }
}

/// Run the machine from a swept place and give the swept places its value gives.
fn sweep_place(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &mut Memo,
    trail: &mut Trail,
    p: Place,
) -> Result<Vec<Place>, Stop> {
    run_place_on(ctx, heap, memo, trail, p)?;
    match value_of_place(memo, p) {
        Some(v) => Ok(swept_by_value(ctx, heap, v, &mut Direct)?.0),
        None => Ok(Vec::new()),
    }
}

/// Replace the cleared root vector with the members of the selected
/// instance. Its existing allocation may already fit the entire definition.
pub fn try_family_places<M: storage::Storage>(
    heap: &mut Heap,
    instance: usize,
    members: &[Member],
    roots: &mut Vec<Place>,
    host: &mut M,
) -> Result<(), Stop> {
    if !roots.is_empty() {
        panic!("BUG: the family reuses an empty root vector");
    }
    storage::reserve(host, roots, members.len())?;
    let mut i = 0;
    loop {
        if i >= members.len() {
            return Ok(());
        }
        let member = &members[i];
        let frame = heap.try_frame(instance, Some(member.label), host)?;
        roots.push(Place {
            frame,
            expr: member.expr,
        });
        i += 1;
    }
}

pub(crate) fn run_roots<S: WorkStack>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &mut Memo,
    roots: &[Place],
    stack: &mut S,
) -> Result<(), Stop> {
    let mut trail = Trail::new(ctx, false);
    let mut i = 0;
    while i < roots.len() {
        run_on_stack(ctx, heap, memo, &mut trail, roots[i], stack)?;
        i += 1;
    }
    Ok(())
}

/// Run the machine from the roots; when `sweep`, also from every swept place (Lean `Swept`),
/// taken from a queue. A table on the places says which are processed.
pub fn run(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &mut Memo,
    roots: &[Place],
    sweep: bool,
) -> Result<(), Stop> {
    run_roots(ctx, heap, memo, roots, &mut PlaceStack::new())?;
    if sweep {
        let mut queue = copy_places(roots);
        let mut trail = Trail::new(ctx, false);
        let mut processed = KeyTable::new();
        let mut head = 0;
        while head < queue.len() {
            storage::room(queue.len())?;
            let p = queue[head];
            head += 1;
            if processed.insert((p.frame, p.expr, 0), 0) {
                let found = sweep_place(ctx, heap, memo, &mut trail, p)?;
                let mut k = 0;
                while k < found.len() {
                    queue.push(found[k]);
                    k += 1;
                }
            }
        }
    }
    Ok(())
}

/// Run the machine from every place of the request (Lean `Placed`), taken from a queue that starts
/// with the roots. A table on the places says which are processed. The reads of the rule of each
/// entry are kept beside the memo while it runs (`Trail::reads`), so no rule is stepped again.
pub(super) fn run_total<M: TotalHost>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &mut Memo,
    mut queue: Vec<Place>,
    mut host: M,
) -> Result<M, Stop> {
    if !memo.entries.is_empty() {
        panic!("BUG: the machine for every place starts from an empty memo");
    }
    let mut trail = Trail::new(ctx, true);
    let mut processed = host.index()?;
    let mut head = 0;
    loop {
        if head >= queue.len() {
            return Ok(host);
        }
        storage::room(queue.len())?;
        let p = queue[head];
        head += 1;
        if host.remember(&mut processed, (p.frame, p.expr, 0), 0)? {
            let (found, next) = placed_from(ctx, heap, memo, &mut trail, p, host)?;
            host = next;
            enqueue_pending(&mut queue, &processed, &found, &mut host)?;
        }
    }
}

fn enqueue_pending<M: Slot<Place>>(
    queue: &mut Vec<Place>,
    processed: &KeyTable,
    found: &[Place],
    host: &mut M,
) -> Result<(), Stop> {
    let mut k = 0;
    loop {
        if k >= found.len() {
            return Ok(());
        }
        let p = found[k];
        if processed.get((p.frame, p.expr, 0)).is_none() {
            host.store(queue, p)?;
        }
        k += 1;
    }
}

/// The places of the sizes of the units of the tables of an instance added to the places found so
/// far (Lean `Placed.size`): the `sizeOf` of each row of each table, in the size frame of the
/// instance.
fn try_size_places<M: FrameBuffer + IndexBuffer + Slot<Place>>(
    ctx: Ctx,
    heap: &mut Heap,
    places: &mut PlaceSet,
    instance: usize,
    host: &mut M,
) -> Result<(), Stop> {
    let d = crate::eval::cells::instance_definition(heap, instance);
    let definition = match ctx.definition(d) {
        None => panic!("BUG: the definition of an instance is of the program"),
        Some(definition) => definition,
    };
    let mut t = 0;
    loop {
        if t >= definition.tables.len() {
            return Ok(());
        }
        add_table_sizes(ctx, heap, places, instance, &definition.tables[t], host)?;
        t += 1;
    }
}

fn add_table_sizes<M: FrameBuffer + IndexBuffer + Slot<Place>>(
    ctx: Ctx,
    heap: &mut Heap,
    places: &mut PlaceSet,
    instance: usize,
    table: &Table,
    host: &mut M,
) -> Result<(), Stop> {
    let mut r = 0;
    loop {
        if r >= table.rows.len() {
            return Ok(());
        }
        let frame = host.frame(heap, instance, None)?;
        let expr = ctx.size_of_expr(table.measure, table.rows[r].name);
        places.try_add(Place { frame, expr }, host)?;
        r += 1;
    }
}

/// The places of the body of a list operator in the frame of each element of its list, when the
/// list has a value (Lean `MayRead.element`), added to the places found so far.
fn add_element_places<M: TotalHost>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &mut Memo,
    trail: &mut Trail,
    places: &mut PlaceSet,
    p: Place,
    host: M,
) -> Result<M, Stop> {
    if let Some((l, b)) = body_op(&ctx.program.exprs.nodes[p.expr]) {
        let lp = Place {
            frame: p.frame,
            expr: l,
        };
        let mut next = host.visit(ctx, heap, memo, trail, lp)?;
        if let Some(v) = value_of_place(memo, lp) {
            if let Some(n) = list_len(heap, v) {
                storage::room(heap.cells.len())?;
                storage::room(places.places.len())?;
                add_bodies(heap, places, p, b, v, n, &mut next)?;
            }
        }
        return Ok(next);
    }
    Ok(host)
}

fn add_bodies<M: crate::eval::steps_lists::MapBuffer + IndexBuffer + Slot<Place>>(
    heap: &mut Heap,
    places: &mut PlaceSet,
    place: Place,
    body: usize,
    value: usize,
    count: usize,
    host: &mut M,
) -> Result<(), Stop> {
    let mut k = 0;
    loop {
        if k >= count {
            return Ok(());
        }
        let (p, next) = crate::eval::steps_lists::body_place(heap, place, value, k, body, host)?;
        places.try_add(p, host)?;
        k = next;
    }
}

/// The places that the rule of a place reads, which the machine kept when it made its entry, and
/// the parts of its expression in its frame (Lean `MayRead.read` and `MayRead.part`), once the
/// place has an entry.
fn try_rule_places<M: IndexBuffer + Slot<Place>>(
    ctx: Ctx,
    memo: &Memo,
    trail: &Trail,
    p: Place,
    host: &mut M,
) -> Result<PlaceSet, Stop> {
    let reads = match memo.index_of(p) {
        None => panic!("BUG: a place has an entry once the machine is run from it"),
        Some(i) => &trail.reads[i],
    };
    let places = PlaceSet::try_new(host)?;
    let places = add_reads(places, reads, host)?;
    let node = &ctx.program.exprs.nodes[p.expr];
    add_parts(places, node, p.frame, outside_len(node), host)
}

fn add_reads<M: IndexBuffer + Slot<Place>>(
    mut places: PlaceSet,
    reads: &[Place],
    host: &mut M,
) -> Result<PlaceSet, Stop> {
    let mut k = 0;
    loop {
        if k >= reads.len() {
            return Ok(places);
        }
        places.try_add(reads[k], host)?;
        k += 1;
    }
}

fn add_parts<M: IndexBuffer + Slot<Place>>(
    mut places: PlaceSet,
    node: &Node,
    frame: usize,
    count: usize,
    host: &mut M,
) -> Result<PlaceSet, Stop> {
    let mut k = 0;
    loop {
        if k >= count {
            return Ok(places);
        }
        let p = Place {
            frame,
            expr: part(node, k),
        };
        places.try_add(p, host)?;
        k += 1;
    }
}

/// Only these values can contain pending elements or instances.
fn has_value_places(heap: &Heap, value: usize) -> bool {
    matches!(
        &heap.cells[value],
        Cell::List(_) | Cell::Inst(_) | Cell::Keyed(_, _)
    )
}

/// The places that the value of a place gives, added to the places found so far: the places it
/// gives as a swept value (`swept_by_value`), and the size of each unit of the tables of each
/// instance inside it.
fn add_value_places<M: FrameBuffer + IndexBuffer + Slot<Place> + SearchBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    places: PlaceSet,
    p: Place,
    host: &mut M,
) -> Result<PlaceSet, Stop> {
    if let Some(v) = value_of_place(memo, p) {
        if !has_value_places(heap, v) {
            return Ok(places);
        }
        let (swept, instances) = swept_by_value(ctx, heap, v, host)?;
        storage::room(places.places.len())?;
        let mut merged = add_reads(places, &swept, host)?;
        add_sizes(ctx, heap, &mut merged, &instances, host)?;
        return Ok(merged);
    }
    Ok(places)
}

fn add_sizes<M: FrameBuffer + IndexBuffer + Slot<Place>>(
    ctx: Ctx,
    heap: &mut Heap,
    places: &mut PlaceSet,
    instances: &[usize],
    host: &mut M,
) -> Result<(), Stop> {
    let mut i = 0;
    loop {
        if i >= instances.len() {
            return Ok(());
        }
        storage::room(heap.cells.len())?;
        storage::room(places.places.len())?;
        try_size_places(ctx, heap, places, instances[i], host)?;
        i += 1;
    }
}

/// A forwarded value is swept at its producer. The producer must already
/// be in the outgoing queue and precede this entry in the memo, so repeated
/// forwarding always reaches a place that performs the sweep.
fn forwards_value(memo: &Memo, p: Place, outgoing: &[Place]) -> bool {
    if outgoing.is_empty() {
        return false;
    }
    let Some(after) = memo.index_of(p) else {
        panic!("BUG: a visited place has a memo entry");
    };
    let Outcome::Val(value) = memo.entries[after].outcome else {
        return false;
    };
    let Some(before) = memo.index_of(outgoing[0]) else {
        return false;
    };
    if before >= after {
        return false;
    }
    match memo.entries[before].outcome {
        Outcome::Val(other) => value == other,
        Outcome::Violation(_) => false,
    }
}

/// Run the machine from a place of the request, and give the places of the request that it gives
/// (Lean `PlacedStep`): the places its rule may read (`rule_places`, `add_element_places`), and
/// the places its value gives (`add_value_places`).
fn placed_from<M: TotalHost>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &mut Memo,
    trail: &mut Trail,
    p: Place,
    host: M,
) -> Result<(Vec<Place>, M), Stop> {
    let mut next = host.visit(ctx, heap, memo, trail, p)?;
    let mut places = try_rule_places(ctx, memo, trail, p, &mut next)?;
    let mut last = add_element_places(ctx, heap, memo, trail, &mut places, p, next)?;
    if forwards_value(memo, p, &places.places) {
        return Ok((places.places, last));
    }
    let places = add_value_places(ctx, heap, memo, places, p, &mut last)?;
    Ok((places.places, last))
}

#[cfg(test)]
mod tests {
    use crate::eval::cells::{make_instance, thunk_pending, thunk_ready, value_inst};
    use crate::eval::heap::{number_draft, Cell, Draft, Heap, Row};
    use crate::eval::outcome::{same_place, Place};
    use crate::eval::stacks::IdStack;
    use crate::math::rationals;

    #[test]
    fn rule_places_keep_the_first_occurrence_across_index_growth() {
        use super::{add_reads, PlaceSet};
        use crate::eval::storage::Reservations;

        let reads: Vec<_> = (0..35)
            .map(|i| Place {
                frame: i / 7,
                expr: i % 7,
            })
            .collect();
        let places = Reservations::check_prefixes(|host| {
            let empty = PlaceSet::try_new(host)?;
            let set = add_reads(empty, &reads, host)?;
            let before = host.sizes.len();
            host.grants = before;
            let set = add_reads(set, &reads, host)?;
            assert_eq!(host.sizes.len(), before);
            Ok(set)
        });
        assert_eq!(places.places.len(), reads.len());
        for (observed, original) in places.places.iter().zip(reads) {
            assert!(same_place(*observed, original));
        }
    }

    #[test]
    fn member_and_unit_frames_stop_at_each_growth_and_reuse_all_duplicates() {
        use super::{try_member_places, try_size_places, Ctx, PlaceSet};
        use crate::eval::cells::{frame_instance, frame_owner};
        use crate::eval::request::Request;
        use crate::eval::storage::Reservations;

        let prepared = crate::eval::tests::family_with_units();
        let data = Request::new();
        let ctx = Ctx::new(&prepared, &data);
        let (heap, instance, places) = Reservations::check_prefixes(|host| {
            let mut heap = Heap::new();
            let instance = make_instance(&mut heap, 0, 0, Vec::new());
            let mut places = PlaceSet::try_new(host)?;
            try_member_places(ctx, &mut heap, &mut places, instance, host)?;
            try_size_places(ctx, &mut heap, &mut places, instance, host)?;
            let before = host.sizes.len();
            host.grants = before;
            try_member_places(ctx, &mut heap, &mut places, instance, host)?;
            try_size_places(ctx, &mut heap, &mut places, instance, host)?;
            assert_eq!(host.sizes.len(), before);
            Ok((heap, instance, places.places))
        });
        assert_eq!(places.len(), 53);
        for (i, p) in places.iter().enumerate() {
            assert_eq!(frame_instance(&heap, p.frame), instance);
            if i < 35 {
                assert_eq!(frame_owner(&heap, p.frame), Some(i));
                assert_eq!(p.expr, ctx.member_expr(0, i).unwrap());
            } else {
                assert_eq!(frame_owner(&heap, p.frame), None);
                assert_eq!(p.frame, places[35].frame);
                assert_eq!(p.expr, ctx.size_of_expr(0, i - 35));
            }
        }
    }

    #[test]
    fn total_sweep_reuses_instance_ids_and_binds_every_occurrence_in_order() {
        use super::{add_bodies, swept_by_value, Ctx, PlaceSet};
        use crate::eval::cells::{frame_binder, frame_instance, frame_positions, make_frame};
        use crate::eval::request::Request;
        use crate::eval::storage::Reservations;

        let prepared = crate::eval::tests::family_with_units();
        let data = Request::new();
        let ctx = Ctx::new(&prepared, &data);
        let (heap, members, ids, bodies, rows, instance) = Reservations::check_prefixes(|host| {
            let mut heap = Heap::new();
            let instance = make_instance(&mut heap, 0, 0, Vec::new());
            let frame = make_frame(&mut heap, instance, Some(0));
            let value = value_inst(&mut heap, instance);
            let row = thunk_ready(&mut heap, value);
            let rows = [row; 17];
            let list = heap.intern(Draft::List(&rows));
            let (members, ids) = swept_by_value(ctx, &mut heap, list, host)?;
            let mut bodies = PlaceSet::try_new(host)?;
            let place = Place { frame, expr: 0 };
            add_bodies(&mut heap, &mut bodies, place, 1, list, rows.len(), host)?;
            Ok((heap, members, ids, bodies.places, rows, instance))
        });
        assert_eq!(ids, [instance]);
        assert_eq!(members.len(), 35);
        for (i, p) in members.iter().enumerate() {
            assert_eq!(frame_instance(&heap, p.frame), instance);
            assert_eq!(p.expr, ctx.member_expr(0, i).unwrap());
        }
        assert_eq!(bodies.len(), rows.len());
        for (i, p) in bodies.iter().enumerate() {
            assert_eq!(p.expr, 1);
            assert_eq!(frame_positions(&heap, p.frame), [i + 1]);
            assert_eq!(frame_binder(&heap, p.frame, 0), Some(rows[i]));
        }
    }

    #[test]
    fn only_a_queued_earlier_producer_can_take_over_a_value_sweep() {
        use super::{forwards_value, Entry, Memo, Outcome};
        let mut memo = Memo::new();
        let at = |frame| Place { frame, expr: 0 };
        for (frame, outcome) in [
            Outcome::Val(7),
            Outcome::Violation(7),
            Outcome::Val(8),
            Outcome::Val(7),
            Outcome::Val(7),
        ]
        .into_iter()
        .enumerate()
        {
            memo.push(Entry {
                place: at(frame),
                outcome,
            });
        }
        assert!(forwards_value(&memo, at(3), &[at(0)]));
        for other in [1, 2, 3, 4, 5] {
            assert!(!forwards_value(&memo, at(3), &[at(other)]));
        }
        assert!(!forwards_value(&memo, at(3), &[]));
        assert!(!forwards_value(&memo, at(1), &[at(0)]));
    }

    #[test]
    fn total_value_merge_keeps_prior_places_before_members_and_sizes() {
        use super::{add_value_places, Ctx, Entry, Memo, Outcome, PlaceSet};
        use crate::eval::cells::{frame_instance, frame_owner, make_frame};
        use crate::eval::request::Request;
        use crate::eval::storage::Reservations;

        let prepared = crate::eval::tests::family_with_units();
        let data = Request::new();
        let ctx = Ctx::new(&prepared, &data);
        let (heap, places, instance) = Reservations::check_prefixes(|host| {
            let mut heap = Heap::new();
            let instance = make_instance(&mut heap, 0, 0, Vec::new());
            let frame = make_frame(&mut heap, instance, Some(11));
            let expr = ctx.member_expr(0, 11).unwrap();
            let place = Place { frame, expr };
            let value = value_inst(&mut heap, instance);
            let row = thunk_ready(&mut heap, value);
            let list = heap.intern(Draft::List(&[row, row]));
            let mut memo = Memo::new();
            memo.push(Entry {
                place,
                outcome: Outcome::Val(list),
            });
            let mut seed = PlaceSet::try_new(host)?;
            seed.try_add(place, host)?;
            let found = add_value_places(ctx, &mut heap, &memo, seed, place, host)?;
            Ok((heap, found.places, instance))
        });
        assert_eq!(places.len(), 53);
        let owners = [11].into_iter().chain((0..35).filter(|i| *i != 11));
        for (p, owner) in places[..35].iter().zip(owners) {
            assert_eq!(frame_instance(&heap, p.frame), instance);
            assert_eq!(frame_owner(&heap, p.frame), Some(owner));
            assert_eq!(p.expr, ctx.member_expr(0, owner).unwrap());
        }
        for (i, p) in places[35..].iter().enumerate() {
            assert_eq!(frame_instance(&heap, p.frame), instance);
            assert_eq!(frame_owner(&heap, p.frame), None);
            assert_eq!(p.expr, ctx.size_of_expr(0, i));
        }
    }

    #[test]
    fn total_reads_grow_only_when_a_completed_entry_needs_a_slot() {
        use super::{run_on_stack, Ctx, Memo, PlaceStack, Stop, Trail};
        use crate::eval::request::Request;
        use crate::eval::stacks::CheckedStack;
        use crate::eval::storage::Reservations;
        use crate::eval::tests::given_program;

        let prepared = given_program(Some(9));
        let request = Request::new();
        let ctx = Ctx::new(&prepared, &request);
        let run = |capacity, grants| {
            let mut heap = Heap::new();
            let root = ctx.root_places(&mut heap)[0];
            let mut memo = Memo::new();
            let mut trail = Trail::new(ctx, true);
            trail.reads = Vec::with_capacity(capacity);
            let mut stack = CheckedStack {
                stack: PlaceStack::new(),
                host: Reservations {
                    sizes: vec![13],
                    grants,
                },
            };
            let result = run_on_stack(ctx, &mut heap, &mut memo, &mut trail, root, &mut stack);
            if result.is_ok() {
                let prior = stack.host.sizes.len();
                run_on_stack(ctx, &mut heap, &mut memo, &mut trail, root, &mut stack).unwrap();
                assert_eq!(stack.host.sizes.len(), prior);
                assert_eq!(trail.reads.len(), memo.entries.len());
                assert_eq!(trail.reads.len(), 2);
                assert!(trail.reads[0].is_empty());
                assert_eq!(trail.reads[1].len(), 1);
                assert!(same_place(trail.reads[1][0], memo.entries[0].place));
            }
            (result, stack.host.sizes)
        };

        let (result, requests) = run(0, usize::MAX);
        result.unwrap();
        let (result, spare) = run(2, usize::MAX);
        result.unwrap();
        assert_eq!(requests.len(), spare.len() + 2);
        for grants in 1..requests.len() {
            let (result, observed) = run(0, grants);
            assert!(matches!(result, Err(Stop::Refused)));
            assert_eq!(observed, requests[..=grants]);
        }
    }

    /// The walk as it was: lists searched for what they have.
    fn scan_by_search(heap: &Heap, value: usize) -> (Vec<Place>, Vec<usize>) {
        let mut places: Vec<Place> = Vec::new();
        let mut instances: Vec<usize> = Vec::new();
        let mut seen: Vec<usize> = Vec::new();
        let mut work = IdStack::new();
        seen.push(value);
        work.push(value);
        let mut first = true;
        while !work.is_empty() {
            let x = work.pop();
            let mut ps = Vec::new();
            let mut vs = Vec::new();
            let mut is = Vec::new();
            match &heap.cells[x] {
                Cell::List(s) => {
                    let ts = heap.ids_of(*s);
                    let mut i = 0;
                    while i < ts.len() {
                        match &heap.cells[ts[i]] {
                            Cell::Pending(e, f) => {
                                if first {
                                    ps.push(Place {
                                        frame: *f,
                                        expr: *e,
                                    })
                                }
                            }
                            Cell::Ready(v) => vs.push(*v),
                            _ => panic!("a thunk"),
                        }
                        i += 1;
                    }
                }
                Cell::Inst(j) => is.push(*j),
                Cell::Keyed(r, _) => {
                    let rows = heap.rows_of(*r);
                    let mut i = 0;
                    while i < rows.len() {
                        is.push(rows[i].instance);
                        i += 1;
                    }
                }
                _ => {}
            }
            first = false;
            let mut i = 0;
            while i < ps.len() {
                let mut there = false;
                let mut k = 0;
                while k < places.len() {
                    there = there || same_place(places[k], ps[i]);
                    k += 1;
                }
                if !there {
                    places.push(ps[i]);
                }
                i += 1;
            }
            let mut i = 0;
            while i < vs.len() {
                if !seen.contains(&vs[i]) {
                    seen.push(vs[i]);
                    work.push(vs[i]);
                }
                i += 1;
            }
            let mut i = 0;
            while i < is.len() {
                if !instances.contains(&is[i]) {
                    instances.push(is[i]);
                }
                i += 1;
            }
        }
        (places, instances)
    }

    #[test]
    fn the_walk_through_tables_finds_what_the_search_found() {
        let mut heap = Heap::new();
        let mut seed: u64 = 1181783497276652981;
        let mut values: Vec<usize> = Vec::new();
        let mut k = 0;
        while k < 6 {
            let q = rationals::from_i64(k);
            values.push(heap.intern(Draft::Num(number_draft(&q))));
            let i = make_instance(&mut heap, 0, k as usize, Vec::new());
            values.push(value_inst(&mut heap, i));
            k += 1;
        }
        let mut trial = 0;
        while trial < 400 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let n = (seed % 12) as usize;
            let mut ts = Vec::new();
            let mut i = 0;
            while i < n {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                let t = if seed.is_multiple_of(3) {
                    thunk_pending(
                        &mut heap,
                        (seed >> 8) as usize % 4,
                        (seed >> 16) as usize % 3,
                    )
                } else {
                    let v = values[(seed >> 8) as usize % values.len()];
                    thunk_ready(&mut heap, v)
                };
                ts.push(t);
                i += 1;
            }
            let list = heap.intern(Draft::List(&ts));
            values.push(list);
            if seed.is_multiple_of(5) {
                let rows = [
                    Row {
                        instance: (seed >> 4) as usize % 5 + 1,
                        key_start: 0,
                        key_len: 0,
                    },
                    Row {
                        instance: (seed >> 9) as usize % 5 + 1,
                        key_start: 0,
                        key_len: 0,
                    },
                ];
                values.push(heap.intern(Draft::Keyed(&rows, &[])));
            }
            let scan = super::try_scan_value(&heap, list, &mut super::Direct).unwrap();
            let checked = crate::eval::storage::Reservations::check_prefixes(|host| {
                super::try_scan_value(&heap, list, host)
            });
            assert_eq!(checked.instances, scan.instances);
            assert_eq!(checked.places.places.len(), scan.places.places.len());
            for (actual, expected) in checked.places.places.iter().zip(&scan.places.places) {
                assert!(same_place(*actual, *expected));
            }
            let (places, instances) = scan_by_search(&heap, list);
            assert_eq!(scan.places.places.len(), places.len());
            let mut p = 0;
            while p < places.len() {
                assert!(same_place(scan.places.places[p], places[p]));
                p += 1;
            }
            assert_eq!(scan.instances, instances);
            trial += 1;
        }
    }
}
