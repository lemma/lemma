//! The depth-first stack machine: it runs `step` from a place, pushing the
//! place that a rule needs, and records an entry when a rule is done. The entries are in the
//! order they are completed, so every place a rule reads has an earlier entry. An entry keeps the
//! place and the outcome; the places a rule reads are given again by `step` on the memo, when an
//! explanation asks for them (`explain_place`). The machine for every place of the request
//! (`run_total`) keeps them beside the memo while it runs.

use crate::eval::cells::{frame_extend, list_len, make_frame, member_place};
use crate::eval::context::{outside_len, Ctx};
use crate::eval::heap::{Cell, Heap};
use crate::eval::outcome::{same_place, Entry, Explained, Memo, Outcome, Place, Stepped};
use crate::eval::paths::NamedPaths;
use crate::eval::reads::copy_places;
use crate::eval::stacks::{IdStack, Pending, PlaceStack, WorkStack};
use crate::eval::storage::{self, Stop};
use crate::eval::table::KeyTable;
use crate::ir::program::{Member, Node};
use crate::plan::occurrences::{body_op, part};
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
                    trail.reads.push(reads);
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

pub(super) fn explain_place<S: WorkStack + Slot<usize> + Slot<Vec<Place>>>(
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
    fn new() -> PlaceSet {
        PlaceSet {
            places: Vec::new(),
            index: KeyTable::new(),
        }
    }

    /// Add a place unless it is there. Whether it was added.
    fn add(&mut self, p: Place) -> bool {
        let added = self.index.insert((p.frame, p.expr, 0), 0);
        if added {
            self.places.push(p);
        }
        added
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
fn add_element(scan: &mut Scan, x: Element, of_place: bool) {
    match x {
        Element::Pending(e, f) => {
            if of_place {
                scan.places.add(Place { frame: f, expr: e });
            }
        }
        Element::Ready(v) => {
            if scan.seen.insert((v, 0, 0), 0) {
                scan.work.push(v);
            }
        }
    }
}

/// An instance added to the walk, unless it is there.
fn add_instance(scan: &mut Scan, j: usize) {
    if scan.instance_index.insert((j, 0, 0), 0) {
        scan.instances.push(j);
    }
}

/// What a value is made of (Lean `Swept`, `SweptValue`), read in place and added to the walk:
/// for a list, the places of its pending elements (for the value of the swept place only) and
/// its ready values that the walk has not reached; for an instance, the instance; for a table,
/// the instances of its rows.
fn absorb(heap: &Heap, scan: &mut Scan, x: usize, of_place: bool) {
    match &heap.cells[x] {
        Cell::List(s) => {
            let ts = heap.ids_of(*s);
            let mut i = 0;
            while i < ts.len() {
                add_element(scan, element(heap, ts[i]), of_place);
                i += 1;
            }
        }
        Cell::Inst(j) => add_instance(scan, *j),
        Cell::Keyed(r, _) => {
            let rows = heap.rows_of(*r);
            let mut i = 0;
            while i < rows.len() {
                add_instance(scan, rows[i].instance);
                i += 1;
            }
        }
        _ => {}
    }
}

/// What the value of a swept place gives (Lean `FoundBy`): the value, and every ready value that
/// it holds, once each.
fn scan_value(heap: &Heap, value: usize) -> Scan {
    let mut scan = Scan {
        places: PlaceSet::new(),
        instances: Vec::new(),
        instance_index: KeyTable::new(),
        seen: KeyTable::new(),
        work: IdStack::new(),
    };
    scan.seen.insert((value, 0, 0), 0);
    absorb(heap, &mut scan, value, true);
    while !scan.work.is_empty() {
        let x = scan.work.pop();
        absorb(heap, &mut scan, x, false);
    }
    scan
}

/// The places of the members of an instance added to the places found so far.
fn add_member_places(ctx: Ctx, heap: &mut Heap, places: &mut PlaceSet, instance: usize) {
    let d = crate::eval::cells::instance_definition(heap, instance);
    match ctx.definition(d) {
        None => panic!("BUG: the definition of an instance is of the program"),
        Some(definition) => {
            let mut m = 0;
            while m < definition.members.len() {
                let p = member_place(
                    heap,
                    instance,
                    definition.members[m].label,
                    definition.members[m].expr,
                );
                places.add(p);
                m += 1;
            }
        }
    }
}

/// The places that a swept value gives (Lean `Swept`, `SweptValue`): for the value of a swept
/// place that is a list, each element that is an expression in a frame; for an instance, the
/// place of each member; for the ready values inside a list, and the rows of a table, the same.
/// The walk holds an index for each cell at most, so the heap has room first.
fn swept_by_value(ctx: Ctx, heap: &mut Heap, value: usize) -> Result<Vec<Place>, Stop> {
    storage::room(heap.cells.len())?;
    let scan = scan_value(heap, value);
    let mut places = scan.places;
    let mut i = 0;
    while i < scan.instances.len() {
        storage::room(heap.cells.len())?;
        storage::room(places.places.len())?;
        add_member_places(ctx, heap, &mut places, scan.instances[i]);
        i += 1;
    }
    Ok(places.places)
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
        Some(v) => swept_by_value(ctx, heap, v),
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
pub fn run_total(ctx: Ctx, heap: &mut Heap, memo: &mut Memo, roots: &[Place]) -> Result<(), Stop> {
    if !memo.entries.is_empty() {
        panic!("BUG: the machine for every place starts from an empty memo");
    }
    let mut queue: Vec<Place> = Vec::new();
    let mut i = 0;
    while i < roots.len() {
        queue.push(roots[i]);
        i += 1;
    }
    let mut trail = Trail::new(ctx, true);
    let mut processed = KeyTable::new();
    let mut head = 0;
    while head < queue.len() {
        storage::room(queue.len())?;
        let p = queue[head];
        head += 1;
        if processed.insert((p.frame, p.expr, 0), 0) {
            let found = placed_from(ctx, heap, memo, &mut trail, p)?;
            let mut k = 0;
            while k < found.len() {
                if processed.get((found[k].frame, found[k].expr, 0)).is_none() {
                    queue.push(found[k]);
                }
                k += 1;
            }
        }
    }
    Ok(())
}

/// The places of the sizes of the units of the tables of an instance added to the places found so
/// far (Lean `Placed.size`): the `sizeOf` of each row of each table, in the size frame of the
/// instance.
fn add_size_places(ctx: Ctx, heap: &mut Heap, places: &mut PlaceSet, instance: usize) {
    let d = crate::eval::cells::instance_definition(heap, instance);
    match ctx.definition(d) {
        None => panic!("BUG: the definition of an instance is of the program"),
        Some(definition) => {
            let mut t = 0;
            while t < definition.tables.len() {
                let mut r = 0;
                while r < definition.tables[t].rows.len() {
                    let frame = make_frame(heap, instance, None);
                    let expr = ctx.size_of_expr(
                        definition.tables[t].measure,
                        definition.tables[t].rows[r].name,
                    );
                    places.add(Place { frame, expr });
                    r += 1;
                }
                t += 1;
            }
        }
    }
}

/// The places of the body of a list operator in the frame of each element of its list, when the
/// list has a value (Lean `MayRead.element`), added to the places found so far.
fn add_element_places(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &mut Memo,
    trail: &mut Trail,
    places: &mut PlaceSet,
    p: Place,
) -> Result<(), Stop> {
    if let Some((l, b)) = body_op(&ctx.program.exprs.nodes[p.expr]) {
        let lp = Place {
            frame: p.frame,
            expr: l,
        };
        run_place_on(ctx, heap, memo, trail, lp)?;
        if let Some(v) = value_of_place(memo, lp) {
            if let Some(n) = list_len(heap, v) {
                let mut j = 0;
                storage::room(heap.cells.len())?;
                storage::room(places.places.len())?;
                while j < n {
                    let t = crate::eval::cells::element(heap, v, j);
                    let f = frame_extend(heap, p.frame, p.expr, t, j + 1);
                    places.add(Place { frame: f, expr: b });
                    j += 1;
                }
            }
        }
    }
    Ok(())
}

/// The places that the rule of a place reads, which the machine kept when it made its entry, and
/// the parts of its expression in its frame (Lean `MayRead.read` and `MayRead.part`), once the
/// place has an entry.
fn rule_places(ctx: Ctx, memo: &Memo, trail: &Trail, p: Place) -> PlaceSet {
    let reads = match memo.index_of(p) {
        None => panic!("BUG: a place has an entry once the machine is run from it"),
        Some(i) => &trail.reads[i],
    };
    let mut places = PlaceSet::new();
    let mut k = 0;
    while k < reads.len() {
        places.add(reads[k]);
        k += 1;
    }
    let node = &ctx.program.exprs.nodes[p.expr];
    let count = outside_len(node);
    let mut k = 0;
    while k < count {
        places.add(Place {
            frame: p.frame,
            expr: part(node, k),
        });
        k += 1;
    }
    places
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
fn add_value_places(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    places: &mut PlaceSet,
    p: Place,
) -> Result<(), Stop> {
    if let Some(v) = value_of_place(memo, p) {
        if !has_value_places(heap, v) {
            return Ok(());
        }
        let swept = swept_by_value(ctx, heap, v)?;
        storage::room(places.places.len())?;
        let mut k = 0;
        while k < swept.len() {
            places.add(swept[k]);
            k += 1;
        }
        let scan = scan_value(heap, v);
        let mut i = 0;
        while i < scan.instances.len() {
            storage::room(heap.cells.len())?;
            storage::room(places.places.len())?;
            add_size_places(ctx, heap, places, scan.instances[i]);
            i += 1;
        }
    }
    Ok(())
}

/// Run the machine from a place of the request, and give the places of the request that it gives
/// (Lean `PlacedStep`): the places its rule may read (`rule_places`, `add_element_places`), and
/// the places its value gives (`add_value_places`).
fn placed_from(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &mut Memo,
    trail: &mut Trail,
    p: Place,
) -> Result<Vec<Place>, Stop> {
    run_place_on(ctx, heap, memo, trail, p)?;
    let mut places = rule_places(ctx, memo, trail, p);
    add_element_places(ctx, heap, memo, trail, &mut places, p)?;
    add_value_places(ctx, heap, memo, &mut places, p)?;
    Ok(places.places)
}

#[cfg(test)]
mod tests {
    use super::scan_value;
    use crate::eval::cells::{make_instance, thunk_pending, thunk_ready, value_inst};
    use crate::eval::heap::{number_draft, Cell, Draft, Heap, Row};
    use crate::eval::outcome::{same_place, Place};
    use crate::eval::stacks::IdStack;
    use crate::math::rationals;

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
            let scan = scan_value(&heap, list);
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
