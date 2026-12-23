//! What is read of a path, once per path: each part is read from what is known of the path above it,
//! so the paths of nested rows share the work for the rows that enclose them.

use crate::eval::cells::{frame_instance, instance_argument, instance_path, FrameBuffer};
use crate::eval::context::{Ctx, DimensionBuffer, SearchBuffer};
use crate::eval::given::{
    application_at, input, may_yet_be_given, row_made, row_of, shape_of_member, step_given,
    supplied_member, try_ratio_range, try_shape_top, try_supplied_ratio, try_supplied_rows,
    try_wrong, Input, KnownPath, KnownPaths, MeasuredInput, PathClass, Sup,
};
use crate::eval::heap::{Cell, Draft, Heap, Seg};
use crate::eval::machine::rule_room;
use crate::eval::outcome::{Entry, Memo, Outcome, Place, Stepped};
use crate::eval::outcomes::{try_raise_present, try_strict, Strict};
use crate::eval::request::{ReqFactor, ReqVal};
use crate::eval::stacks::{Pending, VisitBuffer};
use crate::eval::steps::{step_with_reads, try_force, try_pass, ApplicationBuffer};
use crate::eval::storage::{self, Stop, Storage};
use crate::eval::table::KeyTable;
use crate::eval::units::append_operands;
use crate::ir::program::Node;
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;
use crate::plan::typing::Slot;

/// What is held for paths, by the path and a number. It takes no space until a path is held.
pub struct PathIndex {
    table: Option<KeyTable>,
}

impl PathIndex {
    pub fn new() -> PathIndex {
        PathIndex { table: None }
    }

    /// What is held for a path.
    pub fn get(&self, path: usize, of: usize) -> Option<usize> {
        match &self.table {
            Some(t) => t.get((path, of, 0)),
            None => None,
        }
    }

    /// Hold a value for a path that has none. Whether it had none.
    pub fn insert(&mut self, path: usize, of: usize, value: usize) -> bool {
        if self.table.is_none() {
            self.table = Some(KeyTable::new());
        }
        match &mut self.table {
            Some(t) => t.insert((path, of, 0), value),
            None => panic!("BUG: the table of a path index is made before an insert"),
        }
    }
}

impl Default for PathIndex {
    fn default() -> PathIndex {
        PathIndex::new()
    }
}

/// What is known of a path.
#[derive(Clone, Copy)]
pub struct PathFacts {
    /// Whether it holds the position `0`.
    pub zero: bool,
    /// Whether it is the path of the rows that a request may yet give, or is below it (`row_path`).
    pub possible: bool,
    /// The definition of the site at the path with every position `0` made `1` (`Ctx::site`).
    pub site: Option<usize>,
    /// How an amount that names it reads it.
    pub class: PathClass,
}

/// The facts of the paths asked about and of every path above them.
pub struct Paths {
    /// The definition of the root.
    root: usize,
    /// (path, 0, 0) to its position in `facts`, the empty path first.
    index: PathIndex,
    facts: Vec<PathFacts>,
}

type PathStep = (usize, usize, Seg);

pub(crate) trait PathBuffer {
    fn register(&mut self, index: &mut PathIndex, path: usize, value: usize) -> Result<bool, Stop>;
    fn ascend(&mut self, steps: &mut Vec<PathStep>, step: PathStep) -> Result<(), Stop>;
    fn remember(&mut self, paths: &mut Paths, path: usize, fact: PathFacts) -> Result<(), Stop>;
}

impl PathBuffer for Direct {
    fn register(&mut self, index: &mut PathIndex, path: usize, value: usize) -> Result<bool, Stop> {
        Ok(index.insert(path, 0, value))
    }

    fn ascend(&mut self, steps: &mut Vec<PathStep>, step: PathStep) -> Result<(), Stop> {
        steps.push(step);
        Ok(())
    }

    fn remember(&mut self, paths: &mut Paths, path: usize, fact: PathFacts) -> Result<(), Stop> {
        paths.index.insert(path, 0, paths.facts.len());
        paths.facts.push(fact);
        Ok(())
    }
}

impl<M: storage::Storage> PathBuffer for M {
    fn register(&mut self, index: &mut PathIndex, path: usize, value: usize) -> Result<bool, Stop> {
        if index.table.is_none() {
            index.table = Some(KeyTable::try_new(self)?);
        }
        match &mut index.table {
            Some(table) => table.try_insert((path, 0, 0), value, self),
            None => panic!("BUG: a path index was just created"),
        }
    }

    fn ascend(&mut self, steps: &mut Vec<PathStep>, step: PathStep) -> Result<(), Stop> {
        storage::append(self, steps, step)?;
        Ok(())
    }

    fn remember(&mut self, paths: &mut Paths, path: usize, fact: PathFacts) -> Result<(), Stop> {
        let index = paths.facts.len();
        storage::reserve_index(self, &mut paths.facts, index)?;
        self.register(&mut paths.index, path, index)?;
        paths.facts.push(fact);
        Ok(())
    }
}

impl Paths {
    /// No facts yet, of a program with the root definition `root`.
    pub fn new(root: usize) -> Paths {
        Paths {
            root,
            index: PathIndex::new(),
            facts: Vec::new(),
        }
    }

    /// The facts of the empty path.
    fn empty(&self) -> PathFacts {
        PathFacts {
            zero: false,
            possible: false,
            site: Some(self.root),
            class: PathClass::Made,
        }
    }

    /// The facts of a path, made when they are not known yet.
    pub fn at(&mut self, ctx: Ctx, heap: &Heap, path: usize) -> PathFacts {
        match self.read_path(ctx, heap, path, &mut Direct) {
            Ok(fact) => fact,
            Err(_) => panic!("BUG: direct path storage cannot refuse a write"),
        }
    }

    pub(crate) fn read_path<M: PathBuffer>(
        &mut self,
        ctx: Ctx,
        heap: &Heap,
        path: usize,
        host: &mut M,
    ) -> Result<PathFacts, Stop> {
        if path == 0 {
            return Ok(self.empty());
        }
        if self.facts.is_empty() {
            let none = self.empty();
            host.remember(self, 0, none)?;
        }
        let (mut k, steps) = ascend_to_known(heap, &self.index, 0, path, host)?;
        let mut i = steps.len();
        let mut stored = Ok(());
        while i > 0 && matches!(stored, Ok(())) {
            i -= 1;
            let (p, before, s) = steps[i];
            let f = self.below(ctx, heap, k, before, s);
            k = self.facts.len();
            stored = host.remember(self, p, f);
        }
        stored?;
        Ok(self.facts[k])
    }

    /// Add to `known` what is known of a path that a supplied value names, without the instance on it.
    fn know<M: PathBuffer + Slot<KnownPath>>(
        &mut self,
        ctx: Ctx,
        heap: &Heap,
        known: &mut KnownPaths,
        path: usize,
        host: &mut M,
    ) -> Result<(), Stop> {
        if host.register(&mut known.index, path, known.paths.len())? {
            let at = self.read_path(ctx, heap, path, host)?;
            host.store(
                &mut known.paths,
                KnownPath {
                    path,
                    site: if at.zero { None } else { at.site },
                    class: at.class,
                    instance: None,
                    reads: Vec::new(),
                },
            )?;
        }
        Ok(())
    }

    /// Add to `known` what is known of the paths that a request value names.
    pub(super) fn know_value<M: PathBuffer + Slot<KnownPath> + Slot<usize>>(
        &mut self,
        ctx: Ctx,
        heap: &Heap,
        known: &mut KnownPaths,
        rv: usize,
        host: &mut M,
    ) -> Result<(), Stop> {
        let amounts = ctx.request.try_amounts(rv, host)?;
        self.try_know_amounts(ctx, heap, known, &amounts, host)
    }

    fn know_amounts(&mut self, ctx: Ctx, heap: &Heap, known: &mut KnownPaths, amounts: &[usize]) {
        match self.try_know_amounts(ctx, heap, known, amounts, &mut Direct) {
            Ok(()) => (),
            Err(_) => panic!("BUG: direct path storage cannot refuse a write"),
        }
    }

    fn try_know_amounts<M: PathBuffer + Slot<KnownPath>>(
        &mut self,
        ctx: Ctx,
        heap: &Heap,
        known: &mut KnownPaths,
        amounts: &[usize],
        host: &mut M,
    ) -> Result<(), Stop> {
        let mut i = 0;
        while i < amounts.len() {
            self.know_amount(ctx, heap, known, amounts[i], host)?;
            i += 1;
        }
        Ok(())
    }

    /// Add to `known` what is known of the paths that an amount names.
    fn know_amount<M: PathBuffer + Slot<KnownPath>>(
        &mut self,
        ctx: Ctx,
        heap: &Heap,
        known: &mut KnownPaths,
        amount: usize,
        host: &mut M,
    ) -> Result<(), Stop> {
        match &ctx.request.values[amount] {
            ReqVal::Amount(_, factors) => self.know_factors(ctx, heap, known, factors, host),
            _ => panic!("BUG: a collected amount ID must name an amount"),
        }
    }

    fn know_factors<M: PathBuffer + Slot<KnownPath>>(
        &mut self,
        ctx: Ctx,
        heap: &Heap,
        known: &mut KnownPaths,
        factors: &[ReqFactor],
        host: &mut M,
    ) -> Result<(), Stop> {
        let mut i = 0;
        while i < factors.len() {
            self.know(ctx, heap, known, factors[i].path, host)?;
            i += 1;
        }
        Ok(())
    }

    /// The facts of a path known already.
    fn known(&self, path: usize) -> PathFacts {
        if path == 0 {
            return self.empty();
        }
        match self.index.get(path, 0) {
            Some(k) => self.facts[k],
            None => panic!("BUG: the facts of a path are made after those of the paths above it"),
        }
    }

    /// The facts of the path that is `before` (with its facts at `k`) and the part `s`.
    fn below(&self, ctx: Ctx, heap: &Heap, k: usize, before: usize, s: Seg) -> PathFacts {
        let a = self.facts[k];
        let mut f = PathFacts {
            zero: a.zero || matches!(s, Seg::Position(0)),
            possible: a.possible || (before == 0 && matches!(s, Seg::Position(0))),
            site: None,
            class: a.class,
        };
        match s {
            Seg::Application(n) => {
                f.site = match a.site {
                    Some(d) => ctx.applied_definition(d, n),
                    None => None,
                };
            }
            Seg::Label(_) => {}
            Seg::Position(j) => {
                if let Cell::PathPush(owner, Seg::Label(l)) = heap.cells[before] {
                    let o = self.known(owner);
                    f.site = match o.site {
                        Some(d) => ctx.row_site(d, l),
                        None => None,
                    };
                    if matches!(a.class, PathClass::Made) {
                        f.class = self.row_class(ctx, heap, owner, l, before, j);
                    }
                }
            }
        }
        f
    }

    /// How a path is read that ends in the row at the position `j` of the list of the member `l` at
    /// the path `owner`, with the key `key`, when the request makes every row above it.
    fn row_class(
        &self,
        ctx: Ctx,
        heap: &Heap,
        owner: usize,
        l: usize,
        key: usize,
        j: usize,
    ) -> PathClass {
        match row_made(ctx, key, j) {
            Some(true) => PathClass::Made,
            Some(false) => PathClass::Wrong,
            None => {
                let o = self.known(owner);
                let site = if o.zero { None } else { o.site };
                if may_yet_be_given(ctx, site, l) && !self.sealed(ctx, heap, owner, l) {
                    PathClass::Pending(owner, l)
                } else {
                    PathClass::Wrong
                }
            }
        }
    }

    /// The member `l` of the instance at a path, whose facts are known, is bound by the application
    /// that makes it (`Ctx::sealed`, of the path with every position `0` made `1`).
    pub fn sealed(&self, ctx: Ctx, heap: &Heap, path: usize, l: usize) -> bool {
        match heap.cells[path] {
            Cell::PathPush(before, Seg::Application(n)) => match self.known(before).site {
                None => false,
                Some(d) => ctx.application_binds(d, n, l),
            },
            Cell::PathPush(before, Seg::Position(_)) => match heap.cells[before] {
                Cell::PathPush(owner, Seg::Label(list)) => match self.known(owner).site {
                    Some(d) => ctx.row_binds(d, list, l),
                    None => false,
                },
                _ => false,
            },
            _ => false,
        }
    }
}

/// A label reads nothing. An application reads its member, and a row
/// reads the list followed by its element if the element is pending.
#[derive(Clone, Copy)]
pub(super) enum SegmentReads {
    Empty,
    One(Place),
    Two(Place, Place),
}

impl SegmentReads {
    fn len(self) -> usize {
        match self {
            Self::Empty => 0,
            Self::One(_) => 1,
            Self::Two(_, _) => 2,
        }
    }

    fn push_backwards(self, into: &mut Vec<Place>) {
        match self {
            Self::Empty => {}
            Self::One(p) => into.push(p),
            Self::Two(first, second) => {
                into.push(second);
                into.push(first);
            }
        }
    }
}

/// The instance at a path, found once in a memo: that at the path above it, the places that the last
/// part reads, and the position in `NamedPaths::found` of the path above. For a path that ends in a
/// label, the instance that has that member.
pub(super) struct Found {
    instance: usize,
    reads: SegmentReads,
    above: usize,
}

/// The paths that the amounts of a request name, followed once for the entries of a memo.
pub struct NamedPaths {
    paths: Paths,
    /// (path, 0, 0) to its position in `found`.
    index: PathIndex,
    found: Vec<Found>,
}

impl NamedPaths {
    pub fn new(root: usize) -> NamedPaths {
        NamedPaths {
            paths: Paths::new(root),
            index: PathIndex::new(),
            found: Vec::new(),
        }
    }

    /// The position in `found` of a path whose every row the request makes, or the place that is
    /// needed to follow it.
    fn find<M: PathBuffer + Slot<Found> + ApplicationBuffer + FrameBuffer>(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        path: usize,
        host: &mut M,
    ) -> Result<Result<usize, Place>, Stop> {
        if self.found.is_empty() {
            let instance = host.instance(heap, ctx.program.root, 0, Vec::new())?;
            host.register(&mut self.index, 0, 0)?;
            host.store(
                &mut self.found,
                Found {
                    instance,
                    reads: SegmentReads::Empty,
                    above: 0,
                },
            )?;
        }
        let (mut k, steps) = ascend_to_known(heap, &self.index, 0, path, host)?;
        let mut i = steps.len();
        while i > 0 {
            i -= 1;
            let next = match self.follow(ctx, heap, memo, k, steps[i], host)? {
                Ok(found) => found,
                Err(place) => return Ok(Err(place)),
            };
            k = self.found.len();
            host.register(&mut self.index, steps[i].0, k)?;
            host.store(&mut self.found, next)?;
        }
        Ok(Ok(k))
    }

    /// A step of a way (`known_above`): the path `path`, which is `before` (at the position `k` of
    /// `found`) and the part `s`.
    fn follow<M: FrameBuffer>(
        &self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        k: usize,
        step: (usize, usize, Seg),
        host: &mut M,
    ) -> Result<Result<Found, Place>, Stop> {
        let (path, before, s) = step;
        let above = self.found[k].instance;
        Ok(match s {
            Seg::Label(_) => Ok(Found {
                instance: above,
                reads: SegmentReads::Empty,
                above: k,
            }),
            Seg::Application(n) => {
                let (instance, p) = match application_at(ctx, heap, memo, above, n, host)? {
                    Ok(found) => found,
                    Err(place) => return Ok(Err(place)),
                };
                if instance_path(heap, instance) != path {
                    panic!("BUG: no rule applies: the path of an application is its key");
                }
                Ok(Found {
                    instance,
                    reads: SegmentReads::One(p),
                    above: k,
                })
            }
            Seg::Position(j) => {
                let l = match heap.cells[before] {
                    Cell::PathPush(_, Seg::Label(l)) => l,
                    _ => panic!("BUG: no rule applies: a site path has no lone position"),
                };
                let (instance, reads) = match row_of(ctx, heap, memo, above, l, j, host)? {
                    Ok(found) => found,
                    Err(place) => return Ok(Err(place)),
                };
                if instance_path(heap, instance) != path {
                    panic!("BUG: no rule applies: the path of a row is its key");
                }
                Ok(Found {
                    instance,
                    reads,
                    above: k,
                })
            }
        })
    }

    /// Each parent precedes its child in the table. The first walk determines the
    /// exact reservation. The second visits child before parent and records each
    /// segment backwards, so reversing the buffer gives the original read order.
    fn reads_to<M: TableBuffer<Place>>(&self, k: usize, host: &mut M) -> Result<Vec<Place>, Stop> {
        let mut count = 0;
        let mut current = k;
        while current != 0 {
            count += self.found[current].reads.len();
            current = self.found[current].above;
        }
        let mut reads = host.fresh(count)?;
        let mut at = k;
        while at != 0 {
            self.found[at].reads.push_backwards(&mut reads);
            at = self.found[at].above;
        }
        reads.reverse();
        Ok(reads)
    }

    /// The rule of a place (`steps::step_with_reads`), which follows the paths that a supplied value
    /// names from what is found of them already. It stops when one step cannot read the supplied
    /// value (`Request::tree_room`) or hold the places read on its paths (`reads_room`), or when the
    /// heap with the instances found on them leaves no indices for the step (`storage::room`).
    pub fn step(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        place: Place,
        cursor: usize,
        keep: bool,
    ) -> Result<Stepped, Stop> {
        if let Node::Given(l, fallback) = &ctx.program.exprs.nodes[place.expr] {
            if let Some(rv) = supplied_value(ctx, heap, place, *l) {
                ctx.request.tree_room(rv)?;
                let amounts = ctx.request.amounts(rv);
                let mut known = KnownPaths::new();
                self.paths.know_amounts(ctx, heap, &mut known, &amounts);
                let valid = shape_of_member(ctx, heap, place.frame, *l, rv, &known);
                let found = self.known_value(ctx, heap, memo, valid, known);
                return Self::step_supplied(
                    ctx,
                    heap,
                    memo,
                    Pending { place, cursor },
                    (*l, *fallback),
                    (found, amounts),
                );
            }
        }
        Ok(step_with_reads(ctx, heap, memo, place, cursor, keep))
    }

    fn step_supplied(
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        pending: Pending,
        declared: (usize, Option<usize>),
        supplied: (Result<KnownPaths, Place>, Vec<usize>),
    ) -> Result<Stepped, Stop> {
        let (found, amounts) = supplied;
        match found {
            Err(p) => Ok(Stepped::Need(p, 0)),
            Ok(known) => {
                supplied_room(ctx, heap, &known, &amounts)?;
                Ok(step_given(
                    ctx,
                    heap,
                    memo,
                    pending.place,
                    declared,
                    pending.cursor,
                    &known,
                ))
            }
        }
    }

    pub(super) fn try_given<M: Storage>(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        pending: Pending,
        declared: (usize, Option<usize>),
        host: &mut M,
    ) -> Result<Stepped, Stop> {
        match input(ctx, heap, pending.place, declared, host)? {
            Input::Argument(t) => try_force(heap, memo, t, host),
            Input::Supplied(_, rv) => {
                ctx.request.try_tree_room(rv, host)?;
                let amounts = ctx.request.try_amounts(rv, host)?;
                let mut known = KnownPaths::new();
                self.paths
                    .try_know_amounts(ctx, heap, &mut known, &amounts, host)?;
                let member = supplied_member(ctx, heap, pending.place.frame, declared.0);
                let supplied = &ctx.request.values[rv];
                let valid = try_shape_top(ctx, &known, member, supplied, host)?;
                let found = self.try_known_value(ctx, heap, memo, valid, known, host)?;
                match found {
                    Err(p) => Ok(Stepped::Need(p, 0)),
                    Ok(known) => {
                        supplied_room(ctx, heap, &known, &amounts)?;
                        if !valid {
                            return try_wrong(ctx, heap, member, host);
                        }
                        let reader = MeasuredInput {
                            ctx,
                            memo,
                            known: &known,
                            member,
                        };
                        try_read_supplied(reader, heap, supplied, pending.cursor, host)
                    }
                }
            }
            Input::Fallback(p) => try_pass(memo, p, true, host),
            Input::Missing => {
                let out = try_raise_present(ctx, heap, pending.place.frame, host)?;
                Ok(Stepped::Done(Vec::new(), out))
            }
        }
    }

    /// Follow the supplied paths only when the value has the member's shape.
    /// Keep the places read along each path, or return the first pending dependency.
    fn known_value(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        valid: bool,
        known: KnownPaths,
    ) -> Result<KnownPaths, Place> {
        match self.try_known_value(ctx, heap, memo, valid, known, &mut Direct) {
            Ok(found) => found,
            Err(_) => panic!("BUG: direct path traversal cannot refuse storage"),
        }
    }

    fn try_known_value<
        M: TableBuffer<Place> + PathBuffer + Slot<Found> + ApplicationBuffer + FrameBuffer,
    >(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        valid: bool,
        mut known: KnownPaths,
        host: &mut M,
    ) -> Result<Result<KnownPaths, Place>, Stop> {
        if valid {
            if let Some(place) = self.find_known(ctx, heap, memo, &mut known, host)? {
                return Ok(Err(place));
            }
        }
        Ok(Ok(known))
    }

    /// One round of `follow_alone`: `known` gets what is known of the paths; or the memo gets the
    /// entry of the place that is needed to follow them, and another round is needed.
    fn follow_round<
        M: VisitBuffer
            + PathBuffer
            + Slot<KnownPath>
            + Slot<Found>
            + ApplicationBuffer
            + FrameBuffer
            + TableBuffer<Place>
            + DimensionBuffer,
    >(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &mut Memo,
        known: &mut KnownPaths,
        source: (Place, (usize, usize), &[usize]),
        host: &mut M,
    ) -> Result<bool, Stop> {
        storage::room(heap.cells.len())?;
        storage::step_room(memo.entries.len())?;
        let (place, supplied, amounts) = source;
        let mut paths = KnownPaths::new();
        self.paths
            .try_know_amounts(ctx, heap, &mut paths, amounts, host)?;
        let member = supplied_member(ctx, heap, place.frame, supplied.0);
        let valid = try_shape_top(ctx, &paths, member, &ctx.request.values[supplied.1], host)?;
        match self.try_known_value(ctx, heap, memo, valid, paths, host)? {
            Ok(found) => {
                *known = found;
                Ok(false)
            }
            Err(p) => {
                rule_room(ctx, heap, memo, p)?;
                match host.visit(
                    ctx,
                    heap,
                    memo,
                    self,
                    Pending {
                        place: p,
                        cursor: 0,
                    },
                    true,
                )? {
                    Stepped::Done(_, outcome) => {
                        host.publish(memo, Entry { place: p, outcome })?;
                        Ok(true)
                    }
                    Stepped::Need(_, _) => panic!(
                        "BUG: the rule of a place on a path that the request makes reads nothing"
                    ),
                }
            }
        }
    }

    /// Find the instances on the paths of `known`, or the place that is needed to find one.
    fn find_known<
        M: TableBuffer<Place> + PathBuffer + Slot<Found> + ApplicationBuffer + FrameBuffer,
    >(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        known: &mut KnownPaths,
        host: &mut M,
    ) -> Result<Option<Place>, Stop> {
        let mut i = 0;
        while i < known.paths.len() {
            if let Some(path) = known.followed(i) {
                let k = match self.find(ctx, heap, memo, path, host)? {
                    Ok(index) => index,
                    Err(place) => return Ok(Some(place)),
                };
                let reads = self.reads_to(k, host)?;
                known.paths[i].instance = Some(self.found[k].instance);
                known.paths[i].reads = reads;
            }
            i += 1;
        }
        Ok(None)
    }
}

/// What following the paths that a supplied value names gives: what is known of them, and the entries
/// of the places read on them, in the order that the paths are named.
pub struct Followed {
    pub known: KnownPaths,
    pub met: Vec<Entry>,
}

impl Followed {
    /// Nothing is named.
    pub fn new() -> Followed {
        Followed {
            known: KnownPaths::new(),
            met: Vec::new(),
        }
    }
}

impl Default for Followed {
    fn default() -> Followed {
        Followed::new()
    }
}

/// Follow the paths of a value that the request supplies, without an answer: `supplied` is the
/// member of the `given` of the place and the value. `named` and `memo` hold what is found of the
/// paths followed before and the entries of the places read on them, so that a path that several
/// values name is followed once. The rule of every place on a path that is followed reads nothing (an
/// application, or a list of rows that the request gives), so each has one outcome, the same in every
/// answer. It stops as `NamedPaths::step` does.
pub fn follow_alone(
    ctx: Ctx,
    heap: &mut Heap,
    named: &mut NamedPaths,
    memo: &mut Memo,
    place: Place,
    supplied: (usize, usize),
) -> Result<Followed, Stop> {
    try_follow_alone(ctx, heap, named, memo, place, supplied, &mut Direct)
}

pub(super) fn try_follow_alone<
    M: VisitBuffer
        + PathBuffer
        + Slot<KnownPath>
        + Slot<Found>
        + ApplicationBuffer
        + FrameBuffer
        + TableBuffer<Place>
        + DimensionBuffer
        + Slot<usize>
        + SearchBuffer,
>(
    ctx: Ctx,
    heap: &mut Heap,
    named: &mut NamedPaths,
    memo: &mut Memo,
    place: Place,
    supplied: (usize, usize),
    host: &mut M,
) -> Result<Followed, Stop> {
    ctx.request.try_tree_room(supplied.1, host)?;
    let amounts = ctx.request.try_amounts(supplied.1, host)?;
    let known = follow_rounds(ctx, heap, named, memo, (place, supplied, &amounts), host)?;
    storage::room(heap.cells.len())?;
    reads_room(ctx, &known, &amounts)?;
    let met = met_on(memo, &known, host)?;
    Ok(Followed { known, met })
}

/// `follow_alone` of a value that one step can read.
fn follow_rounds<
    M: VisitBuffer
        + PathBuffer
        + Slot<KnownPath>
        + Slot<Found>
        + ApplicationBuffer
        + FrameBuffer
        + TableBuffer<Place>
        + DimensionBuffer,
>(
    ctx: Ctx,
    heap: &mut Heap,
    named: &mut NamedPaths,
    memo: &mut Memo,
    source: (Place, (usize, usize), &[usize]),
    host: &mut M,
) -> Result<KnownPaths, Stop> {
    let mut known = KnownPaths::new();
    let mut following = true;
    while following {
        following = named.follow_round(ctx, heap, memo, &mut known, source, host)?;
    }
    Ok(known)
}

/// The entries of the places read on the paths of `known`, each once, from the memo in which the
/// paths were followed.
fn met_on<M: VisitBuffer>(
    memo: &Memo,
    known: &KnownPaths,
    host: &mut M,
) -> Result<Vec<Entry>, Stop> {
    let mut met = host.begin_memo(0)?;
    let mut i = 0;
    while i < known.paths.len() {
        add_met(memo, &known.paths[i].reads, &mut met, host)?;
        i += 1;
    }
    Ok(met.entries)
}

/// Add to `met` the entries of the places `reads` that it does not have (`met_on`).
fn add_met<M: VisitBuffer>(
    memo: &Memo,
    reads: &[Place],
    met: &mut Memo,
    host: &mut M,
) -> Result<(), Stop> {
    let mut k = 0;
    while k < reads.len() {
        let place = reads[k];
        if met.index_of(place).is_none() {
            match memo.index_of(place) {
                Some(i) => host.publish(met, memo.entries[i])?,
                None => panic!("BUG: a place read on a path that was followed has an entry"),
            }
        }
        k += 1;
    }
    Ok(())
}

/// Search already followed the named paths for this branch. Their reads
/// are fixed entries in the branch memo.
pub(super) fn try_known_given<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    pending: Pending,
    declared: (usize, Option<usize>),
    known: &KnownPaths,
    host: &mut M,
) -> Result<Stepped, Stop> {
    match input(ctx, heap, pending.place, declared, host)? {
        Input::Argument(t) => try_force(heap, memo, t, host),
        Input::Supplied(_, rv) => {
            let member = supplied_member(ctx, heap, pending.place.frame, declared.0);
            let supplied = &ctx.request.values[rv];
            if !try_shape_top(ctx, known, member, supplied, host)? {
                return try_wrong(ctx, heap, member, host);
            }
            let reader = MeasuredInput {
                ctx,
                memo,
                known,
                member,
            };
            try_read_supplied(reader, heap, supplied, pending.cursor, host)
        }
        Input::Fallback(p) => try_pass(memo, p, true, host),
        Input::Missing => {
            let out = try_raise_present(ctx, heap, pending.place.frame, host)?;
            Ok(Stepped::Done(Vec::new(), out))
        }
    }
}

fn try_read_supplied<M: Storage>(
    reader: MeasuredInput,
    heap: &mut Heap,
    supplied: &ReqVal,
    cursor: usize,
    host: &mut M,
) -> Result<Stepped, Stop> {
    let member = reader.member;
    let ctx = reader.ctx;
    if let ReqVal::Rows(count) = supplied {
        let list = try_supplied_rows(ctx, heap, member, *count, host)?;
        return Ok(Stepped::Done(Vec::new(), Outcome::Val(list)));
    }
    if let ReqVal::Ratio(n, unit) = supplied {
        let result = try_supplied_ratio(ctx, heap, member, n, *unit, host)?;
        return Ok(Stepped::Done(Vec::new(), result));
    }
    if let ReqVal::Range(a, b) = supplied {
        if member.ratio_range() {
            let result = try_ratio_range(ctx, heap, member, *a, *b, host)?;
            return Ok(Stepped::Done(Vec::new(), result));
        }
    }
    if let ReqVal::List(items) = supplied {
        if member.ratio_list() {
            let result = try_ratio_list(ctx, heap, member, items, cursor, host)?;
            return Ok(Stepped::Done(Vec::new(), result));
        }
    }
    if let Some(value) = try_input(ctx, heap, member, supplied, cursor, host)? {
        return Ok(Stepped::Done(Vec::new(), Outcome::Val(value)));
    }
    match supplied {
        ReqVal::List(items) => try_measured_list(reader, heap, items, cursor, host),
        _ => reader.element(heap, supplied, host),
    }
}

/// Collect the item IDs before interning any ready thunks. This keeps
/// the heap order of a supplied list even when some items repeat.
fn try_input<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    member: Sup,
    value: &ReqVal,
    cursor: usize,
    host: &mut M,
) -> Result<Option<usize>, Stop> {
    if let ReqVal::List(items) = value {
        if member.independent_list() {
            let mut ids = host.fresh(items.len())?;
            if cursor != 0 {
                ids = try_items(&PlainItem, ctx, heap, items, cursor, ids, host)?;
            }
            ids = try_items(&PlainItem, ctx, heap, items, 0, ids, host)?;
            let thunks = try_ready_items(heap, ids, host)?;
            return Ok(Some(heap.try_list(&thunks, host)?));
        }
    }
    try_element(ctx, heap, value, host)
}

/// Reading a plain item only needs its value ID. A conversion can
/// instead yield a violation, which participates in the strict merge.
trait ItemReader<T> {
    fn read<M: Storage>(
        &self,
        ctx: Ctx,
        heap: &mut Heap,
        value: &ReqVal,
        host: &mut M,
    ) -> Result<T, Stop>;
}

struct PlainItem;

impl ItemReader<usize> for PlainItem {
    fn read<M: Storage>(
        &self,
        ctx: Ctx,
        heap: &mut Heap,
        value: &ReqVal,
        host: &mut M,
    ) -> Result<usize, Stop> {
        match try_element(ctx, heap, value, host)? {
            Some(id) => Ok(id),
            None => panic!("BUG: validated independent list has a dependent item"),
        }
    }
}

impl ItemReader<Outcome> for Sup<'_> {
    fn read<M: Storage>(
        &self,
        ctx: Ctx,
        heap: &mut Heap,
        value: &ReqVal,
        host: &mut M,
    ) -> Result<Outcome, Stop> {
        match value {
            ReqVal::Ratio(n, unit) => try_supplied_ratio(ctx, heap, *self, n, *unit, host),
            ReqVal::Range(a, b) => try_ratio_range(ctx, heap, *self, *a, *b, host),
            _ => panic!("BUG: validated ratio list has a non-ratio item"),
        }
    }
}

fn try_ratio_list<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    member: Sup,
    items: &[usize],
    cursor: usize,
    host: &mut M,
) -> Result<Outcome, Stop> {
    let mut results = host.fresh(items.len())?;
    if cursor != 0 {
        results = try_items(&member, ctx, heap, items, cursor, results, host)?;
    }
    results = try_items(&member, ctx, heap, items, 0, results, host)?;
    try_list_result(heap, &results, host)
}

fn try_list_result<M: Storage>(
    heap: &mut Heap,
    results: &[Outcome],
    host: &mut M,
) -> Result<Outcome, Stop> {
    match try_strict(heap, results, host)? {
        Strict::Violation(fault) => Ok(fault),
        Strict::Values(ids) => {
            let thunks = try_ready_items(heap, ids, host)?;
            Ok(Outcome::Val(heap.try_list(&thunks, host)?))
        }
    }
}

/// A named unit can suspend even when the list and every item have a valid shape.
/// Check the unfinished suffix first, then collect each item's complete reads once.
fn try_measured_list<M: Storage>(
    reader: MeasuredInput,
    heap: &mut Heap,
    items: &[usize],
    cursor: usize,
    host: &mut M,
) -> Result<Stepped, Stop> {
    let mut i = cursor;
    loop {
        if i >= items.len() {
            return collect_measured_list(reader, heap, items, host);
        }
        let item = &reader.ctx.request.values[items[i]];
        if let Stepped::Need(p, _) = reader.element(heap, item, host)? {
            return Ok(Stepped::Need(p, i));
        }
        i += 1;
    }
}

fn collect_measured_list<M: Storage>(
    reader: MeasuredInput,
    heap: &mut Heap,
    items: &[usize],
    host: &mut M,
) -> Result<Stepped, Stop> {
    let mut reads = Vec::new();
    let mut results = host.fresh(items.len())?;
    let mut i = 0;
    loop {
        if i >= items.len() {
            let out = try_list_result(heap, &results, host)?;
            return Ok(Stepped::Done(reads, out));
        }
        let item = &reader.ctx.request.values[items[i]];
        match reader.element(heap, item, host)? {
            Stepped::Done(r, o) => {
                reads = append_operands(host, reads, &r)?;
                results.push(o);
            }
            Stepped::Need(_, _) => panic!("BUG: an item before the cursor needs a place"),
        }
        i += 1;
    }
}

/// A resumed read visits the outstanding suffix first. The complete
/// traversal then reuses those entries and records all IDs in list order.
fn try_items<T, R: ItemReader<T>, M: Storage>(
    reader: &R,
    ctx: Ctx,
    heap: &mut Heap,
    items: &[usize],
    start: usize,
    mut results: Vec<T>,
    host: &mut M,
) -> Result<Vec<T>, Stop> {
    let mut i = start;
    loop {
        if i >= items.len() {
            return Ok(results);
        }
        let item = reader.read(ctx, heap, &ctx.request.values[items[i]], host)?;
        if start == 0 {
            results.push(item);
        }
        i += 1;
    }
}

fn try_ready_items<M: Storage>(
    heap: &mut Heap,
    mut ids: Vec<usize>,
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    let mut i = 0;
    loop {
        if i >= ids.len() {
            return Ok(ids);
        }
        ids[i] = heap.try_ready(ids[i], host)?;
        i += 1;
    }
}

/// A number range has no unit reads. Resolve its endpoints in request
/// order before comparing them, even for a descending range.
fn try_element<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    value: &ReqVal,
    host: &mut M,
) -> Result<Option<usize>, Stop> {
    if let ReqVal::Range(a, b) = value {
        return match (&ctx.request.values[*a], &ctx.request.values[*b]) {
            (ReqVal::Num(left), ReqVal::Num(right)) => {
                let x = heap.try_number(left, host)?;
                let y = heap.try_number(right, host)?;
                Ok(Some(crate::eval::orders::try_ordered_range(
                    host, heap, x, y,
                )?))
            }
            _ => Ok(None),
        };
    }
    try_scalar(heap, value, host)
}

/// These leaves read no other places. The heap borrows their digits and
/// code points from the request until a miss requires a new payload.
fn try_scalar<M: Storage>(
    heap: &mut Heap,
    value: &ReqVal,
    host: &mut M,
) -> Result<Option<usize>, Stop> {
    match value {
        ReqVal::Bool(b) => Ok(Some(heap.try_bool(*b, host)?)),
        ReqVal::Num(q) => Ok(Some(heap.try_number(q, host)?)),
        ReqVal::Text(s) => Ok(Some(heap.try_text(s, host)?)),
        _ => Ok(None),
    }
}

fn supplied_room(ctx: Ctx, heap: &Heap, known: &KnownPaths, amounts: &[usize]) -> Result<(), Stop> {
    storage::room(heap.cells.len())?;
    reads_room(ctx, known, amounts)
}

/// Whether one step can hold the places read on the paths that a supplied value names: an amount
/// reads the places on a path once for each unit that names it, and one more for a list on it that
/// may yet be given.
fn reads_room(ctx: Ctx, known: &KnownPaths, amounts: &[usize]) -> Result<(), Stop> {
    let mut total = 0;
    let mut i = 0;
    while i < amounts.len() {
        total = amount_reads_room(ctx, known, amounts[i], total)?;
        i += 1;
    }
    Ok(())
}

/// The places that a step holds after an amount, from those it held before it (`reads_room`).
fn amount_reads_room(
    ctx: Ctx,
    known: &KnownPaths,
    amount: usize,
    before: usize,
) -> Result<usize, Stop> {
    let mut total = before;
    if let ReqVal::Amount(_, fs) = &ctx.request.values[amount] {
        let mut k = 0;
        while k < fs.len() {
            let on_path = known.of(fs[k].path).reads.len();
            storage::step_room(on_path)?;
            total += on_path + 1;
            storage::step_room(total)?;
            k += 1;
        }
    }
    Ok(total)
}

/// The value that the request supplies for the `given` of the member `l` of the instance of a place,
/// when no argument binds it. A key that the heap has no path for is no key of the request.
fn supplied_value(ctx: Ctx, heap: &Heap, place: Place, l: usize) -> Option<usize> {
    let instance = frame_instance(heap, place.frame);
    if instance_argument(heap, instance, l).is_some() {
        return None;
    }
    let base = instance_path(heap, instance);
    match heap.find(Draft::PathPush(base, Seg::Label(l))) {
        Some(key) => ctx.request.lookup(key),
        None => None,
    }
}

/// The nearest path above a path, or the path itself, that `index` holds for `of`: what
/// it holds for it, and the way from the path up to it: each path, the path before its last part,
/// and that part. The empty path is held.
pub fn known_above(
    heap: &Heap,
    index: &PathIndex,
    of: usize,
    path: usize,
) -> (usize, Vec<(usize, usize, Seg)>) {
    match ascend_to_known(heap, index, of, path, &mut Direct) {
        Ok(pair) => pair,
        Err(_) => panic!("BUG: direct path storage cannot refuse a write"),
    }
}

pub(super) fn ascend_to_known<M: PathBuffer>(
    heap: &Heap,
    index: &PathIndex,
    of: usize,
    path: usize,
    host: &mut M,
) -> Result<(usize, Vec<PathStep>), Stop> {
    let mut above = Vec::new();
    let mut current = path;
    let mut found = Ok(index.get(current, of));
    while let Ok(None) = found {
        match heap.cells[current] {
            Cell::PathPush(before, s) => {
                #[cfg(test)]
                crate::eval::cells::count_path_step();
                found = match host.ascend(&mut above, (current, before, s)) {
                    Ok(()) => {
                        current = before;
                        Ok(index.get(current, of))
                    }
                    Err(reason) => Err(reason),
                };
            }
            _ => panic!("BUG: a path id is the empty path or a push, and the empty path is held"),
        }
    }
    match found? {
        Some(k) => Ok((k, above)),
        None => panic!("BUG: a path above is held once the search ends"),
    }
}

#[cfg(test)]
mod tests {
    use super::{Found, NamedPaths, Place, SegmentReads, Stop};
    use crate::eval::storage::Reservations;

    #[test]
    fn followed_entries_keep_first_read_order_across_index_growth() {
        use super::{Entry, KnownPath, KnownPaths, Memo, Outcome, PathClass};

        let mut memo = Memo::new();
        let places: Vec<_> = (0..24).map(|expr| Place { frame: 1, expr }).collect();
        for place in &places {
            memo.push(Entry {
                place: *place,
                outcome: Outcome::Val(place.expr),
            });
        }
        let mut known = KnownPaths::new();
        for (path, reads) in [places[8..].to_vec(), places[..16].to_vec()]
            .into_iter()
            .enumerate()
        {
            known.paths.push(KnownPath {
                path,
                site: Some(0),
                class: PathClass::Made,
                instance: Some(path),
                reads,
            });
        }
        let entries = Reservations::check_prefixes(|host| super::met_on(&memo, &known, host));
        let ids: Vec<_> = entries.iter().map(|e| e.place.expr).collect();
        assert_eq!(ids, (8..24).chain(0..8).collect::<Vec<_>>());
        for entry in entries {
            assert!(matches!(entry.outcome, Outcome::Val(i) if i == entry.place.expr));
        }
    }

    #[test]
    fn path_reads_reserve_once_and_keep_parent_and_segment_order() {
        let mut paths = NamedPaths::new(0);
        let application = Place { frame: 2, expr: 3 };
        let rows = Place { frame: 5, expr: 6 };
        let element = Place { frame: 7, expr: 8 };
        paths.found = vec![
            Found {
                instance: 1,
                reads: SegmentReads::Empty,
                above: 0,
            },
            Found {
                instance: 4,
                reads: SegmentReads::One(application),
                above: 0,
            },
            Found {
                instance: 4,
                reads: SegmentReads::Empty,
                above: 1,
            },
            Found {
                instance: 9,
                reads: SegmentReads::Two(rows, element),
                above: 2,
            },
        ];
        let mut host = Reservations {
            grants: 0,
            sizes: vec![],
        };
        assert!(paths.reads_to(0, &mut host).unwrap().is_empty());
        assert!(host.sizes.is_empty());
        assert!(matches!(paths.reads_to(3, &mut host), Err(Stop::Refused)));
        assert_eq!(host.sizes, [3]);
        let mut granted = Reservations {
            grants: 1,
            sizes: Vec::new(),
        };
        let reads = paths.reads_to(3, &mut granted).unwrap();
        assert_eq!(granted.sizes, [3]);
        let ordered: Vec<_> = reads.iter().map(|p| (p.frame, p.expr)).collect();
        assert_eq!(ordered, [(2, 3), (5, 6), (7, 8)]);
    }
}
