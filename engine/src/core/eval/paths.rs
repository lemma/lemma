//! What is read of a path, once per path: each part is read from what is known of the path above it,
//! so the paths of nested rows share the work for the rows that enclose them.

use crate::eval::cells::{frame_instance, instance_argument, instance_path, make_instance};
use crate::eval::context::Ctx;
use crate::eval::copies::one_place;
use crate::eval::given::{
    application_at, may_yet_be_given, row_made, row_of, shape_of_member, step_given, KnownPath,
    KnownPaths, PathClass,
};
use crate::eval::heap::{Cell, Draft, Heap, Seg};
use crate::eval::machine::rule_room;
use crate::eval::outcome::{Entry, Memo, Place, Stepped};
use crate::eval::request::ReqVal;
use crate::eval::steps::step_with_reads;
use crate::eval::storage::{self, Stop};
use crate::eval::table::KeyTable;
use crate::ir::program::Node;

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
    fn ascend(&mut self, steps: &mut Vec<PathStep>, step: PathStep) -> Result<(), Stop>;
    fn remember(&mut self, paths: &mut Paths, path: usize, fact: PathFacts) -> Result<(), Stop>;
}

pub(crate) struct DirectPaths;

impl PathBuffer for DirectPaths {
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
    fn ascend(&mut self, steps: &mut Vec<PathStep>, step: PathStep) -> Result<(), Stop> {
        storage::append(self, steps, step)?;
        Ok(())
    }

    fn remember(&mut self, paths: &mut Paths, path: usize, fact: PathFacts) -> Result<(), Stop> {
        let index = paths.facts.len();
        storage::reserve_index(self, &mut paths.facts, index)?;
        if paths.index.table.is_none() {
            paths.index.table = Some(KeyTable::try_new(self)?);
        }
        match &mut paths.index.table {
            Some(table) => {
                table.try_insert((path, 0, 0), index, self)?;
                paths.facts.push(fact);
                Ok(())
            }
            None => panic!("BUG: a path index was just created"),
        }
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
        match self.read_path(ctx, heap, path, &mut DirectPaths) {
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
    fn know(&mut self, ctx: Ctx, heap: &Heap, known: &mut KnownPaths, path: usize) {
        if known.index.insert(path, 0, known.paths.len()) {
            let at = self.at(ctx, heap, path);
            known.paths.push(KnownPath {
                path,
                site: if at.zero { None } else { at.site },
                class: at.class,
                instance: None,
                reads: Vec::new(),
            });
        }
    }

    /// Add to `known` what is known of the paths that a request value names.
    pub fn know_value(&mut self, ctx: Ctx, heap: &Heap, known: &mut KnownPaths, rv: usize) {
        let amounts = ctx.request.amounts(rv);
        let mut i = 0;
        while i < amounts.len() {
            self.know_amount(ctx, heap, known, amounts[i]);
            i += 1;
        }
    }

    /// Add to `known` what is known of the paths that an amount names.
    fn know_amount(&mut self, ctx: Ctx, heap: &Heap, known: &mut KnownPaths, amount: usize) {
        if let ReqVal::Amount(_, fs) = &ctx.request.values[amount] {
            let mut i = 0;
            while i < fs.len() {
                self.know(ctx, heap, known, fs[i].path);
                i += 1;
            }
        }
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
            _ => false,
        }
    }
}

/// Add the places `from`, the last one first.
fn push_backwards(into: &mut Vec<Place>, from: &[Place]) {
    let mut i = from.len();
    while i > 0 {
        i -= 1;
        into.push(from[i]);
    }
}

/// The instance at a path, found once in a memo: that at the path above it, the places that the last
/// part reads, and the position in `NamedPaths::found` of the path above. For a path that ends in a
/// label, the instance that has that member.
struct Found {
    instance: usize,
    reads: Vec<Place>,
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
    fn find(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        path: usize,
    ) -> Result<usize, Place> {
        if self.found.is_empty() {
            let instance = make_instance(heap, ctx.program.root, 0, Vec::new());
            self.index.insert(0, 0, 0);
            self.found.push(Found {
                instance,
                reads: Vec::new(),
                above: 0,
            });
        }
        let (mut k, steps) = known_above(heap, &self.index, 0, path);
        let mut i = steps.len();
        while i > 0 {
            i -= 1;
            let next = self.follow(ctx, heap, memo, k, steps[i])?;
            k = self.found.len();
            self.index.insert(steps[i].0, 0, k);
            self.found.push(next);
        }
        Ok(k)
    }

    /// A step of a way (`known_above`): the path `path`, which is `before` (at the position `k` of
    /// `found`) and the part `s`.
    fn follow(
        &self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        k: usize,
        step: (usize, usize, Seg),
    ) -> Result<Found, Place> {
        let (path, before, s) = step;
        let above = self.found[k].instance;
        match s {
            Seg::Label(_) => Ok(Found {
                instance: above,
                reads: Vec::new(),
                above: k,
            }),
            Seg::Application(n) => {
                let (instance, p) = application_at(ctx, heap, memo, above, n)?;
                if instance_path(heap, instance) != path {
                    panic!("BUG: no rule applies: the path of an application is its key");
                }
                Ok(Found {
                    instance,
                    reads: one_place(p),
                    above: k,
                })
            }
            Seg::Position(j) => {
                let l = match heap.cells[before] {
                    Cell::PathPush(_, Seg::Label(l)) => l,
                    _ => panic!("BUG: no rule applies: a site path has no lone position"),
                };
                let (instance, reads) = row_of(ctx, heap, memo, above, l, j)?;
                if instance_path(heap, instance) != path {
                    panic!("BUG: no rule applies: the path of a row is its key");
                }
                Ok(Found {
                    instance,
                    reads,
                    above: k,
                })
            }
        }
    }

    /// The places read to find the path at the position `k` of `found`, in order.
    fn reads_to(&self, k: usize) -> Vec<Place> {
        let mut back = Vec::new();
        let mut at = k;
        while at != 0 {
            push_backwards(&mut back, &self.found[at].reads);
            at = self.found[at].above;
        }
        let mut reads = Vec::new();
        push_backwards(&mut reads, &back);
        reads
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
                return match self.known_value(ctx, heap, memo, place, (*l, rv)) {
                    Err(p) => Ok(Stepped::Need(p, 0)),
                    Ok(known) => {
                        storage::room(heap.cells.len())?;
                        reads_room(ctx, &known, rv)?;
                        Ok(step_given(
                            ctx,
                            heap,
                            memo,
                            place,
                            (*l, *fallback),
                            cursor,
                            &known,
                        ))
                    }
                };
            }
        }
        Ok(step_with_reads(ctx, heap, memo, place, cursor, keep))
    }

    /// What is known of the paths of a value that the request supplies: `supplied` is the member of
    /// the `given` and the value. Or the place that is needed to follow them. A value of the wrong shape names no
    /// path that is followed. The places read on the paths are with them.
    fn known_value(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        place: Place,
        supplied: (usize, usize),
    ) -> Result<KnownPaths, Place> {
        let (l, rv) = supplied;
        let mut known = KnownPaths::new();
        self.paths.know_value(ctx, heap, &mut known, rv);
        if shape_of_member(ctx, heap, place.frame, l, rv, &known) {
            self.find_known(ctx, heap, memo, &mut known)?;
        }
        Ok(known)
    }

    /// One round of `follow_alone`: `known` gets what is known of the paths; or the memo gets the
    /// entry of the place that is needed to follow them, and another round is needed.
    fn follow_round(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &mut Memo,
        known: &mut KnownPaths,
        place: Place,
        supplied: (usize, usize),
    ) -> Result<bool, Stop> {
        storage::room(heap.cells.len())?;
        storage::step_room(memo.entries.len())?;
        match self.known_value(ctx, heap, memo, place, supplied) {
            Ok(found) => {
                *known = found;
                Ok(false)
            }
            Err(p) => {
                rule_room(ctx, heap, memo, p)?;
                match self.step(ctx, heap, memo, p, 0, true)? {
                    Stepped::Done(_, outcome) => {
                        memo.push(Entry { place: p, outcome });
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
    fn find_known(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        known: &mut KnownPaths,
    ) -> Result<(), Place> {
        let mut i = 0;
        while i < known.paths.len() {
            if let Some(path) = known.followed(i) {
                let k = self.find(ctx, heap, memo, path)?;
                known.paths[i].instance = Some(self.found[k].instance);
                known.paths[i].reads = self.reads_to(k);
            }
            i += 1;
        }
        Ok(())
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
    ctx.request.tree_room(supplied.1)?;
    follow_rounds(ctx, heap, named, memo, place, supplied)
}

/// `follow_alone` of a value that one step can read.
fn follow_rounds(
    ctx: Ctx,
    heap: &mut Heap,
    named: &mut NamedPaths,
    memo: &mut Memo,
    place: Place,
    supplied: (usize, usize),
) -> Result<Followed, Stop> {
    let mut known = KnownPaths::new();
    let mut following = true;
    while following {
        following = named.follow_round(ctx, heap, memo, &mut known, place, supplied)?;
    }
    storage::room(heap.cells.len())?;
    reads_room(ctx, &known, supplied.1)?;
    let met = met_on(memo, &known);
    Ok(Followed { known, met })
}

/// The entries of the places read on the paths of `known`, each once, from the memo in which the
/// paths were followed.
fn met_on(memo: &Memo, known: &KnownPaths) -> Vec<Entry> {
    let mut met = Memo::new();
    let mut i = 0;
    while i < known.paths.len() {
        add_met(memo, &known.paths[i].reads, &mut met);
        i += 1;
    }
    met.entries
}

/// Add to `met` the entries of the places `reads` that it does not have (`met_on`).
fn add_met(memo: &Memo, reads: &[Place], met: &mut Memo) {
    let mut k = 0;
    while k < reads.len() {
        let place = reads[k];
        if met.index_of(place).is_none() {
            match memo.index_of(place) {
                Some(i) => met.push(memo.entries[i]),
                None => panic!("BUG: a place read on a path that was followed has an entry"),
            }
        }
        k += 1;
    }
}

/// Whether one step can hold the places read on the paths that a supplied value names: an amount
/// reads the places on a path once for each unit that names it, and one more for a list on it that
/// may yet be given.
fn reads_room(ctx: Ctx, known: &KnownPaths, rv: usize) -> Result<(), Stop> {
    let amounts = ctx.request.amounts(rv);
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
    match ascend_to_known(heap, index, of, path, &mut DirectPaths) {
        Ok(pair) => pair,
        Err(_) => panic!("BUG: direct path storage cannot refuse a write"),
    }
}

fn ascend_to_known<M: PathBuffer>(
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
