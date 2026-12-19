use super::storage::Allocation;
use crate::runtime::representation::{exponent, named, number};
use crate::verified::eval::{
    cells::path_push,
    heap::{Heap, Seg},
    request::{ReqVal, Request},
    storage,
};

/// Indices identify positions in this input's tables. Amount factors refer to
/// paths, list items and range endpoints to earlier values. Each entry binds a
/// path to a value. The runtime translates paths to request-local heap IDs.
#[derive(Default)]
pub struct Input {
    /// Each path holds the segments following its prefix, or the full path.
    pub paths: Vec<Vec<Seg>>,
    /// A prefix refers to an earlier path. Omitted entries start at the root.
    pub prefixes: Vec<Option<usize>>,
    pub values: Vec<ReqVal>,
    pub entries: Vec<(usize, usize)>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum RequestError {
    Selection,
    IndexOverflow,
    LayoutOverflow,
    AllocationRefused,
    InvalidPath(usize),
    InvalidValue(usize),
    DuplicateKey(usize),
    Intake,
}

#[derive(Clone, Copy, Default)]
struct ResolvedPath {
    id: usize,
    length: usize,
}

impl Input {
    /// Append a suffix to a shared path and return the new path index.
    pub fn extend_path(&mut self, parent: usize, suffix: Vec<Seg>) -> usize {
        let index = self.paths.len();
        if self.prefixes.len() < index {
            self.prefixes.resize(index, None);
        }
        self.prefixes.insert(index, Some(parent));
        self.paths.push(suffix);
        index
    }

    /// Bind an input value to a path already in this request.
    pub fn supply_at(&mut self, path: usize, value: ReqVal) {
        self.entries.push((path, self.values.len()));
        self.values.push(value);
    }

    pub(super) fn expand_prefixes(&mut self) -> Result<(), RequestError> {
        if self.prefixes.len() > self.paths.len() {
            return Err(RequestError::InvalidPath(self.paths.len()));
        }
        for (i, parent) in self.prefixes.drain(..).enumerate() {
            if let Some(parent) = parent {
                if parent >= i {
                    return Err(RequestError::InvalidPath(i));
                }
                let (prior, next) = self.paths.split_at_mut(i);
                let count = prior[parent]
                    .len()
                    .checked_add(next[0].len())
                    .ok_or(RequestError::IndexOverflow)?;
                let mut path = Vec::new();
                storage::reserve(&mut Allocation::Exact, &mut path, count)?;
                path.extend_from_slice(&prior[parent]);
                path.append(&mut next[0]);
                next[0] = path;
            }
        }
        Ok(())
    }

    /// Bind a caller path such as `staff.2.salary` to a request-local value.
    /// Admission checks duplicates, row bounds and supply permissions at evaluation.
    pub fn set(
        &mut self,
        plan: &super::ExecutionPlan,
        name: &str,
        value: ReqVal,
    ) -> Result<(), RequestError> {
        let path = super::segments(name)
            .and_then(|parts| plan.key(&parts))
            .ok_or(RequestError::InvalidPath(self.paths.len()))?;
        self.try_supply(path, value)
    }

    /// Supply a date in UTC microseconds since 0001-01-01. The generated date
    /// member checks the calendar range when read, including for bound inputs.
    pub fn supply_instant(&mut self, key: Vec<crate::verified::eval::heap::Seg>, instant: u64) {
        let value = self.instant(instant);
        self.supply(key, value);
    }

    /// Build a date value for a list item or range endpoint in this input.
    pub fn instant(&mut self, instant: u64) -> ReqVal {
        self.microseconds(false, instant)
    }

    /// Build a time standing in signed microseconds from UTC midnight.
    pub fn time(&mut self, micros: i64) -> ReqVal {
        self.microseconds(micros < 0, micros.unsigned_abs())
    }

    fn microseconds(&mut self, negative: bool, instant: u64) -> ReqVal {
        use crate::verified::{
            eval::request::{ReqFactor, ReqVal},
            math::{naturals::from_u128, rationals::ratio},
        };
        let path = self.paths.len();
        self.paths.push(vec![]);
        let value = ratio(negative, from_u128(instant.into()), from_u128(1));
        ReqVal::Amount(
            value,
            vec![ReqFactor {
                path,
                measure: 0,
                unit: 1,
                exponent: 1,
            }],
        )
    }

    pub fn supply(&mut self, path: Vec<Seg>, value: ReqVal) {
        let index = self.paths.len();
        self.paths.push(path);
        self.supply_at(index, value);
    }

    pub(super) fn try_supply(&mut self, path: Vec<Seg>, value: ReqVal) -> Result<(), RequestError> {
        let host = &mut Allocation::Growing;
        let path_index = self.paths.len();
        let value_index = self.values.len();
        let entry_index = self.entries.len();
        storage::reserve_index(host, &mut self.paths, path_index)?;
        storage::reserve_index(host, &mut self.values, value_index)?;
        storage::reserve_index(host, &mut self.entries, entry_index)?;
        self.supply(path, value);
        Ok(())
    }

    pub(super) fn finish(self) -> Result<(Heap, Request), RequestError> {
        if !named(self.entries.len()) || !named(self.values.len()) {
            return Err(RequestError::IndexOverflow);
        }
        // Keep short-lived path IDs on the stack for small requests.
        if self.paths.len() <= 32 {
            return self.finish_with(&mut [ResolvedPath::default(); 32]);
        }
        let mut paths = Vec::new();
        storage::reserve(&mut Allocation::Exact, &mut paths, self.paths.len())?;
        paths.resize(self.paths.len(), ResolvedPath::default());
        self.finish_with(&mut paths)
    }

    fn finish_with(self, paths: &mut [ResolvedPath]) -> Result<(Heap, Request), RequestError> {
        let paths = &mut paths[..self.paths.len()];
        let mut heap = Heap::new();
        if self.prefixes.len() > self.paths.len() {
            return Err(RequestError::InvalidPath(self.paths.len()));
        }
        for (i, key) in self.paths.iter().enumerate() {
            let base = match self.prefixes.get(i).copied().flatten() {
                Some(parent) => *paths[..i].get(parent).ok_or(RequestError::InvalidPath(i))?,
                None => ResolvedPath::default(),
            };
            let length = base
                .length
                .checked_add(key.len())
                .ok_or(RequestError::IndexOverflow)?;
            if !named(length)
                || key.iter().any(|s| match s {
                    Seg::Application(n) | Seg::Label(n) | Seg::Position(n) => !named(*n),
                })
            {
                return Err(RequestError::InvalidPath(i));
            }
            let last = heap
                .cells
                .len()
                .checked_add(key.len())
                .ok_or(RequestError::IndexOverflow)?;
            storage::reserve(&mut Allocation::Growing, &mut heap.cells, last)?;
            let mut path = base.id;
            for &segment in key {
                path = path_push(&mut heap, path, segment);
            }
            paths[i] = ResolvedPath { id: path, length };
        }
        // Core's data format numbers the paths of a request with 32 bits.
        if !named(heap.cells.len()) {
            return Err(RequestError::IndexOverflow);
        }
        let mut request = Request::new();
        request.values = self.values;
        storage::reserve(
            &mut Allocation::Exact,
            &mut request.entries,
            self.entries.len(),
        )?;
        for i in 0..request.values.len() {
            let (earlier, value) = request.values.split_at_mut(i);
            if !resolve_value(&mut value[0], earlier.len(), paths) {
                return Err(RequestError::InvalidValue(i));
            }
        }
        for (path, value) in self.entries {
            let key = paths.get(path).ok_or(RequestError::InvalidPath(path))?.id;
            if request.first_entry(key).is_some() {
                return Err(RequestError::DuplicateKey(path));
            }
            if value >= request.values.len() {
                return Err(RequestError::InvalidValue(value));
            }
            request.try_supply(&mut Allocation::Growing, key, value)?;
        }
        Ok((heap, request))
    }
}

/// Whether a value has the request format and refers only to the earlier values and the paths.
/// The factors of an amount get the IDs of their paths.
fn resolve_value(value: &mut ReqVal, earlier: usize, paths: &[ResolvedPath]) -> bool {
    match value {
        ReqVal::Bool(_) => true,
        ReqVal::Num(q) | ReqVal::Ratio(q, _) => number(q),
        ReqVal::Text(s) => named(s.len()),
        ReqVal::Rows(n) => named(*n),
        ReqVal::Amount(q, fs) => {
            number(q)
                && named(fs.len())
                && fs.iter_mut().all(|f| {
                    let Some(path) = paths.get(f.path) else {
                        return false;
                    };
                    f.path = path.id;
                    named(f.measure) && named(f.unit) && exponent(f.exponent)
                })
        }
        ReqVal::Range(a, b) => *a < earlier && *b < earlier,
        ReqVal::List(items) => named(items.len()) && items.iter().all(|&i| i < earlier),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ten_thousand_component_rows_store_each_path_step_once() {
        let mut input = Input::default();
        input.paths.push(Vec::new());
        let mut path = 0;
        for _ in 0..10_000 {
            let list = input.extend_path(path, vec![Seg::Label(3)]);
            input.supply_at(list, ReqVal::Rows(1));
            path = input.extend_path(list, vec![Seg::Position(1)]);
        }
        let cost = input.extend_path(path, vec![Seg::Label(7)]);
        input.supply_at(
            cost,
            ReqVal::Amount(
                crate::verified::math::rationals::from_i64(1),
                vec![crate::verified::eval::request::ReqFactor {
                    path,
                    measure: 0,
                    unit: 1,
                    exponent: 1,
                }],
            ),
        );
        assert_eq!(input.paths.iter().map(Vec::len).sum::<usize>(), 20_001);
        let (heap, request) = input.finish().unwrap();
        assert_eq!(heap.cells.len(), 20_002);
        assert_eq!(request.entries.len(), 10_001);
        let ReqVal::Amount(_, factors) = &request.values[10_000] else {
            panic!("expected a unit price")
        };
        assert_eq!(factors[0].path, 20_000);
        assert_eq!(request.first_entry(20_001), Some(10_000));
    }

    #[test]
    fn shared_and_flat_keys_are_duplicates() {
        let mut input = Input::default();
        input.paths.push(vec![Seg::Label(3), Seg::Position(1)]);
        let cost = input.extend_path(0, vec![Seg::Label(7)]);
        input.supply_at(cost, ReqVal::Bool(true));
        input.supply(
            vec![Seg::Label(3), Seg::Position(1), Seg::Label(7)],
            ReqVal::Bool(false),
        );
        assert!(matches!(input.finish(), Err(RequestError::DuplicateKey(2))));
    }

    #[test]
    fn recursive_path_references_are_rejected() {
        let mut input = Input::default();
        input.extend_path(0, vec![Seg::Label(1)]);
        assert!(matches!(input.finish(), Err(RequestError::InvalidPath(0))));
    }

    #[test]
    fn full_paths_share_their_prefixes() {
        let path = vec![Seg::Label(1), Seg::Position(2)];
        let input = Input {
            paths: vec![path.clone(), path.clone()],
            ..Input::default()
        };
        let (heap, _) = input.finish().expect("two segments plus root");
        assert_eq!(heap.cells.len(), 3);
        let input = Input {
            paths: vec![path, vec![Seg::Label(1), Seg::Position(3)]],
            ..Input::default()
        };
        let (heap, _) = input.finish().expect("three segments plus root");
        assert_eq!(heap.cells.len(), 4);
    }
}
