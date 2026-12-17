use super::storage::Allocation;
use crate::runtime::representation::{exponent, named, number};
use crate::verified::eval::{
    cells::{path_of_prefix, path_push},
    heap::{Draft, Heap, Seg},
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
    TooLarge,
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

    pub(super) fn finish(self) -> Result<(Heap, Request, u64), RequestError> {
        self.finish_with_budget(super::INITIAL_CELLS)
    }

    fn finish_with_budget(self, cells: u64) -> Result<(Heap, Request, u64), RequestError> {
        if !named(self.entries.len()) || !named(self.values.len()) {
            return Err(RequestError::TooLarge);
        }
        // Keep short-lived path IDs and expansion costs on the stack for small
        // requests. Larger requests use the same checks with exact-size slices.
        if self.paths.len() <= 32 && self.values.len() <= 32 {
            return self.finish_with(&mut [ResolvedPath::default(); 32], &mut [0; 32], cells);
        }
        let mut paths = Vec::new();
        storage::reserve(&mut Allocation::Exact, &mut paths, self.paths.len())?;
        paths.resize(self.paths.len(), ResolvedPath::default());
        let mut costs = Vec::new();
        storage::reserve(&mut Allocation::Exact, &mut costs, self.values.len())?;
        costs.resize(self.values.len(), 0);
        self.finish_with(&mut paths, &mut costs, cells)
    }

    fn finish_with(
        self,
        paths: &mut [ResolvedPath],
        costs: &mut [u64],
        cells: u64,
    ) -> Result<(Heap, Request, u64), RequestError> {
        let paths = &mut paths[..self.paths.len()];
        let mut heap = Heap::new();
        let path_limit = cells.min(u32::MAX as u64) as usize;
        if heap.cells.len() > path_limit {
            return Err(RequestError::TooLarge);
        }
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
                .ok_or(RequestError::TooLarge)?;
            if !named(length)
                || key.iter().any(|s| match s {
                    Seg::Application(n) | Seg::Label(n) | Seg::Position(n) => !named(*n),
                })
            {
                return Err(RequestError::InvalidPath(i));
            }
            // A prefix can hit an existing cell even with no free slots.
            let (mut path, remaining) = if base.id == 0 {
                let prefix = key.len().min(path_limit - heap.cells.len());
                (path_of_prefix(&mut heap, key, prefix), &key[prefix..])
            } else {
                (base.id, key.as_slice())
            };
            for &segment in remaining {
                path = if heap.cells.len() == path_limit {
                    heap.find(Draft::PathPush(path, segment))
                        .ok_or(RequestError::TooLarge)?
                } else {
                    path_push(&mut heap, path, segment)
                };
            }
            paths[i] = ResolvedPath { id: path, length };
        }
        let mut request = Request::new();
        request.values = self.values;
        storage::reserve(
            &mut Allocation::Exact,
            &mut request.entries,
            self.entries.len(),
        )?;
        let costs = &mut costs[..request.values.len()];
        for (i, value) in request.values.iter_mut().enumerate() {
            let cost =
                value_cost(value, &costs[..i], paths).ok_or(RequestError::InvalidValue(i))?;
            if cost > cells.min(1 << 29) {
                return Err(RequestError::TooLarge);
            }
            costs[i] = cost;
        }
        let mut total = 0u64;
        for (path, value) in self.entries {
            let key = paths.get(path).ok_or(RequestError::InvalidPath(path))?.id;
            if request.first_entry(key).is_some() {
                return Err(RequestError::DuplicateKey(path));
            }
            total += costs.get(value).ok_or(RequestError::InvalidValue(value))?;
            if total > cells {
                return Err(RequestError::TooLarge);
            }
            request.try_supply(&mut Allocation::Growing, key, value)?;
        }
        Ok((heap, request, total))
    }
}

/// ReqVal.cost counts occurrences, including repeated references to the same item.
fn value_cost(value: &mut ReqVal, costs: &[u64], paths: &[ResolvedPath]) -> Option<u64> {
    match value {
        ReqVal::Bool(_) => Some(4),
        ReqVal::Num(q) => number(q).then_some(4),
        ReqVal::Text(s) => named(s.len()).then_some(4),
        ReqVal::Ratio(q, _) => number(q).then_some(24),
        ReqVal::Rows(n) => named(*n).then(|| 16 + 8 * (*n as u64)),
        ReqVal::Amount(q, fs) => {
            if !number(q) || !named(fs.len()) {
                return None;
            }
            let mut cost = 16u64;
            for f in fs {
                if !named(f.measure) || !named(f.unit) || !exponent(f.exponent) {
                    return None;
                }
                let path = paths.get(f.path)?;
                cost = cost.saturating_add(8 * (path.length as u64 + 3));
                f.path = path.id;
            }
            Some(cost)
        }
        ReqVal::Range(a, b) => Some(16 + costs.get(*a)? + costs.get(*b)?),
        ReqVal::List(items) => {
            if !named(items.len()) {
                return None;
            }
            items
                .iter()
                .try_fold(16u64, |sum, &i| Some(sum + 2 + costs.get(i)?))
        }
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
        let (heap, request, cost) = input.finish().unwrap();
        assert_eq!(heap.cells.len(), 20_002);
        assert_eq!(request.entries.len(), 10_001);
        assert_eq!(cost, 240_000 + 16 + 8 * (20_000 + 3));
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
    fn full_path_table_allows_shared_prefixes_and_rejects_new_cells() {
        let path = vec![Seg::Label(1), Seg::Position(2)];
        let input = Input {
            paths: vec![path.clone(), path.clone()],
            ..Input::default()
        };
        let (heap, _, _) = input.finish_with_budget(3).expect("two segments plus root");
        assert_eq!(heap.cells.len(), 3);
        let input = Input {
            paths: vec![path, vec![Seg::Label(1), Seg::Position(3)]],
            ..Input::default()
        };
        assert!(matches!(
            input.finish_with_budget(3),
            Err(RequestError::TooLarge)
        ));
    }

    #[test]
    fn expanded_values_and_distinct_keys_share_the_request_budget() {
        let request = || Input {
            paths: vec![vec![Seg::Label(1)], vec![Seg::Label(2)]],
            values: vec![ReqVal::Bool(true), ReqVal::List(vec![0, 0])],
            entries: vec![(0, 1), (1, 1)],
            ..Input::default()
        };
        // Each list costs 16 + 2 * (2 + 4), even with shared value IDs.
        assert!(request().finish_with_budget(56).is_ok());
        assert!(matches!(
            request().finish_with_budget(55),
            Err(RequestError::TooLarge)
        ));
        let mut one = request();
        one.entries.pop();
        assert!(matches!(
            one.finish_with_budget(27),
            Err(RequestError::TooLarge)
        ));
    }
}
