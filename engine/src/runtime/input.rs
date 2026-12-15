use crate::runtime::representation::{exponent, named, number};
use crate::verified::eval::{
    cells::path_of_prefix,
    heap::{Heap, Seg},
    request::{ReqVal, Request},
};

/// Indices identify positions in this input's tables. Amount factors refer to
/// paths, list items and range endpoints to earlier values. Each entry binds a
/// path to a value. The runtime translates paths to request-local heap IDs.
#[derive(Default)]
pub struct Input {
    pub paths: Vec<Vec<Seg>>,
    pub values: Vec<ReqVal>,
    pub entries: Vec<(usize, usize)>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum RequestError {
    Selection,
    TooLarge,
    InvalidPath(usize),
    InvalidValue(usize),
    DuplicateKey(usize),
    Intake,
}

impl Input {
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
        self.supply(path, value);
        Ok(())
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
        self.entries.push((self.paths.len(), self.values.len()));
        self.paths.push(path);
        self.values.push(value);
    }

    pub(super) fn finish(self) -> Result<(Heap, Request), RequestError> {
        if !named(self.entries.len()) || !named(self.values.len()) {
            return Err(RequestError::TooLarge);
        }
        // Keep short-lived path IDs and expansion costs on the stack for small
        // requests. Larger requests use the same checks with exact-size slices.
        if self.paths.len() <= 32 && self.values.len() <= 32 {
            return self.finish_with(&mut [0; 32], &mut [0; 32]);
        }
        let mut paths = vec![0; self.paths.len()];
        let mut costs = vec![0; self.values.len()];
        self.finish_with(&mut paths, &mut costs)
    }

    fn finish_with(
        self,
        paths: &mut [usize],
        costs: &mut [u64],
    ) -> Result<(Heap, Request), RequestError> {
        let paths = &mut paths[..self.paths.len()];
        let mut heap = Heap::new();
        for (i, key) in self.paths.iter().enumerate() {
            if !named(key.len())
                || key.iter().any(|s| match s {
                    Seg::Application(n) | Seg::Label(n) | Seg::Position(n) => !named(*n),
                })
            {
                return Err(RequestError::InvalidPath(i));
            }
            paths[i] = path_of_prefix(&mut heap, key, key.len());
            if !named(heap.cells.len()) {
                return Err(RequestError::TooLarge);
            }
        }
        let mut request = Request::new();
        request.values = self.values;
        request.entries.reserve_exact(self.entries.len());
        let costs = &mut costs[..request.values.len()];
        for (i, value) in request.values.iter_mut().enumerate() {
            let cost = value_cost(value, &costs[..i], &self.paths, paths)
                .ok_or(RequestError::InvalidValue(i))?;
            if cost > 1 << 29 {
                return Err(RequestError::TooLarge);
            }
            costs[i] = cost;
        }
        let mut total = 0u64;
        for (path, value) in self.entries {
            let &key = paths.get(path).ok_or(RequestError::InvalidPath(path))?;
            if request.first_entry(key).is_some() {
                return Err(RequestError::DuplicateKey(path));
            }
            total += costs.get(value).ok_or(RequestError::InvalidValue(value))?;
            if total > 1 << 40 {
                return Err(RequestError::TooLarge);
            }
            request.supply(key, value);
        }
        Ok((heap, request))
    }
}

/// ReqVal.cost counts occurrences, including repeated references to the same item.
fn value_cost(value: &mut ReqVal, costs: &[u64], paths: &[Vec<Seg>], ids: &[usize]) -> Option<u64> {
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
                cost = cost.saturating_add(8 * (paths.get(f.path)?.len() as u64 + 3));
                f.path = ids[f.path];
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
