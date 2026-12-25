use super::storage::Allocation;
use crate::runtime::representation::{exponent, named, number};
use crate::verified::eval::{
    heap::{Heap, Seg},
    request::{try_paths, BindingError, ReqVal, Request},
    storage,
};
use crate::verified::plan::{premises::TableBuffer, types::copy_slice};

/// Indices identify positions in this input's tables. Amount factors refer to
/// paths, list items and range endpoints to earlier values. Each entry binds a
/// path to a value. The runtime translates paths to request-local heap IDs.
#[derive(Default)]
pub struct Input {
    /// Each path holds the segments following its prefix, or the full path.
    pub paths: Vec<Vec<Seg>>,
    /// A prefix refers to an earlier path. Omitted entries start at the root.
    pub prefixes: Vec<Option<usize>>,
    /// UTC offset in minutes by value index for offset-bearing date inputs.
    pub offsets: std::collections::BTreeMap<usize, i16>,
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
    /// A path below a row that its list does not have in the request.
    MissingRow(String),
}

impl Input {
    /// Match the order of the supplied list or the ordered range. An
    /// instant without an explicit timezone denotes UTC.
    pub(super) fn clock_offsets(
        &mut self,
        value: usize,
        host: &mut impl storage::Storage,
    ) -> Result<ReqVal, RequestError> {
        use crate::verified::math::{orders, rationals};
        let mut offsets = match &self.values[value] {
            ReqVal::List(items) => copy_slice(items, host)?,
            ReqVal::Range(a, b) if *a < value && *b < value => {
                let (ReqVal::Amount(x, _), ReqVal::Amount(y, _)) =
                    (&self.values[*a], &self.values[*b])
                else {
                    return Err(RequestError::InvalidValue(value));
                };
                if orders::is_greater(rationals::try_compare(host, x, y)?) {
                    copy_slice(&[*b, *a], host)?
                } else {
                    copy_slice(&[*a, *b], host)?
                }
            }
            _ => return self.clock_offset(value),
        };
        for index in &mut offsets {
            if *index >= value {
                return Err(RequestError::InvalidValue(value));
            }
            let seconds = self.clock_offset(*index)?;
            *index = storage::append(host, &mut self.values, seconds)?;
        }
        Ok(ReqVal::List(offsets))
    }

    fn clock_offset(&self, value: usize) -> Result<ReqVal, RequestError> {
        let minutes = self.offsets.get(&value).copied().unwrap_or(0);
        if minutes.unsigned_abs() >= 1440 {
            return Err(RequestError::InvalidValue(value));
        }
        Ok(ReqVal::Num(crate::verified::math::rationals::from_i64(
            i64::from(minutes) * 60,
        )))
    }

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

    /// Every prefix refers to an earlier path.
    pub(super) fn check_prefixes(&self) -> Result<(), RequestError> {
        if self.prefixes.len() > self.paths.len() {
            return Err(RequestError::InvalidPath(self.paths.len()));
        }
        match (0..self.paths.len()).find(|&i| self.prefix(i).is_some_and(|prefix| prefix >= i)) {
            Some(i) => Err(RequestError::InvalidPath(i)),
            None => Ok(()),
        }
    }

    pub(crate) fn prefix(&self, path: usize) -> Option<usize> {
        self.prefixes.get(path).copied().flatten()
    }

    /// Set the prefix of the last path.
    pub(super) fn try_prefix(
        &mut self,
        path: usize,
        prefix: Option<usize>,
        host: &mut impl storage::Storage,
    ) -> Result<(), RequestError> {
        if prefix.is_some() {
            while self.prefixes.len() < path {
                storage::append(host, &mut self.prefixes, None)?;
            }
            storage::append(host, &mut self.prefixes, prefix)?;
        }
        Ok(())
    }

    #[cfg(feature = "compiler")]
    pub(crate) fn path_from_root(&self, path: usize) -> Vec<Seg> {
        self.full_path(path, &mut crate::verified::plan::occurrences::Direct)
            .unwrap_or_else(|_| unreachable!("BUG: a direct path buffer cannot refuse a write"))
    }

    pub(super) fn full_path(
        &self,
        path: usize,
        host: &mut impl super::source::PathBuffers,
    ) -> Result<Vec<Seg>, storage::Stop> {
        let mut full = Vec::new();
        let mut at = Some(path);
        while let Some(path) = at {
            for &part in self.paths[path].iter().rev() {
                host.put(&mut full, part)?;
            }
            at = self.prefix(path);
        }
        full.reverse();
        Ok(full)
    }

    /// Bind a caller path such as `staff.2.salary` to a request-local value.
    /// Admission checks duplicates, row bounds and supply permissions at evaluation.
    pub fn set(
        &mut self,
        plan: &super::ExecutionPlan,
        name: &str,
        value: ReqVal,
    ) -> Result<(), RequestError> {
        self.set_at(plan, plan.sources().selection, name, value)
    }

    /// Bind an input exposed by the application active at the requested instant.
    pub fn set_at(
        &mut self,
        plan: &super::ExecutionPlan,
        instant: u64,
        name: &str,
        value: ReqVal,
    ) -> Result<(), RequestError> {
        self.set_on(plan, instant, name, value, &mut Allocation::Growing)
    }

    pub(super) fn set_on(
        &mut self,
        plan: &super::ExecutionPlan,
        instant: u64,
        name: &str,
        value: ReqVal,
        host: &mut impl storage::Storage,
    ) -> Result<(), RequestError> {
        if !plan.covers(instant) {
            return Err(RequestError::Selection);
        }
        let invalid = RequestError::InvalidPath(self.paths.len());
        let Some(parts) = super::source::checked_segments(name, host)? else {
            return Err(invalid);
        };
        let path = plan.key_on(instant, &parts, host)?.ok_or(invalid)?;
        self.try_supply(path, value, host)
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
        use crate::verified::math::{naturals::from_u128, rationals::ratio};
        let value = ratio(negative, from_u128(instant.into()), from_u128(1));
        self.date_amount(value, Vec::new())
    }

    fn date_amount(
        &mut self,
        value: crate::verified::math::rationals::Rational,
        mut factors: Vec<crate::verified::eval::request::ReqFactor>,
    ) -> ReqVal {
        let path = self.paths.len();
        self.paths.push(Vec::new());
        factors.push(crate::verified::eval::request::ReqFactor {
            path,
            measure: 0,
            unit: 1,
            exponent: 1,
        });
        ReqVal::Amount(value, factors)
    }

    /// The admitted selection window lies within the signed microsecond range.
    pub(super) fn supply_selection(
        &mut self,
        label: usize,
        instant: u64,
        host: &mut impl storage::Storage,
    ) -> Result<(), RequestError> {
        let micros =
            i64::try_from(instant).expect("BUG: selection instant lies outside the calendar");
        let value = crate::verified::math::rationals::from_i64(micros);
        let path = self.paths.len();
        storage::reserve_index(host, &mut self.paths, path)?;
        let amount = self.date_amount(value, host.fresh(1)?);
        self.try_supply(copy_slice(&[Seg::Label(label)], host)?, amount, host)
    }

    pub fn supply(&mut self, path: Vec<Seg>, value: ReqVal) {
        let index = self.paths.len();
        self.paths.push(path);
        self.supply_at(index, value);
    }

    pub(super) fn try_supply(
        &mut self,
        path: Vec<Seg>,
        value: ReqVal,
        host: &mut impl storage::Storage,
    ) -> Result<(), RequestError> {
        let path_index = self.paths.len();
        let value_index = self.values.len();
        let entry_index = self.entries.len();
        storage::reserve_index(host, &mut self.paths, path_index)?;
        storage::reserve_index(host, &mut self.values, value_index)?;
        storage::reserve_index(host, &mut self.entries, entry_index)?;
        self.supply(path, value);
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn finish(self) -> Result<(Heap, Request), RequestError> {
        self.finish_on(&mut Allocation::Growing)
    }

    pub(super) fn finish_on(
        self,
        host: &mut impl storage::Storage,
    ) -> Result<(Heap, Request), RequestError> {
        // Keep short-lived path IDs on the stack for small requests.
        if self.paths.len() <= 32 {
            return self.finish_with(host, &mut [0; 32]);
        }
        let mut paths = Vec::new();
        storage::reserve(host, &mut paths, self.paths.len())?;
        paths.resize(self.paths.len(), 0);
        self.finish_with(host, &mut paths)
    }

    /// `paths` gets the heap ID of each path of this input.
    fn finish_with(
        self,
        host: &mut impl storage::Storage,
        paths: &mut [usize],
    ) -> Result<(Heap, Request), RequestError> {
        let paths = &mut paths[..self.paths.len()];
        let mut heap = Heap::try_new(host)?;
        if let Some(index) = try_paths(&mut heap, &self.paths, &self.prefixes, paths, host)? {
            return Err(RequestError::InvalidPath(index));
        }
        let mut request = Request::new();
        request.values = self.values;
        storage::reserve(host, &mut request.entries, self.entries.len())?;
        for i in 0..request.values.len() {
            let (earlier, value) = request.values.split_at_mut(i);
            if !resolve_value(&mut value[0], earlier.len(), paths) {
                return Err(RequestError::InvalidValue(i));
            }
        }
        if let Some(error) = request.try_bindings(paths, &self.entries, host)? {
            return Err(match error {
                BindingError::Path(i) => RequestError::InvalidPath(i),
                BindingError::Duplicate(i) => RequestError::DuplicateKey(i),
                BindingError::Value(i) => RequestError::InvalidValue(i),
            });
        }
        Ok((heap, request))
    }
}

/// Whether a value has the request format and refers only to the earlier values and the paths.
/// The factors of an amount get the IDs of their paths.
fn resolve_value(value: &mut ReqVal, earlier: usize, paths: &[usize]) -> bool {
    match value {
        ReqVal::Bool(_) | ReqVal::Text(_) | ReqVal::Rows(_) => true,
        ReqVal::Num(q) | ReqVal::Ratio(q, _) => number(q),
        ReqVal::Amount(q, fs) => {
            number(q)
                && fs.iter_mut().all(|f| {
                    let Some(&path) = paths.get(f.path) else {
                        return false;
                    };
                    f.path = path;
                    named(f.measure) && named(f.unit) && exponent(f.exponent)
                })
        }
        ReqVal::Range(a, b) => *a < earlier && *b < earlier,
        ReqVal::List(items) => items.iter().all(|&i| i < earlier),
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
