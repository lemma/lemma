//! Count each declaration at its first evidence entry. Reject duplicate
//! targets and entries that do not name a declaration.

use super::{add_child, annotation_size, Invalid};
use crate::eval::storage::{reserve, Stop, Storage};
use crate::eval::table::KeyTable;
use crate::ir::annotations::Annotations;
use crate::ir::program::{Definition, Program, Table};

struct Targets {
    index: KeyTable,
    seen: Vec<bool>,
}

impl Targets {
    fn new<M: Storage>(host: &mut M, count: usize) -> Result<Self, Stop> {
        let mut seen = Vec::new();
        reserve(host, &mut seen, count)?;
        let index = KeyTable::try_new(host)?;
        Ok(Self { index, seen })
    }

    fn register<M: Storage>(
        &mut self,
        host: &mut M,
        key: (usize, usize, usize),
    ) -> Result<bool, Stop> {
        let i = self.seen.len();
        if self.index.try_insert(key, i, host)? {
            self.seen.push(false);
            Ok(true)
        } else {
            Ok(false)
        }
    }

    fn mark(&mut self, key: (usize, usize, usize)) -> Option<usize> {
        let id = self.index.get(key);
        if let Some(i) = id {
            self.seen[i] = true;
        }
        id
    }

    fn complete(&self) -> bool {
        let mut i = 0;
        while i < self.seen.len() && self.seen[i] {
            i += 1;
        }
        i == self.seen.len()
    }
}

struct Uses {
    members: Targets,
    units: Targets,
    ranks: Targets,
    occurrences: u64,
    trees: u64,
    invalid: Option<usize>,
}

impl Uses {
    fn register_members<M: Storage>(
        &mut self,
        host: &mut M,
        a: &Annotations,
    ) -> Result<bool, Stop> {
        let mut i = 0;
        let mut unique = true;
        while unique && i < a.members.len() {
            let m = &a.members[i];
            unique = self.members.register(host, (m.definition, m.label, 0))?;
            i += 1;
        }
        Ok(unique)
    }

    fn register_units<M: Storage>(&mut self, host: &mut M, a: &Annotations) -> Result<bool, Stop> {
        let mut i = 0;
        let mut unique = true;
        while unique && i < a.sizes.len() {
            let u = &a.sizes[i];
            unique = self
                .units
                .register(host, (u.definition, u.measure, u.unit))?;
            i += 1;
        }
        Ok(unique)
    }

    fn register_ranks<M: Storage>(&mut self, host: &mut M, a: &Annotations) -> Result<bool, Stop> {
        let mut i = 0;
        let mut unique = true;
        while unique && i < a.unit_ranks.len() {
            let u = &a.unit_ranks[i];
            unique = self
                .ranks
                .register(host, (u.definition, u.measure, u.unit))?;
            i += 1;
        }
        Ok(unique)
    }

    fn record(
        &mut self,
        sizes: &[u64],
        expressions: &[u64],
        expr: usize,
        root: Option<usize>,
    ) -> bool {
        match add_child(expressions, self.occurrences, expr) {
            Some(total) => self.occurrences = total,
            None => {
                if self.invalid.is_none() {
                    self.invalid = Some(expr);
                }
            }
        }
        match root {
            None => {
                self.trees = self.trees.saturating_add(1);
                true
            }
            Some(id) => match add_child(sizes, self.trees, id) {
                Some(total) => {
                    self.trees = total;
                    true
                }
                None => false,
            },
        }
    }

    fn table(
        &mut self,
        a: &Annotations,
        sizes: &[u64],
        expressions: &[u64],
        d: usize,
        table: &Table,
    ) -> bool {
        let mut i = 0;
        let mut valid = true;
        while valid && i < table.rows.len() {
            let row = &table.rows[i];
            let key = (d, table.measure, row.name);
            self.ranks.mark(key);
            valid = match self.units.mark(key) {
                Some(j) => self.record(sizes, expressions, row.size, Some(a.sizes[j].root)),
                None => self.record(sizes, expressions, row.size, None),
            };
            i += 1;
        }
        valid
    }

    fn definition(
        &mut self,
        a: &Annotations,
        sizes: &[u64],
        expressions: &[u64],
        d: usize,
        def: &Definition,
    ) -> bool {
        let mut i = 0;
        let mut valid = true;
        while valid && i < def.members.len() {
            let m = &def.members[i];
            valid = match self.members.mark((d, m.label, 0)) {
                Some(j) => self.record(sizes, expressions, m.expr, Some(a.members[j].root)),
                None => self.record(sizes, expressions, m.expr, None),
            };
            i += 1;
        }
        i = 0;
        while valid && i < def.tables.len() {
            valid = self.table(a, sizes, expressions, d, &def.tables[i]);
            i += 1;
        }
        valid
    }
}

pub fn evidence<M: Storage>(
    host: &mut M,
    p: &Program,
    a: &Annotations,
    expressions: &[u64],
) -> Result<Option<Invalid>, Stop> {
    let mut sizes = Vec::new();
    reserve(host, &mut sizes, a.nodes.len())?;
    let mut i = 0;
    let mut valid = true;
    while valid && i < a.nodes.len() {
        match annotation_size(&sizes, &a.nodes[i]) {
            Some(size) => sizes.push(size),
            None => valid = false,
        }
        i += 1;
    }
    if !valid {
        return Ok(Some(Invalid::Annotation(sizes.len())));
    }
    let members = Targets::new(host, a.members.len())?;
    let units = Targets::new(host, a.sizes.len())?;
    let ranks = Targets::new(host, a.unit_ranks.len())?;
    let mut uses = Uses {
        members,
        units,
        ranks,
        occurrences: 0,
        trees: 0,
        invalid: None,
    };
    if !uses.register_members(host, a)?
        || !uses.register_units(host, a)?
        || !uses.register_ranks(host, a)?
    {
        return Ok(Some(Invalid::DuplicateTarget));
    }
    let mut d = 0;
    while valid && d < p.definitions.len() {
        valid = uses.definition(a, &sizes, expressions, d, &p.definitions[d]);
        d += 1;
    }
    if !valid || !uses.members.complete() || !uses.units.complete() || !uses.ranks.complete() {
        Ok(Some(Invalid::Target))
    } else if let Some(expr) = uses.invalid {
        Ok(Some(Invalid::Expression(expr)))
    } else if uses.occurrences > u32::MAX as u64 || uses.trees > u32::MAX as u64 {
        Ok(Some(Invalid::Unnumbered))
    } else {
        Ok(None)
    }
}
