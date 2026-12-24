//! Representation checks before walking definitions or computing dimensions.

use super::{exponent, named, ty, Invalid, EXPRESSION_LIMIT};
use crate::eval::storage::{Stop, Storage};
use crate::eval::table::KeyTable;
use crate::ir::program::{Definition, MeasureDecl, Member, Program, Table};
use crate::plan::measures::try_dim;

fn member(m: &Member) -> bool {
    let mut valid = named(m.label) && named(m.about) && ty(&m.ty) && named(m.row_arguments.len());
    let mut i = 0;
    while valid && i < m.row_arguments.len() {
        let pair = m.row_arguments[i];
        valid = named(pair.0) && named(pair.1);
        i += 1;
    }
    valid
}

fn members(d: &Definition) -> bool {
    let mut valid = named(d.members.len()) && named(d.key.len());
    let mut i = 0;
    while valid && i < d.key.len() {
        valid = named(d.key[i]);
        i += 1;
    }
    i = 0;
    while valid && i < d.members.len() {
        valid = member(&d.members[i]);
        i += 1;
    }
    valid
}

fn row_names(t: &Table) -> bool {
    let mut i = 0;
    while i < t.rows.len() && named(t.rows[i].name) {
        i += 1;
    }
    i == t.rows.len()
}

struct Counts {
    tables: usize,
    rows: usize,
}

impl Counts {
    fn table(&mut self, t: &Table) -> Option<Invalid> {
        if t.rows.len() > usize::MAX - self.rows {
            return Some(Invalid::Rows);
        }
        self.rows += t.rows.len();
        if !named(t.measure) || !named(t.rows.len()) {
            Some(Invalid::Table)
        } else if !row_names(t) {
            Some(Invalid::Unit)
        } else {
            None
        }
    }

    fn definition(&mut self, d: &Definition) -> Option<Invalid> {
        if !members(d) {
            return Some(Invalid::Member);
        }
        if d.tables.len() > usize::MAX - self.tables {
            return Some(Invalid::Tables);
        }
        self.tables += d.tables.len();
        let mut i = 0;
        let mut error = None;
        while error.is_none() && i < d.tables.len() {
            error = self.table(&d.tables[i]);
            i += 1;
        }
        error
    }
}

fn table_units<M: Storage>(host: &mut M, units: &mut KeyTable, t: &Table) -> Result<(), Stop> {
    let mut i = 0;
    while i < t.rows.len() {
        units.try_insert((t.measure, t.rows[i].name, 0), 0, host)?;
        i += 1;
    }
    Ok(())
}

fn definition_units<M: Storage>(
    host: &mut M,
    units: &mut KeyTable,
    d: &Definition,
) -> Result<(), Stop> {
    let mut i = 0;
    while i < d.tables.len() {
        table_units(host, units, &d.tables[i])?;
        i += 1;
    }
    Ok(())
}

/// Preparation interns one synthetic size per distinct (measure, unit).
fn distinct_units<M: Storage>(host: &mut M, p: &Program) -> Result<usize, Stop> {
    let mut units = KeyTable::try_new(host)?;
    let mut i = 0;
    while i < p.definitions.len() {
        definition_units(host, &mut units, &p.definitions[i])?;
        i += 1;
    }
    Ok(units.entries.len())
}

fn factors(m: &MeasureDecl) -> bool {
    match m {
        MeasureDecl::Own => true,
        MeasureDecl::Derived(fs) => {
            let mut valid = named(fs.len());
            let mut i = 0;
            while valid && i < fs.len() {
                valid = named(fs[i].0) && exponent(fs[i].1);
                i += 1;
            }
            valid
        }
    }
}

fn measures(p: &Program) -> bool {
    let mut i = 0;
    while i < p.measures.len() && factors(&p.measures[i]) {
        i += 1;
    }
    i == p.measures.len()
}

fn dimensions<M: Storage>(host: &mut M, p: &Program) -> Result<bool, Stop> {
    let mut valid = true;
    let mut i = 0;
    while valid && i < p.measures.len() {
        valid = try_dim(host, p, i)?.is_some();
        i += 1;
    }
    Ok(valid)
}

fn count(p: &Program, counts: &mut Counts) -> Option<Invalid> {
    let mut i = 0;
    let mut error = None;
    while error.is_none() && i < p.definitions.len() {
        error = counts.definition(&p.definitions[i]);
        i += 1;
    }
    error
}

pub(super) fn declarations<M: Storage>(host: &mut M, p: &Program) -> Result<Option<Invalid>, Stop> {
    if !named(p.root)
        || !named(p.definitions.len())
        || !named(p.measures.len())
        || !named(p.exprs.nodes.len())
    {
        return Ok(Some(Invalid::Program));
    }
    let mut counts = Counts { tables: 0, rows: 0 };
    if let Some(error) = count(p, &mut counts) {
        return Ok(Some(error));
    }
    if !named(counts.rows) || !named(counts.tables) {
        return Ok(Some(Invalid::Count));
    }
    let remaining = EXPRESSION_LIMIT - p.exprs.nodes.len();
    if counts.rows > remaining && distinct_units(host, p)? > remaining {
        return Ok(Some(Invalid::Count));
    }
    if !measures(p) {
        Ok(Some(Invalid::Factors))
    } else if !dimensions(host, p)? {
        Ok(Some(Invalid::Dimension))
    } else {
        Ok(None)
    }
}
