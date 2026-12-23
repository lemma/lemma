//! Programs for the tests of `plan`.

use crate::ir::program::{
    Argument, Definition, Exprs, MeasureDecl, Member, Node, Program, Table, UnitRow,
};
use crate::ir::syntax::{Elem, Meas, Ty};
use crate::math::rationals;

/// A program with measures money (0) and time (1), a derived measure speed (2), and no
/// definition.
pub fn base() -> Program {
    Program {
        exprs: Exprs::new(),
        definitions: Vec::new(),
        measures: vec![
            MeasureDecl::Own,
            MeasureDecl::Own,
            MeasureDecl::Derived(vec![(0, 1), (1, -1)]),
        ],
        root: 0,
    }
}

pub fn money() -> Elem {
    Elem::Measure(Meas::Dimension(vec![(0, 1)]))
}

pub fn time() -> Elem {
    Elem::Measure(Meas::Dimension(vec![(1, 1)]))
}

pub fn number(p: &mut Program, n: i64) -> usize {
    p.exprs.intern(Node::Number(rationals::from_i64(n)))
}

pub fn member(label: usize, ty: Ty, about: usize, expr: usize) -> Member {
    Member {
        row_arguments: Vec::new(),
        label,
        ty,
        about,
        expr,
    }
}

pub fn given(p: &mut Program, label: usize) -> usize {
    p.exprs.intern(Node::Given(label, None))
}

pub fn definition(members: Vec<Member>) -> Definition {
    Definition {
        members,
        key: Vec::new(),
        tables: Vec::new(),
    }
}

pub fn table(measure: usize, rows: Vec<(usize, usize)>) -> Table {
    let mut out = Vec::new();
    for r in rows {
        out.push(UnitRow {
            name: r.0,
            size: r.1,
        });
    }
    Table { measure, rows: out }
}

pub fn argument(label: usize, expr: usize) -> Argument {
    Argument { label, expr }
}
