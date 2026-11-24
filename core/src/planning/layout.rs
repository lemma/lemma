//! Where the places of a frame are (`CORE.md` 7.1).

use crate::ir::program::Program;

/// Where the places of a frame are among its slots: the number of terms of every scope, and the
/// position of every term in its scope.
pub struct Layout {
    pub sizes: Vec<usize>,
    pub positions: Vec<usize>,
}

fn zeros(count: usize) -> Vec<usize> {
    let mut all = Vec::new();
    let mut i = 0;
    while i < count {
        all.push(0);
        i += 1;
    }
    all
}

fn no_layout(program: &Program) -> Layout {
    Layout {
        sizes: zeros(program.scopes.len()),
        positions: Vec::new(),
    }
}

/// The next term has the next position in its scope.
fn place_term(program: &Program, mut layout: Layout, e: usize) -> Layout {
    let scope = program.terms[e].scope;
    let position = layout.sizes[scope];
    layout.positions.push(position);
    layout.sizes[scope] = position + 1;
    layout
}

pub fn lay_out(program: &Program) -> Layout {
    let mut layout = no_layout(program);
    let mut e = 0;
    while e < program.terms.len() {
        layout = place_term(program, layout, e);
        e += 1;
    }
    layout
}
