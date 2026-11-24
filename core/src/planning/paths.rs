//! Paths, and the terms that spell them (`CORE.md` 3.3).

use crate::ir::program::{Definition, Node, Owned, Path, Program, Root, Term};
use crate::ir::queries::{field_count, field_label};
use crate::ir::types::{is_instance_of, is_unowned};

/// The label of a root, when it is a field.
pub fn root_label(definition: &Definition, root: Root) -> Option<usize> {
    match root {
        Root::Field(l) => {
            if l < field_count(definition) {
                Some(field_label(definition, l))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn reads_root(node: &Node, root: Root) -> bool {
    match &node.term {
        Term::Own => matches!(root, Root::Own),
        Term::Read(l) => is_field_root(root, *l),
        Term::Binder(k) => is_variable_root(root, *k),
        _ => false,
    }
}

fn is_field_root(root: Root, l: usize) -> bool {
    match root {
        Root::Field(other) => other == l,
        _ => false,
    }
}

fn is_variable_root(root: Root, k: usize) -> bool {
    match root {
        Root::Variable(other) => other == k,
        _ => false,
    }
}

/// The operand of a projection of the label.
fn projected(node: &Node, label: usize) -> Option<usize> {
    match &node.term {
        Term::Project(a, other, _) => {
            if *other == label {
                Some(*a)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// How far a term is compared with a path: what is left of the term, and the number of labels.
struct Spelling {
    term: Option<usize>,
    count: usize,
}

fn spell_label(program: &Program, labels: &[usize], spelling: Spelling) -> Spelling {
    let label = labels[spelling.count - 1];
    match spelling.term {
        None => Spelling {
            term: None,
            count: spelling.count - 1,
        },
        Some(e) => Spelling {
            term: projected_at(program, e, label),
            count: spelling.count - 1,
        },
    }
}

fn projected_at(program: &Program, e: usize, label: usize) -> Option<usize> {
    if e < program.terms.len() {
        projected(&program.terms[e], label)
    } else {
        None
    }
}

fn spell_labels(program: &Program, e: usize, labels: &[usize], count: usize) -> Option<usize> {
    let mut spelling = Spelling {
        term: Some(e),
        count,
    };
    while spelling.count > 0 {
        spelling = spell_label(program, labels, spelling);
    }
    spelling.term
}

/// The term spells the path up to a number of its labels (3.3).
pub fn spells(program: &Program, e: usize, path: &Path, count: usize) -> bool {
    match spell_labels(program, e, &path.labels, count) {
        None => false,
        Some(root) => root < program.terms.len() && reads_root(&program.terms[root], path.root),
    }
}

/// The definitions that a type of instances is of are those of the path, which the term spells.
pub fn owner_spells(program: &Program, e: usize, path: &Path) -> bool {
    e < program.terms.len()
        && is_instance_of(&program.terms[e].ty, &path.definitions)
        && spells(program, e, path, path.labels.len())
}

/// The origin of an owner (6.3).
pub fn is_origin(program: &Program, owner: Option<usize>, owned: &Owned) -> bool {
    match owner {
        None => is_unowned(owned) || is_several(owned),
        Some(e) => is_origin_of(program, e, owned),
    }
}

pub fn is_several(owned: &Owned) -> bool {
    matches!(owned, Owned::Several)
}

pub fn is_origin_of(program: &Program, e: usize, owned: &Owned) -> bool {
    match owned {
        Owned::By(path) => owner_spells(program, e, path),
        _ => false,
    }
}
