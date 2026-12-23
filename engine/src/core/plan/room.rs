//! The room that a program asks of the machine (Lean `Program.Fits`, `Annotations.Fits`).
//!
//! `plan`, the list check and the preparation of a run hold each item of a program and its evidence
//! in vectors, a bounded number of times. They count the items first: within a 64th of the indices
//! no index of theirs overflows, and otherwise they stop. On a machine of 64 bits every program of the
//! data format is within it.

use crate::eval::context::{index_members, member_ann_table};
use crate::eval::machine::listed_parts;
use crate::eval::storage::{reserve, Stop, Storage};
use crate::eval::table::KeyTable;
use crate::ir::annotations::{AnnNode, Annotations};
use crate::ir::program::{Definition, Node, Program, Table};
use crate::ir::syntax::{Elem, KeyPart, Meas, Part, RangeOf, Ty};
use crate::plan::occurrences::root_annotation;
use crate::plan::{size_ann, AnnRef};

/// Add a number of items to those counted, which are at most a 64th of the indices.
fn count(counted: usize, items: usize) -> Result<usize, Stop> {
    if items > usize::MAX / 64 - counted {
        Err(Stop::Index)
    } else {
        Ok(counted + items)
    }
}

fn larger(a: usize, b: usize) -> usize {
    if a < b {
        b
    } else {
        a
    }
}

fn largest_id(ids: &[usize]) -> usize {
    let mut largest = 0;
    let mut i = 0;
    while i < ids.len() {
        largest = larger(largest, ids[i]);
        i += 1;
    }
    largest
}

fn largest_measure(m: &Meas) -> usize {
    let mut largest = 0;
    if let Meas::Dimension(d) = m {
        let mut i = 0;
        while i < d.len() {
            largest = larger(largest, d[i].0);
            i += 1;
        }
    }
    largest
}

fn largest_part(p: &Part) -> usize {
    match p {
        Part::Measure(m) => largest_measure(m),
        _ => 0,
    }
}

fn largest_key_part(ps: &[KeyPart]) -> usize {
    let mut largest = 0;
    let mut i = 0;
    while i < ps.len() {
        let part = match &ps[i] {
            KeyPart::Plain(p) => largest_part(p),
            KeyPart::Range(p) => largest_part(p),
        };
        largest = larger(largest, part);
        i += 1;
    }
    largest
}

fn largest_elem(e: &Elem) -> usize {
    match e {
        Elem::Measure(m) => largest_measure(m),
        Elem::Range(RangeOf::Measure(m)) => largest_measure(m),
        Elem::Inst(ds) => largest_id(ds),
        Elem::Row(d) => *d,
        _ => 0,
    }
}

/// The largest measure or definition that a dimension or a set of a type names (`Ty.Below`).
fn largest_ty(t: &Ty) -> usize {
    match t {
        Ty::Elem(e) => largest_elem(e),
        Ty::List(e) => largest_elem(e),
        Ty::Keyed(ds, ps) => larger(largest_id(ds), largest_key_part(ps)),
    }
}

/// The parts of an expression that has a list of them, and 2 for another, which has no more.
fn parts_count(node: &Node) -> usize {
    let listed = listed_parts(node);
    match node {
        Node::Choose(_, _, _) => {
            if listed < usize::MAX / 2 {
                2 * listed + 1
            } else {
                usize::MAX
            }
        }
        Node::Lookup(_, _) => {
            if listed < usize::MAX {
                listed + 1
            } else {
                usize::MAX
            }
        }
        _ => larger(listed, 2),
    }
}

/// The least number that an expression is below (`Expr.Below`).
fn largest_node(node: &Node) -> usize {
    let named = match node {
        Node::Project(_, _, ds, t) => larger(largest_id(ds), largest_ty(t)),
        Node::Choose(_, _, t) => largest_ty(t),
        Node::Violate(_, _, t) => largest_ty(t),
        Node::List(_, t) => largest_elem(t),
        Node::Sum(_, _, t) => largest_elem(t),
        _ => 0,
    };
    larger(named, parts_count(node))
}

/// The rows of the tables of a definition.
pub(super) fn count_rows(counted: usize, tables: &[Table]) -> Result<usize, Stop> {
    let mut total = counted;
    let mut t = 0;
    while t < tables.len() {
        total = count(total, tables[t].rows.len())?;
        t += 1;
    }
    Ok(total)
}

/// The members, the tables and the rows of the definitions.
fn count_definitions(counted: usize, definitions: &[Definition]) -> Result<usize, Stop> {
    let mut total = counted;
    let mut d = 0;
    while d < definitions.len() {
        total = count(total, definitions[d].members.len())?;
        total = count(total, definitions[d].tables.len())?;
        total = count_rows(total, &definitions[d].tables)?;
        d += 1;
    }
    Ok(total)
}

/// The program reserves at least two parts, even when it has no member expressions.
/// Each row captures only the bindings on its own list member.
fn largest_member(definitions: &[Definition]) -> (usize, usize) {
    let mut largest = 2;
    let mut bindings = 0;
    let mut d = 0;
    while d < definitions.len() {
        let members = &definitions[d].members;
        let mut m = 0;
        while m < members.len() {
            largest = larger(largest, largest_ty(&members[m].ty));
            bindings = larger(bindings, members[m].row_arguments.len());
            m += 1;
        }
        d += 1;
    }
    (largest, bindings)
}

/// The largest number of the expressions (`largest_node`).
fn largest_expression(nodes: &[Node]) -> usize {
    let mut largest = 0;
    let mut i = 0;
    while i < nodes.len() {
        largest = larger(largest, largest_node(&nodes[i]));
        i += 1;
    }
    largest
}

/// The items of a program (`Program.size`) and the entries of its evidence. Two dimensions or two sets
/// merge in one vector, so what bounds them counts twice.
fn count_items(program: &Program, annotations: &Annotations) -> Result<usize, Stop> {
    let mut total = count(0, program.definitions.len())?;
    total = count(total, program.measures.len())?;
    total = count(total, program.measures.len())?;
    total = count_definitions(total, &program.definitions)?;
    total = count(total, program.exprs.nodes.len())?;
    let (member, bindings) = largest_member(&program.definitions);
    let largest = larger(member, largest_expression(&program.exprs.nodes));
    total = count(total, bindings)?;
    total = count(total, largest)?;
    total = count(total, largest)?;
    total = count(total, annotations.nodes.len())?;
    total = count(total, annotations.members.len())?;
    total = count(total, annotations.sizes.len())?;
    count(total, annotations.unit_ranks.len())
}

/// The sum of two sizes of trees, or the least size that no machine has the room for (`count`).
fn add_size(a: usize, b: usize) -> usize {
    let none = usize::MAX / 64 + 1;
    if a >= none || b >= none - a {
        none
    } else {
        a + b
    }
}

/// The nodes of a tree, whose parts have their sizes before it.
fn tree_size(sizes: &[usize], parts: &[usize]) -> usize {
    let mut size = 1;
    let mut p = 0;
    while p < parts.len() {
        if parts[p] >= sizes.len() {
            panic!("BUG: a part of an annotation is not an earlier node");
        }
        size = add_size(size, sizes[parts[p]]);
        p += 1;
    }
    size
}

/// The nodes of the tree of each node of the evidence (`Ann.size`).
fn tree_sizes(nodes: &[AnnNode], mut sizes: Vec<usize>) -> Vec<usize> {
    let mut i = 0;
    while i < nodes.len() {
        let size = tree_size(&sizes, &nodes[i].parts);
        sizes.push(size);
        i += 1;
    }
    sizes
}

/// The nodes of the tree of a spot: one when the evidence has none for it.
fn size_of_tree(sizes: &[usize], a: AnnRef) -> usize {
    match a {
        AnnRef::Default => 1,
        AnnRef::Node(i) => sizes[i],
    }
}

/// The nodes of the trees of the members of a definition.
fn count_member_trees(
    counted: usize,
    program: &Program,
    annotations: &Annotations,
    index: &KeyTable,
    sizes: &[usize],
    d: usize,
) -> Result<usize, Stop> {
    let mut total = counted;
    let mut m = 0;
    while m < program.definitions[d].members.len() {
        let label = program.definitions[d].members[m].label;
        let tree = root_annotation(annotations, index, d, label);
        total = count(total, size_of_tree(sizes, tree))?;
        m += 1;
    }
    Ok(total)
}

/// The nodes of the trees of the units of a table of a definition.
fn count_table_trees(
    counted: usize,
    program: &Program,
    annotations: &Annotations,
    sizes: &[usize],
    d: usize,
    t: usize,
) -> Result<usize, Stop> {
    let measure = program.definitions[d].tables[t].measure;
    let mut total = counted;
    let mut r = 0;
    while r < program.definitions[d].tables[t].rows.len() {
        let name = program.definitions[d].tables[t].rows[r].name;
        let tree = size_ann(annotations, d, measure, name);
        total = count(total, size_of_tree(sizes, tree))?;
        r += 1;
    }
    Ok(total)
}

/// The nodes of the trees of the units of the tables of a definition.
fn count_unit_trees(
    counted: usize,
    program: &Program,
    annotations: &Annotations,
    sizes: &[usize],
    d: usize,
) -> Result<usize, Stop> {
    let mut total = counted;
    let mut t = 0;
    while t < program.definitions[d].tables.len() {
        total = count_table_trees(total, program, annotations, sizes, d, t)?;
        t += 1;
    }
    Ok(total)
}

/// The nodes of the trees at the spots of a program (`Annotations.spotNodes`): a tree counts once for
/// each spot, so two members with one label count it twice.
fn count_trees(
    counted: usize,
    program: &Program,
    annotations: &Annotations,
    index: &KeyTable,
    sizes: &[usize],
) -> Result<usize, Stop> {
    let mut total = counted;
    let mut d = 0;
    while d < program.definitions.len() {
        total = count_member_trees(total, program, annotations, index, sizes, d)?;
        total = count_unit_trees(total, program, annotations, sizes, d)?;
        d += 1;
    }
    Ok(total)
}

/// Whether the machine has room to plan a program and to prepare its runs.
pub fn room(program: &Program, annotations: &Annotations) -> Result<(), Stop> {
    let items = count_items(program, annotations)?;
    let sizes = tree_sizes(&annotations.nodes, Vec::new());
    let index = member_ann_table(annotations);
    count_trees(items, program, annotations, &index, &sizes)?;
    Ok(())
}

/// Count the same trees using storage granted by the host. The initial count
/// bounds the number of members by a 64th of the machine's indices.
pub fn try_room<M: Storage>(
    program: &Program,
    annotations: &Annotations,
    host: &mut M,
) -> Result<(), Stop> {
    try_index(program, annotations, host)?;
    Ok(())
}

/// Keep the annotation index for the caller's remaining lookups.
pub(crate) fn try_index<M: Storage>(
    program: &Program,
    annotations: &Annotations,
    host: &mut M,
) -> Result<KeyTable, Stop> {
    let items = count_items(program, annotations)?;
    let mut sizes = Vec::new();
    reserve(host, &mut sizes, annotations.nodes.len())?;
    let sizes = tree_sizes(&annotations.nodes, sizes);
    let table = KeyTable::try_empty(annotations.members.len(), host)?;
    let index = index_members(annotations, table);
    count_trees(items, program, annotations, &index, &sizes)?;
    Ok(index)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::plan::typing::fixtures::{base, definition, given, member};

    #[test]
    fn room_charges_only_the_widest_set_of_row_arguments() {
        let mut program = base();
        let annotations = Annotations {
            nodes: Vec::new(),
            members: Vec::new(),
            sizes: Vec::new(),
            unit_ranks: Vec::new(),
        };
        assert_eq!(largest_member(&program.definitions), (2, 0));
        let rate = member(0, Ty::Elem(Elem::Number), 0, given(&mut program, 0));
        let tax = member(1, Ty::Elem(Elem::Number), 1, given(&mut program, 1));
        let sales = member(2, Ty::List(Elem::Row(0)), 2, given(&mut program, 2));
        let costs = member(3, Ty::List(Elem::Row(0)), 3, given(&mut program, 3));
        program
            .definitions
            .push(definition(vec![rate, tax, sales, costs]));
        let items = |p: &Program| count_items(p, &annotations).expect("a four-member program fits");
        let initial = items(&program);
        program.definitions[0].members[2].row_arguments = vec![(0, 0), (1, 1)];
        assert_eq!(items(&program), initial + 2);
        program.definitions[0].members[3].row_arguments = vec![(0, 0)];
        assert_eq!(items(&program), initial + 2);
        program.definitions[0].members[2].row_arguments.clear();
        assert_eq!(items(&program), initial + 1);
    }
}
