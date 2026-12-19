//! Structural preconditions of Specification/Ir/Representable.lean.
//! Core decides scope, typing, and ranks after these checks.

use super::{Artifact, LoadError};
use crate::verified::ir::{
    annotations::Annotations,
    program::{Exprs, MeasureDecl, Node, Program},
    syntax::{Elem, KeyPart, Meas, Part, RangeOf, Ty},
};
use crate::verified::math::rationals::Rational;
use crate::verified::plan::{measures::dim, occurrences::node_parts};
use std::collections::{BTreeMap, BTreeSet};

type Checked = Result<(), LoadError>;
/// The most expressions of a program, and the most parts of one: below the numbers of the data
/// format, and a sixteenth of the indices of the machine (`Program.Counted`).
const EXPRESSION_LIMIT: usize = {
    let named = u32::MAX as usize;
    let room = usize::MAX / 16 + 1;
    if room < named {
        room
    } else {
        named
    }
};

pub(super) fn named(n: usize) -> bool {
    u32::try_from(n).is_ok()
}

pub(super) fn exponent(n: i64) -> bool {
    n.unsigned_abs() < (1 << 31)
}

pub(super) fn number(value: &Rational) -> bool {
    match value {
        Rational::Small(_) => true,
        Rational::Large(parts) => {
            let fits = |limbs: &[u32]| {
                limbs.len() <= u32::MAX as usize
                    || (limbs.len() as u64 == 1u64 << 32 && limbs[limbs.len() - 1] < (1 << 31))
            };
            fits(&parts.numerator().limbs) && fits(&parts.denominator().limbs)
        }
    }
}

fn ids(set: &[usize]) -> bool {
    named(set.len()) && set.iter().copied().all(named) && set.windows(2).all(|p| p[0] < p[1])
}

fn measure(m: &Meas) -> bool {
    match m {
        Meas::Ratio => true,
        Meas::Dimension(d) => {
            named(d.len())
                && d.iter().all(|&(i, n)| named(i) && n != 0)
                && d.windows(2).all(|p| p[0].0 < p[1].0)
        }
    }
}

fn element(e: &Elem) -> bool {
    match e {
        Elem::Measure(m) | Elem::Range(RangeOf::Measure(m)) => measure(m),
        Elem::Inst(s) => ids(s),
        Elem::Row(d) => named(*d),
        Elem::Boolean | Elem::Number | Elem::Text | Elem::Range(RangeOf::Number) => true,
    }
}

fn ty(t: &Ty) -> bool {
    match t {
        Ty::List(e) | Ty::Elem(e) => element(e),
        Ty::Keyed(s, parts) => {
            ids(s)
                && named(parts.len())
                && parts.iter().all(|p| match p {
                    KeyPart::Plain(Part::Measure(m)) | KeyPart::Range(Part::Measure(m)) => {
                        measure(m)
                    }
                    _ => true,
                })
        }
    }
}

fn valid_node(node: &Node, max_parts: usize) -> bool {
    match node {
        Node::Number(q) => number(q),
        Node::Text(s) => named(s.len()),
        Node::Given(l, _) | Node::Name(l) | Node::Binder(l) => named(*l),
        Node::Project(_, l, ds, t) => named(*l) && ids(ds) && ty(t),
        Node::Apply(d, n, args) => {
            args.len() <= max_parts && named(*d) && named(*n) && args.iter().all(|a| named(a.label))
        }
        Node::Unit(fs) => {
            fs.len() <= max_parts
                && fs
                    .iter()
                    .all(|f| named(f.measure) && named(f.unit) && exponent(f.exponent))
        }
        // node_parts adds a default before pairs and a table before keys.
        // Check before allocating either expanded vector.
        Node::Choose(_, branches, t) => branches.len() < max_parts.div_ceil(2) && ty(t),
        Node::Lookup(_, keys) => keys.len() < max_parts,
        Node::Violate(g, args, t) => args.len() <= max_parts && named(*g) && ty(t),
        Node::List(items, e) => items.len() <= max_parts && element(e),
        Node::Prim(_, args) | Node::And(args) | Node::Or(args) => args.len() <= max_parts,
        Node::Sum(_, _, e) => element(e),
        // Prepared generates these after admission.
        Node::SizeOf(_, _) => false,
        _ => true,
    }
}

/// The data format numbers the expanded expressions and their evidence with 32 bits.
const UNNUMBERED: &str = "expanded program or evidence exceeds the data format";

/// The size of the tree of each node of a shared table, without walking an exponentially
/// shared tree.
fn tree_size(counts: &[usize], parts: &[usize]) -> Option<usize> {
    parts
        .iter()
        .try_fold(1usize, |sum, &i| sum.checked_add(*counts.get(i)?))
}

fn expressions(exprs: &mut Exprs) -> Result<Vec<usize>, LoadError> {
    let mut rebuilt = Exprs::new();
    let mut sizes = Vec::with_capacity(exprs.nodes.len());
    for (i, node) in exprs.nodes.drain(..).enumerate() {
        if !valid_node(&node, EXPRESSION_LIMIT) {
            return Err(LoadError::Expression(i));
        }
        sizes.push(tree_size(&sizes, &node_parts(&node)).ok_or(LoadError::Expression(i))?);
        if rebuilt.intern(node) != i {
            return Err(LoadError::Expression(i));
        }
    }
    *exprs = rebuilt;
    Ok(sizes)
}

fn declarations(p: &Program) -> Checked {
    let mut tables = 0usize;
    let mut rows = 0usize;
    let mut units = BTreeSet::new();
    for d in &p.definitions {
        if !named(d.members.len())
            || !named(d.key.len())
            || !d.key.iter().copied().all(named)
            || !d
                .members
                .iter()
                .all(|m| named(m.label) && named(m.about) && ty(&m.ty))
        {
            return Err(LoadError::Representation(
                "invalid member or key representation",
            ));
        }
        tables = tables
            .checked_add(d.tables.len())
            .ok_or(LoadError::Representation("too many tables"))?;
        for table in &d.tables {
            rows = rows
                .checked_add(table.rows.len())
                .ok_or(LoadError::Representation("too many unit rows"))?;
            if !named(table.measure) || !named(table.rows.len()) {
                return Err(LoadError::Representation("invalid unit table"));
            }
            for row in &table.rows {
                if !named(row.name) {
                    return Err(LoadError::Representation("invalid unit name"));
                }
                units.insert((table.measure, row.name));
            }
        }
    }
    if !named(rows)
        || !named(tables)
        || units.len() > EXPRESSION_LIMIT - p.exprs.nodes.len()
        || tables == usize::MAX
        || rows >= usize::MAX - p.exprs.nodes.len()
    {
        return Err(LoadError::Representation("too many tables or expressions"));
    }
    for m in &p.measures {
        if let MeasureDecl::Derived(fs) = m {
            if !named(fs.len()) || !fs.iter().all(|&(i, n)| named(i) && exponent(n)) {
                return Err(LoadError::Representation("invalid measure factors"));
            }
        }
    }
    if (0..p.measures.len()).any(|i| dim(p, i).is_none()) {
        return Err(LoadError::Representation(
            "dimension exceeds signed 64-bit range",
        ));
    }
    Ok(())
}

fn evidence(p: &Program, a: &Annotations, expressions: &[usize]) -> Checked {
    let mut sizes = Vec::with_capacity(a.nodes.len());
    for (i, node) in a.nodes.iter().enumerate() {
        if !named(node.parts.len()) {
            return Err(LoadError::Annotation(i));
        }
        sizes.push(tree_size(&sizes, &node.parts).ok_or(LoadError::Annotation(i))?);
    }
    // Index the sparse evidence once. An annotation names a declaration
    // exactly once, but a malformed program can declare the same label
    // twice. Count both occurrences and let Core diagnose the duplicate.
    let mut members = BTreeMap::new();
    let mut units = BTreeMap::new();
    let mut ranks = BTreeSet::new();
    if !a.members.iter().all(|m| {
        members
            .insert((m.definition, m.label), (m.root, false))
            .is_none()
    }) || !a.sizes.iter().all(|s| {
        units
            .insert((s.definition, s.measure, s.unit), (s.root, false))
            .is_none()
    }) || !a
        .unit_ranks
        .iter()
        .all(|r| ranks.insert((r.definition, r.measure, r.unit)))
    {
        return Err(LoadError::Representation("duplicate annotation target"));
    }
    let mut roots = Vec::new();
    let mut record = |expr, annotation: Option<&mut (usize, bool)>| {
        let root = annotation.map(|(id, found)| {
            *found = true;
            *id
        });
        roots.push((expr, root));
    };
    for (d, def) in p.definitions.iter().enumerate() {
        for member in &def.members {
            record(member.expr, members.get_mut(&(d, member.label)));
        }
        for table in &def.tables {
            for row in &table.rows {
                let key = (d, table.measure, row.name);
                ranks.remove(&key);
                record(row.size, units.get_mut(&key));
            }
        }
    }
    if !ranks.is_empty()
        || members
            .values()
            .chain(units.values())
            .any(|&(root, found)| !found || root >= sizes.len())
    {
        return Err(LoadError::Representation("invalid annotation target"));
    }
    let mut occurrences = 0usize;
    let mut nodes = 0usize;
    for (expr, root) in roots {
        let size = expressions.get(expr).ok_or(LoadError::Expression(expr))?;
        occurrences = occurrences
            .checked_add(*size)
            .ok_or(LoadError::Representation(UNNUMBERED))?;
        // Core assigns the one-node default tree to an unannotated root.
        nodes = nodes
            .checked_add(root.map_or(1, |i| sizes[i]))
            .ok_or(LoadError::Representation(UNNUMBERED))?;
    }
    if !named(occurrences) || !named(nodes) {
        return Err(LoadError::Representation(UNNUMBERED));
    }
    Ok(())
}

pub(super) fn validate(artifact: &mut Artifact) -> Result<Vec<usize>, LoadError> {
    let p = &mut artifact.program;
    if ![p.root, p.definitions.len(), p.measures.len()]
        .into_iter()
        .all(named)
        || p.exprs.nodes.len() > EXPRESSION_LIMIT
    {
        return Err(LoadError::Representation("program exceeds the data format"));
    }
    declarations(p)?;
    let sizes = expressions(&mut p.exprs)?;
    evidence(p, &artifact.annotations, &sizes)?;
    Ok(sizes)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn expanded_evidence_fits_the_data_format() {
        use crate::verified::ir::{
            annotations::{AnnNode, MemberAnn},
            program::{Definition, Member},
        };

        let mut exprs = Exprs::new();
        let expr = exprs.intern(Node::Boolean(true));
        let member = |label| Member {
            label,
            about: label,
            ty: Ty::Elem(Elem::Boolean),
            expr,
        };
        let mut program = Program {
            definitions: vec![Definition {
                members: vec![member(1), member(2)],
                key: vec![],
                tables: vec![],
            }],
            measures: vec![],
            exprs,
            root: 0,
        };
        // At node n, the shared tree expands to 2^(n+1) - 1 nodes.
        let mut annotations = Annotations {
            nodes: (0..32)
                .map(|i| AnnNode {
                    rank: 0,
                    layer: 0,
                    parts: if i == 0 { vec![] } else { vec![i - 1, i - 1] },
                })
                .collect(),
            members: vec![MemberAnn {
                definition: 0,
                label: 1,
                root: 19,
            }],
            sizes: vec![],
            unit_ranks: vec![],
        };
        let sizes = expressions(&mut program.exprs).unwrap();
        // The second member contributes one default node.
        assert!(evidence(&program, &annotations, &sizes).is_ok());
        annotations.members[0].root = 31;
        assert!(matches!(
            evidence(&program, &annotations, &sizes),
            Err(LoadError::Representation(UNNUMBERED))
        ));
        program.definitions[0].members.truncate(1);
        assert!(evidence(&program, &annotations, &sizes).is_ok());
    }

    #[test]
    fn composite_parts_include_the_default_and_the_lookup_table() {
        use crate::verified::ir::program::Branch;
        let choose = Node::Choose(
            0,
            vec![
                Branch {
                    condition: 1,
                    value: 2,
                },
                Branch {
                    condition: 3,
                    value: 4,
                },
            ],
            Ty::Elem(Elem::Boolean),
        );
        let lookup = Node::Lookup(0, vec![1, 2, 3, 4]);
        for node in [choose, lookup] {
            let count = node_parts(&node).len();
            assert_eq!(count, 5);
            assert!(valid_node(&node, count));
            assert!(!valid_node(&node, count - 1));
        }
    }

    #[test]
    fn expanded_sizes_count_every_use_of_a_shared_expression() {
        let mut exprs = Exprs::new();
        let truth = exprs.intern(Node::Boolean(true));
        let list = exprs.intern(Node::List(vec![truth], Elem::Boolean));
        let mut chain = list;
        for _ in 0..5000 {
            chain = exprs.intern(Node::Map(chain, truth));
        }
        let mut body = truth;
        for _ in 0..4096 {
            body = exprs.intern(Node::Any(list, body));
        }
        let sizes = expressions(&mut exprs).expect("numbered expressions");
        assert_eq!(sizes[chain], 10002);
        assert_eq!(sizes[body], 12289);
    }
}
