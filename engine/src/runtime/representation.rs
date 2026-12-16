//! Structural preconditions of Specification/Ir/Representable.lean.
//! Core decides scope, typing, ranks, lengths and costs after these checks.

use super::{Artifact, LoadError};
use crate::verified::eval::query::graph::amount_dimension;
use crate::verified::ir::{
    annotations::Annotations,
    program::{Exprs, MeasureDecl, Node, Program},
    syntax::{Elem, KeyPart, Meas, Part, RangeOf, Ty},
};
use crate::verified::math::rationals::Rational;
use crate::verified::plan::{
    bound::LARGEST,
    measures::dim,
    occurrences::{body_op, node_parts},
};
use std::collections::{BTreeMap, BTreeSet};

type Checked = Result<(), LoadError>;
const EXPRESSION_LIMIT: usize = 1 << 28;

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

// Count expanded occurrences and retained diagnostic paths without walking
// an exponentially shared tree. The planner can visit expressions and
// annotations independently, even when they disagree.
struct TreeSizes {
    counts: Vec<usize>,
    paths: Vec<usize>,
}

impl TreeSizes {
    fn new(capacity: usize) -> Self {
        Self {
            counts: Vec::with_capacity(capacity),
            paths: Vec::new(),
        }
    }

    fn push<const NARROW: bool>(&mut self, parts: &[usize]) -> Option<()> {
        let mut count = 1usize;
        let mut paths = 0usize;
        for &i in parts {
            count = count.checked_add(*self.counts.get(i)?)?;
            if NARROW {
                paths = paths.saturating_add(self.paths[i]);
            }
        }
        self.counts.push(count);
        if NARROW {
            // Sum of depth + 1 over the tree. Each child path gains a
            // segment, and the root contributes one.
            self.paths.push(paths.saturating_add(count));
        }
        Some(())
    }
}

fn expressions<const NARROW: bool>(exprs: &mut Exprs) -> Result<TreeSizes, LoadError> {
    let mut rebuilt = Exprs::new();
    let mut sizes = TreeSizes::new(exprs.nodes.len());
    let mut stack = 1usize;
    let mut binders: Vec<u16> = Vec::new();
    for (i, node) in exprs.nodes.drain(..).enumerate() {
        if !valid_node(&node, EXPRESSION_LIMIT) {
            return Err(LoadError::Expression(i));
        }
        let parts = node_parts(&node);
        // Application search can push every direct child of each visited node once.
        stack = stack
            .checked_add(parts.len())
            .ok_or(LoadError::Expression(i))?;
        sizes
            .push::<NARROW>(&parts)
            .ok_or(LoadError::Expression(i))?;
        if NARROW {
            // Each active list body saves its outer bindings. The planner stores
            // two u128s per binding, so 4096² entries fit the 2^29-byte budget.
            let depth = match body_op(&node) {
                Some((list, body)) => binders[list].max(1 + binders[body]),
                None => parts.iter().fold(0, |n, &part| n.max(binders[part])),
            };
            if depth > 4096 {
                return Err(LoadError::Representation(
                    "nested list bodies exceed 32-bit vector bounds",
                ));
            }
            binders.push(depth);
        }
        if rebuilt.intern(node) != i {
            return Err(LoadError::Expression(i));
        }
    }
    *exprs = rebuilt;
    Ok(sizes)
}

fn declarations<const NARROW: bool>(p: &Program) -> Checked {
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
        if NARROW
            && d.members.iter().any(|m| {
                amount_dimension(&m.ty)
                    .is_some_and(|axes| axes.iter().any(|&(i, _)| i == usize::MAX))
            })
        {
            return Err(LoadError::Representation(
                "dimension axis exceeds 32-bit workspace",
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
    let mut axes = BTreeSet::new();
    for i in 0..p.measures.len() {
        let dimension = dim(p, i).ok_or(LoadError::Representation(
            "dimension exceeds signed 64-bit range",
        ))?;
        if NARROW && units.range((i, 0)..=(i, usize::MAX)).next().is_some() {
            axes.extend(dimension.into_iter().map(|(axis, _)| axis));
        }
    }
    if NARROW {
        // unit_vectors builds a dense matrix before the planner can check
        // its room. Every selected row is a declared unit and every column
        // occurs in its measure or the target. Include the target row.
        const INTEGER_BYTES: usize = 16;
        const {
            assert!(
                usize::BITS != 32
                    || size_of::<crate::verified::eval::query::hnf::Integer>() == INTEGER_BYTES
            );
        }
        let targets = p
            .definitions
            .iter()
            .flat_map(|d| &d.members)
            .filter_map(|m| amount_dimension(&m.ty));
        for target in targets {
            let extra = target.iter().filter(|(i, _)| !axes.contains(i)).count();
            let columns = axes.len() + extra;
            if columns > 0 {
                // dense pushes into an empty vector, starting at four slots.
                let capacity = columns.next_power_of_two().max(4);
                if (rows + 1) > (1 << 29) / INTEGER_BYTES / capacity {
                    return Err(LoadError::Representation(
                        "unit matrix exceeds 32-bit planning workspace",
                    ));
                }
            }
        }
    }
    Ok(())
}

fn evidence<const NARROW: bool>(p: &Program, a: &Annotations, expressions: &TreeSizes) -> Checked {
    let mut sizes = TreeSizes::new(a.nodes.len());
    for (i, node) in a.nodes.iter().enumerate() {
        if !named(node.parts.len()) {
            return Err(LoadError::Annotation(i));
        }
        sizes
            .push::<NARROW>(&node.parts)
            .ok_or(LoadError::Annotation(i))?;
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
            .any(|&(root, found)| !found || root >= sizes.counts.len())
    {
        return Err(LoadError::Representation("invalid annotation target"));
    }
    let mut occurrences = 0usize;
    let mut nodes = 0usize;
    let mut expr_paths = 0usize;
    let mut ann_paths = 0usize;
    for (expr, root) in roots {
        let size = expressions
            .counts
            .get(expr)
            .ok_or(LoadError::Expression(expr))?;
        occurrences = occurrences.saturating_add(*size);
        // Core assigns the one-node default tree to an unannotated root.
        nodes = nodes
            .checked_add(root.map_or(1, |i| sizes.counts[i]))
            .ok_or(LoadError::Representation(
                "expanded program or evidence exceeds limits",
            ))?;
        // Size diagnostics can traverse the entire annotation before rejecting
        // a shape mismatch. Matching evidence has one node per occurrence.
        if occurrences > LARGEST || !named(nodes) || (NARROW && nodes > LARGEST) {
            return Err(LoadError::Representation(
                "expanded program or evidence exceeds limits",
            ));
        }
        if NARROW {
            // Each retained path of depth d can reserve up to 2(d+1)
            // four-byte indices when copied and extended. Bound each walk
            // by the same 2^29-byte allowance as the planner vectors.
            const PATH_LIMIT: usize = (1 << 29) / 8;
            expr_paths = expr_paths.saturating_add(expressions.paths[expr]);
            ann_paths = ann_paths.saturating_add(root.map_or(1, |i| sizes.paths[i]));
            if expr_paths.max(ann_paths) > PATH_LIMIT {
                return Err(LoadError::Representation(
                    "diagnostic paths exceed 32-bit planning workspace",
                ));
            }
        }
    }
    Ok(())
}

pub(super) fn validate(artifact: &mut Artifact) -> Result<Vec<usize>, LoadError> {
    let p = &mut artifact.program;
    if ![
        p.root,
        p.definitions.len(),
        p.measures.len(),
        artifact.limits.rows,
        artifact.limits.steps,
    ]
    .into_iter()
    .all(named)
        || p.exprs.nodes.len() > EXPRESSION_LIMIT
    {
        return Err(LoadError::Representation(
            "program or limits exceed representation",
        ));
    }
    if usize::BITS == 32
        && (p.definitions.len() > LARGEST
            || p.measures.len() > LARGEST
            || artifact.annotations.members.len() == usize::MAX)
    {
        return Err(LoadError::Representation(
            "program exceeds 32-bit planning workspace",
        ));
    }
    declarations::<{ usize::BITS == 32 }>(p)?;
    let sizes = expressions::<{ usize::BITS == 32 }>(&mut p.exprs)?;
    evidence::<{ usize::BITS == 32 }>(p, &artifact.annotations, &sizes)?;
    Ok(sizes.counts)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn expanded_evidence_is_bounded_before_planning() {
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
                    length: 0,
                    total: 0,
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
        let sizes = expressions::<true>(&mut program.exprs).unwrap();
        // The second member contributes one default node.
        assert!(evidence::<true>(&program, &annotations, &sizes).is_ok());
        program.definitions[0].members.push(member(3));
        assert!(matches!(
            evidence::<true>(&program, &annotations, &sizes),
            Err(LoadError::Representation(
                "expanded program or evidence exceeds limits"
            ))
        ));
        annotations.members[0].root = 28;
        assert!(matches!(
            evidence::<true>(&program, &annotations, &sizes),
            Err(LoadError::Representation(
                "expanded program or evidence exceeds limits"
            ))
        ));
        assert!(evidence::<false>(&program, &annotations, &sizes).is_ok());
        annotations.members[0].root = 31;
        assert!(matches!(
            evidence::<false>(&program, &annotations, &sizes),
            Err(LoadError::Representation(
                "expanded program or evidence exceeds limits"
            ))
        ));
        program.definitions[0].members.truncate(1);
        assert!(evidence::<false>(&program, &annotations, &sizes).is_ok());

        // An n-node chain retains 1 + ... + n path units. The last
        // fitting chain on Wasm has 11,584 nodes.
        annotations.nodes = (0..11_585usize)
            .map(|i| AnnNode {
                rank: 0,
                layer: 0,
                length: 0,
                total: 0,
                parts: i.checked_sub(1).into_iter().collect(),
            })
            .collect();
        annotations.members[0].root = 11_583;
        assert!(evidence::<true>(&program, &annotations, &sizes).is_ok());
        annotations.members[0].root = 11_584;
        assert!(matches!(
            evidence::<true>(&program, &annotations, &sizes),
            Err(LoadError::Representation(
                "diagnostic paths exceed 32-bit planning workspace"
            ))
        ));
        assert!(evidence::<false>(&program, &annotations, &sizes).is_ok());
        annotations.members.clear();
        let mut id = expr;
        for _ in 1..11_585 {
            id = program.exprs.intern(Node::First(id));
        }
        let sizes = expressions::<true>(&mut program.exprs).unwrap();
        program.definitions[0].members[0].expr = id - 1;
        assert!(evidence::<true>(&program, &annotations, &sizes).is_ok());
        program.definitions[0].members[0].expr = id;
        assert!(matches!(
            evidence::<true>(&program, &annotations, &sizes),
            Err(LoadError::Representation(
                "diagnostic paths exceed 32-bit planning workspace"
            ))
        ));
        assert!(evidence::<false>(&program, &annotations, &sizes).is_ok());
    }

    #[test]
    fn dense_unit_vectors_charge_reserved_columns_and_the_target() {
        use crate::verified::ir::program::{Definition, Member, Table, UnitRow};
        let mut exprs = Exprs::new();
        let expr = exprs.intern(Node::Boolean(true));
        let target = |n| {
            Ty::Elem(Elem::Measure(Meas::Dimension(
                (0..n).map(|i| (i, 1)).collect(),
            )))
        };
        let mut program = Program {
            definitions: vec![Definition {
                members: vec![Member {
                    label: 1,
                    about: 1,
                    ty: target(4096),
                    expr,
                }],
                key: vec![],
                tables: vec![Table {
                    measure: 0,
                    rows: (0..8191).map(|name| UnitRow { name, size: expr }).collect(),
                }],
            }],
            measures: (0..4097).map(|_| MeasureDecl::Own).collect(),
            exprs,
            root: 0,
        };
        // At 4096 columns the 8191 rows and target take exactly 2^29 bytes.
        assert!(declarations::<true>(&program).is_ok());
        program.definitions[0].tables[0].measure = 4096;
        assert!(matches!(
            declarations::<true>(&program),
            Err(LoadError::Representation(
                "unit matrix exceeds 32-bit planning workspace"
            ))
        ));
        assert!(declarations::<false>(&program).is_ok());
        program.definitions[0].tables[0].measure = 0;
        program.definitions[0].members[0].ty = target(2049);
        program.definitions[0].tables[0].rows.push(UnitRow {
            name: 8191,
            size: expr,
        });
        assert!(matches!(
            declarations::<true>(&program),
            Err(LoadError::Representation(
                "unit matrix exceeds 32-bit planning workspace"
            ))
        ));
        assert!(declarations::<false>(&program).is_ok());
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
    fn only_nested_bodies_accumulate_saved_bindings() {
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
        let sizes = expressions::<true>(&mut exprs).expect("bounded saved bindings");
        assert_eq!(sizes.counts[chain], 10002);
        assert_eq!(sizes.counts[body], 12289);
        exprs.intern(Node::Any(list, body));
        assert!(expressions::<false>(&mut exprs).is_ok());
        assert!(matches!(
            expressions::<true>(&mut exprs),
            Err(LoadError::Representation(
                "nested list bodies exceed 32-bit vector bounds"
            ))
        ));
    }
}
