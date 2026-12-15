//! Structural preconditions of Specification/Ir/Representable.lean.
//! Core decides scope, typing, ranks, lengths and costs after these checks.

use super::{Artifact, LoadError};
use crate::verified::ir::{
    annotations::Annotations,
    program::{Exprs, MeasureDecl, Node, Program},
    syntax::{Elem, KeyPart, Meas, Part, RangeOf, Ty},
};
use crate::verified::math::rationals::Rational;
use crate::verified::plan::{bound::LARGEST, measures::dim, occurrences::node_parts};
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

fn valid_node(node: &Node) -> bool {
    match node {
        Node::Number(q) => number(q),
        Node::Text(s) => named(s.len()),
        Node::Given(l, _) | Node::Name(l) | Node::Binder(l) => named(*l),
        Node::Project(_, l, ds, t) => named(*l) && ids(ds) && ty(t),
        Node::Apply(d, n, args) => named(*d) && named(*n) && args.iter().all(|a| named(a.label)),
        Node::Unit(fs) => fs
            .iter()
            .all(|f| named(f.measure) && named(f.unit) && exponent(f.exponent)),
        Node::Choose(_, _, t) => ty(t),
        Node::Violate(g, _, t) => named(*g) && ty(t),
        Node::List(_, e) | Node::Sum(_, _, e) => element(e),
        // Prepared generates these after admission.
        Node::SizeOf(_, _) => false,
        _ => true,
    }
}

// Count expanded occurrences without walking an exponentially shared tree.
fn tree_size(parts: &[usize], sizes: &[usize]) -> Option<usize> {
    parts
        .iter()
        .try_fold(1usize, |n, &i| n.checked_add(*sizes.get(i)?))
}

fn expressions(exprs: &mut Exprs) -> Result<Vec<usize>, LoadError> {
    let mut rebuilt = Exprs::new();
    let mut sizes = Vec::with_capacity(exprs.nodes.len());
    for (i, node) in exprs.nodes.drain(..).enumerate() {
        let parts = node_parts(&node);
        if parts.len() > EXPRESSION_LIMIT || !valid_node(&node) {
            return Err(LoadError::Expression(i));
        }
        let count = tree_size(&parts, &sizes).ok_or(LoadError::Expression(i))?;
        if rebuilt.intern(node) != i {
            return Err(LoadError::Expression(i));
        }
        sizes.push(count);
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
        tables += d.tables.len();
        for table in &d.tables {
            rows += table.rows.len();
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
    if !named(rows) || !named(tables) || p.exprs.nodes.len() + units.len() > EXPRESSION_LIMIT {
        return Err(LoadError::Representation("too many tables or expressions"));
    }
    for m in &p.measures {
        if let MeasureDecl::Derived(fs) = m {
            if !named(fs.len()) || !fs.iter().all(|&(i, n)| named(i) && exponent(n)) {
                return Err(LoadError::Representation("invalid measure factors"));
            }
        }
    }
    for i in 0..p.measures.len() {
        if dim(p, i).is_none() {
            return Err(LoadError::Representation(
                "dimension exceeds signed 64-bit range",
            ));
        }
    }
    Ok(())
}

fn evidence(p: &Program, a: &Annotations, expressions: &[usize]) -> Checked {
    let mut sizes = Vec::with_capacity(a.nodes.len());
    for (i, node) in a.nodes.iter().enumerate() {
        if !named(node.parts.len()) {
            return Err(LoadError::Annotation(i));
        }
        sizes.push(tree_size(&node.parts, &sizes).ok_or(LoadError::Annotation(i))?);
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
        occurrences = occurrences.saturating_add(*size);
        // Core assigns the one-node default tree to an unannotated root.
        nodes = nodes.saturating_add(root.map_or(1, |i| sizes[i]));
        if occurrences > LARGEST || !named(nodes) {
            return Err(LoadError::Representation(
                "expanded program or evidence exceeds limits",
            ));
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
    declarations(p)?;
    let sizes = expressions(&mut p.exprs)?;
    evidence(p, &artifact.annotations, &sizes)?;
    Ok(sizes)
}
