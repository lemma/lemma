//! Structural preconditions of Specification/Ir/Representable.lean.
//! Core decides scope, typing, and ranks after these checks.

use super::{Artifact, LoadError};
pub(super) use crate::verified::eval::request::named;
use crate::verified::eval::storage::Storage;
use crate::verified::ir::{
    annotations::Annotations,
    program::{Exprs, MeasureDecl, Node, Program},
    syntax::{Elem, KeyPart, Meas, Part, RangeOf, Ty},
};
use crate::verified::math::{naturals, rationals::Rational};
use crate::verified::plan::{
    measures::try_dim,
    occurrences::{part, part_len},
    premises::TableBuffer,
};

type Checked = Result<(), LoadError>;
/// The most expressions of a program, and the most parts of one: the numbers of the data format
/// (`Program.Counted`).
const EXPRESSION_LIMIT: usize = u32::MAX as usize;

pub(super) fn exponent(n: i64) -> bool {
    n.unsigned_abs() < (1 << 31)
}

pub(super) fn number(value: &Rational) -> bool {
    match value {
        Rational::Small(x) => x.denominator > 0,
        Rational::Large(parts) => {
            let fits = |limbs: &[u32]| {
                limbs.len() <= u32::MAX as usize
                    || (limbs.len() as u64 == 1u64 << 32 && limbs[limbs.len() - 1] < (1 << 31))
            };
            let n = parts.numerator();
            let d = parts.denominator();
            // The tag participates in equality. A small fraction in the large
            // representation would compare unequal to its canonical value.
            !naturals::is_zero(d)
                && n.limbs.last() != Some(&0)
                && d.limbs.last() != Some(&0)
                && !(naturals::below_top(n) && naturals::below_top(d))
                && fits(&n.limbs)
                && fits(&d.limbs)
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
        // Choose includes its default. Lookup includes its table.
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
/// shared tree: `None` for a part that the table does not have before the node. It stops at
/// `u64::MAX`, far above the numbers of the data format, so that it is the same on every machine.
fn tree_size(counts: &[u64], mut parts: impl Iterator<Item = usize>) -> Option<u64> {
    parts.try_fold(1u64, |sum, i| Some(sum.saturating_add(*counts.get(i)?)))
}

fn expressions(host: &mut impl Storage, exprs: &mut Exprs) -> Result<Vec<u64>, LoadError> {
    let mut rebuilt = Exprs::new();
    let mut sizes = host.fresh(exprs.nodes.len()).map_err(LoadError::Room)?;
    for (i, node) in exprs.nodes.drain(..).enumerate() {
        if !valid_node(&node, EXPRESSION_LIMIT) {
            return Err(LoadError::Expression(i));
        }
        sizes.push(
            tree_size(&sizes, (0..part_len(&node)).map(|k| part(&node, k)))
                .ok_or(LoadError::Expression(i))?,
        );
        if rebuilt.try_intern(node, host).map_err(LoadError::Room)? != i {
            return Err(LoadError::Expression(i));
        }
    }
    *exprs = rebuilt;
    Ok(sizes)
}

fn declarations(host: &mut impl Storage, p: &Program) -> Checked {
    let mut tables = 0usize;
    let mut rows = 0usize;
    for d in &p.definitions {
        if !named(d.members.len())
            || !named(d.key.len())
            || !d.key.iter().copied().all(named)
            || !d.members.iter().all(|m| {
                named(m.label)
                    && named(m.about)
                    && ty(&m.ty)
                    && named(m.row_arguments.len())
                    && m.row_arguments
                        .iter()
                        .all(|&(child, owner)| named(child) && named(owner))
            })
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
            }
        }
    }
    if !named(rows) || !named(tables) {
        return Err(LoadError::Representation("too many tables or expressions"));
    }
    // Distinct unit identities each add at most one synthetic expression.
    let remaining = EXPRESSION_LIMIT - p.exprs.nodes.len();
    if rows > remaining {
        let mut units = host.fresh(rows).map_err(LoadError::Room)?;
        for table in p.definitions.iter().flat_map(|d| &d.tables) {
            units.extend(table.rows.iter().map(|row| (table.measure, row.name)));
        }
        units.sort_unstable();
        units.dedup();
        if units.len() > remaining {
            return Err(LoadError::Representation("too many tables or expressions"));
        }
    }
    for m in &p.measures {
        if let MeasureDecl::Derived(fs) = m {
            if !named(fs.len()) || !fs.iter().all(|&(i, n)| named(i) && exponent(n)) {
                return Err(LoadError::Representation("invalid measure factors"));
            }
        }
    }
    for i in 0..p.measures.len() {
        if try_dim(host, p, i).map_err(LoadError::Room)?.is_none() {
            return Err(LoadError::Representation(
                "dimension exceeds signed 64-bit range",
            ));
        }
    }
    Ok(())
}

struct Target<K> {
    key: K,
    root: usize,
    found: bool,
}

impl<K: Ord + Copy> Target<K> {
    fn index(
        host: &mut impl Storage,
        items: impl ExactSizeIterator<Item = (K, usize)>,
    ) -> Result<Vec<Self>, LoadError> {
        let mut entries = host.fresh(items.len()).map_err(LoadError::Room)?;
        entries.extend(items.map(|(key, root)| Self {
            key,
            root,
            found: false,
        }));
        entries.sort_unstable_by_key(|t| t.key);
        if entries.windows(2).any(|w| w[0].key == w[1].key) {
            return Err(LoadError::Representation("duplicate annotation target"));
        }
        Ok(entries)
    }

    fn mark(entries: &mut [Self], key: K) -> Option<usize> {
        let i = entries.binary_search_by_key(&key, |t| t.key).ok()?;
        entries[i].found = true;
        Some(entries[i].root)
    }
}

fn evidence(host: &mut impl Storage, p: &Program, a: &Annotations, expressions: &[u64]) -> Checked {
    let mut sizes = host.fresh(a.nodes.len()).map_err(LoadError::Room)?;
    for (i, node) in a.nodes.iter().enumerate() {
        if !named(node.parts.len()) {
            return Err(LoadError::Annotation(i));
        }
        sizes.push(tree_size(&sizes, node.parts.iter().copied()).ok_or(LoadError::Annotation(i))?);
    }
    // Index the sparse evidence once. An annotation names a declaration
    // exactly once, but a malformed program can declare the same label
    // twice. Count both occurrences and let Core diagnose the duplicate.
    let mut members = Target::index(
        host,
        a.members.iter().map(|m| ((m.definition, m.label), m.root)),
    )?;
    let mut units = Target::index(
        host,
        a.sizes
            .iter()
            .map(|u| ((u.definition, u.measure, u.unit), u.root)),
    )?;
    let mut ranks = Target::index(
        host,
        a.unit_ranks
            .iter()
            .map(|r| ((r.definition, r.measure, r.unit), r.rank)),
    )?;
    let mut occurrences = 0u64;
    let mut nodes = 0u64;
    let mut invalid_expression = None;
    let mut record = |expr: usize, root: Option<usize>| {
        if let Some(size) = expressions.get(expr) {
            occurrences = occurrences.saturating_add(*size);
        } else {
            invalid_expression.get_or_insert(expr);
        }
        // Unannotated declarations use the one-node default.
        if let Some(index) = root {
            if let Some(size) = sizes.get(index) {
                nodes = nodes.saturating_add(*size);
            }
        } else {
            nodes = nodes.saturating_add(1);
        }
    };
    for (d, def) in p.definitions.iter().enumerate() {
        for member in &def.members {
            record(member.expr, Target::mark(&mut members, (d, member.label)));
        }
        for table in &def.tables {
            for row in &table.rows {
                let key = (d, table.measure, row.name);
                Target::mark(&mut ranks, key);
                record(row.size, Target::mark(&mut units, key));
            }
        }
    }
    if ranks.iter().any(|r| !r.found)
        || members.iter().any(|t| !t.found || t.root >= sizes.len())
        || units.iter().any(|t| !t.found || t.root >= sizes.len())
    {
        return Err(LoadError::Representation("invalid annotation target"));
    }
    if let Some(expr) = invalid_expression {
        return Err(LoadError::Expression(expr));
    }
    if occurrences > u64::from(u32::MAX) || nodes > u64::from(u32::MAX) {
        return Err(LoadError::Representation(UNNUMBERED));
    }
    Ok(())
}

pub(super) fn validate(
    host: &mut impl Storage,
    artifact: &mut Artifact,
) -> Result<Vec<u64>, LoadError> {
    let p = &mut artifact.program;
    if ![
        p.root,
        p.definitions.len(),
        p.measures.len(),
        p.exprs.nodes.len(),
    ]
    .into_iter()
    .all(named)
    {
        return Err(LoadError::Representation("program exceeds the data format"));
    }
    declarations(host, p)?;
    let sizes = expressions(host, &mut p.exprs)?;
    evidence(host, p, &artifact.annotations, &sizes)?;
    Ok(sizes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::runtime::storage::Allocation;

    #[test]
    fn expanded_evidence_fits_the_data_format() {
        use crate::verified::ir::{
            annotations::{AnnNode, MemberAnn},
            program::{Definition, Member},
        };

        let mut exprs = Exprs::new();
        let expr = exprs.intern(Node::Boolean(true));
        let member = |label| Member {
            row_arguments: Vec::new(),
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
        let sizes = expressions(&mut Allocation::Growing, &mut program.exprs).unwrap();
        // The second member contributes one default node.
        assert!(evidence(&mut Allocation::Growing, &program, &annotations, &sizes).is_ok());
        annotations.members[0].root = 31;
        assert!(matches!(
            evidence(&mut Allocation::Growing, &program, &annotations, &sizes),
            Err(LoadError::Representation(UNNUMBERED))
        ));
        program.definitions[0].members.truncate(1);
        assert!(evidence(&mut Allocation::Growing, &program, &annotations, &sizes).is_ok());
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
            let count = crate::verified::plan::occurrences::node_parts(&node).len();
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
        let sizes =
            expressions(&mut Allocation::Growing, &mut exprs).expect("numbered expressions");
        assert_eq!(sizes[chain], 10002);
        assert_eq!(sizes[body], 12289);
    }
}
