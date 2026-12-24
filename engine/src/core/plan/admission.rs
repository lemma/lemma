//! Structural checks on serialized tables before the planner can use their indices.

use crate::eval::request::named;
use crate::eval::storage::{clear_slots, reserve, Stop, Storage};
use crate::ir::annotations::AnnNode;
use crate::ir::program::{Exprs, Node};
use crate::plan::occurrences::part_at;

use crate::ir::syntax::{Elem, KeyPart, Meas, Part, RangeOf, Ty};
use crate::math::{
    naturals,
    rationals::{self, Rational},
};

pub const EXPRESSION_LIMIT: usize = u32::MAX as usize;

pub fn exponent(n: i64) -> bool {
    -2147483648 < n && n < 2147483648
}

fn fits(limbs: &[u32]) -> bool {
    let n = limbs.len();
    named(n) || (n as u64 == 4294967296 && limbs[n - 1] < 2147483648)
}

pub fn number(value: &Rational) -> bool {
    match value {
        Rational::Small(x) => rationals::is_small_exact(x),
        Rational::Large(parts) => {
            let n = &parts.numerator;
            let d = &parts.denominator;
            !naturals::is_zero(d)
                && naturals::is_trimmed(n)
                && naturals::is_trimmed(d)
                && !(parts.negative && naturals::is_zero(n))
                && rationals::is_large(parts)
                && fits(&n.limbs)
                && fits(&d.limbs)
        }
    }
}

fn ids(set: &[usize]) -> bool {
    let mut i = 0;
    let mut valid = named(set.len());
    while valid && i < set.len() {
        valid = named(set[i]) && (i == 0 || set[i - 1] < set[i]);
        i += 1;
    }
    valid
}

fn measure(m: &Meas) -> bool {
    match m {
        Meas::Ratio => true,
        Meas::Dimension(d) => {
            let mut i = 0;
            let mut valid = named(d.len());
            while valid && i < d.len() {
                valid = named(d[i].0) && d[i].1 != 0 && (i == 0 || d[i - 1].0 < d[i].0);
                i += 1;
            }
            valid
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

pub fn ty(t: &Ty) -> bool {
    match t {
        Ty::List(e) | Ty::Elem(e) => element(e),
        Ty::Keyed(s, parts) => {
            let mut i = 0;
            let mut valid = ids(s) && named(parts.len());
            while valid && i < parts.len() {
                valid = match &parts[i] {
                    KeyPart::Plain(Part::Measure(m)) | KeyPart::Range(Part::Measure(m)) => {
                        measure(m)
                    }
                    _ => true,
                };
                i += 1;
            }
            valid
        }
    }
}

pub fn valid_node(node: &Node, max_parts: usize) -> bool {
    match node {
        Node::Number(q) => number(q),
        Node::Text(s) => named(s.len()),
        Node::Given(l, _) | Node::Name(l) | Node::Binder(l) => named(*l),
        Node::Project(_, l, ds, t) => named(*l) && ids(ds) && ty(t),
        Node::Apply(d, n, args) => {
            let mut i = 0;
            let mut valid = args.len() <= max_parts && named(*d) && named(*n);
            while valid && i < args.len() {
                valid = named(args[i].label);
                i += 1;
            }
            valid
        }
        Node::Unit(fs) => {
            let mut i = 0;
            let mut valid = fs.len() <= max_parts;
            while valid && i < fs.len() {
                let f = &fs[i];
                valid = named(f.measure) && named(f.unit) && exponent(f.exponent);
                i += 1;
            }
            valid
        }
        Node::Choose(_, branches, t) => branches.len() < max_parts / 2 + max_parts % 2 && ty(t),
        Node::Lookup(_, keys) => keys.len() < max_parts,
        Node::Violate(g, args, t) => args.len() <= max_parts && named(*g) && ty(t),
        Node::List(items, e) => items.len() <= max_parts && element(e),
        Node::Prim(_, args) | Node::And(args) | Node::Or(args) => args.len() <= max_parts,
        Node::Sum(_, _, e) => element(e),
        Node::SizeOf(_, _) => false,
        _ => true,
    }
}

fn unique_representation<M: Storage>(host: &mut M, node: &Node) -> Result<bool, Stop> {
    if !valid_node(node, EXPRESSION_LIMIT) {
        return Ok(false);
    }
    match node {
        Node::Number(Rational::Large(p)) => {
            let common = naturals::try_gcd(host, &p.numerator, &p.denominator)?;
            Ok(naturals::is_one(&common))
        }
        _ => Ok(true),
    }
}

/// A child must already have been validated. A repeated ID contributes its
/// entire subtree on every visit, even after the count saturates.
fn add_child(sizes: &[u64], count: u64, child: usize) -> Option<u64> {
    if child >= sizes.len() {
        None
    } else {
        let size = sizes[child];
        if size > u64::MAX - count {
            Some(u64::MAX)
        } else {
            Some(count + size)
        }
    }
}

fn expression_size(sizes: &[u64], node: &Node) -> Option<u64> {
    let mut i = 0;
    let mut count = 1;
    let mut child = part_at(node, i);
    let mut valid = true;
    while valid && child.is_some() {
        if let Some(id) = child {
            match add_child(sizes, count, id) {
                Some(next) => count = next,
                None => valid = false,
            }
        }
        i += 1;
        child = part_at(node, i);
    }
    if valid {
        Some(count)
    } else {
        None
    }
}

pub fn annotation_size(sizes: &[u64], node: &AnnNode) -> Option<u64> {
    let mut i = 0;
    let mut count = 1;
    let mut valid = named(node.parts.len());
    while valid && i < node.parts.len() {
        match add_child(sizes, count, node.parts[i]) {
            Some(next) => count = next,
            None => valid = false,
        }
        i += 1;
    }
    if valid {
        Some(count)
    } else {
        None
    }
}

/// Rebuild the index from the nodes alone. The first occurrence of a
/// duplicate is found before its later copy in the probing sequence.
pub fn expressions<M: Storage>(
    host: &mut M,
    exprs: &mut Exprs,
) -> Result<Result<Vec<u64>, usize>, Stop> {
    let count = crate::eval::heap::root_slots(16, exprs.nodes.len());
    let mut sizes = Vec::new();
    reserve(host, &mut sizes, exprs.nodes.len())?;
    let mut slots = Vec::new();
    reserve(host, &mut slots, count)?;
    exprs.slots = clear_slots(slots, count);
    let mut i = 0;
    let mut valid = true;
    while valid && i < exprs.nodes.len() {
        let node = &exprs.nodes[i];
        valid = unique_representation(host, node)?;
        if valid {
            match expression_size(&sizes, node) {
                Some(size) if exprs.find(node).is_none() => {
                    let hash = crate::ir::program::hash_node(node);
                    let slot = crate::eval::heap::empty_slot(&exprs.slots, hash);
                    exprs.slots[slot] = i + 1;
                    sizes.push(size);
                }
                _ => valid = false,
            }
        }
        i += 1;
    }
    if valid {
        Ok(Ok(sizes))
    } else {
        Ok(Err(sizes.len()))
    }
}

mod declarations;
mod evidence;
pub use evidence::evidence;

pub enum Invalid {
    Program,
    Member,
    Tables,
    Rows,
    Table,
    Unit,
    Count,
    Factors,
    Dimension,
    Annotation(usize),
    DuplicateTarget,
    Target,
    Expression(usize),
    Unnumbered,
}

/// Check an untrusted program and its evidence before planning. Only the
/// expression index is rebuilt. The sizes are used for diagnostic locations.
pub fn validate<M: Storage>(
    host: &mut M,
    p: &mut crate::ir::program::Program,
    a: &crate::ir::annotations::Annotations,
) -> Result<Result<Vec<u64>, Invalid>, Stop> {
    if let Some(reason) = declarations::declarations(host, p)? {
        return Ok(Err(reason));
    }
    match expressions(host, &mut p.exprs)? {
        Err(i) => Ok(Err(Invalid::Expression(i))),
        Ok(sizes) => match evidence(host, p, a, &sizes)? {
            Some(reason) => Ok(Err(reason)),
            None => Ok(Ok(sizes)),
        },
    }
}
