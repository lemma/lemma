//! Execution-local storage for exact magnitudes. Heap references name immutable
//! numeric cells. Operation arguments name earlier nodes of this graph.

use crate::eval::table::KeyTable;
use crate::ir::syntax::{op_number, Op};

#[derive(Clone, Copy)]
pub enum Node {
    Leaf(usize),
    Unary(Op, usize),
    Binary(Op, usize, usize),
    /// A base node and a reduced rational exponent in the heap.
    Power(usize, usize),
}

impl Node {
    fn key(self) -> (usize, usize, usize) {
        match self {
            Node::Leaf(cell) => (0, cell, 0),
            Node::Power(base, exponent) => (1, base, exponent),
            Node::Unary(op, child) => (2 + 2 * op_number(op), child, 0),
            Node::Binary(op, left, right) => (3 + 2 * op_number(op), left, right),
        }
    }
}

pub struct Graph {
    nodes: Vec<Node>,
    index: KeyTable,
}

impl Graph {
    pub fn new() -> Graph {
        Graph {
            nodes: Vec::new(),
            index: KeyTable::new(),
        }
    }

    pub fn node(&self, id: usize) -> Node {
        self.nodes[id]
    }

    /// The caller has established the domain of the stored operation.
    /// No approximate value participates in the structural key.
    fn intern(&mut self, node: Node) -> usize {
        let key = node.key();
        match self.index.get(key) {
            Some(id) => id,
            None => {
                let id = self.nodes.len();
                self.index.insert(key, id);
                self.nodes.push(node);
                id
            }
        }
    }

    /// A direct inverse candidate for a domain-checked unary operation.
    fn inverse(&self, op: Op, id: usize) -> Option<usize> {
        match (op, self.node(id)) {
            (Op::Exp, Node::Unary(Op::Log, child)) | (Op::Log, Node::Unary(Op::Exp, child)) => {
                Some(child)
            }
            _ => None,
        }
    }

    /// Record one completed numeric result after the caller has checked its
    /// kind, domain and heap operands. Both operands of a binary operation
    /// must already have handles, including when they are the same value.
    pub fn record(&mut self, node: Node) -> usize {
        match node {
            Node::Unary(op, child) => {
                if let Some(original) = self.inverse(op, child) {
                    return original;
                }
            }
            Node::Binary(_, left, right) => {
                assert!(
                    left < self.nodes.len() && right < self.nodes.len(),
                    "BUG: numeric operand must precede its result"
                );
            }
            Node::Power(base, _) => {
                assert!(
                    base < self.nodes.len(),
                    "BUG: numeric base must precede its power"
                );
            }
            Node::Leaf(_) => {}
        }
        self.intern(node)
    }
}

impl Default for Graph {
    fn default() -> Graph {
        Graph::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::heap::{number_draft, Draft, Heap};
    use crate::math::approximate::{log, Approximation};
    use crate::math::rationals::{from_i64, is_zero, Rational, Small};

    #[test]
    fn inverse_candidates_survive_equal_previews_and_index_growth() {
        let mut heap = Heap::new();
        let mut graph = Graph::new();
        let mut inputs = Vec::new();
        for digits in [30, 31] {
            let denominator = 10_i128.pow(digits);
            let q = Rational::Small(Small {
                numerator: denominator + 1,
                denominator,
            });
            assert!(matches!(log(&q), Approximation::Value(v) if is_zero(&v)));
            let cell = heap.intern(Draft::Num(number_draft(&q)));
            let leaf = graph.record(Node::Leaf(cell));
            let rate = graph.record(Node::Unary(Op::Log, leaf));
            inputs.push((cell, leaf, rate));
        }
        assert_ne!(inputs[0].2, inputs[1].2);
        let mut value = inputs[0].2;
        for _ in 0..4096 {
            let double = Node::Binary(Op::Add, value, value);
            value = graph.record(double);
            assert_eq!(graph.record(double), value);
        }
        assert_eq!(graph.nodes.len(), 4100);
        for (cell, leaf, rate) in inputs {
            assert_eq!(graph.inverse(Op::Exp, rate), Some(leaf));
            assert_eq!(graph.record(Node::Unary(Op::Exp, rate)), leaf);
            assert_eq!(graph.inverse(Op::Log, rate), None);
            assert!(matches!(graph.node(leaf), Node::Leaf(id) if id == cell));
            assert_eq!(graph.record(Node::Unary(Op::Log, leaf)), rate);
        }
        assert_eq!(graph.nodes.len(), 4100);
    }

    #[test]
    fn storage_layout_fits_the_graph_byte_bounds() {
        assert!(size_of::<Node>() <= 24);
        assert_eq!(
            size_of::<crate::eval::table::KeyEntry>(),
            4 * size_of::<usize>()
        );
        assert!(size_of::<usize>() <= 8);
    }

    #[test]
    fn structural_keys_preserve_order_and_exact_exponents() {
        let mut heap = Heap::new();
        let mut graph = Graph::new();
        let two = heap.intern(Draft::Num(number_draft(&from_i64(2))));
        let three = heap.intern(Draft::Num(number_draft(&from_i64(3))));
        let a = graph.record(Node::Leaf(two));
        let b = graph.record(Node::Leaf(three));
        let ab = graph.record(Node::Binary(Op::Sub, a, b));
        let ba = graph.record(Node::Binary(Op::Sub, b, a));
        assert_ne!(ab, ba);
        assert_ne!(ab, graph.record(Node::Binary(Op::Add, a, b)));
        let square = graph.record(Node::Power(a, two));
        assert_ne!(square, graph.record(Node::Power(a, three)));
        assert_ne!(square, graph.record(Node::Binary(Op::Pow, a, a)));
        let exp = graph.record(Node::Unary(Op::Exp, ba));
        assert_eq!(graph.inverse(Op::Log, exp), Some(ba));
        assert_eq!(graph.record(Node::Unary(Op::Log, exp)), ba);
        assert_eq!(graph.inverse(Op::Log, square), None);
    }
}
