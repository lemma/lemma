//! The evidence given with a program: for every expression of a definition
//! a tree of annotations of the shape of the expression, and a rank for every unit.
//!
//! The evidence is by occurrence, not by expression: two occurrences of one expression have
//! trees of their own. A tree is a node with a rank, a layer, a length, a total and the ids of the
//! nodes of its parts, in the order of the parts of the expression (`Expr.parts`); a part has a
//! smaller id than its whole.

/// A node of an annotation tree.
pub struct AnnNode {
    pub rank: usize,
    pub layer: usize,
    pub length: usize,
    pub total: usize,
    pub parts: Vec<usize>,
}

/// The tree of the expression of a member of a definition.
pub struct MemberAnn {
    pub definition: usize,
    pub label: usize,
    pub root: usize,
}

/// The tree of the size of a unit of the table of a measure of a definition.
pub struct SizeAnn {
    pub definition: usize,
    pub measure: usize,
    pub unit: usize,
    pub root: usize,
}

/// The rank of a unit of the table of a measure of a definition.
pub struct UnitRank {
    pub definition: usize,
    pub measure: usize,
    pub unit: usize,
    pub rank: usize,
}

/// The evidence of a program: the nodes and the roots of the trees.
pub struct Annotations {
    pub nodes: Vec<AnnNode>,
    pub members: Vec<MemberAnn>,
    pub sizes: Vec<SizeAnn>,
    pub unit_ranks: Vec<UnitRank>,
}
