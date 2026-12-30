//! Structural preconditions of Specification/Ir/Representable.lean.
//! Core decides scope, typing, and ranks after these checks.

use super::{Artifact, LoadError};
pub(super) use crate::verified::eval::request::named;
use crate::verified::eval::storage::Storage;
use crate::verified::plan::admission::{self, Invalid};
pub(super) use crate::verified::plan::admission::{exponent, number};

const UNNUMBERED: &str = "expanded program or evidence exceeds the data format";

fn invalid(reason: Invalid) -> LoadError {
    LoadError::Representation(match reason {
        Invalid::Program => "program exceeds the data format",
        Invalid::Member => "invalid property or key representation",
        Invalid::Tables => "too many tables",
        Invalid::Rows => "too many unit rows",
        Invalid::Table => "invalid unit table",
        Invalid::Unit => "invalid unit name",
        Invalid::Count => "too many tables or expressions",
        Invalid::Factors => "invalid measure factors",
        Invalid::Dimension => "dimension exceeds signed 64-bit range",
        Invalid::Annotation(i) => return LoadError::Annotation(i),
        Invalid::Expression(i) => return LoadError::Expression(i),
        Invalid::DuplicateTarget => "duplicate annotation target",
        Invalid::Target => "invalid annotation target",
        Invalid::Unnumbered => UNNUMBERED,
    })
}

pub(super) fn validate(
    host: &mut impl Storage,
    artifact: &mut Artifact,
) -> Result<Vec<u64>, LoadError> {
    admission::validate(host, &mut artifact.program, &artifact.annotations)?.map_err(invalid)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::runtime::storage::Allocation;
    use crate::verified::ir::{
        annotations::Annotations,
        program::{Exprs, Node, Program},
        syntax::{Elem, Ty},
    };
    use crate::verified::plan::admission::valid_node;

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
        let sizes = admission::expressions(&mut Allocation::Growing, &mut program.exprs)
            .unwrap()
            .unwrap();
        // The second member contributes one default node.
        assert!(
            admission::evidence(&mut Allocation::Growing, &program, &annotations, &sizes)
                .unwrap()
                .is_none()
        );
        annotations.members[0].root = 31;
        assert!(matches!(
            admission::evidence(&mut Allocation::Growing, &program, &annotations, &sizes).unwrap(),
            Some(Invalid::Unnumbered)
        ));
        program.definitions[0].members.truncate(1);
        assert!(
            admission::evidence(&mut Allocation::Growing, &program, &annotations, &sizes)
                .unwrap()
                .is_none()
        );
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
        let sizes = admission::expressions(&mut Allocation::Growing, &mut exprs)
            .unwrap()
            .expect("numbered expressions");
        assert_eq!(sizes[chain], 10002);
        assert_eq!(sizes[body], 12289);
    }
}
