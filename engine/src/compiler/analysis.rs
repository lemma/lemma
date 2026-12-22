//! Read-only inspection of a selected, admitted program.
use crate::core::program::{Member, Program};
use crate::runtime::{ExecutionPlan, Sources};

/// A borrowed view of the base program of a [plan](crate::Plan).
///
/// Preparation can add expressions. A node index belongs only to this program.
/// Keep it with the view that produced it, including when a catalog is edited
/// or an evaluation prepares a different row count. The view is independent of
/// request data and includes branches that an evaluation may never visit.
///
/// For scalar analysis, follow [`Node::Name`](crate::core::program::Node::Name)
/// with [`Self::member`]. At each [`Node::Apply`](crate::core::program::Node::Apply)
/// keep the caller path and arguments. Evaluate a binding in the caller's scope.
/// Equal expression indices can occur in two instances with different inputs.
/// Check [`Plan::input_kind`](crate::Plan::input_kind) before offering an input.
/// A [`Given`](crate::core::program::Node::Given) can have a fallback, while
/// [`Plan::suggestion`](crate::Plan::suggestion) only provides guidance.
///
/// [`Plan::identity_at`](crate::Plan::identity_at) resolves a fixed import.
/// A selection that depends on data has no single identity. For request-sized
/// lists and rows, inspect the actual answer from [`Plan::evaluate`](crate::Plan::evaluate).
/// A missing lookup in this view does not imply an evaluation violation.
///
/// ```
/// use lemma_engine::{Engine, core::program::Node};
///
/// let mut engine = Engine::new();
/// engine.load("spec invoice\ndata amount: number\nrule due: amount")?;
/// let plan = engine.plan("invoice")?;
/// let view = plan.analysis("2026")?;
/// let program = view.program();
/// let due = view.root_member("due").unwrap();
/// let Node::Name(label) = program.exprs.nodes[due.expr] else {
///     panic!("expected a local reference");
/// };
/// let input = view.member(program.root, label).unwrap();
/// assert_eq!(input.label, view.root_member("amount").unwrap().label);
/// # Ok::<(), lemma_engine::Error>(())
/// ```
#[derive(Clone, Copy)]
pub struct Analysis<'a> {
    execution: &'a ExecutionPlan,
    public: usize,
    labels: &'a indexmap::IndexMap<String, usize>,
}

impl<'a> Analysis<'a> {
    pub(super) fn new(
        execution: &'a ExecutionPlan,
        public: usize,
        labels: &'a indexmap::IndexMap<String, usize>,
    ) -> Self {
        Self {
            execution,
            public,
            labels,
        }
    }

    /// The program used by the base execution plan.
    pub fn program(self) -> &'a Program {
        &self.execution.prepared().program
    }

    /// Locations in Core operand order for each declaration. Shared expressions
    /// can have several occurrences. Generated nodes need not have their own span.
    pub fn sources(self) -> &'a Sources {
        self.execution.sources()
    }

    /// Look up a public root declaration by its case-insensitive name.
    /// For an input, the source declaration's [`response`](crate::runtime::Declaration::response)
    /// can point to a separate member that applies its constraints.
    pub fn root_member(self, name: &str) -> Option<&'a Member> {
        let &label = self
            .labels
            .get(name)
            .or_else(|| self.labels.get(&name.to_ascii_lowercase()))?;
        self.member(self.public, label)
    }

    /// Follow a Core name in its definition. A label can differ from its
    /// position in the member vector. Includes internal members.
    pub fn member(self, definition: usize, label: usize) -> Option<&'a Member> {
        let prepared = self.execution.prepared();
        let index = prepared.tables.members.get((definition, label, 0))?;
        Some(&prepared.program.definitions[definition].members[index])
    }
}
