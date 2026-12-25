//! Retain one syntax index per authored spec. Repeated applications and rows
//! share it, and only expressions requested by an explanation are printed.
use super::{Scope, Span};
use crate::compiler::{
    formatting::expression::Syntax,
    parsing::{
        arena::{ExprKind, ExprRef},
        AsLemmaSource, DataValue, ExprId, ExprTable, Expression, ExpressionKind, LemmaRule,
        ParsedValue, Source,
    },
};
use std::{collections::BTreeMap, sync::Arc};

#[derive(Default)]
pub(crate) struct Formulas {
    definitions: Vec<Arc<Declarations>>,
    row_references: BTreeMap<(usize, usize, usize), usize>,
}

/// A literal or an expression of a member, printed when its text is read.
#[derive(Clone, Copy)]
pub(crate) struct Authored {
    definition: usize,
    member: usize,
    /// The tree and the expression in it, or none for a literal.
    node: Option<(usize, ExprId)>,
}

struct Declarations {
    literals: BTreeMap<usize, (Span, ParsedValue)>,
    rules: BTreeMap<usize, Formula>,
}

struct Formula {
    file: String,
    trees: Vec<Expression>,
    sites: BTreeMap<(usize, usize), (usize, ExprId)>,
}

impl Formulas {
    pub(super) fn new(scopes: &[Scope], graph: &mut super::Graph) -> Self {
        let mut specs = BTreeMap::new();
        let definitions = scopes
            .iter()
            .map(|scope| {
                let spec = specs
                    .entry(std::ptr::from_ref(scope.spec))
                    .or_insert_with(|| Arc::new(Declarations::new(scope)));
                Arc::clone(spec)
            })
            .collect();
        Self {
            definitions,
            row_references: std::mem::take(&mut graph.row_references),
        }
    }

    /// Number of leading segments resolving to the row binder. A bare field
    /// has zero, and references outside a row binding have no entry.
    pub(crate) fn row_qualifier(
        &self,
        definition: usize,
        start: usize,
        end: usize,
    ) -> Option<usize> {
        self.row_references.get(&(definition, start, end)).copied()
    }

    pub(crate) fn is_rule(&self, definition: usize, member: usize) -> bool {
        self.definitions[definition].rules.contains_key(&member)
    }

    pub(crate) fn has_guards(&self, definition: usize, member: usize) -> bool {
        self.definitions[definition]
            .rules
            .get(&member)
            .is_some_and(|rule| rule.trees.len() > 1)
    }

    pub(crate) fn body(&self, definition: usize, member: usize) -> Option<Authored> {
        let declarations = &self.definitions[definition];
        let node = if declarations.literals.contains_key(&member) {
            None
        } else {
            Some((0, declarations.rules.get(&member)?.trees[0].root))
        };
        Some(Authored {
            definition,
            member,
            node,
        })
    }

    pub(crate) fn expression(
        &self,
        definition: usize,
        member: usize,
        span: &Span,
    ) -> Option<Authored> {
        let declarations = &self.definitions[definition];
        let node = if let Some((site, _)) = declarations.literals.get(&member) {
            if site != span {
                return None;
            }
            None
        } else {
            Some(declarations.rules.get(&member)?.site(span)?)
        };
        Some(Authored {
            definition,
            member,
            node,
        })
    }

    /// Print authored text as read from an instance.
    pub(crate) fn print(&self, text: Authored, instance: &str) -> String {
        let Authored {
            definition,
            member,
            node,
        } = text;
        let declarations = &self.definitions[definition];
        let Some((tree, id)) = node else {
            return AsLemmaSource(&declarations.literals[&member].1).to_string();
        };
        let node = declarations.rules[&member].trees[tree].at(id);
        Syntax(node).qualified(instance, |part| {
            if !matches!(part.kind(), ExpressionKind::Reference(_)) {
                return false;
            }
            let at = part
                .source()
                .expect("BUG: authored reference must have a source")
                .span;
            self.row_qualifier(definition, at.start, at.end).is_none()
        })
    }

    pub(crate) fn pipeline(
        &self,
        definition: usize,
        member: usize,
        span: &Span,
    ) -> Option<crate::compiler::ListPipeline> {
        use crate::compiler::parsing::ast::display_list_command;
        let mut node = self.definitions[definition].rules.get(&member)?.at(span)?;
        let mut commands = Vec::new();
        while let ExpressionKind::ListCommand { list, command } = node.kind() {
            commands.push(crate::compiler::ListStage {
                op: command.keyword(),
                stage: display_list_command(node.table, command),
            });
            node = node.child(*list);
        }
        if commands.is_empty() {
            return None;
        }
        commands.reverse();
        Some(crate::compiler::ListPipeline {
            input: Syntax(node).to_string(),
            commands,
        })
    }

    pub(crate) fn is_conversion(&self, definition: usize, member: usize, span: &Span) -> bool {
        self.definitions[definition]
            .rules
            .get(&member)
            .and_then(|rule| rule.at(span))
            .is_some_and(|node| matches!(node.kind(), ExpressionKind::UnitConversion(..)))
    }
}

impl Declarations {
    fn new(scope: &Scope) -> Self {
        let literals = scope
            .spec
            .data
            .iter()
            .enumerate()
            .filter_map(|(label, data)| {
                let DataValue::Definition {
                    value: Some(value), ..
                } = &data.value
                else {
                    return None;
                };
                Some((label, (super::span(&data.source_location), value.clone())))
            })
            .collect();
        let rules = scope
            .spec
            .rules
            .iter()
            .map(|rule| (scope.labels[rule.name.as_str()], Formula::new(rule)))
            .collect();
        Self { literals, rules }
    }
}

impl Formula {
    fn new(rule: &LemmaRule) -> Self {
        let mut formula = Self {
            file: rule.source_location.source_type.to_string(),
            trees: Vec::new(),
            sites: BTreeMap::new(),
        };
        formula.index(&rule.expression);
        for clause in &rule.unless_clauses {
            formula.index(&clause.condition);
            formula.index(&clause.result);
        }
        formula
    }

    fn at(&self, span: &Span) -> Option<ExprRef<'_, ExpressionKind>> {
        let (tree, id) = self.site(span)?;
        Some(self.trees[tree].at(id))
    }

    fn site(&self, span: &Span) -> Option<(usize, ExprId)> {
        if self.file != span.file {
            return None;
        }
        self.sites.get(&(span.start, span.end)).copied()
    }

    fn index(&mut self, expr: &Expression) {
        let mut table = ExprTable::with_capacity(expr.table.len());
        let mut ids = Vec::with_capacity(expr.table.len());
        let mut record = |source: &Source, id| {
            self.sites
                .insert((source.span.start, source.span.end), (self.trees.len(), id));
        };
        for node in expr.table.nodes() {
            let mut kind = node.kind.clone();
            for child in kind.children_mut() {
                *child = ids[child.index()];
            }
            // Lowering emits one occurrence per arithmetic step. Link each
            // prefix to the previous one so the table stays linear in size.
            let id = if let ExpressionKind::Arithmetic { mut first, steps } = kind {
                for step in steps {
                    let source = step.source_location.clone();
                    first = table.push(
                        ExpressionKind::Arithmetic {
                            first,
                            steps: vec![step],
                        },
                        Some(source.clone()),
                    );
                    record(&source, first);
                }
                first
            } else {
                table.push(kind, node.source_location.clone())
            };
            // The implicit binder has no source spelling of its own.
            if !matches!(node.kind, ExpressionKind::ImplicitRowValue) {
                if let Some(source) = &node.source_location {
                    record(source, id);
                }
            }
            ids.push(id);
        }
        self.trees
            .push(Expression::new(table, ids[expr.root.index()]));
    }
}
