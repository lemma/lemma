//! Retain one syntax index per authored spec. Repeated applications and rows
//! share it, and only expressions requested by an explanation are printed.
use super::{Scope, Span};
use crate::{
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
    row_references: std::collections::BTreeSet<(usize, usize, usize)>,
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

    pub(crate) fn has_guards(&self, definition: usize, member: usize) -> bool {
        self.definitions[definition]
            .rules
            .get(&member)
            .is_some_and(|rule| rule.trees.len() > 1)
    }

    pub(crate) fn body(&self, definition: usize, member: usize, instance: &str) -> Option<String> {
        let declarations = &self.definitions[definition];
        if let Some((_, value)) = declarations.literals.get(&member) {
            return Some(AsLemmaSource(value).to_string());
        }
        let root = declarations.rules.get(&member)?.trees[0].root();
        Some(self.render(definition, root, instance))
    }

    pub(crate) fn expression(
        &self,
        definition: usize,
        member: usize,
        span: &Span,
        instance: &str,
    ) -> Option<String> {
        let declarations = &self.definitions[definition];
        if let Some((site, value)) = declarations.literals.get(&member) {
            return (site == span).then(|| AsLemmaSource(value).to_string());
        }
        let node = declarations.rules.get(&member)?.at(span)?;
        Some(self.render(definition, node, instance))
    }

    fn render(
        &self,
        definition: usize,
        node: ExprRef<'_, ExpressionKind>,
        instance: &str,
    ) -> String {
        Syntax(node).qualified(instance, |part| {
            if !matches!(part.kind(), ExpressionKind::Reference(_)) {
                return false;
            }
            let at = part
                .source()
                .expect("BUG: authored reference must have a source")
                .span;
            !self
                .row_references
                .contains(&(definition, at.start, at.end))
        })
    }

    pub(crate) fn pipeline(
        &self,
        definition: usize,
        member: usize,
        span: &Span,
    ) -> Option<crate::ListPipeline> {
        use crate::parsing::{ast::display_list_command, ListCommand::*};
        let mut node = self.definitions[definition].rules.get(&member)?.at(span)?;
        let mut commands = Vec::new();
        while let ExpressionKind::ListCommand { list, command } = node.kind() {
            let op = match command {
                Key { .. } => "key",
                With { .. } => "with",
                First => "first",
                Last => "last",
                Find { .. } => "find",
                Sum { .. } => "sum",
                Avg { .. } => "avg",
                Product { .. } => "product",
                Min { .. } => "min",
                Max { .. } => "max",
                Count => "count",
                Any { .. } => "any",
                All { .. } => "all",
                Where { .. } => "where",
                Sort { .. } => "sort",
                Top { .. } => "top",
            };
            commands.push(crate::ListStage {
                op,
                stage: display_list_command(node.table, command),
            });
            node = node.child(*list);
        }
        if commands.is_empty() {
            return None;
        }
        commands.reverse();
        Some(crate::ListPipeline {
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
        if self.file != span.file {
            return None;
        }
        let &(tree, id) = self.sites.get(&(span.start, span.end))?;
        Some(self.trees[tree].at(id))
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
