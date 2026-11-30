use crate::computation::{OperationResult, VetoType};
use crate::evaluation::lookup::Supplied;
use crate::parsing::ast::{ascii_lowercase_logical_name, canonical_logical_name};
use crate::planning::execution_plan::{validate_value_against_type, ExecutionPlan, RequestGlobals};
use crate::planning::instance_list::{
    default_of, row_end_type, typed_from_bound, InstanceListSource, KeyIndex,
};
use crate::planning::semantics::{
    is_global_slot_name, parse_value_from_string, row_literal, typed_literal_from_bound,
    typed_literal_from_parsed, typed_literal_with_binding_unit, BoundValueKind, DataDefinition,
    DataPath, InstanceKey, KeyField, LemmaType, ListKey, ListValue, LiteralValue, RowBinding,
    RowEnd, RowInstance, RowOrigin, Source, SpecIdentity, SpecValue, TypeSpecification,
    TypedLiteral, ValueKind,
};
use crate::planning::unit_index::UnitIndex;
use crate::Error;
use crate::ResourceLimits;
use indexmap::IndexMap;
use std::collections::HashSet;
use std::sync::Arc;

/// Neutral overlay tree. [`EvaluateData::resolve`] reads each value by declared type.
///
/// Host input may nest arbitrarily deep, so `Clone`, `Debug`, `PartialEq` and `Drop` are
/// iterative. Derived versions recurse on the native stack.
pub enum EvaluateDataValue {
    /// Unparsed Lemma literal text, parsed against the declared type by [`parse_value_from_string`].
    Literal(String),
    Boolean(bool),
    Map(IndexMap<String, EvaluateDataValue>),
    List(Vec<EvaluateDataValue>),
}

impl EvaluateDataValue {
    pub fn string(value: impl Into<String>) -> Self {
        Self::Literal(value.into())
    }

    pub(crate) fn is_empty(&self) -> bool {
        match self {
            Self::Literal(s) => s.trim().is_empty(),
            Self::Boolean(_) | Self::Map(_) | Self::List(_) => false,
        }
    }

    pub(crate) fn into_list(mut self) -> Option<Vec<EvaluateDataValue>> {
        match &mut self {
            Self::List(items) => Some(std::mem::take(items)),
            Self::Literal(_) | Self::Boolean(_) | Self::Map(_) => None,
        }
    }

    pub(crate) fn into_map(mut self) -> Option<IndexMap<String, EvaluateDataValue>> {
        match &mut self {
            Self::Map(map) => Some(std::mem::take(map)),
            Self::Literal(_) | Self::Boolean(_) | Self::List(_) => None,
        }
    }
}

impl Drop for EvaluateDataValue {
    fn drop(&mut self) {
        let mut pending = Vec::new();
        take_children(self, &mut pending);
        while let Some(mut node) = pending.pop() {
            take_children(&mut node, &mut pending);
        }
    }
}

fn take_children(node: &mut EvaluateDataValue, pending: &mut Vec<EvaluateDataValue>) {
    match node {
        EvaluateDataValue::Literal(_) | EvaluateDataValue::Boolean(_) => {}
        EvaluateDataValue::Map(map) => pending.extend(std::mem::take(map).into_values()),
        EvaluateDataValue::List(items) => pending.append(items),
    }
}

impl Clone for EvaluateDataValue {
    fn clone(&self) -> Self {
        let mut frames: Vec<CloneFrame<'_>> = Vec::new();
        let mut step = CloneStep::Descend(self);
        loop {
            step = match step {
                CloneStep::Descend(value) => match value {
                    EvaluateDataValue::Literal(s) => {
                        CloneStep::Deliver(EvaluateDataValue::Literal(s.clone()))
                    }
                    EvaluateDataValue::Boolean(b) => {
                        CloneStep::Deliver(EvaluateDataValue::Boolean(*b))
                    }
                    EvaluateDataValue::List(items) => {
                        frames.push(CloneFrame::List {
                            out: Vec::with_capacity(items.len()),
                            children: items.iter(),
                        });
                        CloneStep::NextChild
                    }
                    EvaluateDataValue::Map(map) => {
                        frames.push(CloneFrame::Map {
                            out: IndexMap::with_capacity(map.len()),
                            pending_key: None,
                            children: map.iter(),
                        });
                        CloneStep::NextChild
                    }
                },
                CloneStep::NextChild => {
                    let frame = frames
                        .last_mut()
                        .expect("BUG: clone frame stack empty while reading a child");
                    match frame.next_child() {
                        Some(child) => CloneStep::Descend(child),
                        None => {
                            let frame = frames
                                .pop()
                                .expect("BUG: clone frame stack empty on completion");
                            CloneStep::Deliver(frame.finish())
                        }
                    }
                }
                CloneStep::Deliver(value) => match frames.last_mut() {
                    None => return value,
                    Some(frame) => {
                        frame.push(value);
                        CloneStep::NextChild
                    }
                },
            };
        }
    }
}

enum CloneStep<'a> {
    Descend(&'a EvaluateDataValue),
    NextChild,
    Deliver(EvaluateDataValue),
}

enum CloneFrame<'a> {
    List {
        out: Vec<EvaluateDataValue>,
        children: std::slice::Iter<'a, EvaluateDataValue>,
    },
    Map {
        out: IndexMap<String, EvaluateDataValue>,
        pending_key: Option<String>,
        children: indexmap::map::Iter<'a, String, EvaluateDataValue>,
    },
}

impl<'a> CloneFrame<'a> {
    fn next_child(&mut self) -> Option<&'a EvaluateDataValue> {
        match self {
            CloneFrame::List { children, .. } => children.next(),
            CloneFrame::Map {
                pending_key,
                children,
                ..
            } => children.next().map(|(key, child)| {
                *pending_key = Some(key.clone());
                child
            }),
        }
    }

    fn push(&mut self, value: EvaluateDataValue) {
        match self {
            CloneFrame::List { out, .. } => out.push(value),
            CloneFrame::Map {
                out, pending_key, ..
            } => {
                let key = pending_key
                    .take()
                    .expect("BUG: clone map child delivered without its key");
                out.insert(key, value);
            }
        }
    }

    fn finish(self) -> EvaluateDataValue {
        match self {
            CloneFrame::List { out, .. } => EvaluateDataValue::List(out),
            CloneFrame::Map { out, .. } => EvaluateDataValue::Map(out),
        }
    }
}

impl PartialEq for EvaluateDataValue {
    fn eq(&self, other: &Self) -> bool {
        let mut pending: Vec<(&EvaluateDataValue, &EvaluateDataValue)> = vec![(self, other)];
        while let Some((left, right)) = pending.pop() {
            match (left, right) {
                (EvaluateDataValue::Literal(a), EvaluateDataValue::Literal(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (EvaluateDataValue::Boolean(a), EvaluateDataValue::Boolean(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (EvaluateDataValue::List(a), EvaluateDataValue::List(b)) => {
                    if a.len() != b.len() {
                        return false;
                    }
                    pending.extend(a.iter().zip(b.iter()));
                }
                (EvaluateDataValue::Map(a), EvaluateDataValue::Map(b)) => {
                    if a.len() != b.len() {
                        return false;
                    }
                    for (key, value) in a {
                        match b.get(key) {
                            Some(other_value) => pending.push((value, other_value)),
                            None => return false,
                        }
                    }
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for EvaluateDataValue {}

enum DebugTask<'a> {
    Node(&'a EvaluateDataValue, usize),
    Text(&'static str),
    Quoted(&'a str),
    Indent(usize),
}

impl std::fmt::Debug for EvaluateDataValue {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let pretty = f.alternate();
        let mut tasks = vec![DebugTask::Node(self, 0)];
        while let Some(task) = tasks.pop() {
            match task {
                DebugTask::Node(value, level) => {
                    let mut seq = Vec::new();
                    debug_seq(value, level, pretty, &mut seq);
                    tasks.extend(seq.into_iter().rev());
                }
                DebugTask::Text(text) => f.write_str(text)?,
                DebugTask::Quoted(text) => write!(f, "{text:?}")?,
                DebugTask::Indent(level) => write!(f, "{:width$}", "", width = 4 * level)?,
            }
        }
        Ok(())
    }
}

/// Tokens of `value` at nesting `level`, matching the derived `Debug` layout.
fn debug_seq<'a>(
    value: &'a EvaluateDataValue,
    level: usize,
    pretty: bool,
    seq: &mut Vec<DebugTask<'a>>,
) {
    match value {
        EvaluateDataValue::Literal(text) => debug_tuple(seq, level, pretty, "Literal", |out, _| {
            out.push(DebugTask::Quoted(text))
        }),
        EvaluateDataValue::Boolean(b) => debug_tuple(seq, level, pretty, "Boolean", |out, _| {
            out.push(DebugTask::Text(if *b { "true" } else { "false" }))
        }),
        EvaluateDataValue::Map(map) => {
            debug_tuple(seq, level, pretty, "Map", |out, field_level| {
                if map.is_empty() {
                    out.push(DebugTask::Text("{}"));
                } else if pretty {
                    out.push(DebugTask::Text("{\n"));
                    for (key, child) in map {
                        out.push(DebugTask::Indent(field_level + 1));
                        out.push(DebugTask::Quoted(key));
                        out.push(DebugTask::Text(": "));
                        out.push(DebugTask::Node(child, field_level + 1));
                        out.push(DebugTask::Text(",\n"));
                    }
                    out.push(DebugTask::Indent(field_level));
                    out.push(DebugTask::Text("}"));
                } else {
                    out.push(DebugTask::Text("{"));
                    for (index, (key, child)) in map.iter().enumerate() {
                        if index > 0 {
                            out.push(DebugTask::Text(", "));
                        }
                        out.push(DebugTask::Quoted(key));
                        out.push(DebugTask::Text(": "));
                        out.push(DebugTask::Node(child, field_level));
                    }
                    out.push(DebugTask::Text("}"));
                }
            })
        }
        EvaluateDataValue::List(items) => {
            debug_tuple(seq, level, pretty, "List", |out, field_level| {
                if items.is_empty() {
                    out.push(DebugTask::Text("[]"));
                } else if pretty {
                    out.push(DebugTask::Text("[\n"));
                    for child in items {
                        out.push(DebugTask::Indent(field_level + 1));
                        out.push(DebugTask::Node(child, field_level + 1));
                        out.push(DebugTask::Text(",\n"));
                    }
                    out.push(DebugTask::Indent(field_level));
                    out.push(DebugTask::Text("]"));
                } else {
                    out.push(DebugTask::Text("["));
                    for (index, child) in items.iter().enumerate() {
                        if index > 0 {
                            out.push(DebugTask::Text(", "));
                        }
                        out.push(DebugTask::Node(child, field_level));
                    }
                    out.push(DebugTask::Text("]"));
                }
            })
        }
    }
}

/// `Name(field)` with the field's tokens at `field_level`; pretty mode puts it on its own line.
fn debug_tuple<'a>(
    seq: &mut Vec<DebugTask<'a>>,
    level: usize,
    pretty: bool,
    name: &'static str,
    field: impl FnOnce(&mut Vec<DebugTask<'a>>, usize),
) {
    seq.push(DebugTask::Text(name));
    if pretty {
        seq.push(DebugTask::Text("(\n"));
        seq.push(DebugTask::Indent(level + 1));
        field(seq, level + 1);
        seq.push(DebugTask::Text(",\n"));
        seq.push(DebugTask::Indent(level));
        seq.push(DebugTask::Text(")"));
    } else {
        seq.push(DebugTask::Text("("));
        field(seq, level);
        seq.push(DebugTask::Text(")"));
    }
}

impl From<bool> for EvaluateDataValue {
    fn from(value: bool) -> Self {
        Self::Boolean(value)
    }
}

impl From<String> for EvaluateDataValue {
    fn from(value: String) -> Self {
        Self::Literal(value)
    }
}

impl From<&str> for EvaluateDataValue {
    fn from(value: &str) -> Self {
        Self::Literal(value.to_string())
    }
}

fn reject_case_insensitive_duplicates<'a>(
    keys: impl IntoIterator<Item = &'a str>,
    describe: impl Fn(&str) -> String,
) -> Result<(), Error> {
    let mut seen = HashSet::new();
    for key in keys {
        let canonical = ascii_lowercase_logical_name(key.to_string());
        if !seen.insert(canonical.clone()) {
            return Err(Error::request(
                describe(&canonical),
                Some("Keys are case-insensitive; remove the duplicate"),
            ));
        }
    }
    Ok(())
}

/// Top-level run-data entries from a host walker. Keys differing only in case: request Error.
pub fn evaluate_data_from_entries(
    entries: Vec<(String, EvaluateDataValue)>,
) -> Result<IndexMap<String, EvaluateDataValue>, Error> {
    reject_case_insensitive_duplicates(entries.iter().map(|(k, _)| k.as_str()), |k| {
        format!("Duplicate data key '{k}'")
    })?;
    Ok(entries.into_iter().collect())
}

/// Nested object entries from a host walker. Keys differing only in case: request Error.
pub fn evaluate_data_map_from_entries(
    entries: Vec<(String, EvaluateDataValue)>,
) -> Result<EvaluateDataValue, Error> {
    reject_case_insensitive_duplicates(entries.iter().map(|(k, _)| k.as_str()), |k| {
        format!("Duplicate object key '{k}'")
    })?;
    Ok(EvaluateDataValue::Map(entries.into_iter().collect()))
}

/// Host list item that is null (JSON `null`, JS `null` / `undefined`, Elixir `nil`).
/// A list has no unsupplied row, so this is a request Error, never an omitted item.
/// `position` is 1-based within its list.
pub fn evaluate_data_null_list_item(position: usize) -> Error {
    Error::request(
        format!("list item {position} is null"),
        Some("remove the item or supply a value"),
    )
}

/// Attribute a walker error to its top-level data key unless already attributed.
pub fn attribute_evaluate_data_error(error: Error, key: &str) -> Error {
    if error.related_data().is_some() {
        error
    } else {
        error.with_related_data(key)
    }
}

pub fn parse_data_value(
    input: &EvaluateDataValue,
    lemma_type: &Arc<LemmaType>,
    source: &Source,
    unit_index: &UnitIndex,
    named_types: &IndexMap<String, Arc<LemmaType>>,
) -> Result<TypedLiteral, Error> {
    let mut frames: Vec<ListParseFrame<'_>> = Vec::new();
    let mut step = ParseStep::Parse(input, Arc::clone(lemma_type));
    loop {
        step = match step {
            ParseStep::Parse(value, ty) => {
                match parse_node(value, &ty, source, unit_index, named_types)? {
                    ParseNode::Literal(literal) => ParseStep::Deliver(literal),
                    ParseNode::List {
                        rows,
                        lemma_type,
                        element_type,
                    } => {
                        frames.push(ListParseFrame {
                            rows: rows.iter(),
                            lemma_type,
                            element_type,
                            converted: Vec::with_capacity(rows.len()),
                        });
                        ParseStep::NextChild
                    }
                }
            }
            ParseStep::NextChild => {
                let frame = frames
                    .last_mut()
                    .expect("BUG: list parse frame stack empty while reading a child");
                match frame.rows.next() {
                    Some(child) => ParseStep::Parse(child, Arc::clone(&frame.element_type)),
                    None => {
                        let frame = frames
                            .pop()
                            .expect("BUG: list parse frame stack empty on completion");
                        ParseStep::Deliver(TypedLiteral {
                            value: ValueKind::List(frame.converted.into()),
                            lemma_type: frame.lemma_type,
                        })
                    }
                }
            }
            ParseStep::Deliver(literal) => match frames.last_mut() {
                None => return Ok(literal),
                Some(frame) => {
                    frame.converted.push(literal);
                    ParseStep::NextChild
                }
            },
        };
    }
}

enum ParseStep<'a> {
    Parse(&'a EvaluateDataValue, Arc<LemmaType>),
    NextChild,
    Deliver(TypedLiteral),
}

struct ListParseFrame<'a> {
    rows: std::slice::Iter<'a, EvaluateDataValue>,
    lemma_type: Arc<LemmaType>,
    element_type: Arc<LemmaType>,
    converted: Vec<TypedLiteral>,
}

enum ParseNode<'a> {
    Literal(TypedLiteral),
    List {
        rows: &'a [EvaluateDataValue],
        lemma_type: Arc<LemmaType>,
        element_type: Arc<LemmaType>,
    },
}

/// Shape mismatches are request Errors from `evaluate_data_shape_error`, checked before parsing.
/// The mismatch panics below are therefore unreachable.
fn parse_node<'a>(
    input: &'a EvaluateDataValue,
    lemma_type: &Arc<LemmaType>,
    source: &Source,
    unit_index: &UnitIndex,
    named_types: &IndexMap<String, Arc<LemmaType>>,
) -> Result<ParseNode<'a>, Error> {
    let type_spec = &lemma_type.specifications;

    let (kind, binding_unit) = match (input, type_spec) {
        (EvaluateDataValue::Literal(s), _) => {
            return parse_literal(s, lemma_type, source, unit_index, named_types)
                .map(ParseNode::Literal);
        }
        (EvaluateDataValue::Boolean(b), TypeSpecification::Boolean { .. }) => {
            (ValueKind::Boolean(*b), None)
        }
        (EvaluateDataValue::Boolean(_), _) => {
            panic!("BUG: boolean overlay on non-boolean type is a request shape error, not parse")
        }
        (EvaluateDataValue::Map(map), TypeSpecification::Measure { .. })
        | (EvaluateDataValue::Map(map), TypeSpecification::Ratio { .. }) => {
            let (magnitude, unit) = single_unit_literal_map(map).expect(
                "BUG: measure/ratio map overlay is a request shape error unless it is a single-unit Literal",
            );
            return parse_literal(
                &format!("{magnitude} {unit}"),
                lemma_type,
                source,
                unit_index,
                named_types,
            )
            .map(ParseNode::Literal);
        }
        (EvaluateDataValue::Map(_), _) => {
            panic!("BUG: map overlay on this type is a request shape error, not parse")
        }
        (EvaluateDataValue::List(rows), TypeSpecification::List { .. }) => {
            return Ok(ParseNode::List {
                rows: rows.as_slice(),
                lemma_type: Arc::clone(lemma_type),
                element_type: Arc::clone(lemma_type.list_element_lemma_type()),
            });
        }
        (EvaluateDataValue::List(_), _) => {
            panic!("BUG: list overlay on this type is a request shape error, not parse")
        }
    };

    Ok(ParseNode::Literal(typed_literal_with_binding_unit(
        kind,
        binding_unit,
        lemma_type,
    )))
}

fn parse_literal(
    text: &str,
    lemma_type: &Arc<LemmaType>,
    source: &Source,
    unit_index: &UnitIndex,
    named_types: &IndexMap<String, Arc<LemmaType>>,
) -> Result<TypedLiteral, Error> {
    let parsed = parse_value_from_string(text, &lemma_type.specifications, source)?;
    typed_literal_from_parsed(&parsed, lemma_type, unit_index, named_types)
        .map_err(|msg| Error::validation(msg, Some(source.clone()), None::<String>))
}

/// Resolve a unit the caller actually wrote to a bare declared name.
///
/// Qualified paths go through [`UnitIndex::resolve_with_named_types`]. Bare names
/// accepted only when this data type (or range element) declares that exact name.
/// Never invents a unit the caller did not pass.
fn single_unit_literal_map(map: &IndexMap<String, EvaluateDataValue>) -> Option<(&str, &str)> {
    if map.len() != 1 {
        return None;
    }
    let (unit, value) = map.iter().next()?;
    match value {
        EvaluateDataValue::Literal(magnitude) => Some((magnitude.as_str(), unit.as_str())),
        _ => None,
    }
}

enum ShapeCheck<'a> {
    Accepts,
    Mismatch(String),
    Rows {
        rows: &'a [EvaluateDataValue],
        element: &'a LemmaType,
    },
}

fn shape_check<'a>(input: &'a EvaluateDataValue, lemma_type: &'a LemmaType) -> ShapeCheck<'a> {
    let type_spec = &lemma_type.specifications;
    match (input, type_spec) {
        (EvaluateDataValue::Literal(_), TypeSpecification::List { .. }) => ShapeCheck::Mismatch(
            format!("literal overlay is not valid for list data ({type_spec})"),
        ),
        (EvaluateDataValue::Literal(_), _) => ShapeCheck::Accepts,
        (EvaluateDataValue::Boolean(_), TypeSpecification::Boolean { .. }) => ShapeCheck::Accepts,
        (EvaluateDataValue::Boolean(_), _) => ShapeCheck::Mismatch(format!(
            "boolean input is only valid for boolean data, not {type_spec}"
        )),
        (
            EvaluateDataValue::Map(map),
            TypeSpecification::Measure { .. } | TypeSpecification::Ratio { .. },
        ) => {
            if single_unit_literal_map(map).is_some() {
                ShapeCheck::Accepts
            } else {
                ShapeCheck::Mismatch(
                    "measure and ratio data must be a convenience string or a single-unit map"
                        .to_string(),
                )
            }
        }
        (EvaluateDataValue::Map(_), _) => ShapeCheck::Mismatch(format!(
            "object overlay is only valid for measure or ratio data, not {type_spec}"
        )),
        (EvaluateDataValue::List(rows), TypeSpecification::List { .. }) => ShapeCheck::Rows {
            rows: rows.as_slice(),
            element: lemma_type.list_element_lemma_type().as_ref(),
        },
        (EvaluateDataValue::List(_), _) => ShapeCheck::Mismatch(format!(
            "array overlay is not valid for scalar data ({type_spec})"
        )),
    }
}

struct ShapeFrame<'a> {
    rows: std::slice::Iter<'a, EvaluateDataValue>,
    element: &'a LemmaType,
    position: usize,
}

/// First shape mismatch in `input` against `lemma_type`, at any list depth. `None` if every
/// value matches the type its parse node will use. List items are reported by 1-based position.
fn evaluate_data_shape_error(input: &EvaluateDataValue, lemma_type: &LemmaType) -> Option<String> {
    let mut frames: Vec<ShapeFrame<'_>> = Vec::new();
    let mut pending = Some((input, lemma_type));
    loop {
        if let Some((value, ty)) = pending.take() {
            match shape_check(value, ty) {
                ShapeCheck::Accepts => {}
                ShapeCheck::Mismatch(message) => return Some(item_path_message(&frames, message)),
                ShapeCheck::Rows { rows, element } => frames.push(ShapeFrame {
                    rows: rows.iter(),
                    element,
                    position: 0,
                }),
            }
        }
        let frame = frames.last_mut()?;
        match frame.rows.next() {
            Some(child) => {
                frame.position += 1;
                pending = Some((child, frame.element));
            }
            None => {
                frames.pop();
            }
        }
    }
}

fn item_path_message(frames: &[ShapeFrame<'_>], message: String) -> String {
    if frames.is_empty() {
        return message;
    }
    let positions: Vec<String> = frames.iter().map(|f| f.position.to_string()).collect();
    format!("list item {}: {message}", positions.join(", item "))
}

/// User-provided data values resolved against a plan's type declarations.
///
/// Lightweight and cheap to construct — no plan cloning required. The
/// [`ExecutionPlan`] stays immutable; callers pass `(&ExecutionPlan, &EvaluateData)`
/// to evaluation and show paths.
#[derive(Debug, Clone, Default)]
pub struct EvaluateData {
    /// Caller bindings by plan data slot, in caller order: successful literals or Veto
    /// (bad override) per Data.
    pub bindings: IndexMap<usize, OperationResult>,
    /// Values supplied for fields of instances: `uses` instances (`i.x`, `i.j.x`) and
    /// rows (`staff.1.salary`, `i.staff.2.x`).
    pub(crate) supplied: Supplied,
    /// Input keys that did not match any plan Data (including Import aliases).
    pub ignored_unknown: Vec<String>,
}

impl EvaluateData {
    /// Parse and validate caller-supplied values against the plan's data declarations.
    ///
    /// Unknown keys and Import aliases are ignored (recorded in [`Self::ignored_unknown`]).
    /// Parse, constraint, options, decimals, and input-oversize failures bind that Data
    /// as [`OperationResult::Veto`]; evaluation still runs. Duplicate canonical keys Error.
    pub fn resolve(
        plan: &ExecutionPlan,
        raw_values: IndexMap<String, EvaluateDataValue>,
        limits: &ResourceLimits,
    ) -> Result<Self, Error> {
        Self::resolve_level(plan, raw_values, limits, ListLevel::Top)
    }

    fn resolve_level(
        plan: &ExecutionPlan,
        raw_values: IndexMap<String, EvaluateDataValue>,
        limits: &ResourceLimits,
        level: ListLevel,
    ) -> Result<Self, Error> {
        reject_whole_list_with_row_keys(plan, &raw_values)?;
        match run_resolve(ResolveFrame::Level(LevelFrame::new(
            plan, plan, None, raw_values, limits, level,
        )))? {
            ResolveOutput::Level(evaluate_data) => Ok(evaluate_data),
            ResolveOutput::Binding(..) => {
                panic!("BUG: root level frame returned a list binding")
            }
        }
    }
}

enum ResolveOutput {
    Level(EvaluateData),
    /// A list value, with the values supplied for fields of instances inside its rows.
    Binding(OperationResult, Supplied),
}

enum ResolveStep<'a> {
    Call(Box<ResolveFrame<'a>>),
    Return(ResolveOutput),
}

enum ResolveFrame<'a> {
    Level(LevelFrame<'a>),
    List(ListFrame<'a>),
}

impl<'a> ResolveFrame<'a> {
    fn resume(&mut self, input: Option<ResolveOutput>) -> Result<ResolveStep<'a>, Error> {
        match self {
            ResolveFrame::Level(frame) => frame.resume(input),
            ResolveFrame::List(frame) => frame.resume(input),
        }
    }
}

fn run_resolve(root: ResolveFrame<'_>) -> Result<ResolveOutput, Error> {
    let mut frames = vec![root];
    let mut input = None;
    loop {
        let frame = frames.last_mut().expect("BUG: resolve frame stack empty");
        match frame.resume(input.take())? {
            ResolveStep::Call(child) => frames.push(*child),
            ResolveStep::Return(output) => {
                frames.pop();
                if frames.is_empty() {
                    return Ok(output);
                }
                input = Some(output);
            }
        }
    }
}

/// Cells of value lists: holding row, data slot and 1-based row number.
type PatchedCells = HashSet<(Option<InstanceKey>, usize, usize)>;

/// The request error for a key that supplies a field something writes (rule 3).
fn sealed(name: &str) -> Error {
    Error::request(
        format!("data '{name}' is sealed by `uses -> with` and cannot be supplied at evaluate"),
        Some("remove this key, or change the `uses` binding if the value should be caller-owned data"),
    )
    .with_related_data(name.to_string())
}

/// One level of run data: its entries in caller order. A list entry suspends the level
/// until its rows are resolved.
struct LevelFrame<'a> {
    plan: &'a ExecutionPlan,
    /// The plan of the request: what its plans write is read from it.
    root: &'a ExecutionPlan,
    /// Evaluation-data key of the run-data row this level writes (`items.1`); `None`
    /// for the request's plan.
    row_key: Option<Arc<str>>,
    /// What the list of the run-data row this level writes writes on every row of it
    /// (rule 2): those fields cannot be supplied.
    row_writes: Option<Arc<RowInstance>>,
    /// The instance of the `uses` that list names, where what is written on it is read.
    row_uses: Option<InstanceKey>,
    limits: &'a ResourceLimits,
    level: ListLevel,
    entries: indexmap::map::IntoIter<String, EvaluateDataValue>,
    seen_canonical: HashSet<String>,
    /// The instances the global slots of this level's plan read: built for the first key
    /// that names a field of a `uses` instance, then reused for the level.
    globals: Option<Box<RequestGlobals>>,
    evaluate_data: EvaluateData,
    /// Cells of value lists dotted keys of this level supplied: built for the first.
    patched_cells: Option<Box<PatchedCells>>,
    awaiting: Option<AwaitBinding>,
    /// List fields of instances one key supplies, still to resolve, last first: one per
    /// body of a `uses … -> effective` slot that has the field.
    queued_lists: Vec<QueuedList<'a>>,
}

/// A list field of an instance a key supplies, resolved against the instance's spec.
struct QueuedList<'a> {
    instance: InstanceKey,
    slot: usize,
    template: &'a ExecutionPlan,
    field: &'a DataPath,
    list_key: String,
    name: String,
    raw_value: EvaluateDataValue,
}

/// Where a suspended level frame puts the list a nested list frame returns: a data slot
/// of the plan, or a field of an instance.
enum AwaitBinding {
    Data { slot: usize },
    Field { instance: InstanceKey, slot: usize },
}

impl<'a> LevelFrame<'a> {
    fn new(
        plan: &'a ExecutionPlan,
        root: &'a ExecutionPlan,
        row_key: Option<Arc<str>>,
        raw_values: IndexMap<String, EvaluateDataValue>,
        limits: &'a ResourceLimits,
        level: ListLevel,
    ) -> Self {
        let capacity = raw_values.len();
        Self {
            plan,
            root,
            row_key,
            row_writes: None,
            row_uses: None,
            limits,
            level,
            entries: raw_values.into_iter(),
            seen_canonical: HashSet::with_capacity(capacity),
            globals: None,
            evaluate_data: EvaluateData {
                bindings: IndexMap::with_capacity(capacity),
                ..EvaluateData::default()
            },
            patched_cells: None,
            awaiting: None,
            queued_lists: Vec::new(),
        }
    }

    fn resume(&mut self, input: Option<ResolveOutput>) -> Result<ResolveStep<'a>, Error> {
        match (self.awaiting.take(), input) {
            (None, None) => {}
            (Some(AwaitBinding::Data { slot }), Some(ResolveOutput::Binding(binding, rows))) => {
                self.evaluate_data.bindings.insert(slot, binding);
                self.evaluate_data.supplied.extend(rows);
            }
            (
                Some(AwaitBinding::Field { instance, slot }),
                Some(ResolveOutput::Binding(binding, rows)),
            ) => {
                // The rows are the instance's: what is supplied inside them is too.
                self.evaluate_data.supplied.extend(rows.under(&instance));
                self.evaluate_data.supplied.insert(instance, slot, binding);
            }
            _ => panic!("BUG: level frame resumed with an unexpected output"),
        }
        self.advance()
    }

    /// The list frame of the next queued list field, if any.
    fn next_queued_list(&mut self) -> Option<ResolveStep<'a>> {
        let queued = self.queued_lists.pop()?;
        self.awaiting = Some(AwaitBinding::Field {
            instance: queued.instance.clone(),
            slot: queued.slot,
        });
        Some(ResolveStep::Call(Box::new(ResolveFrame::List(ListFrame {
            plan: queued.template,
            root: self.root,
            path: queued.field,
            list_key: queued.list_key,
            under: self.row_key.clone(),
            name: queued.name,
            holder: Some(queued.instance.clone()),
            supplied: Supplied::default(),
            limits: self.limits,
            level: self.level,
            raw_value: Some(queued.raw_value),
            rows: None,
        }))))
    }

    fn advance(&mut self) -> Result<ResolveStep<'a>, Error> {
        if let Some(step) = self.next_queued_list() {
            return Ok(step);
        }
        let plan = self.plan;
        let limits = self.limits;
        let level = self.level;
        let evaluate_data = &mut self.evaluate_data;
        let seen_canonical = &mut self.seen_canonical;
        let globals = &mut self.globals;

        for (name, raw_value) in self.entries.by_ref() {
            let canonical = canonical_logical_name(&name);
            if seen_canonical.contains(canonical.as_ref()) {
                let canonical = canonical.into_owned();
                return Err(Error::request(
                    format!("Duplicate data key '{canonical}'"),
                    Some("Data keys are case-insensitive; remove the duplicate"),
                )
                .with_related_data(name));
            }
            seen_canonical.insert(canonical.to_string());

            let Some((slot, data_path, data_definition)) =
                resolve_evaluate_data_target(plan, &canonical)
            else {
                let mut fields = Vec::new();
                let mut cells = Vec::new();
                let globals: &RequestGlobals =
                    globals.get_or_insert_with(|| Box::new(plan.request_globals()));
                for lookup in resolve_row_field_keys(plan, globals, &canonical, Vec::new()) {
                    match lookup {
                        RowKeyLookup::Field(row_field) => fields.push(row_field),
                        RowKeyLookup::Cell(cell) => cells.push(cell),
                        RowKeyLookup::Unknown => {}
                        RowKeyLookup::Invalid(error) => return Err(error.with_related_data(name)),
                    }
                }
                if fields
                    .iter()
                    .any(|field| matches!(field.definition, DataDefinition::Import { .. }))
                {
                    if matches!(
                        raw_value,
                        EvaluateDataValue::Map(_) | EvaluateDataValue::List(_)
                    ) {
                        return Err(Error::request(
                            format!(
                                "data '{name}': '{name}' is a uses alias; objects and arrays are not a nesting level"
                            ),
                            Some(format!("bind fields with dotted keys, e.g. '{name}.<field>'")),
                        )
                        .with_related_data(name));
                    }
                    fields
                        .retain(|field| !matches!(field.definition, DataDefinition::Import { .. }));
                }
                if fields.is_empty() && cells.is_empty() {
                    evaluate_data.ignored_unknown.push(name);
                    continue;
                }
                // One field, or one per body of a `uses … -> effective` slot that has it.
                let mut lists = Vec::new();
                for field in fields {
                    // At a run-data row, what is written on the `uses` its list names
                    // at the same path is written on the row (rule 2).
                    let by_list = self.row_uses.as_ref().is_some_and(|uses| {
                        crate::evaluation::lookup::list_writes_field(
                            uses,
                            Some(&field.key),
                            field.template,
                            field.slot,
                            &self.root.writes_by_spec,
                            &self.root.identity,
                        )
                    });
                    if field.written || by_list {
                        return Err(sealed(&name));
                    }
                    if let Some(list) = field.keyed_list.clone() {
                        evaluate_data.supplied.key_supplied(list.0, list.1);
                    }
                    if matches!(field.definition, DataDefinition::InstanceList { .. }) {
                        // A list a plan writes a row of through a path cannot be replaced.
                        // So can a list a plan fills with copies (`-> with items: a, b`).
                        if crate::evaluation::lookup::writes_rows_above(
                            Some(&field.key),
                            field.field,
                            &plan.writes_by_spec,
                            &plan.identity,
                        ) || crate::evaluation::lookup::list_above(
                            Some(&field.key),
                            field.field,
                            &plan.writes_by_spec,
                            &plan.identity,
                        )
                        .is_some()
                        {
                            return Err(sealed(&name));
                        }
                        lists.push(field);
                        continue;
                    }
                    let type_arc = Arc::clone(
                        field
                            .definition
                            .resolved_type_arc()
                            .expect("BUG: a field of an instance is typed data"),
                    );
                    let binding = resolve_scalar_binding(
                        field.template,
                        &name,
                        &canonical,
                        &raw_value,
                        &type_arc,
                        field.definition.source(),
                        limits,
                    )?;
                    evaluate_data
                        .supplied
                        .insert(field.key, field.slot, binding);
                }
                for field in lists {
                    self.queued_lists.push(QueuedList {
                        instance: field.key,
                        slot: field.slot,
                        template: field.template,
                        field: field.field,
                        list_key: canonical.to_string(),
                        name: name.clone(),
                        raw_value: raw_value.clone(),
                    });
                }
                // One cell, or one per body of a `uses … -> effective` slot that has the
                // list.
                for cell in cells {
                    bind_value_cell(
                        evaluate_data,
                        self.patched_cells.get_or_insert_with(Box::default),
                        &name,
                        &canonical,
                        &raw_value,
                        cell,
                        limits,
                    )?;
                }
                if !self.queued_lists.is_empty() {
                    break;
                }
                continue;
            };

            let written_by_list = !matches!(data_definition, DataDefinition::Import { .. })
                && self.row_uses.as_ref().is_some_and(|uses| {
                    crate::evaluation::lookup::list_writes_field(
                        uses,
                        None,
                        plan,
                        slot,
                        &self.root.writes_by_spec,
                        &self.root.identity,
                    )
                });
            if data_definition.is_bound() || written_by_list {
                return Err(sealed(&name));
            }

            let data_source = data_definition.source();
            let type_arc = match data_definition {
                DataDefinition::TypeDeclaration { resolved_type, .. }
                | DataDefinition::Value { resolved_type, .. }
                | DataDefinition::Reference { resolved_type, .. } => Arc::clone(resolved_type),
                DataDefinition::Import { .. } => {
                    if matches!(
                        raw_value,
                        EvaluateDataValue::Map(_) | EvaluateDataValue::List(_)
                    ) {
                        return Err(Error::request(
                            format!(
                                "data '{name}': '{name}' is a uses alias; objects and arrays are not a nesting level"
                            ),
                            Some(format!("bind fields with dotted keys, e.g. '{name}.<field>'")),
                        )
                        .with_related_data(name));
                    }
                    evaluate_data.ignored_unknown.push(name);
                    continue;
                }
                DataDefinition::InstanceList { .. } => {
                    self.awaiting = Some(AwaitBinding::Data { slot });
                    return Ok(ResolveStep::Call(Box::new(ResolveFrame::List(ListFrame {
                        plan,
                        root: self.root,
                        path: data_path,
                        list_key: data_path.input_key(),
                        under: self.row_key.clone(),
                        name,
                        holder: None,
                        supplied: Supplied::default(),
                        limits,
                        level,
                        raw_value: Some(raw_value),
                        rows: None,
                    }))));
                }
            };

            let binding = resolve_scalar_binding(
                plan,
                &name,
                &canonical,
                &raw_value,
                &type_arc,
                data_source,
                limits,
            )?;
            evaluate_data.bindings.insert(slot, binding);
        }

        if let Some(step) = self.next_queued_list() {
            return Ok(step);
        }
        Ok(ResolveStep::Return(ResolveOutput::Level(std::mem::take(
            &mut self.evaluate_data,
        ))))
    }
}

/// Bind run-data value `raw_value` for the dotted key `name` to one cell of a value
/// list: the list the request holds so far, or the rows the spec writes, with that row
/// replaced. A bad value vetoes the list.
fn bind_value_cell(
    evaluate_data: &mut EvaluateData,
    patched: &mut PatchedCells,
    name: &str,
    canonical: &str,
    raw_value: &EvaluateDataValue,
    cell: ValueCell<'_>,
    limits: &ResourceLimits,
) -> Result<(), Error> {
    if !patched.insert((cell.holder.clone(), cell.slot, cell.number)) {
        return Err(Error::request(
            format!("data '{name}' supplies a row another key supplies"),
            Some(format!("supply row {} of the list once", cell.number)),
        )
        .with_related_data(name.to_string()));
    }
    let list_type = cell
        .definition
        .resolved_type_arc()
        .expect("BUG: a value list is typed data");
    let element = list_type.list_element_lemma_type();
    let replacement = resolve_scalar_binding(
        cell.template,
        name,
        canonical,
        raw_value,
        element,
        cell.definition.source(),
        limits,
    )?;
    let supplied = match &cell.holder {
        None => evaluate_data.bindings.get(&cell.slot),
        Some(instance) => evaluate_data.supplied.get(instance, cell.slot),
    };
    let binding = match (supplied, &replacement) {
        (Some(veto @ OperationResult::Veto(_)), _) => veto.clone(),
        (_, OperationResult::Veto(_)) => replacement,
        (supplied, OperationResult::Value(bound)) => {
            let mut rows = match supplied.and_then(OperationResult::value) {
                Some(list) => value_list_rows(&list.value),
                None => cell.written_rows(),
            };
            rows[cell.number - 1] = typed_literal_from_bound(bound, element);
            let list = LiteralValue::new(ValueKind::List(rows.into()));
            match validate_value_against_type(
                list_type,
                &list,
                cell.template.expression_unit_index(),
                None,
            ) {
                Ok(()) => OperationResult::from_literal(list),
                Err(message) => OperationResult::Veto(VetoType::computation(
                    list_type.data_veto_message(canonical, &message),
                )),
            }
        }
    };
    match cell.holder {
        None => {
            evaluate_data.bindings.insert(cell.slot, binding);
        }
        Some(instance) => evaluate_data.supplied.insert(instance, cell.slot, binding),
    }
    Ok(())
}

/// The rows of value list `value`.
fn value_list_rows(value: &ValueKind) -> Vec<TypedLiteral> {
    let ValueKind::List(rows) = value else {
        panic!("BUG: value list data holds {value:?}");
    };
    rows.values().to_vec()
}

/// One caller value against its slot type: parse, size-check and validate it. The
/// result to bind — the parsed value or a veto for a bad overlay; structural
/// failures (shape, too many rows) are request errors.
fn resolve_scalar_binding(
    plan: &ExecutionPlan,
    name: &str,
    input_key: &str,
    raw_value: &EvaluateDataValue,
    type_arc: &Arc<LemmaType>,
    data_source: &Source,
    limits: &ResourceLimits,
) -> Result<OperationResult, Error> {
    if raw_value.is_empty() && type_arc.empty_runtime_input_vetoes() {
        return Ok(OperationResult::Veto(VetoType::computation(format!(
            "Data {} cannot be empty.",
            type_arc.label_for_data_input(input_key)
        ))));
    }

    if let Some(message) = evaluate_data_shape_error(raw_value, type_arc) {
        return Err(Error::request(
            format!("data '{name}': {message}"),
            Some(format!("fix the overlay for '{name}'")),
        )
        .with_related_data(name));
    }

    let typed = match parse_data_value(
        raw_value,
        type_arc,
        data_source,
        plan.expression_unit_index(),
        &plan.resolved_types.resolved,
    ) {
        Ok(value) => value,
        Err(error) => {
            return Ok(OperationResult::Veto(VetoType::computation(
                type_arc.data_veto_message(input_key, error.message()),
            )));
        }
    };

    if let ValueKind::List(rows) = &typed.value {
        if rows.len() > limits.max_list_rows {
            return Err(Error::request(
                format!(
                    "data '{name}' has {} rows, over max_list_rows {}",
                    rows.len(),
                    limits.max_list_rows
                ),
                Some("reduce the list size or raise max_list_rows".to_string()),
            )
            .with_related_data(name));
        }
    }

    let literal_value = LiteralValue {
        value: typed.value.clone(),
    };
    let oversize = match &typed.value {
        ValueKind::List(items) => items
            .iter()
            .position(|item| item.byte_size() > limits.max_data_value_bytes)
            .map(|index| {
                format!(
                    "Data {} list item {} exceeds the size limit.",
                    type_arc.label_for_data_input(input_key),
                    index + 1
                )
            }),
        _ => (literal_value.byte_size() > limits.max_data_value_bytes).then(|| {
            format!(
                "Data {} exceeds the size limit.",
                type_arc.label_for_data_input(input_key)
            )
        }),
    };
    if let Some(reason) = oversize {
        return Ok(OperationResult::Veto(VetoType::computation(reason)));
    }

    if let Err(message) = validate_value_against_type(
        typed.lemma_type.as_ref(),
        &literal_value,
        plan.expression_unit_index(),
        None,
    ) {
        return Ok(OperationResult::Veto(VetoType::computation(
            type_arc.data_veto_message(input_key, &message),
        )));
    }

    Ok(OperationResult::from_bound(BoundValueKind {
        value: typed.value.clone(),
        unit: typed.lemma_type.unit().map(std::sync::Arc::from),
        instance_factors: None,
    }))
}

/// Plan data slot and path matched by `input_key`: local data or data of a flattened
/// import. Fields of spec-written rows (`staff.1.salary`) are not plan data; they
/// resolve through [`resolve_row_field_key`].
fn resolve_evaluate_data_target<'a>(
    plan: &'a ExecutionPlan,
    key: &str,
) -> Option<(usize, &'a DataPath, &'a DataDefinition)> {
    let path = plan.input_key_index.get(key)?;
    let (slot, path, definition) = plan
        .data
        .get_full(path)
        .unwrap_or_else(|| panic!("BUG: indexed input '{key}' has no data definition"));
    Some((slot, path, definition))
}

/// A stored list as a row reads it: the row holding it (`None` for the plan) and its path.
type ListAddress = (Option<InstanceKey>, DataPath);

/// A dotted key naming one field of a row the plan holds: a field of a `uses` row
/// (`i.x`, `i.j.x`) or of a spec-written list row (`staff.2.salary`, `i.staff.1.x`).
struct RowFieldKey<'a> {
    /// The row as evaluation reads it.
    key: InstanceKey,
    template: &'a ExecutionPlan,
    slot: usize,
    field: &'a DataPath,
    definition: &'a DataDefinition,
    /// The instance writes the field: it cannot be supplied (rule 3).
    written: bool,
    /// The stored list whose index the field changes: set when the instance is a row of
    /// that list and the field is one of its key fields.
    keyed_list: Option<ListAddress>,
    /// Every list the key steps through a row of, with its dotted key.
    lists: Vec<(ListAddress, String)>,
}

/// A dotted key naming one row of a value list (`fares.2`, `staff.1.tags.2`).
struct ValueCell<'a> {
    /// The row holding the list; `None` for a list of the level's plan.
    holder: Option<InstanceKey>,
    template: &'a ExecutionPlan,
    slot: usize,
    definition: &'a DataDefinition,
    /// Row of the list, 1-based.
    number: usize,
    /// The list, and every list the key steps through a row of, with its dotted key.
    lists: Vec<(ListAddress, String)>,
}

impl ValueCell<'_> {
    /// The rows the spec writes in the list.
    fn written_rows(&self) -> Vec<TypedLiteral> {
        written_value_rows(self.definition)
    }
}

/// The rows a spec writes in value list `definition`; none for a list without rows.
fn written_value_rows(definition: &DataDefinition) -> Vec<TypedLiteral> {
    match definition.bound_value() {
        Some(bound) => value_list_rows(&bound.value),
        None => definition
            .value()
            .map(|literal| value_list_rows(&literal.value))
            .unwrap_or_default(),
    }
}

/// Whether `definition` is a list of values: a list whose rows are no instances.
fn is_value_list(definition: &DataDefinition) -> bool {
    match definition {
        DataDefinition::Value { resolved_type, .. }
        | DataDefinition::TypeDeclaration { resolved_type, .. }
        | DataDefinition::Reference { resolved_type, .. } => resolved_type.is_list(),
        DataDefinition::InstanceList { .. } | DataDefinition::Import { .. } => false,
    }
}

enum RowKeyLookup<'a> {
    Field(RowFieldKey<'a>),
    Cell(ValueCell<'a>),
    /// No row field of the plan: an ignorable key.
    Unknown,
    /// A key under a list that names no row or field of it: the caller addressed a row
    /// that is not there, or a field those rows do not have.
    Invalid(Error),
}

/// Bodies chosen for `uses … -> effective` slots while resolving one key: the slot's
/// holder (`None` for the plan), the slot, and the body read there.
pub(crate) type BodyChoice = Vec<(Option<InstanceKey>, DataPath, Arc<RowInstance>)>;

/// A `-> effective` slot a key walk reached without a chosen body: its holder, the
/// slot, and the bodies it can read.
struct BodyFork {
    holder: Option<InstanceKey>,
    slot: DataPath,
    bodies: Vec<Arc<RowInstance>>,
}

/// Every field the dotted key `key` names: one per body a `uses … -> effective` slot on
/// its path can select (a body without the field contributes `Unknown`).
/// Whether the `uses` a list names, `uses`, writes the dotted row field `key` (`b.d`) of
/// rows of `template` on every row: the key resolved as evaluation data for a row
/// resolves it.
pub(crate) fn list_writes_row_key(
    template: &ExecutionPlan,
    uses: &InstanceKey,
    key: &str,
    writes: &crate::planning::fill::WritesIndex,
    root: &SpecIdentity,
) -> bool {
    let globals = template.request_globals();
    resolve_row_field_keys(template, &globals, key, Vec::new())
        .into_iter()
        .any(|lookup| match lookup {
            RowKeyLookup::Field(field) => crate::evaluation::lookup::list_writes_field(
                uses,
                Some(&field.key),
                field.template,
                field.slot,
                writes,
                root,
            ),
            RowKeyLookup::Cell(_) | RowKeyLookup::Unknown | RowKeyLookup::Invalid(_) => false,
        })
}

fn resolve_row_field_keys<'a>(
    plan: &'a ExecutionPlan,
    globals: &RequestGlobals,
    key: &str,
    chosen: BodyChoice,
) -> Vec<RowKeyLookup<'a>> {
    let mut lookups = Vec::new();
    let mut pending = vec![chosen];
    while let Some(chosen) = pending.pop() {
        match resolve_row_field_key_body(plan, globals, key, &chosen) {
            Ok(lookup) => lookups.push(lookup),
            Err(BodyFork {
                holder,
                slot,
                bodies,
            }) => {
                for body in bodies.into_iter().rev() {
                    let mut next = chosen.clone();
                    next.push((holder.clone(), slot.clone(), body));
                    pending.push(next);
                }
            }
        }
    }
    lookups
}

/// `i.j.x`, `staff.2.salary`, `i.staff.1.x` → the field of the row the key names under
/// `chosen`, stepping through `uses` slots and the rows of stored lists; `Err` at a
/// `-> effective` slot `chosen` leaves open.
fn resolve_row_field_key_body<'a>(
    plan: &'a ExecutionPlan,
    globals: &RequestGlobals,
    key: &str,
    chosen: &BodyChoice,
) -> Result<RowKeyLookup<'a>, BodyFork> {
    let mut parts: Vec<std::borrow::Cow<'_, str>> =
        key.split('.').map(std::borrow::Cow::Borrowed).collect();
    // `global.x.f` / `<repo> global.x.f`: the first two parts name the slot of global `x`.
    if parts.len() > 1 && (parts[0] == "global" || parts[0].ends_with(" global")) {
        let slot = format!("{}.{}", parts[0], parts[1]);
        parts.splice(0..2, [std::borrow::Cow::Owned(slot)]);
    }
    let parts: Vec<&str> = parts.iter().map(AsRef::as_ref).collect();
    let mut template = plan;
    let mut holder: Option<InstanceKey> = None;
    let mut lists: Vec<(ListAddress, String)> = Vec::new();
    // The stored list whose row `holder` is, with its key.
    let mut keyed: Option<(ListAddress, &'a ListKey)> = None;
    let mut index = 0;
    loop {
        let Some(path) = template.input_key_index.get(parts[index]) else {
            return Ok(unknown_under_list(key, &lists));
        };
        let (slot, _, definition) = template
            .data
            .get_full(path)
            .expect("BUG: indexed input key has a data definition");
        let row = holder.as_ref().map(|key| key.row.as_ref());
        if index + 1 < parts.len() && is_value_list(definition) {
            let list_key = parts[..=index].join(".");
            let keyed_as = || {
                no_list_data(
                    key,
                    &list_key,
                    format!("rows of '{list_key}' are keyed '{list_key}.<row>'"),
                )
            };
            let number = match parts[index + 1..] {
                [number] => number.parse::<usize>().ok(),
                _ => None,
            };
            let Some(number) = number else {
                return Ok(RowKeyLookup::Invalid(keyed_as()));
            };
            let written = holder.as_ref().is_some_and(|key| {
                crate::evaluation::lookup::field(
                    key,
                    template,
                    slot,
                    &plan.writes_by_spec,
                    &plan.identity,
                    &Supplied::default(),
                )
                .is_some()
            });
            if definition.is_bound() || written {
                return Ok(RowKeyLookup::Invalid(Error::request(
                    format!(
                        "data '{key}' is sealed by `uses -> with` and cannot be supplied at evaluate"
                    ),
                    Some("remove this key, or change the `uses` binding if the value should be caller-owned data"),
                )));
            }
            let rows = written_value_rows(definition).len();
            if number == 0 || number > rows {
                return Ok(RowKeyLookup::Invalid(no_list_data(
                    key,
                    &list_key,
                    format!(
                        "'{list_key}' has {rows} spec-written row(s); rows are numbered from 1"
                    ),
                )));
            }
            lists.push(((holder.clone(), path.clone()), list_key));
            return Ok(RowKeyLookup::Cell(ValueCell {
                holder,
                template,
                slot,
                definition,
                number,
                lists,
            }));
        }
        if index + 1 == parts.len() {
            if matches!(definition, DataDefinition::Import { .. }) && !lists.is_empty() {
                return Ok(unknown_under_list(key, &lists));
            }
            let Some(key) = holder else {
                return Ok(RowKeyLookup::Unknown);
            };
            let keyed_list = keyed.and_then(|(list, list_key)| match list_key {
                ListKey::Fields(fields) => fields
                    .iter()
                    .any(|field| field.path == *path)
                    .then_some(list),
                ListKey::Numbered => None,
            });
            let written = crate::evaluation::lookup::field(
                &key,
                template,
                slot,
                &plan.writes_by_spec,
                &plan.identity,
                &Supplied::default(),
            )
            .is_some();
            return Ok(RowKeyLookup::Field(RowFieldKey {
                written,
                key,
                template,
                slot,
                field: path,
                definition,
                keyed_list,
                lists,
            }));
        }
        match definition {
            DataDefinition::Import { global, .. } => {
                if let Some(global) = global {
                    if holder.is_some() || !is_global_slot_name(&path.data) {
                        let rest = parts[index + 1..].join(".");
                        let canonical = global.alias_in(plan.identity.repository.as_deref());
                        return Ok(RowKeyLookup::Invalid(Error::request(
                            format!(
                                "data '{key}' is data of the global instance '{canonical}' (`uses global`)"
                            ),
                            Some(format!("supply it as '{canonical}.{rest}'")),
                        )));
                    }
                }
                let import = match definition {
                    // A `-> effective` slot: each body.
                    DataDefinition::Import {
                        pin: Some(_),
                        candidates,
                        ..
                    } => {
                        let chosen_body = chosen.iter().find_map(|(at, slot, body)| {
                            (*at == holder && slot == path).then_some(body)
                        });
                        let Some(body) = chosen_body else {
                            return Err(BodyFork {
                                holder,
                                slot: path.clone(),
                                bodies: candidates.values().cloned().collect(),
                            });
                        };
                        InstanceKey::new(Arc::clone(body), holder.clone())
                    }
                    _ => template.import_key(holder.as_ref(), path, None, globals),
                };
                template = template.row_template(&import.row.identity);
                holder = Some(import);
                keyed = None;
                index += 1;
            }
            DataDefinition::InstanceList { .. } => {
                let list_key = parts[..=index].join(".");
                let source = template
                    .instance_lists
                    .get(path)
                    .unwrap_or_else(|| panic!("BUG: instance list '{list_key}' has no source"));
                let filled = crate::evaluation::lookup::list_above(
                    holder.as_ref(),
                    path,
                    &plan.writes_by_spec,
                    &plan.identity,
                );
                let (rows, owner) = match row.and_then(|row| row.bindings[slot].as_ref()) {
                    // Rows a plan above fills the list with (`-> with items: a, b`).
                    None if filled.is_some() => (
                        filled.expect("BUG: checked above").rows.as_slice(),
                        holder.clone(),
                    ),
                    None => (source.store.rows.as_slice(), holder.clone()),
                    Some(RowBinding::Bound(_) | RowBinding::Deferred { .. }) => {
                        return Ok(RowKeyLookup::Invalid(Error::request(
                            format!(
                                "data '{key}' is sealed by `uses -> with` and cannot be supplied at evaluate"
                            ),
                            Some(format!(
                                "'{list_key}' is bound by `uses -> with`; its rows take no run data"
                            )),
                        )));
                    }
                };
                let rest = &parts[index + 1..];
                let number = match rest.first().map(|row| row.parse::<usize>()) {
                    Some(Ok(number)) if rest.len() > 1 => number,
                    _ => {
                        return Ok(RowKeyLookup::Invalid(no_list_data(
                            key,
                            &list_key,
                            format!("fields of a row of '{list_key}' are keyed '{list_key}.<row>.<field>'"),
                        )));
                    }
                };
                if number == 0 || number > rows.len() {
                    return Ok(RowKeyLookup::Invalid(no_list_data(
                        key,
                        &list_key,
                        format!(
                            "'{list_key}' has {} spec-written row(s); rows are numbered from 1",
                            rows.len()
                        ),
                    )));
                }
                let list = (owner.clone(), path.clone());
                lists.push((list.clone(), list_key));
                keyed = Some((list, &source.key));
                let listed = Arc::clone(&rows[number - 1]);
                template = template.row_template(&listed.identity);
                holder = Some(InstanceKey::new(listed, owner));
                index += 2;
            }
            DataDefinition::Value { .. }
            | DataDefinition::TypeDeclaration { .. }
            | DataDefinition::Reference { .. } => {
                return Ok(unknown_under_list(key, &lists));
            }
        }
    }
}

/// Template, definition, instance and field path of every `uses` instance field a dotted
/// run-data key names (`i.x`, `i.j.x`, `global.x.f`); empty for any other key.
///
/// `selected` holds the bodies evaluation selected for `uses … -> effective` slots, by
/// holding instance (`None` for the plan) and slot. A slot on the key's path without a
/// selection (a nested slot evaluation has not read, or a global with several bodies)
/// yields the field of every body it can select.
pub(crate) fn row_field_definitions<'a>(
    plan: &'a ExecutionPlan,
    globals: &RequestGlobals,
    key: &str,
    selected: BodyChoice,
) -> Vec<(
    &'a ExecutionPlan,
    &'a DataDefinition,
    InstanceKey,
    &'a DataPath,
)> {
    resolve_row_field_keys(plan, globals, key, selected)
        .into_iter()
        .filter_map(|lookup| match lookup {
            RowKeyLookup::Field(row_field) if row_field.lists.is_empty() => Some((
                row_field.template,
                row_field.definition,
                row_field.key,
                row_field.field,
            )),
            _ => None,
        })
        .collect()
}

/// A key that names nothing past its last list row (`items.1.bonus`): a request error
/// under a list, an ignorable key otherwise.
fn unknown_under_list<'a>(key: &str, lists: &[(ListAddress, String)]) -> RowKeyLookup<'a> {
    match lists.last() {
        Some((_, list_key)) => {
            let field = key[list_key.len() + 1..]
                .split_once('.')
                .map_or("", |(_, field)| field);
            RowKeyLookup::Invalid(no_list_data(
                key,
                list_key,
                format!("rows of '{list_key}' have no field '{field}'"),
            ))
        }
        None => RowKeyLookup::Unknown,
    }
}

fn no_list_data(key: &str, list_key: &str, hint: String) -> Error {
    Error::request(
        format!("data '{key}' names no data of '{list_key}'"),
        Some(hint),
    )
}

/// A request that replaces a list as a whole and also supplies a row of it, or a field
/// of one of its spec-written rows, is contradictory: the whole list has no such row.
/// `raw_values` are the entries of one level: the request, or a run-data row.
fn reject_whole_list_with_row_keys(
    plan: &ExecutionPlan,
    raw_values: &IndexMap<String, EvaluateDataValue>,
) -> Result<(), Error> {
    if !raw_values.keys().any(|name| name.contains('.')) {
        return Ok(());
    }
    let is_list = |definition: &DataDefinition| {
        matches!(definition, DataDefinition::InstanceList { .. }) || is_value_list(definition)
    };
    let mut whole_lists: HashSet<ListAddress> = HashSet::new();
    let mut row_fields: Vec<(&String, Vec<(ListAddress, String)>)> = Vec::new();
    let globals = plan.request_globals();
    for name in raw_values.keys() {
        let canonical = canonical_logical_name(name);
        if let Some((_, path, definition)) = resolve_evaluate_data_target(plan, &canonical) {
            if is_list(definition) {
                whole_lists.insert((None, path.clone()));
            }
            continue;
        }
        for lookup in resolve_row_field_keys(plan, &globals, &canonical, Vec::new()) {
            match lookup {
                RowKeyLookup::Field(row_field) => {
                    if is_list(row_field.definition) {
                        whole_lists.insert((Some(row_field.key.clone()), row_field.field.clone()));
                    }
                    row_fields.push((name, row_field.lists));
                }
                RowKeyLookup::Cell(cell) => row_fields.push((name, cell.lists)),
                RowKeyLookup::Unknown | RowKeyLookup::Invalid(_) => {}
            }
        }
    }
    for (name, lists) in row_fields {
        for (list, list_key) in lists {
            if whole_lists.contains(&list) {
                return Err(Error::request(
                    format!(
                        "data '{list_key}': cannot supply both the whole list and dotted row keys such as '{name}'"
                    ),
                    Some(format!(
                        "pass either '{list_key}' as an array, or only dotted keys under '{list_key}'"
                    )),
                )
                .with_related_data(list_key));
            }
        }
    }
    Ok(())
}

/// Whether a run-data list value is a top-level one, whose whole row tree is checked
/// against the list limits, or rows nested inside one already checked.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ListLevel {
    Top,
    Nested,
}

/// Rows of one top-level list value across all its levels, `template` being the plan
/// its rows read. Over `max_list_nodes` rows in total, or rows nesting deeper than
/// `max_list_depth` levels (the spec holding the list is level 1), is a request Error.
/// Node count is checked first so a wide tree reports its size, not its depth.
fn check_list_tree(
    template: &ExecutionPlan,
    raw_rows: &[EvaluateDataValue],
    limits: &ResourceLimits,
) -> Result<(), String> {
    let mut stack: Vec<(&ExecutionPlan, &EvaluateDataValue, usize)> =
        raw_rows.iter().map(|row| (template, row, 2)).collect();
    let mut nodes = 0usize;
    let mut deepest = 0usize;
    while let Some((row_template, raw_row, depth)) = stack.pop() {
        nodes += 1;
        if nodes > limits.max_list_nodes {
            return Err(format!(
                "has more than max_list_nodes {} rows across all levels",
                limits.max_list_nodes
            ));
        }
        deepest = deepest.max(depth);
        let EvaluateDataValue::Map(fields) = raw_row else {
            continue;
        };
        for (field, value) in fields {
            let EvaluateDataValue::List(rows) = value else {
                continue;
            };
            let Some(source) = row_template
                .input_key_index
                .get(canonical_logical_name(field).as_ref())
                .and_then(|path| row_template.instance_lists.get(path))
            else {
                continue;
            };
            let nested = row_template.row_template(&source.identity);
            stack.extend(rows.iter().map(|row| (nested, row, depth + 1)));
        }
    }
    if deepest > limits.max_list_depth {
        return Err(format!(
            "rows nest {deepest} levels deep counting the spec itself, over max_list_depth {}",
            limits.max_list_depth
        ));
    }
    Ok(())
}

/// Frame of one instance list entry: validates the list, then resolves each row through
/// a level frame of the row template. A vetoed field, duplicate key or overlapping key
/// range resolves the list to a veto.
struct ListFrame<'a> {
    plan: &'a ExecutionPlan,
    /// The plan of the request.
    root: &'a ExecutionPlan,
    path: &'a DataPath,
    /// Dotted key of the list from the plan of its level, naming its rows.
    list_key: String,
    /// Evaluation-data key of the run-data row holding the list; `None` for a list of
    /// the request's plan.
    under: Option<Arc<str>>,
    name: String,
    /// The instance whose list this is; `None` for a list of the plan of its level.
    holder: Option<InstanceKey>,
    /// Values supplied for fields of instances inside the rows resolved so far.
    supplied: Supplied,
    limits: &'a ResourceLimits,
    level: ListLevel,
    raw_value: Option<EvaluateDataValue>,
    rows: Option<ListRows<'a>>,
}

struct ListRows<'a> {
    source: &'a InstanceListSource,
    /// Row spec identity, shared by the rows.
    identity: Arc<SpecIdentity>,
    template: &'a ExecutionPlan,
    row_type: Arc<LemmaType>,
    raw_rows: std::vec::IntoIter<EvaluateDataValue>,
    number: usize,
    literals: Vec<TypedLiteral>,
    /// Template data slot and type of each key field, in key order.
    key_slots: Box<[KeySlot<'a>]>,
    keyed: Vec<Vec<TypedLiteral>>,
}

struct KeySlot<'a> {
    field: &'a KeyField,
    slot: usize,
    field_type: Arc<LemmaType>,
}

fn request_error(name: &str, message: String) -> Error {
    Error::request(format!("data '{name}': {message}"), None::<String>).with_related_data(name)
}

impl<'a> ListFrame<'a> {
    fn resume(&mut self, input: Option<ResolveOutput>) -> Result<ResolveStep<'a>, Error> {
        match self.rows.take() {
            None => {
                assert!(
                    input.is_none(),
                    "BUG: list frame started with a child output"
                );
                let raw_value = self
                    .raw_value
                    .take()
                    .expect("BUG: list frame started twice");
                let rows = self.start(raw_value)?;
                self.next_row(rows)
            }
            Some(mut rows) => {
                let Some(ResolveOutput::Level(row_data)) = input else {
                    panic!("BUG: list frame resumed without a row result");
                };
                match self.finish_row(&mut rows, row_data)? {
                    Some(veto) => Ok(ResolveStep::Return(ResolveOutput::Binding(
                        veto,
                        Supplied::default(),
                    ))),
                    None => self.next_row(rows),
                }
            }
        }
    }

    fn start(&self, raw_value: EvaluateDataValue) -> Result<ListRows<'a>, Error> {
        let plan = self.plan;
        let source = plan
            .instance_lists
            .get(self.path)
            .expect("BUG: instance list data without a source");
        let template = plan.row_template(&source.identity);
        let Some(raw_rows) = raw_value.into_list() else {
            return Err(request_error(
                &self.name,
                format!(
                    "rows of a `{}` list are an array of objects",
                    source.identity.spec
                ),
            ));
        };
        if raw_rows.len() > self.limits.max_list_rows {
            return Err(request_error(
                &self.name,
                format!(
                    "has {} rows, over max_list_rows {}",
                    raw_rows.len(),
                    self.limits.max_list_rows
                ),
            ));
        }
        if self.level == ListLevel::Top {
            check_list_tree(template, &raw_rows, self.limits)
                .map_err(|message| request_error(&self.name, message))?;
        }
        let row_type = Arc::new(LemmaType::primitive(TypeSpecification::Spec {
            spec: source.identity.clone(),
        }));
        let key_slots = match &source.key {
            ListKey::Fields(key_fields) => key_fields
                .iter()
                .map(|field| KeySlot {
                    field,
                    slot: template
                        .data
                        .get_index_of(&field.path)
                        .expect("BUG: key field is template data"),
                    field_type: row_end_type(template, &RowEnd::Data(field.path.clone())),
                })
                .collect(),
            ListKey::Numbered => Box::default(),
        };
        Ok(ListRows {
            source,
            identity: Arc::new(source.identity.clone()),
            template,
            row_type,
            literals: Vec::with_capacity(raw_rows.len()),
            key_slots,
            keyed: Vec::new(),
            number: 0,
            raw_rows: raw_rows.into_iter(),
        })
    }

    fn next_row(&mut self, mut rows: ListRows<'a>) -> Result<ResolveStep<'a>, Error> {
        let Some(raw_row) = rows.raw_rows.next() else {
            return Ok(ResolveStep::Return(ResolveOutput::Binding(
                self.finish_list(rows),
                std::mem::take(&mut self.supplied),
            )));
        };
        rows.number += 1;
        let Some(fields) = raw_row.into_map() else {
            return Err(request_error(
                &self.name,
                format!("row {} must be an object", rows.number),
            ));
        };
        let template = rows.template;
        let origin = crate::planning::semantics::numbered_row_origin(&self.list_key, rows.number);
        let row_key: Arc<str> = match &self.under {
            Some(under) => Arc::from(format!("{under}.{origin}")),
            None => Arc::from(origin),
        };
        reject_whole_list_with_row_keys(template, &fields)?;
        let row_writes = rows.source.row_writes.clone();
        let row_uses = row_writes
            .as_ref()
            .map(|named| InstanceKey::new(Arc::clone(named), self.holder.clone()));
        self.rows = Some(rows);
        let mut level = LevelFrame::new(
            template,
            self.root,
            Some(row_key),
            fields,
            self.limits,
            ListLevel::Nested,
        );
        level.row_writes = row_writes;
        level.row_uses = row_uses;
        Ok(ResolveStep::Call(Box::new(ResolveFrame::Level(level))))
    }

    /// Adds the resolved row `rows.number`. `Some` is a veto of the whole list.
    fn finish_row(
        &mut self,
        rows: &mut ListRows<'a>,
        row_data: EvaluateData,
    ) -> Result<Option<OperationResult>, Error> {
        let number = rows.number;
        let name = self.name.as_str();
        let mut bindings: Vec<Option<RowBinding>> = vec![None; rows.template.data.len()];
        if let Some(OperationResult::Veto(veto)) = row_data.supplied.first_veto() {
            return Ok(Some(OperationResult::Veto(VetoType::computation(format!(
                "In {name} row {number}: {veto}"
            )))));
        }
        for (slot, binding) in row_data.bindings {
            if let OperationResult::Veto(veto) = &binding {
                return Ok(Some(OperationResult::Veto(VetoType::computation(format!(
                    "In {name} row {number}: {veto}"
                )))));
            }
            bindings[slot] = Some(RowBinding::Bound(binding));
        }
        if let ListKey::Fields(_) = &rows.source.key {
            let mut values = Vec::with_capacity(rows.key_slots.len());
            for KeySlot {
                field: key_field,
                slot,
                field_type,
            } in &rows.key_slots
            {
                let key_path = &key_field.path;
                let value = match bindings.get(*slot).and_then(Option::as_ref) {
                    Some(RowBinding::Bound(OperationResult::Value(bound))) => {
                        typed_from_bound(bound, field_type)
                    }
                    Some(RowBinding::Bound(OperationResult::Veto(_))) => {
                        unreachable!("BUG: vetoed row binding returned above")
                    }
                    Some(RowBinding::Deferred { .. }) => {
                        unreachable!(
                            "BUG: a key field of an evaluation data row is a resolved value"
                        )
                    }
                    None => default_of(&rows.template.data, key_path).ok_or_else(|| {
                        request_error(
                            name,
                            format!(
                                "row {number} has no value for key field '{}'",
                                key_field.name
                            ),
                        )
                    })?,
                };
                values.push(value);
            }
            rows.keyed.push(values);
        }
        let literal = row_literal(
            Arc::clone(&rows.identity),
            RowOrigin::Numbered {
                list: self.list_key.clone(),
                number,
                under: self.under.clone(),
            },
            bindings,
            Arc::clone(&rows.row_type),
        );
        let ValueKind::Spec(SpecValue::Row(row)) = &literal.value else {
            unreachable!("BUG: a row literal is a row value");
        };
        self.supplied.extend(row_data.supplied.under(row));
        rows.literals.push(literal);
        Ok(None)
    }

    fn finish_list(&self, rows: ListRows<'a>) -> OperationResult {
        let literals: Arc<[TypedLiteral]> = rows.literals.into();
        let list = match &rows.source.key {
            ListKey::Fields(key_fields) => {
                let field_names: Vec<String> = key_fields
                    .iter()
                    .map(|key_field| key_field.name.clone())
                    .collect();
                match KeyIndex::build_numbered(field_names, &rows.keyed) {
                    Ok(index) => ListValue::indexed(literals, Arc::new(index)),
                    Err(conflict) => {
                        return OperationResult::Veto(VetoType::computation(format!(
                            "{}: {conflict}",
                            self.name
                        )));
                    }
                }
            }
            ListKey::Numbered => ListValue::from(literals),
        };
        OperationResult::from_literal(LiteralValue {
            value: ValueKind::List(list),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::computation::rational::{decimal_to_rational, rational_new, rational_one};
    use crate::planning::semantics::{
        primitive_number_arc, MeasureUnit, MeasureUnits, RatioUnit, RatioUnits, TypeExtends,
    };
    use rust_decimal::Decimal;

    fn dummy_source() -> Source {
        Source::new(
            crate::parsing::source::SourceType::Volatile,
            crate::parsing::ast::Span {
                start: 0,
                end: 0,
                line: 1,
                col: 1,
            },
        )
    }

    fn mass_measure_type() -> Arc<LemmaType> {
        Arc::new(LemmaType::new(
            "Mass".to_string(),
            TypeSpecification::Measure {
                minimum: None,
                maximum: None,
                units: MeasureUnits::from(vec![
                    MeasureUnit {
                        name: "kilogram".to_string(),
                        scale: crate::literals::UnitScale::Literal(rational_one()),
                        derived_measure_factors: Vec::new(),
                        decomposition: crate::literals::BaseMeasureVector::new(),
                        minimum: None,
                        maximum: None,
                        suggestion_magnitude: None,
                    },
                    MeasureUnit {
                        name: "gram".to_string(),
                        scale: crate::literals::UnitScale::Literal(
                            decimal_to_rational(Decimal::new(1, 3)).expect("factor"),
                        ),
                        derived_measure_factors: Vec::new(),
                        decomposition: crate::literals::BaseMeasureVector::new(),
                        minimum: None,
                        maximum: None,
                        suggestion_magnitude: None,
                    },
                ]),
                traits: Vec::new(),
                decomposition: None,
                unit: None,
                help: String::new(),
            },
            TypeExtends::Primitive,
        ))
    }

    fn ratio_with_percent_type() -> Arc<LemmaType> {
        Arc::new(LemmaType::new(
            "Rate".to_string(),
            TypeSpecification::Ratio {
                minimum: None,
                maximum: None,
                units: RatioUnits::from(vec![
                    RatioUnit {
                        name: "percent".to_string(),
                        value: decimal_to_rational(Decimal::new(100, 0)).expect("factor"),
                        minimum: None,
                        maximum: None,
                        suggestion_magnitude: None,
                    },
                    RatioUnit {
                        name: "fraction".to_string(),
                        value: rational_one(),
                        minimum: None,
                        maximum: None,
                        suggestion_magnitude: None,
                    },
                ]),
                unit: None,
                help: String::new(),
            },
            TypeExtends::Primitive,
        ))
    }

    #[test]
    fn string_input_parsed_against_type() {
        let ty = primitive_number_arc();
        let lit = parse_data_value(
            &EvaluateDataValue::Literal("42".to_string()),
            ty,
            &dummy_source(),
            &UnitIndex::new(),
            &IndexMap::new(),
        )
        .unwrap();
        assert!(matches!(lit.value, ValueKind::Number(_)));
    }

    fn unit_map(unit: &str, magnitude: &str) -> EvaluateDataValue {
        let mut map = IndexMap::new();
        map.insert(
            unit.to_string(),
            EvaluateDataValue::Literal(magnitude.into()),
        );
        EvaluateDataValue::Map(map)
    }

    #[test]
    fn single_unit_measure_map_parses() {
        let ty = mass_measure_type();
        let lit = parse_data_value(
            &unit_map("kilogram", "2"),
            &ty,
            &dummy_source(),
            &UnitIndex::new(),
            &IndexMap::new(),
        )
        .unwrap();
        let ValueKind::Measure(magnitude) = &lit.value else {
            panic!("expected measure");
        };
        assert_eq!(magnitude, &rational_new(2, 1));
    }

    #[test]
    fn single_unit_ratio_map_parses() {
        let ty = ratio_with_percent_type();
        let lit = parse_data_value(
            &unit_map("percent", "5"),
            &ty,
            &dummy_source(),
            &UnitIndex::new(),
            &IndexMap::new(),
        )
        .unwrap();
        let ValueKind::Ratio(canonical) = &lit.value else {
            panic!("expected ratio");
        };
        assert_eq!(
            *canonical,
            decimal_to_rational(Decimal::new(5, 2)).expect("canonical")
        );
    }

    #[test]
    fn multi_key_map_is_shape_error() {
        let mut map = IndexMap::new();
        map.insert(
            "kilogram".to_string(),
            EvaluateDataValue::Literal("2".to_string()),
        );
        map.insert(
            "gram".to_string(),
            EvaluateDataValue::Literal("2000".into()),
        );
        let message = evaluate_data_shape_error(&EvaluateDataValue::Map(map), &mass_measure_type())
            .expect("shape");
        assert!(message.contains("single-unit"), "{message}");
    }

    #[test]
    fn empty_map_is_shape_error() {
        let message = evaluate_data_shape_error(
            &EvaluateDataValue::Map(IndexMap::new()),
            &mass_measure_type(),
        )
        .expect("shape");
        assert!(message.contains("single-unit"), "{message}");
    }

    #[test]
    fn map_on_text_is_shape_error() {
        let message = evaluate_data_shape_error(
            &unit_map("eur", "84"),
            &LemmaType::primitive(TypeSpecification::Text {
                length: None,
                help: String::new(),
            }),
        )
        .expect("shape");
        assert!(message.contains("text"), "{message}");
    }

    #[test]
    fn list_on_scalar_is_shape_error() {
        let message = evaluate_data_shape_error(
            &EvaluateDataValue::List(vec![EvaluateDataValue::Literal("1".to_string())]),
            &LemmaType::primitive(TypeSpecification::Number {
                minimum: None,
                maximum: None,
                decimals: None,
                help: String::new(),
            }),
        )
        .expect("shape");
        assert!(message.contains("array"), "{message}");
    }

    #[test]
    fn boolean_on_number_is_shape_error() {
        let message = evaluate_data_shape_error(
            &EvaluateDataValue::Boolean(true),
            &LemmaType::primitive(TypeSpecification::Number {
                minimum: None,
                maximum: None,
                decimals: None,
                help: String::new(),
            }),
        )
        .expect("shape");
        assert!(message.contains("boolean"), "{message}");
    }

    fn mass_list_type() -> LemmaType {
        LemmaType::list_of(mass_measure_type())
    }

    #[test]
    fn nested_boolean_item_is_shape_error() {
        let message = evaluate_data_shape_error(
            &EvaluateDataValue::List(vec![
                EvaluateDataValue::Literal("1 kilogram".to_string()),
                EvaluateDataValue::Boolean(true),
            ]),
            &mass_list_type(),
        )
        .expect("shape");
        assert!(
            message.starts_with("list item 2: boolean input is only valid for boolean data"),
            "{message}"
        );
    }

    #[test]
    fn nested_map_item_is_shape_error() {
        let text_list =
            LemmaType::list_of(Arc::new(LemmaType::primitive(TypeSpecification::Text {
                length: None,
                help: String::new(),
            })));
        let message = evaluate_data_shape_error(
            &EvaluateDataValue::List(vec![unit_map("eur", "84")]),
            &text_list,
        )
        .expect("shape");
        assert!(
            message.starts_with("list item 1: object overlay"),
            "{message}"
        );
    }

    #[test]
    fn nested_list_item_is_shape_error() {
        let message = evaluate_data_shape_error(
            &EvaluateDataValue::List(vec![EvaluateDataValue::List(vec![
                EvaluateDataValue::Literal("1 eur".to_string()),
            ])]),
            &mass_list_type(),
        )
        .expect("shape");
        assert!(
            message.starts_with("list item 1: array overlay"),
            "{message}"
        );
    }

    #[test]
    fn deeply_nested_item_reports_full_item_path() {
        let nested = LemmaType::list_of(Arc::new(mass_list_type()));
        let message = evaluate_data_shape_error(
            &EvaluateDataValue::List(vec![
                EvaluateDataValue::List(vec![EvaluateDataValue::Literal("1 kilogram".to_string())]),
                EvaluateDataValue::List(vec![EvaluateDataValue::Boolean(true)]),
            ]),
            &nested,
        )
        .expect("shape");
        assert!(
            message
                .starts_with("list item 2, item 1: boolean input is only valid for boolean data"),
            "{message}"
        );
    }

    #[test]
    fn nested_literal_under_list_type_is_shape_error() {
        let nested = LemmaType::list_of(Arc::new(mass_list_type()));
        let message = evaluate_data_shape_error(
            &EvaluateDataValue::List(vec![EvaluateDataValue::Literal("1 kilogram".to_string())]),
            &nested,
        )
        .expect("shape");
        assert!(
            message.starts_with("list item 1: literal overlay"),
            "{message}"
        );
    }

    #[test]
    fn valid_nested_measure_list_has_no_shape_error() {
        let message = evaluate_data_shape_error(
            &EvaluateDataValue::List(vec![
                unit_map("kilogram", "2"),
                EvaluateDataValue::Literal("500 gram".to_string()),
            ]),
            &mass_list_type(),
        );
        assert!(message.is_none(), "{message:?}");
    }

    fn load_engine(code: &str) -> crate::Engine {
        let mut engine = crate::Engine::new();
        engine
            .load([(crate::SourceType::Volatile, code.to_string())])
            .expect("load");
        engine
    }

    fn ordered(pairs: &[(&str, EvaluateDataValue)]) -> IndexMap<String, EvaluateDataValue> {
        pairs
            .iter()
            .map(|(k, v)| (k.to_string(), v.clone()))
            .collect()
    }

    fn sample_shallow() -> EvaluateDataValue {
        EvaluateDataValue::Map(ordered(&[
            (
                "price",
                EvaluateDataValue::Map(ordered(&[("eur", EvaluateDataValue::from("84"))])),
            ),
            (
                "fares",
                EvaluateDataValue::List(vec![
                    EvaluateDataValue::from("89 eur"),
                    EvaluateDataValue::Boolean(true),
                    EvaluateDataValue::Map(IndexMap::new()),
                    EvaluateDataValue::List(Vec::new()),
                ]),
            ),
        ]))
    }

    #[test]
    fn debug_matches_derived_layout_compact_and_pretty() {
        let value = sample_shallow();
        assert_eq!(
            format!("{value:?}"),
            r#"Map({"price": Map({"eur": Literal("84")}), "fares": List([Literal("89 eur"), Boolean(true), Map({}), List([])])})"#
        );
        assert_eq!(
            format!("{value:#?}"),
            concat!(
                "Map(\n",
                "    {\n",
                "        \"price\": Map(\n",
                "            {\n",
                "                \"eur\": Literal(\n",
                "                    \"84\",\n",
                "                ),\n",
                "            },\n",
                "        ),\n",
                "        \"fares\": List(\n",
                "            [\n",
                "                Literal(\n",
                "                    \"89 eur\",\n",
                "                ),\n",
                "                Boolean(\n",
                "                    true,\n",
                "                ),\n",
                "                Map(\n",
                "                    {},\n",
                "                ),\n",
                "                List(\n",
                "                    [],\n",
                "                ),\n",
                "            ],\n",
                "        ),\n",
                "    },\n",
                ")",
            )
        );
    }

    #[test]
    fn deep_chains_clone_eq_debug_and_drop_on_small_stack() {
        const DEPTH: usize = 1_000_000;
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let mut list = EvaluateDataValue::Literal("leaf".to_string());
                for _ in 0..DEPTH {
                    list = EvaluateDataValue::List(vec![list]);
                }
                let cloned = list.clone();
                assert!(list == cloned);
                let rendered = format!("{list:?}");
                assert_eq!(
                    rendered.len(),
                    DEPTH * "List([".len() + "Literal(\"leaf\")".len() + DEPTH * "])".len()
                );
                drop(cloned);

                let mut map = EvaluateDataValue::Boolean(false);
                for _ in 0..DEPTH {
                    let mut level = IndexMap::new();
                    level.insert("n".to_string(), map);
                    map = EvaluateDataValue::Map(level);
                }
                let cloned = map.clone();
                assert!(map == cloned);
                assert!(map != list);
                drop(cloned);
                drop(map);
                drop(list);
            })
            .expect("spawn small-stack thread")
            .join()
            .expect("deep run data must not overflow the stack");
    }

    #[test]
    fn eq_is_order_insensitive_for_maps_and_ordered_for_lists() {
        let forward = EvaluateDataValue::Map(ordered(&[
            ("a", EvaluateDataValue::from("1")),
            ("b", EvaluateDataValue::from("2")),
        ]));
        let reversed = EvaluateDataValue::Map(ordered(&[
            ("b", EvaluateDataValue::from("2")),
            ("a", EvaluateDataValue::from("1")),
        ]));
        assert!(forward == reversed);
        assert!(
            EvaluateDataValue::List(vec![
                EvaluateDataValue::from("1"),
                EvaluateDataValue::from("2")
            ]) != EvaluateDataValue::List(vec![
                EvaluateDataValue::from("2"),
                EvaluateDataValue::from("1")
            ])
        );
        assert!(EvaluateDataValue::from("1") != EvaluateDataValue::Boolean(true));
    }

    #[test]
    fn request_error_names_first_key_in_caller_order() {
        let engine = load_engine(
            r#"
spec inner
data n: 1

spec s
uses left: inner
uses right: inner
rule out: 1
"#,
        );
        let now = crate::DateTimeValue::now();
        let overlay = EvaluateDataValue::Map(ordered(&[("n", EvaluateDataValue::from("2"))]));
        let left_first = engine
            .evaluate(
                None,
                "s",
                Some(&now),
                ordered(&[("left", overlay.clone()), ("right", overlay.clone())]),
                None,
                false,
            )
            .expect_err("uses alias map is a request error");
        assert!(left_first.to_string().contains("'left'"), "{left_first}");
        assert!(!left_first.to_string().contains("'right'"), "{left_first}");

        let right_first = engine
            .evaluate(
                None,
                "s",
                Some(&now),
                ordered(&[("right", overlay.clone()), ("left", overlay)]),
                None,
                false,
            )
            .expect_err("uses alias map is a request error");
        assert!(right_first.to_string().contains("'right'"), "{right_first}");
        assert!(!right_first.to_string().contains("'left'"), "{right_first}");
    }

    fn roster_engine() -> crate::Engine {
        load_engine(
            r#"
spec person
data age: number
  -> minimum 0
data score: number
  -> minimum 0

spec roster
uses person
data people: person list
rule n: people -> count
"#,
        )
    }

    #[test]
    fn row_veto_names_first_field_in_caller_order() {
        let engine = roster_engine();
        let now = crate::DateTimeValue::now();
        let age_first = engine
            .evaluate(
                None,
                "roster",
                Some(&now),
                ordered(&[(
                    "people",
                    EvaluateDataValue::List(vec![EvaluateDataValue::Map(ordered(&[
                        ("age", EvaluateDataValue::from("-1")),
                        ("score", EvaluateDataValue::from("-1")),
                    ]))]),
                )]),
                Some(&["n".to_string()]),
                false,
            )
            .expect("evaluate");
        let reason = age_first
            .results
            .get("n")
            .expect("n")
            .veto_reason
            .as_deref()
            .expect("veto");
        assert!(reason.contains("age"), "{reason}");
        assert!(!reason.contains("score"), "{reason}");

        let score_first = engine
            .evaluate(
                None,
                "roster",
                Some(&now),
                ordered(&[(
                    "people",
                    EvaluateDataValue::List(vec![EvaluateDataValue::Map(ordered(&[
                        ("score", EvaluateDataValue::from("-1")),
                        ("age", EvaluateDataValue::from("-1")),
                    ]))]),
                )]),
                Some(&["n".to_string()]),
                false,
            )
            .expect("evaluate");
        let reason = score_first
            .results
            .get("n")
            .expect("n")
            .veto_reason
            .as_deref()
            .expect("veto");
        assert!(reason.contains("score"), "{reason}");
        assert!(!reason.contains("age"), "{reason}");
    }

    #[test]
    fn row_unknown_fields_are_ignored() {
        let engine = roster_engine();
        let now = crate::DateTimeValue::now();
        let bogus_first = engine
            .evaluate(
                None,
                "roster",
                Some(&now),
                ordered(&[(
                    "people",
                    EvaluateDataValue::List(vec![EvaluateDataValue::Map(ordered(&[
                        ("bogus", EvaluateDataValue::from("1")),
                        ("also", EvaluateDataValue::from("2")),
                        ("age", EvaluateDataValue::from("1")),
                        ("score", EvaluateDataValue::from("1")),
                    ]))]),
                )]),
                None,
                false,
            )
            .expect("unknown row fields are ignored");
        assert!(bogus_first.results.get("n").is_some());

        let also_first = engine
            .evaluate(
                None,
                "roster",
                Some(&now),
                ordered(&[(
                    "people",
                    EvaluateDataValue::List(vec![EvaluateDataValue::Map(ordered(&[
                        ("also", EvaluateDataValue::from("2")),
                        ("bogus", EvaluateDataValue::from("1")),
                        ("age", EvaluateDataValue::from("1")),
                        ("score", EvaluateDataValue::from("1")),
                    ]))]),
                )]),
                None,
                false,
            )
            .expect("unknown row fields are ignored");
        assert!(also_first.results.get("n").is_some());
    }

    fn tags_engine(limits: crate::ResourceLimits) -> crate::Engine {
        let mut engine = crate::Engine::with_limits(limits);
        engine
            .load([(
                crate::SourceType::Volatile,
                "spec tagged\ndata tags: text list\nrule n: tags -> count".to_string(),
            )])
            .expect("load");
        engine
    }

    fn evaluate_tags(engine: &crate::Engine, tags: Vec<String>) -> crate::Response {
        let now = crate::DateTimeValue::now();
        engine
            .evaluate(
                None,
                "tagged",
                Some(&now),
                ordered(&[(
                    "tags",
                    EvaluateDataValue::List(
                        tags.into_iter().map(EvaluateDataValue::Literal).collect(),
                    ),
                )]),
                Some(&["n".to_string()]),
                false,
            )
            .expect("evaluate")
    }

    #[test]
    fn value_list_over_value_byte_limit_binds() {
        let engine = tags_engine(crate::ResourceLimits::default());
        let limit = crate::ResourceLimits::default().max_data_value_bytes;
        let tags: Vec<String> = (0..200).map(|i| format!("customer-tag-{i:04}")).collect();
        let total: usize = tags.iter().map(String::len).sum();
        assert!(
            total > limit,
            "fixture must exceed {limit} bytes, has {total}"
        );

        let response = evaluate_tags(&engine, tags);
        let result = response.results.get("n").expect("n");
        assert_eq!(result.veto_reason, None);
        assert_eq!(result.result(), Some("200"));
    }

    #[test]
    fn value_list_item_over_value_byte_limit_vetoes() {
        let engine = tags_engine(crate::ResourceLimits {
            max_data_value_bytes: 50,
            ..crate::ResourceLimits::default()
        });
        let response = evaluate_tags(
            &engine,
            vec!["vip".to_string(), "x".repeat(51), "trial".to_string()],
        );
        let reason = response
            .results
            .get("n")
            .expect("n")
            .veto_reason
            .as_deref()
            .expect("veto");
        assert!(
            reason.contains("list item 2 exceeds the size limit."),
            "{reason}"
        );
    }
}
