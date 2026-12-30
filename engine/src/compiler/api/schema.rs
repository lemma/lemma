//! Request schemas are assembled from the selected declarations and resolved Core types.
use super::{dependencies::Consumers, rules, Plan, Spec};
use crate::compiler::parsing::{
    CommandArg, DataValue, InstanceListRow, ParsedValue, PrimitiveKind, TypeConstraintCommand,
    WithRhs,
};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};

type Member = (usize, usize);

pub(super) struct Schema<'a> {
    plan: &'a Plan,
    pub(super) instant: u64,
    pub(super) public: usize,
}
impl std::ops::Deref for Schema<'_> {
    type Target = Plan;
    fn deref(&self) -> &Plan {
        self.plan
    }
}
impl Plan {
    /// Draft 2020-12 schema for the business inputs at the requested instant.
    pub fn input_schema<'a>(
        &self,
        effective_at: impl Into<crate::Effective<'a>>,
    ) -> Result<Value, super::Error> {
        self.schema(effective_at.into(), None)
    }
    /// Apply a caller's list limit to every array in the input document.
    pub fn input_schema_with_max_items<'a>(
        &self,
        effective_at: impl Into<crate::Effective<'a>>,
        limit: usize,
    ) -> Result<Value, super::Error> {
        self.schema(effective_at.into(), Some(limit))
    }
    fn schema(
        &self,
        effective_at: crate::Effective<'_>,
        limit: Option<usize>,
    ) -> Result<Value, super::Error> {
        let (instant, public) = self.selection(effective_at)?;
        Ok(Schema {
            plan: self,
            instant,
            public,
        }
        .document(limit))
    }
}

impl Schema<'_> {
    fn document(&self, limit: Option<usize>) -> Value {
        let mut builder = Builder {
            plan: self,
            limit,
            names: BTreeMap::new(),
            allocated: BTreeMap::new(),
            pending: Vec::new(),
            consumers: self.consumers(self.public),
            row_consumers: BTreeMap::new(),
        };
        let mut document = builder.object(self.public, None, &RowPath::default());
        let mut defs = BTreeMap::new();
        while let Some((key, path)) = builder.pending.pop() {
            let row = builder.object(key.0, Some(&key.1), &path);
            defs.insert(builder.names[&key].clone(), row);
        }
        let mut row_consumers = builder.row_consumers;
        for (name, shared) in share_rows(&mut document, &mut defs) {
            for (field, rules) in row_consumers.remove(&name).into_iter().flatten() {
                let fields = row_consumers.entry(shared.clone()).or_default();
                fields.entry(field).or_default().extend(rules);
            }
        }
        if !row_consumers.is_empty() {
            document["x-lemma-row-field-needed-by-rules"] = json!(row_consumers);
        }
        document["$schema"] = json!("https://json-schema.org/draft/2020-12/schema");
        document["$defs"] = Value::Object(defs.into_iter().collect());
        document["x-lemma-effective-from"] = json!(self
            .spec_at_site(self.public)
            .declaration
            .effective_from
            .as_ref()
            .map(ToString::to_string));
        document["x-lemma-rules"] = rules::rules(self);
        document
    }
}
fn title(spec: &Spec) -> String {
    let name = &spec.declaration.name;
    match &spec.book {
        Some(book) => format!("{book} {name}"),
        None => name.clone(),
    }
}

pub(super) fn member_type(plan: &Schema, member: &str) -> Value {
    let key = (plan.public, plan.labels[&plan.public][member]);
    if plan.formats.member_types.contains_key(&key) {
        resolved_type(plan, key)
    } else {
        json!({"kind":"violation"})
    }
}

fn resolved_type(plan: &Schema, key: Member) -> Value {
    let ty = &plan.formats.member_types[&key];
    let mut result =
        json!({"kind":ty.kind.map_or_else(||"instance".to_owned(),|kind|kind.to_string())});
    if matches!(
        ty.kind,
        Some(PrimitiveKind::Measure | PrimitiveKind::MeasureRange)
    ) {
        let mut decomposition = Map::new();
        for &(m, power) in &ty.dimension {
            let family = if m == 0 {
                "lemma units.duration"
            } else {
                &plan.formats.families[&m]
            };
            decomposition.insert(family.to_owned(), json!(power));
        }
        let mut units = Vec::new();
        if let Some(declared) = plan.formats.declared_units.get(&key) {
            units.extend(declared.iter().map(String::as_str));
        } else if let Some((receiver, measure)) = plan.measure_receiver(key.0, key.1) {
            let owner = if receiver.is_empty() {
                Some(key.0)
            } else {
                plan.execution
                    .key_at(plan.instant, receiver)
                    .and_then(|path| plan.execution.site_at(&path))
            };
            if let Some(table) = owner.and_then(|site| plan.formats.units.get(&(site, measure))) {
                units.extend(table.keys().map(String::as_str));
            }
        }
        result["units"] = Value::Array(
            units
                .into_iter()
                .map(|name| json!({"name":name,"decomposition":decomposition}))
                .collect(),
        );
        result["decomposition"] = Value::Object(decomposition);
    }
    if ty.list {
        result = json!({"kind":"list","element":result});
        if let Some(field) = plan.spec_at_site(key.0).declaration.data.get(key.1) {
            if let DataValue::Definition {
                list: Some(body), ..
            } = &field.value
            {
                if let Some(key) = &body.key {
                    result["key"] = json!({"fields":key.fields.iter().map(ToString::to_string).collect::<Vec<_>>()});
                }
            }
        }
    }
    result
}

fn literal(value: &ParsedValue) -> Value {
    match value {
        ParsedValue::Boolean(b) => json!(bool::from(b)),
        _ => Value::String(value.to_string()),
    }
}

/// The rows that a list declaration writes, unless one holds a reference.
fn written_rows(data: &crate::compiler::parsing::LemmaData) -> Option<Vec<Value>> {
    let DataValue::Definition {
        constraints, list, ..
    } = &data.value
    else {
        return None;
    };
    if let Some(body) = list {
        let mut rows = Vec::new();
        for row in &body.rows {
            let InstanceListRow::Fields { bindings, .. } = row else {
                return None;
            };
            let mut fields = Map::new();
            for binding in bindings {
                let WithRhs::Literal(value) = &binding.rhs else {
                    return None;
                };
                fields.insert(binding.path.to_string(), literal(value));
            }
            rows.push(Value::Object(fields));
        }
        return Some(rows);
    }
    let mut values = Vec::new();
    for command in constraints
        .iter()
        .flatten()
        .filter(|c| c.command == TypeConstraintCommand::Add)
    {
        for arg in &command.args {
            let CommandArg::Literal(value) = arg else {
                return None;
            };
            values.push(literal(value));
        }
    }
    Some(values)
}

/// Compare recursive rows modulo their own definition name. Two bindings
/// of the same spec can leave different fields open to the caller.
/// Return the removed definitions with the ones that replace them.
fn share_rows(document: &mut Value, defs: &mut BTreeMap<String, Value>) -> Vec<(String, String)> {
    fn references(row: &mut Value) -> impl Iterator<Item = &mut Value> {
        let objects = match row.get("oneOf") {
            Some(_) => row["oneOf"]
                .as_array_mut()
                .expect("BUG: spec list alternatives")
                .as_mut_slice(),
            None => std::slice::from_mut(row),
        };
        objects
            .iter_mut()
            .flat_map(|object| {
                object["properties"]
                    .as_object_mut()
                    .expect("BUG: input properties are an object")
                    .values_mut()
            })
            .filter_map(|property| property.get_mut("items")?.get_mut("$ref"))
    }
    let mut shapes = std::collections::HashMap::new();
    let mut aliases = BTreeMap::new();
    defs.retain(|name, row| {
        let own = format!("#/$defs/{name}");
        let mut shape = row.clone();
        for link in references(&mut shape) {
            if *link == own {
                *link = json!("#")
            }
        }
        match shapes.entry(shape) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(own);
                true
            }
            std::collections::hash_map::Entry::Occupied(slot) => {
                aliases.insert(own, slot.get().clone());
                false
            }
        }
    });
    if !aliases.is_empty() {
        for row in defs.values_mut().chain(std::iter::once(document)) {
            for link in references(row) {
                if let Some(target) =
                    aliases.get(link.as_str().expect("BUG: row reference is a string"))
                {
                    *link = Value::String(target.clone());
                }
            }
        }
    }
    aliases
        .into_iter()
        .map(|(name, link)| {
            let own = |link: &str| link.trim_start_matches("#/$defs/").to_owned();
            (own(&name), own(&link))
        })
        .collect()
}

// The same definition may be used directly, or in a list whose owner
// supplies some of the row inputs.
type Row = (usize, BTreeSet<usize>);

/// A row schema describes a supplied list. Numbered fields inside it
/// still resolve relative to the document root. Only the enclosing arrays
/// are replacements, never an intervening written position.
#[derive(Clone, Default)]
struct RowPath {
    segments: Vec<crate::runtime::Segment>,
    supplied: Vec<usize>,
}

impl RowPath {
    fn child(&self, list: &str) -> Self {
        let mut path = self.clone();
        path.segments
            .extend(super::data::segments(list).expect("BUG: declared row path"));
        path.supplied.push(path.segments.len());
        path.segments.push(crate::runtime::Segment::Position(1));
        path
    }
}

struct Builder<'a> {
    plan: &'a Schema<'a>,
    limit: Option<usize>,
    names: BTreeMap<Row, String>,
    allocated: BTreeMap<String, usize>,
    pending: Vec<(Row, RowPath)>,
    consumers: Consumers<'a>,
    /// The rules that need each field of a row definition. Every list of a spec
    /// shares its definition, so these stay beside it.
    row_consumers: BTreeMap<String, BTreeMap<String, BTreeSet<&'a str>>>,
}

impl Builder<'_> {
    fn reference(&mut self, site: usize, list: Member, parent: &RowPath, field: &str) -> Value {
        let key = (site, self.plan.execution.bound_row_inputs(list));
        let name = match self.names.entry(key) {
            std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
            std::collections::btree_map::Entry::Vacant(entry) => {
                let title = if self
                    .plan
                    .spec_at_site(site)
                    .declaration
                    .name
                    .starts_with(crate::runtime::VARIANT_PREFIX)
                {
                    field.to_owned()
                } else {
                    title(self.plan.spec_at_site(site))
                };
                let base = format!("LemmaRow_{}", title.replace(['@', '/', ' '], "_"));
                let mut name = base.clone();
                while self.allocated.contains_key(&name) {
                    let suffix = self
                        .allocated
                        .get_mut(&base)
                        .expect("BUG: duplicate row has an allocated base name");
                    *suffix += 1;
                    name = format!("{base}_{suffix}");
                }
                self.allocated.insert(name.clone(), 1);
                let path = if self.plan.formats.references.numbered.is_empty() {
                    RowPath::default()
                } else {
                    parent.child(field)
                };
                self.pending.push((entry.key().clone(), path));
                entry.insert(name)
            }
        };
        json!({"$ref":format!("#/$defs/{name}")})
    }

    /// The schema of one input. The caller adds the rules that need it.
    fn property(
        &mut self,
        key: Member,
        full: &str,
        data: &crate::compiler::parsing::LemmaData,
        parent: &RowPath,
        path: &[Value],
    ) -> Value {
        let plan = self.plan;
        let ty = &plan.formats.member_types[&key];
        let info = resolved_type(plan, key);
        let mut property = if ty.list {
            let mut array = json!({"type":"array"});
            if let Some(limit) = self.limit {
                array["maxItems"] = limit.into()
            }
            if let Some(&child) = plan.formats.rows.get(&key) {
                array["items"] = self.reference(child, key, parent, full);
            } else {
                let mut item = scalar(ty.kind, &info["element"]);
                if let Some(pattern) = item
                    .as_object_mut()
                    .expect("BUG: scalar schema is an object")
                    .remove("pattern")
                {
                    array["allOf"] = json!([{"items":{"pattern":pattern}}]);
                }
                array["items"] = item;
            }
            array
        } else {
            scalar(ty.kind, &info)
        };
        if let Some(options) = plan.literal_choices(key) {
            if !options.is_empty() {
                let schema = if ty.list {
                    &mut property["items"]
                } else {
                    &mut property
                };
                schema["enum"] = json!(options);
            }
        }
        if let Some(help) = plan.member_help(key, ty.kind) {
            property["description"] = json!(help);
        }
        property["x-lemma-type"] = info;
        property["x-lemma-path"] = json!(path);
        for (bounds, element) in [(&*plan.bounds, false), (&plan.formats.element_bounds, true)] {
            let Some(Some(bounds)) = bounds.get(&key) else {
                continue;
            };
            let target = if element {
                &mut property["items"]
            } else {
                &mut property
            };
            target["x-lemma-bounds"] = bounds
                .iter()
                .map(|bound| {
                    json!({
                        "command": bound.command.to_string(),
                        "value": bound.value.to_string(),
                        "exclusive": bound.exclusive
                    })
                })
                .collect();
            if ty.list && !element {
                for bound in bounds {
                    let ParsedValue::Number(n) = &bound.value else {
                        unreachable!("BUG: list limits are whole numbers")
                    };
                    let size = u64::from(n.to_u32().expect("BUG: validated list limit"));
                    match bound.command {
                        TypeConstraintCommand::Minimum => {
                            target["minItems"] = size.into();
                        }
                        TypeConstraintCommand::Maximum => {
                            target["maxItems"] = target["maxItems"]
                                .as_u64()
                                .map_or(size, |v| v.min(size))
                                .into();
                        }
                        _ => unreachable!("BUG: unexpected list limit"),
                    }
                }
            }
        }
        if ty.list {
            let inherited = plan.formats.list_parents.get(&key).into_iter().flatten();
            let rows = inherited
                .map(|&parent| &plan.spec_at_site(key.0).declaration.data[parent])
                .chain([data])
                .map(written_rows)
                .collect::<Option<Vec<_>>>()
                .map(|rows| rows.concat());
            if let Some(rows) = rows.filter(|rows| !rows.is_empty()) {
                property["default"] = Value::Array(rows);
            }
        } else if let Some(value) = plan.formats.defaults.get(&key) {
            property["default"] = literal(value);
        }
        if let Some(suggestion) = plan.formats.suggestions.get(&key) {
            property["examples"] = json!([literal(suggestion)]);
        }
        property
    }

    fn object(
        &mut self,
        site: usize,
        bindings: Option<&BTreeSet<usize>>,
        parent: &RowPath,
    ) -> Value {
        let row = bindings.is_some();
        let plan = self.plan;
        let mut name = title(plan.spec_at_site(site));
        if row {
            name.push_str(" row")
        }
        let mut row_rules = row.then(|| plan.consumers(site));
        let mut properties = Map::new();
        let mut required = Vec::new();
        let mut stack = vec![(site, String::new(), Vec::new(), false)];
        while let Some((d, prefix, path, numbered)) = stack.pop() {
            let spec = plan.spec_at_site(d);
            for (label, data) in spec.declaration.data.iter().enumerate() {
                if prefix.is_empty() && bindings.is_some_and(|bound| bound.contains(&label)) {
                    continue;
                }
                let key = (d, label);
                let field = &data.reference.name;
                let full = format!("{prefix}{field}");
                if let Some(child) = plan
                    .execution
                    .inherited_definition(key, plan.instant)
                    .or_else(|| plan.formats.children.get(&key).copied())
                {
                    let mut nested = path.clone();
                    nested.push(
                        json!({"uses":field,"spec":plan.spec_at_site(child).declaration.name}),
                    );
                    stack.push((child, format!("{full}."), nested, numbered));
                }
                if let Some(&(child, count)) = plan.formats.references.numbered.get(&key) {
                    for position in (1..=count).rev() {
                        stack.push((child, format!("{full}.{position}."), path.clone(), true));
                    }
                    continue;
                }
                if numbered
                    && !super::data::segments(&full).is_some_and(|segments| {
                        let mut absolute = parent.segments.clone();
                        absolute.extend(segments);
                        plan.execution
                            .key_at(plan.instant, &absolute)
                            .is_some_and(|key| {
                                plan.execution
                                    .written_input(key, &absolute, &parent.supplied)
                            })
                    })
                {
                    if let Some(&child) = plan.formats.rows.get(&key) {
                        if let DataValue::Definition {
                            list: Some(list), ..
                        } = &data.value
                        {
                            for position in (1..=list.rows.len()).rev() {
                                stack.push((
                                    child,
                                    format!("{full}.{position}."),
                                    path.clone(),
                                    true,
                                ));
                            }
                        }
                    }
                    continue;
                }
                let Some(&node) = plan.formats.references.writable.get(&key) else {
                    continue;
                };
                let rules = if row {
                    self.consumers.of(vec![node])
                } else {
                    self.consumers.of_own(vec![node])
                };
                // An import that provides a list type also exposes a separate instance.
                // Its inputs count only when a rule reads that instance.
                let used = if let Some(local) = &mut row_rules {
                    path.is_empty() || !local.of(vec![node]).is_empty()
                } else {
                    plan.formats
                        .references
                        .inputs
                        .get(&full)
                        .is_some_and(|ids| !self.consumers.of_own(ids.clone()).is_empty())
                };
                let list = plan.formats.member_types[&key].list;
                let mut property = self.property(key, &full, data, parent, &path);
                if let Some(bound) = bindings {
                    property["x-lemma-needed-by-rules"] = json!([]);
                    if !rules.is_empty() {
                        self.row_consumers
                            .entry(self.names[&(site, bound.clone())].clone())
                            .or_default()
                            .entry(full.clone())
                            .or_default()
                            .extend(rules);
                    }
                } else {
                    property["x-lemma-needed-by-rules"] = json!(rules);
                }
                if property.get("default").is_none() && !list && used {
                    required.push(full.clone())
                }
                properties.insert(full, property);
            }
        }
        // A book input that only rows or imports read has its own path.
        let shared = &plan.formats.shared_inputs;
        for (full, &(d, label)) in shared.get(&site).filter(|_| !row).into_iter().flatten() {
            if properties.contains_key(full) {
                continue;
            }
            let rules = self
                .consumers
                .of(plan.formats.references.inputs[full].clone());
            let spec = plan.spec_at_site(d);
            let data = &spec.declaration.data[label];
            let path = [json!({"uses":spec.declaration.name,"spec":spec.declaration.name})];
            let mut property = self.property((d, label), full, data, parent, &path);
            property["x-lemma-needed-by-rules"] = json!(rules);
            let list = plan.formats.member_types[&(d, label)].list;
            if property.get("default").is_none() && !list && !rules.is_empty() {
                required.push(full.clone())
            }
            properties.insert(full.clone(), property);
        }
        if row
            && plan
                .spec_at_site(site)
                .declaration
                .name
                .starts_with(crate::runtime::VARIANT_PREFIX)
        {
            let mut alternatives = Vec::new();
            for option in plan.spec_at_site(site).declaration.data.iter().skip(1) {
                let tag = &option.reference.name;
                let prefix = format!("{tag}.");
                let mut fields = Map::new();
                fields.insert("spec".into(), json!({"const":tag}));
                for (path, property) in &properties {
                    if let Some(field) = path.strip_prefix(&prefix) {
                        fields.insert(field.to_owned(), property.clone());
                    }
                }
                alternatives.push(json!({"type":"object","properties":fields,
                    "required":["spec"],"additionalProperties":false}));
            }
            return json!({"oneOf":alternatives});
        }
        required.sort();
        let mut schema =
            json!({"type":"object","title":name,"additionalProperties":row,"required":required});
        if let Some(text) = &plan.spec_at_site(site).declaration.commentary {
            schema["description"] = json!(text);
        }
        if row {
            schema["propertyNames"] = json!({"enum":properties.keys().collect::<Vec<_>>()})
        }
        schema["properties"] = Value::Object(properties);
        schema
    }
}

fn scalar(kind: Option<PrimitiveKind>, info: &Value) -> Value {
    const NUMBER: &str = r"[+-]?[0-9]+(?:\.[0-9]+)?";
    match kind {
        Some(PrimitiveKind::Boolean) => json!({"type":"boolean"}),
        Some(PrimitiveKind::Number) => json!({"type":"string","pattern":format!("^{NUMBER}$")}),
        Some(PrimitiveKind::Measure)
            if info["units"]
                .as_array()
                .is_some_and(|units| !units.is_empty()) =>
        {
            let names = info["units"]
                .as_array()
                .expect("BUG: units are an array")
                .iter()
                .map(|unit| {
                    unit["name"]
                        .as_str()
                        .expect("BUG: unit has a name")
                        .replace('.', r"\.")
                })
                .collect::<Vec<_>>();
            json!({"type":"string","pattern":format!("^{NUMBER} +(?:{})$",names.join("|"))})
        }
        _ => json!({"type":"string"}),
    }
}
