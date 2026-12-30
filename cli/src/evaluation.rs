//! Request binding and response presentation shared by command-line clients.
use anyhow::{anyhow, bail, ensure, Result};
use lemma_engine::{parsing::PrimitiveKind, Data, InputKind, InputValue, Plan};
use lemma_engine::{DecimalNumber, Error};
use serde_json::Value;
use std::num::NonZeroUsize;

/// Decode a selection supplied by a package caller.
pub fn effective_date(date: Option<&str>) -> Result<lemma_engine::parsing::DateTimeValue, Error> {
    match date {
        Some(at) => lemma_engine::parsing::parser::selection_date(at)
            .map_err(|error| Error::invalid_argument(error.message(), Some("effective"))),
        None => Ok(crate::openapi::now()),
    }
}

pub const DECIMAL_INPUT: &str =
    "Supply the number as a decimal string to preserve its exact value.";

pub fn selected_rules(rules: Option<Vec<String>>) -> Result<Vec<String>, Error> {
    let Some(mut names) = rules else {
        return Ok(Vec::new());
    };
    if names.is_empty() {
        return Err(Error::invalid_argument(
            "Select at least one rule or omit the selection to evaluate all rules.",
            Some("rules"),
        ));
    }
    for (index, name) in names.iter_mut().enumerate() {
        *name = name.trim().to_owned();
        if name.is_empty() {
            return Err(Error::invalid_argument(
                "Expected a rule name.",
                Some(&format!("rules.{}", index + 1)),
            ));
        }
    }
    Ok(names)
}

pub fn comma_separated_rules(names: Option<&str>) -> Result<Vec<String>, Error> {
    selected_rules(names.map(|names| names.split(',').map(str::to_owned).collect()))
}

pub fn invalid_option(field: &str) -> Error {
    let message = match field {
        "spec" => "Expected a spec name.",
        "book" => "Expected a book name.",
        "effective" => "Expected a selection date.",
        "rules" => "Expected a rule name or a list of rule names.",
        "explain" => "Expected true or false.",
        "explain_levels" | "x-explain-levels" => "Expected a positive whole number.",
        "data" => "Expected an object containing input values.",
        "sources" => "Expected source text or labelled documents.",
        _ => return unknown_option(field),
    };
    Error::invalid_argument(message, Some(field))
}

pub fn unknown_option(field: &str) -> Error {
    let message = match field {
        "rule" => "Use 'rules' to select a rule or a list of rules.",
        _ => "Unknown evaluation option.",
    };
    Error::invalid_argument(message, Some(field))
}

/// Attribute a date literal to the argument that supplied it.
fn date_error(error: lemma_engine::Error, argument: &str) -> lemma_engine::Error {
    use lemma_engine::{DiagnosticKind, Error};
    match error {
        Error::Parse(parse) => Error::invalid_argument(parse.message(), Some(argument)),
        Error::Source(issue) if matches!(issue.kind, DiagnosticKind::InvalidSelection) => {
            Error::invalid_argument(&issue.message, Some(argument))
        }
        _ => error,
    }
}

pub fn duplicate_input(path: &str) -> Error {
    Error::invalid_argument(
        "This input was supplied more than once.",
        Some(&path.to_ascii_lowercase()),
    )
}

pub fn unknown_book(book: &str) -> Error {
    Error::invalid_argument(format!("Unknown book '{book}'."), Some("book"))
}

pub fn merge_arguments(payload: &mut Value, arguments: &[String]) -> Result<()> {
    let Value::Object(fields) = payload else {
        bail!(invalid_option("data"));
    };
    fields.retain(|_, value| !value.is_null());
    for pair in arguments {
        let (key, value) = pair
            .split_once('=')
            .ok_or_else(|| anyhow!("expected name=value"))?;
        ensure!(
            fields
                .insert(key.into(), Value::String(value.into()))
                .is_none(),
            duplicate_input(key)
        );
    }
    Ok(())
}

/// Capture the host clock once at Lemma's microsecond resolution.
pub fn now() -> jiff::Timestamp {
    jiff::Timestamp::from_microsecond(jiff::Timestamp::now().as_microsecond())
        .expect("BUG: the current timestamp is representable in microseconds")
}

/// The host request selects a date. The compiled plan itself is reusable.
pub struct Target {
    pub plan: Plan,
    pub effective_at: jiff::Timestamp,
}

impl Target {
    pub fn new<'a, 'b>(
        engine: &lemma_engine::Engine,
        spec: impl Into<lemma_engine::SpecName<'a>>,
        effective_at: impl Into<lemma_engine::Effective<'b>>,
    ) -> Result<Self, lemma_engine::Error> {
        let effective_at = jiff::Timestamp::try_from(effective_at.into())
            .map_err(|error| date_error(error, "effective"))?;
        let plan = engine.plan(spec)?;
        plan.show(effective_at)?;
        Ok(Self { plan, effective_at })
    }
    pub fn spec(&self) -> &lemma_engine::Spec {
        self.plan
            .show(self.effective_at)
            .expect("BUG: validated target must have a declaration")
    }
}

pub struct Inputs {
    pub data: Data,
    pub evaluation_at: String,
}

/// Keep the request path and cause separate for structured clients.
pub fn request_error(error: anyhow::Error) -> Error {
    error
        .downcast::<Error>()
        .unwrap_or_else(|error| Error::invalid_argument(error, None))
}

pub fn bind(target: &Target, mut payload: Value, arguments: &[String]) -> Result<Inputs> {
    merge_arguments(&mut payload, arguments)?;
    let Value::Object(mut fields) = payload else {
        unreachable!("BUG: merge_arguments requires an object")
    };
    // The caller names the moment of the calculation. It never becomes a business field.
    let evaluation_at = match fields.remove("now") {
        Some(Value::String(date)) => date,
        Some(_) => bail!(Error::invalid_argument("Expected a date.", Some("now"))),
        None => bail!(Error::invalid_argument(
            "A calculation date is required. Supply a date such as 2026-03-15.",
            Some("now")
        )),
    };
    if fields.is_empty() {
        return Ok(Inputs {
            data: Data::new(),
            evaluation_at,
        });
    }
    let mut pending = vec![(fields, String::new(), 0usize, Vec::new())];
    let mut objects = vec![Data::new()];
    let mut groups = Vec::new();
    while let Some((fields, prefix, parent, supplied_lists)) = pending.pop() {
        let mut supplied = std::collections::BTreeSet::new();
        let mut children = Vec::new();
        // Resolve types through the selected import, regardless of JSON field order.
        // Data itself retains the caller's row shape for engine intake.
        let selected = fields
            .iter()
            .find(|(key, _)| key.eq_ignore_ascii_case("spec"))
            .and_then(|(_, value)| value.as_str())
            .map(|tag| format!("{prefix}{tag}."));
        for (key, value) in &fields {
            if !value.is_null() && !supplied.insert(key.to_ascii_lowercase()) {
                return Err(duplicate_input(&format!("{prefix}{key}")).into());
            }
        }
        for (field, value) in fields {
            if value.is_null() {
                continue;
            }
            let name = field.to_ascii_lowercase();
            let base = if name == "spec" {
                &prefix
            } else {
                selected.as_ref().unwrap_or(&prefix)
            };
            let path = format!("{base}{name}");
            let invalid = |message: String| Error::invalid_argument(message, Some(&path));
            match target
                .plan
                .input_kind_in_rows(target.effective_at, &path, &supplied_lists)
                .map_err(|mut error| {
                    if let Error::UnknownInput { suggestion, .. } = &mut error {
                        if suggestion
                            .as_deref()
                            .and_then(|name| name.strip_prefix(base))
                            .is_some_and(|name| supplied.contains(name))
                        {
                            *suggestion = None;
                        }
                    }
                    error
                })? {
                InputKind::Rows => {
                    let Value::Array(rows) = value else {
                        bail!(invalid("Expected an array of rows.".into()));
                    };
                    let start = objects.len();
                    objects.resize_with(start + rows.len(), Data::new);
                    groups.push((parent, name, start..objects.len()));
                    let mut nested = supplied_lists.clone();
                    nested.push(path.split('.').count());
                    for (i, row) in rows.into_iter().enumerate() {
                        let Value::Object(row) = row else {
                            bail!(Error::invalid_argument(
                                "Expected a row of named fields.",
                                Some(&format!("{path}.{}", i + 1))
                            ));
                        };
                        children.push((
                            row,
                            format!("{path}.{}.", i + 1),
                            start + i,
                            nested.clone(),
                        ));
                    }
                }
                InputKind::List(kind) => {
                    let Value::Array(values) = value else {
                        bail!(invalid(format!("Expected an array for the {kind} list.")));
                    };
                    let items = values
                        .into_iter()
                        .enumerate()
                        .map(|(index, value)| {
                            let item = format!("{path}.{}", index + 1);
                            ensure!(
                                !value.is_null(),
                                Error::invalid_argument("Expected a list item.", Some(&item))
                            );
                            input_literal(kind, value, false, &item)
                        })
                        .collect::<Result<_>>()?;
                    objects[parent].insert(name, InputValue::List(items));
                }
                InputKind::Scalar(kind) => {
                    let item = input_literal(kind, value, true, &path)?;
                    objects[parent].insert(name, item);
                }
            }
        }
        pending.extend(children.into_iter().rev());
    }
    for (parent, name, range) in groups.into_iter().rev() {
        let rows = range
            .map(|index| std::mem::take(&mut objects[index]))
            .collect();
        objects[parent].insert(name, InputValue::Rows(rows));
    }
    Ok(Inputs {
        data: objects.swap_remove(0),
        evaluation_at,
    })
}

fn input_literal(
    kind: PrimitiveKind,
    value: Value,
    direct: bool,
    path: &str,
) -> Result<InputValue> {
    let value = match value {
        Value::Object(map) if matches!(kind, PrimitiveKind::Measure | PrimitiveKind::Ratio) => {
            if map.len() != 1 {
                bail!(Error::invalid_argument(
                    "Expected one unit and its value.",
                    Some(path)
                ));
            }
            let (unit, magnitude) = map.into_iter().next().expect("BUG: single unit");
            let Value::String(number) = magnitude else {
                let message = if magnitude.is_number() {
                    DECIMAL_INPUT
                } else {
                    "Supply the amount as a decimal string."
                };
                bail!(Error::invalid_argument(
                    message,
                    Some(&format!("{path}.{unit}"))
                ));
            };
            Value::String(format!("{number} {unit}"))
        }
        other => other,
    };
    literal(kind, value, direct).map_err(|error| Error::invalid_argument(error, Some(path)).into())
}

fn literal(kind: PrimitiveKind, value: Value, direct: bool) -> Result<InputValue> {
    let mismatch = |received: &str| {
        let expected = kind.to_string().to_ascii_lowercase();
        anyhow!("Expected {expected}. Received {received}.")
    };
    let text = match value {
        Value::Bool(v) if kind == PrimitiveKind::Boolean => return Ok(v.into()),
        Value::String(s) => s,
        Value::Number(_) => bail!(DECIMAL_INPUT),
        Value::Array(_) => return Err(mismatch("a list")),
        Value::Bool(value) => return Err(mismatch(&format!("the boolean `{value}`"))),
        Value::Object(_) => return Err(mismatch("an object")),
        Value::Null => return Err(mismatch("null")),
    };
    let endpoint = match kind {
        PrimitiveKind::NumberRange => Some(PrimitiveKind::Number),
        PrimitiveKind::RatioRange => Some(PrimitiveKind::Ratio),
        PrimitiveKind::MeasureRange => Some(PrimitiveKind::Measure),
        PrimitiveKind::DateRange => Some(PrimitiveKind::Date),
        PrimitiveKind::TimeRange => Some(PrimitiveKind::Time),
        _ => None,
    };
    if let Some(element) = endpoint {
        let (lo, hi) = text
            .split_once("...")
            .ok_or_else(|| anyhow!("Expected a range with two endpoints separated by `...`."))?;
        return Ok((scalar(element, lo.trim())?..scalar(element, hi.trim())?).into());
    }
    if direct && matches!(kind, PrimitiveKind::Measure | PrimitiveKind::Ratio) {
        return Ok(text.into());
    }
    scalar(kind, &text)
}

fn decimal(text: &str) -> Result<DecimalNumber> {
    text.parse::<DecimalNumber>()
        .map_err(|error| anyhow!("Invalid number: {error}."))
}

fn scalar(kind: PrimitiveKind, text: &str) -> Result<InputValue> {
    let raw = text.trim();
    Ok(match kind {
        PrimitiveKind::Text => text.into(),
        PrimitiveKind::Number => decimal(raw)?.into(),
        PrimitiveKind::Boolean => raw
            .parse::<bool>()
            .map_err(|_| anyhow!("Expected true or false."))?
            .into(),
        PrimitiveKind::Time => InputValue::Time(raw.into()),
        PrimitiveKind::Date => InputValue::Date(raw.into()),
        PrimitiveKind::Measure => {
            let (magnitude, unit) = raw
                .split_once(char::is_whitespace)
                .ok_or_else(|| anyhow!("Include the unit after the amount."))?;
            InputValue::Amount(decimal(magnitude)?.into(), unit.trim().into())
        }
        PrimitiveKind::Ratio => {
            if let Some(value) = raw.strip_suffix("%%") {
                InputValue::Permille(decimal(value)?)
            } else if let Some(value) = raw.strip_suffix('%') {
                InputValue::Percent(decimal(value)?)
            } else {
                bail!("Expected a ratio.");
            }
        }
        _ => bail!("Expected a value of kind {kind}."),
    })
}

use lemma_engine::{Answer, ExplanationGraph, Outcome, Requirement};
use serde_json::json;
use super_table::{presets, Table};

type Rows<'a> = indexmap::IndexMap<String, (&'a lemma_engine::Spec, String)>;

/// How much of each result to explain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Explain {
    Nothing,
    Everything,
    /// Stop after this number of levels of rules.
    Levels(NonZeroUsize),
}

impl Explain {
    /// Read the options of a request.
    pub fn from_options(explain: bool, levels: Option<usize>) -> Result<Self, Error> {
        Self::validate(explain, levels, "explain_levels")
    }

    pub fn from_text(explain: bool, levels: Option<&str>, field: &str) -> Result<Self, Error> {
        let levels = levels
            .map(str::parse)
            .transpose()
            .map_err(|_| invalid_option(field))?;
        Self::validate(explain, levels, field)
    }

    fn validate(explain: bool, levels: Option<usize>, field: &str) -> Result<Self, Error> {
        let levels = levels
            .map(|n| NonZeroUsize::new(n).ok_or_else(|| invalid_option(field)))
            .transpose()?;
        match (explain, levels) {
            (false, None) => Ok(Self::Nothing),
            (false, Some(_)) => Err(Error::invalid_argument(
                "Enable explanations before setting the number of levels.",
                Some(field),
            )),
            (true, None) => Ok(Self::Everything),
            (true, Some(levels)) => Ok(Self::Levels(levels)),
        }
    }

    fn with<T>(self, outcome: &Outcome, read: impl FnOnce(&ExplanationGraph) -> T) -> Option<T> {
        match self {
            Self::Nothing => None,
            Self::Everything => Some(read(outcome.explain())),
            Self::Levels(levels) => Some(read(&outcome.explain_to(levels))),
        }
    }
}

pub struct Evaluation<'a> {
    target: &'a Target,
    answer: Answer,
    /// The requested results by name.
    rules: Vec<(String, Outcome)>,
}

impl<'a> Evaluation<'a> {
    /// Evaluate the selected rules, or all rules of the spec. Select a rule of an instance below
    /// the spec by its path, such as `staff.2.salary`.
    pub fn run(target: &'a Target, inputs: Inputs, selected: &[String]) -> Result<Self> {
        let declared = &target.spec().declaration.rules;
        let mut names = indexmap::IndexSet::new();
        if selected.is_empty() {
            names.extend(declared.iter().map(|rule| rule.name.clone()));
        } else {
            names.extend(selected.iter().map(|name| name.to_ascii_lowercase()));
        }
        let answer = target
            .plan
            .evaluate(target.effective_at, &inputs.evaluation_at, inputs.data)
            .map_err(|error| date_error(error, "now"))?;
        let rules = names
            .into_iter()
            .map(|name| {
                let outcome = answer.rule(&name)?;
                Ok((name, outcome))
            })
            .collect::<Result<_>>()?;
        Ok(Self {
            target,
            answer,
            rules,
        })
    }

    fn value_json(&self, name: &str, outcome: &Outcome, rows: &mut Rows<'a>) -> Value {
        use lemma_engine::Value as Evaluated;
        let mut result = json!({"result":outcome.format()});
        let Some(value) = outcome.value() else {
            result["violations"] = json!(outcome.violations());
            return result;
        };
        result["value"] = json!(&value);
        match value {
            Evaluated::Boolean(b) => result["boolean"] = json!(b),
            Evaluated::Text(text) => result["text"] = json!(text),
            Evaluated::Number(_) => {
                let field = match self.target.plan.primitive(self.target.effective_at, name) {
                    Some(PrimitiveKind::Date) => "date",
                    Some(PrimitiveKind::Time) => "time",
                    _ => "number",
                };
                result[field] = json!(outcome.format());
            }
            Evaluated::Instance => {
                let (declaration, instance) = self
                    .target
                    .plan
                    .evaluated_instance(outcome)
                    .expect("BUG: an instance has a definition");
                let spec = &declaration.declaration.name;
                result["result"] = json!(instance);
                if instance
                    .split('.')
                    .next_back()
                    .is_some_and(|s| s.parse::<usize>().is_ok())
                {
                    let entry = rows.entry(instance.clone());
                    let index = entry.index();
                    entry.or_insert_with(|| (declaration, name.to_owned()));
                    result["row"] = json!({"instance":instance,"spec":spec,"index":index});
                } else {
                    result["spec"] = json!({"instance":instance,"spec":spec});
                }
            }
            Evaluated::List { .. }
            | Evaluated::Keyed { .. }
            | Evaluated::Range(_)
            | Evaluated::Amount(..)
            | Evaluated::Ratio(_) => {}
        }
        if let Some(preferred) = outcome.preferred_unit() {
            result["preferred_unit"] = json!(preferred);
        }
        let mut measure = serde_json::Map::new();
        let mut ratio = serde_json::Map::new();
        for unit in outcome.units() {
            for (values, value) in [
                (&mut measure, outcome.amount_in(unit)),
                (&mut ratio, outcome.ratio_in(unit)),
            ] {
                if let Some(value) = value {
                    let mut value = json!(Evaluated::Number(value));
                    values.insert(unit.to_owned(), value["value"].take());
                }
            }
        }
        for (family, values) in [("measure", measure), ("ratio", ratio)] {
            if !values.is_empty() {
                result[family] = values.into();
            }
        }
        result
    }

    fn result_json(&self, name: &str, outcome: &Outcome, rows: &mut Rows<'a>) -> Value {
        let mut result = self.value_json(name, outcome, rows);
        if let Some(lemma_engine::Value::List { len } | lemma_engine::Value::Keyed { len }) =
            outcome.value()
        {
            let mut list = Vec::with_capacity(len);
            for index in 1..=len {
                let key = format!("{name}.{index}");
                let item = self
                    .answer
                    .get(&key)
                    .expect("BUG: result list has this index");
                list.push(self.value_json(&key, &item, rows));
            }
            let texts = list
                .iter()
                .map(|item| item["result"].as_str())
                .collect::<Option<Vec<_>>>();
            result["result"] = json!(texts.map(|texts| texts.join(", ")));
            result["list"] = Value::Array(list);
        }
        result
    }

    fn row_table(&self, mut paths: Rows<'a>) -> Vec<Value> {
        let mut table = Vec::new();
        while table.len() < paths.len() {
            let (spec, path) = paths[table.len()].clone();
            let mut row = json!({"spec":spec.declaration.name,"effective":self.target.effective_at,"data":{},"rules":{}});
            if let Some(book) = &spec.book {
                row["book"] = json!(book);
            }
            for (section, member) in spec
                .declaration
                .data
                .iter()
                .map(|d| ("data", &d.reference.name))
                .chain(spec.declaration.rules.iter().map(|r| ("rules", &r.name)))
            {
                let key = format!("{path}.{member}");
                if let Some(value) = self.answer.get(&key) {
                    row[section][member] =
                        json!({"result":self.result_json(&key,&value,&mut paths)});
                }
            }
            table.push(row);
        }
        table
    }

    pub fn json(&self, explain: Explain) -> Value {
        let mut results = serde_json::Map::new();
        let mut rows = Rows::new();
        for (name, outcome) in &self.rules {
            let violations = outcome.violations();
            let open = outcome.open().paths();
            let mut row = self.result_json(name, outcome, &mut rows);
            row["violations"] = json!(violations);
            row["required"] = json!(outcome.required());
            row["open"] = json!(open);
            row["vetoed"] = json!(!violations.is_empty());
            if let Some(primitive) = self.target.plan.primitive(self.target.effective_at, name) {
                row["rule_type"] = json!(primitive.to_string());
            } else if let Some(kind) = row["value"]["type"].as_str() {
                row["rule_type"] = json!(kind);
            }
            let choices = open
                .iter()
                .filter_map(|path| {
                    outcome
                        .options(path)
                        .map(|values| (path.clone(), json!(values)))
                })
                .collect::<serde_json::Map<_, _>>();
            if !choices.is_empty() {
                row["open_options"] = choices.into();
            }
            let explanation = explain.with(outcome, |graph| {
                let causes = graph
                    .conditions()
                    .into_iter()
                    .map(|(condition,truth)| json!({"condition":condition,"value":truth.to_string()}))
                    .collect::<Vec<_>>();
                let mut graph = json!(graph);
                for step in graph["steps"]
                    .as_array_mut()
                    .expect("BUG: explanation steps")
                {
                    if let Some(micros) = step["effective_from"].as_i64() {
                        step["effective_from"] = json!(lemma_engine::runtime::date_at(micros)
                            .expect("BUG: admitted selection"));
                    }
                }
                json!({"type":"rule","name":name,"result":outcome.format(),"graph":graph,"causes":causes})
            });
            if let Some(explanation) = explanation {
                row["explanation"] = explanation;
            }
            results.insert(name.clone(), row);
        }
        let spec = &self.target.spec().declaration;
        let mut response =
            json!({"spec":spec.name,"effective":self.target.effective_at,"results":results});
        if let Some(start) = spec.effective_from() {
            response["spec_effective_from"] = json!(start);
        }
        if let Some(end) = self.target.plan.effective_to(self.target.effective_at) {
            response["spec_effective_to"] = json!(end);
        }
        if !rows.is_empty() {
            response["rows"] = Value::Array(self.row_table(rows));
        }
        response
    }

    pub fn missing(&self) -> indexmap::IndexSet<String> {
        let mut missing = indexmap::IndexSet::new();
        for (_, outcome) in &self.rules {
            let violations = outcome.violations();
            if violations
                .iter()
                .all(|v| v.requirement == Requirement::Present)
            {
                missing.extend(violations.into_iter().map(|v| v.path));
            }
        }
        missing
    }

    pub fn choices(&self, path: &str) -> Option<Vec<lemma_engine::Choice>> {
        self.rules
            .iter()
            .find_map(|(_, outcome)| outcome.options(path))
            .or_else(|| self.target.plan.options(self.target.effective_at, path))
    }

    pub fn explanations(&self) -> String {
        let missing = self.missing();
        let trees = self
            .rules
            .iter()
            .map(|(_, outcome)| outcome.explain().to_string())
            .collect::<Vec<_>>();
        let mut output = String::new();
        if !missing.is_empty() {
            output.push_str("Missing data\n");
            for path in missing {
                output.push_str(&format!("  {path}\n"));
            }
            output.push('\n');
        }
        output.push_str(&trees.join("\n\n"));
        output
    }

    fn instance_text(&self, outcome: &Outcome) -> String {
        let instance = self.target.plan.evaluated_instance(outcome);
        instance.expect("BUG: an instance has a definition").1
    }

    pub fn text(&self, explain: Explain) -> String {
        use lemma_engine::Value as Evaluated;
        let mut table = Table::new();
        table.load_preset(presets::UTF8_FULL);
        for (name, outcome) in &self.rules {
            if let Some(tree) = explain.with(outcome, ToString::to_string) {
                table.add_row(vec![tree]);
            } else {
                let formatted = match (outcome.format(), outcome.value()) {
                    (Some(text), _) => text.to_owned(),
                    // The amount is exact, but its unit has no usable size.
                    (None, Some(Evaluated::Amount(..) | Evaluated::Range(..))) => {
                        "display unit unavailable".to_owned()
                    }
                    (None, Some(Evaluated::Instance)) => self.instance_text(outcome),
                    (None, Some(Evaluated::List { len } | Evaluated::Keyed { len })) => (1..=len)
                        .map(|index| {
                            let item = self
                                .answer
                                .get(&format!("{name}.{index}"))
                                .expect("BUG: result list has this index");
                            match item.format() {
                                Some(text) => text.to_owned(),
                                None if item.value().is_some() => self.instance_text(&item),
                                None => violations_text(&item),
                            }
                        })
                        .collect::<Vec<_>>()
                        .join(", "),
                    (None, _) => violations_text(outcome),
                };
                if self.rules.len() == 1 {
                    return formatted;
                }
                table.add_row(vec![name.as_str(), formatted.as_str()]);
            }
        }
        table.to_string()
    }
}

fn violations_text(outcome: &Outcome) -> String {
    let violations = outcome.violations();
    let lines = violations.iter().map(ToString::to_string);
    lines.collect::<Vec<_>>().join("\n")
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn missing_options_include_later_branches_but_prompts_start_with_the_guard() {
        let mut engine = lemma_engine::Engine::new();
        engine
            .load(
                "spec pricing
data quantity: number -> options 1, 5
data waived: boolean
rule charge: quantity * 10
  unless waived then 0",
            )
            .unwrap();
        let plan = Target::new(&engine, "pricing", "2026").unwrap();
        let evaluation = Evaluation::run(
            &plan,
            bind(&plan, json!({"now":"2026-03-15"}), &[]).unwrap(),
            &[],
        )
        .unwrap();
        assert_eq!(
            evaluation.missing().into_iter().collect::<Vec<_>>(),
            ["waived"]
        );
        for explain in [Explain::Nothing, Explain::Everything] {
            let response = evaluation.json(explain);
            let charge = &response["results"]["charge"];
            assert_eq!(charge["open"], json!(["waived", "quantity"]));
            assert_eq!(charge["violations"].as_array().unwrap().len(), 1);
            assert_eq!(
                charge["open_options"]["quantity"],
                json!(evaluation.choices("quantity").unwrap())
            );
        }
    }
}
