//! Request binding and response presentation shared by command-line clients.
use anyhow::{anyhow, bail, ensure, Result};
use lemma_engine::DecimalNumber;
use lemma_engine::{parsing::PrimitiveKind, Data, InputKind, InputValue, Plan};
use serde_json::Value;
use std::num::NonZeroUsize;

pub fn merge_arguments(payload: &mut Value, arguments: &[String]) -> Result<()> {
    let Value::Object(fields) = payload else {
        bail!("stdin must contain a JSON object");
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
            "Duplicate data key '{}'",
            key.to_ascii_lowercase()
        );
    }
    Ok(())
}

/// The host request selects a date. The compiled plan itself is reusable.
pub struct Target {
    pub plan: Plan,
    pub effective_at: chrono::DateTime<chrono::Utc>,
}

impl Target {
    pub fn new<'a, 'b>(
        engine: &lemma_engine::Engine,
        spec: impl Into<lemma_engine::SpecName<'a>>,
        effective_at: impl Into<lemma_engine::Effective<'b>>,
    ) -> Result<Self, lemma_engine::Error> {
        let effective_at = chrono::DateTime::try_from(effective_at.into())?;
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

pub fn bind(target: &Target, mut payload: Value, arguments: &[String]) -> Result<Inputs> {
    merge_arguments(&mut payload, arguments)?;
    let Value::Object(mut fields) = payload else {
        unreachable!("BUG: merge_arguments requires an object")
    };
    // The caller names the moment of the calculation. It never becomes a business field.
    let evaluation_at = match fields.remove("now") {
        Some(Value::String(date)) => date,
        Some(_) => bail!("now: expected a date"),
        None => bail!(
            "now: required, supply the moment of the calculation, such as 2026-03-15T12:00:00Z"
        ),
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
        let mut names = std::collections::BTreeSet::new();
        let mut children = Vec::new();
        // Resolve types through the selected import, regardless of JSON field order.
        // Data itself retains the caller's row shape for engine intake.
        let selected = fields
            .iter()
            .find(|(key, _)| key.eq_ignore_ascii_case("spec"))
            .and_then(|(_, value)| value.as_str())
            .map(|tag| format!("{prefix}{tag}."));
        for (field, value) in fields {
            if value.is_null() {
                continue;
            }
            let name = field.to_ascii_lowercase();
            ensure!(names.insert(name.clone()), "Duplicate data key '{name}'");
            let base = if name == "spec" {
                &prefix
            } else {
                selected.as_ref().unwrap_or(&prefix)
            };
            let path = format!("{base}{name}");
            match target
                .plan
                .input_kind_in_rows(target.effective_at, &path, &supplied_lists)?
            {
                InputKind::Rows => {
                    let Value::Array(rows) = value else {
                        bail!("{path}: expected an array of rows");
                    };
                    let start = objects.len();
                    objects.resize_with(start + rows.len(), Data::new);
                    groups.push((parent, name, start..objects.len()));
                    let mut nested = supplied_lists.clone();
                    nested.push(path.split('.').count());
                    for (i, row) in rows.into_iter().enumerate() {
                        let Value::Object(row) = row else {
                            bail!("{path}: expected an object at row {}", i + 1);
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
                        bail!("Request error: data '{path}': literal overlay is not valid for list data ({kind} list) (suggestion: fix the overlay for '{path}')");
                    };
                    let items = values
                        .into_iter()
                        .enumerate()
                        .map(|(index, value)| {
                            ensure!(!value.is_null(), "{path}: list item {} is null", index + 1);
                            literal(kind, value, false)
                                .map_err(|e| anyhow!("{path}: list item {}: {e}", index + 1))
                        })
                        .collect::<Result<_>>()?;
                    objects[parent].insert(name, InputValue::List(items));
                }
                InputKind::Scalar(kind) => {
                    let item = literal(kind, value, true).map_err(|e| anyhow!("{path}: {e}"))?;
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

fn literal(kind: PrimitiveKind, value: Value, direct: bool) -> Result<InputValue> {
    let text = match value {
        Value::Bool(v) if kind == PrimitiveKind::Boolean => return Ok(v.into()),
        Value::String(s) => s,
        Value::Number(n) => bail!("pass as string: \"{n}\""),
        Value::Array(_) => bail!("array overlay requires a list"),
        Value::Object(map) if matches!(kind, PrimitiveKind::Measure | PrimitiveKind::Ratio) => {
            ensure!(map.len() == 1, "expected a single-unit map");
            let (unit, magnitude) = map.into_iter().next().expect("BUG: single unit");
            match magnitude {
                Value::Number(n) => bail!("pass as string: \"{n}\""),
                Value::String(n) => format!("{n} {unit}"),
                _ => bail!("expected a string magnitude"),
            }
        }
        _ => bail!("expected {kind}"),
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
            .ok_or_else(|| anyhow!("expected a range"))?;
        return Ok((scalar(element, lo.trim())?..scalar(element, hi.trim())?).into());
    }
    if direct && matches!(kind, PrimitiveKind::Measure | PrimitiveKind::Ratio) {
        return Ok(text.into());
    }
    scalar(kind, &text)
}

fn scalar(kind: PrimitiveKind, text: &str) -> Result<InputValue> {
    let raw = text.trim();
    Ok(match kind {
        PrimitiveKind::Text => text.into(),
        PrimitiveKind::Number => raw.parse::<DecimalNumber>()?.into(),
        PrimitiveKind::Boolean => raw.parse::<bool>()?.into(),
        PrimitiveKind::Time => InputValue::Time(raw.into()),
        PrimitiveKind::Date => InputValue::Date(raw.into()),
        PrimitiveKind::Measure => {
            let (magnitude, unit) = raw
                .split_once(char::is_whitespace)
                .ok_or_else(|| anyhow!("expected a measure unit"))?;
            InputValue::Amount(
                magnitude.parse::<DecimalNumber>()?.into(),
                unit.trim().into(),
            )
        }
        PrimitiveKind::Ratio => {
            if let Some(value) = raw.strip_suffix("%%") {
                InputValue::Permille(value.parse::<DecimalNumber>()?)
            } else if let Some(value) = raw.strip_suffix('%') {
                InputValue::Percent(value.parse::<DecimalNumber>()?)
            } else {
                bail!("expected a ratio");
            }
        }
        _ => bail!("expected {kind}"),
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
    pub fn new(explain: bool, levels: Option<NonZeroUsize>) -> Result<Self> {
        Ok(match (explain, levels) {
            (false, None) => Self::Nothing,
            (false, Some(_)) => bail!("explain levels need explanations to be on"),
            (true, None) => Self::Everything,
            (true, Some(levels)) => Self::Levels(levels),
        })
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
        let missing = |name: &str| anyhow!("Rule '{name}' not found");
        let mut names = indexmap::IndexSet::new();
        for name in selected {
            let rule = declared
                .iter()
                .find(|rule| rule.name.eq_ignore_ascii_case(name));
            names.insert(match rule {
                Some(rule) => rule.name.clone(),
                None if name.contains('.') => name.to_ascii_lowercase(),
                None => return Err(missing(name)),
            });
        }
        if selected.is_empty() {
            names.extend(declared.iter().map(|rule| rule.name.clone()));
        }
        let answer =
            target
                .plan
                .evaluate(target.effective_at, &inputs.evaluation_at, inputs.data)?;
        let rules = names
            .into_iter()
            .map(|name| {
                let outcome = answer.rule(&name).ok_or_else(|| missing(&name))?;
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
            if let Some(repository) = &spec.repository {
                row["repository"] = json!(repository);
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
