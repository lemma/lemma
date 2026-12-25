use crate::evaluation::{bind, Evaluation, Target};
use crate::output;
use anyhow::{Context, Result};
use chrono::NaiveDate;
use inquire::{validator::Validation, Confirm, DateSelect, MultiSelect, Select, Text};
use lemma_engine::DecimalNumber;
use lemma_engine::{
    parsing::{
        DataValue, ParentType, ParsedValue, PrimitiveKind, TimezoneValue, TypeConstraintCommand,
    },
    Choice, Engine, InputKind, Spec, SpecName,
};
use serde_json::{json, Value};
use std::str::FromStr;

fn spec_picker_label(spec: &Spec) -> String {
    let name = &spec.declaration.name;
    let title = match &spec.repository {
        Some(repo) => format!("{repo} {name}"),
        None => name.clone(),
    };
    format!(
        "{title} ({} data, {} rules)",
        spec.declaration.data.len(),
        spec.declaration.rules.len()
    )
}

pub fn select_plan(engine: &Engine, args: &[String], effective: Option<&String>) -> Result<Target> {
    let date = match effective {
        Some(raw) => lemma_engine::parsing::parser::selection_date(raw)?,
        None => crate::openapi::now(),
    };
    let (repo, name) = match args {
        [] => (None, None),
        [arg] => {
            let repo = engine.specs_in(arg).next().is_some();
            let local = engine
                .specs()
                .any(|s| s.repository.is_none() && s.declaration.name.eq_ignore_ascii_case(arg));
            if repo && local {
                anyhow::bail!("'{arg}' resolves to both a repository and a specification. Please specify both [repo] [spec] to disambiguate.");
            }
            if repo {
                (Some(arg.as_str()), None)
            } else {
                (None, Some(arg.as_str()))
            }
        }
        [repo, spec] => (Some(repo.as_str()), Some(spec.as_str())),
        _ => unreachable!("BUG: expected at most two positionals"),
    };
    let (repository, name) = if let Some(spec) = name {
        (repo, spec)
    } else {
        let mut specs: Vec<_> = engine
            .active_specs(&date)?
            .filter(|s| repo.is_none() || s.repository.as_deref() == repo)
            .collect();
        if repo == Some(lemma_engine::STANDARD_REPO) {
            specs.extend(engine.specs_in(lemma_engine::STANDARD_REPO));
        }
        let selected = match specs.as_slice() {
            [] => anyhow::bail!("No specs found. Add .lemma files to get started."),
            [only] => only,
            _ => {
                let labels = specs.iter().map(|s| spec_picker_label(s)).collect();
                let index = Select::new("Select a spec:", labels).raw_prompt()?.index;
                &specs[index]
            }
        };
        (
            selected.repository.as_deref(),
            selected.declaration.name.as_str(),
        )
    };
    let target: SpecName = match repository {
        Some(repo) => (repo, name).into(),
        None => name.into(),
    };
    Ok(Target::new(engine, target, &date.to_string())?)
}

pub fn select_rules(target: &Target) -> Result<Vec<String>> {
    let names: Vec<_> = target
        .spec()
        .declaration
        .rules
        .iter()
        .map(|rule| rule.name.clone())
        .collect();
    if names.is_empty() {
        return Ok(names);
    }
    let indices = (0..names.len()).collect::<Vec<_>>();
    Ok(MultiSelect::new("Select rules to evaluate:", names)
        .with_default(&indices)
        .prompt()?)
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Step {
    Field(String),
    Row(usize),
}

fn steps(key: &str) -> Vec<Step> {
    let mut result = Vec::new();
    let mut fields = Vec::new();
    for piece in key.split('.') {
        if let Ok(index) = piece.parse::<usize>() {
            result.push(Step::Field(fields.join(".")));
            fields.clear();
            result.push(Step::Row(
                index.checked_sub(1).expect("BUG: rows are one-based"),
            ));
        } else {
            fields.push(piece);
        }
    }
    if !fields.is_empty() {
        result.push(Step::Field(fields.join(".")));
    }
    result
}

fn write_at(input: &mut Value, key: &str, value: Value) {
    *slot(input, key) = value;
}
fn slot<'a>(input: &'a mut Value, key: &str) -> &'a mut Value {
    let mut target = input;
    for step in steps(key) {
        target = match step {
            Step::Field(name) => &mut target[name],
            Step::Row(index) => target
                .get_mut(index)
                .expect("BUG: prompt row must already exist"),
        };
    }
    target
}

fn supplied<'a>(input: &'a Value, path: &str) -> Option<&'a Value> {
    let mut value = input;
    for step in steps(path) {
        value = match step {
            Step::Field(name) => {
                value
                    .as_object()?
                    .iter()
                    .find(|(key, _)| key.eq_ignore_ascii_case(&name))?
                    .1
            }
            Step::Row(index) => value.get(index)?,
        };
    }
    Some(value)
}

fn row_schema<'a>(schema: &'a Value, property: &'a Value) -> Option<&'a Value> {
    let target = property["items"]["$ref"].as_str()?.strip_prefix('#')?;
    Some(
        schema
            .pointer(target)
            .expect("BUG: unresolved planned row schema"),
    )
}

fn list_prompts(
    target: &Target,
    schema: &Value,
    object: &Value,
    rules: &[String],
    input: &Value,
    prefix: &str,
) -> Vec<String> {
    object["properties"]
        .as_object()
        .expect("BUG: planned object")
        .iter()
        .filter_map(|(name, property)| {
            row_schema(schema, property)?;
            let key = format!("{prefix}{name}");
            if supplied(input, &key).is_some() {
                return None;
            }
            if prefix.is_empty()
                && !target
                    .plan
                    .needed_by(target.effective_at, name)?
                    .into_iter()
                    .any(|rule| {
                        rules.is_empty()
                            || rules
                                .iter()
                                .any(|selected| selected.eq_ignore_ascii_case(rule))
                    })
            {
                return None;
            }
            Some(key)
        })
        .collect()
}

fn field_schema<'a>(schema: &'a Value, key: &str) -> Option<&'a Value> {
    let mut value = schema;
    for step in steps(key) {
        value = match step {
            Step::Field(name) => value["properties"].get(name)?,
            Step::Row(_) => row_schema(schema, value)?,
        }
    }
    Some(value)
}

fn declared_row_count(property: &Value) -> Option<usize> {
    Some(property["default"].as_array()?.len()).filter(|&n| n > 0)
}

fn inherited_list(input: &Value, key: &str) -> Option<String> {
    let mut name = String::new();
    for step in steps(key) {
        match step {
            Step::Field(field) => {
                if !name.is_empty() {
                    name.push('.');
                }
                name.push_str(&field)
            }
            Step::Row(index) => {
                if supplied(input, &name).is_none() {
                    return Some(name);
                }
                name.push('.');
                name.push_str(&(index + 1).to_string());
            }
        }
    }
    None
}

fn next_prompt(evaluation: &Evaluation<'_>, input: &Value) -> Option<String> {
    let missing = evaluation.missing();
    let name = missing.iter().find(|key| supplied(input, key).is_none());
    assert!(
        missing.is_empty() || name.is_some(),
        "BUG: MissingData veto but no unbound key left to prompt"
    );
    name.cloned()
}

enum Task {
    Fill,
    Offer(String),
    Add(String),
    Again(String),
}

pub fn prompt_data(target: &Target, rules: &[String], input: &mut Value) -> Result<()> {
    let schema = target
        .plan
        .input_schema(target.effective_at)
        .expect("BUG: validated target has a schema");
    let mut tasks = list_prompts(target, &schema, &schema, rules, input, "")
        .into_iter()
        .rev()
        .map(Task::Offer)
        .collect::<Vec<_>>();
    tasks.push(Task::Fill);
    while let Some(task) = tasks.pop() {
        match task {
            Task::Fill => {
                let evaluation = Evaluation::run(target, bind(target, input.clone(), &[])?, rules)?;
                let Some(key) = next_prompt(&evaluation, input) else {
                    continue;
                };
                if let Some(list) = inherited_list(input, &key) {
                    if !Confirm::new(&format!(
                        "The default items of {list} need {key}. Enter your own items instead?"
                    ))
                    .with_default(true)
                    .prompt()?
                    {
                        anyhow::bail!("data '{key}' is a field of a default item of {list}");
                    }
                    write_at(input, &list, json!([]));
                    tasks.push(Task::Add(list));
                    continue;
                }
                let choices = evaluation.choices(&key);
                loop {
                    let value = prompt_value(target, &schema, &key, choices.as_deref())?;
                    let mut candidate = input.clone();
                    write_at(&mut candidate, &key, value);
                    match bind(target, candidate.clone(), &[])
                        .and_then(|data| Evaluation::run(target, data, rules))
                    {
                        Ok(_) => {
                            *input = candidate;
                            break;
                        }
                        Err(error) => output::note(format_args!("{error}")),
                    }
                }
                tasks.push(Task::Fill);
            }
            Task::Offer(key) => {
                if supplied(input, &key).is_some() {
                    continue;
                }
                let label = step_label(&steps(&key));
                let property = field_schema(&schema, &key).expect("BUG: missing list schema");
                let choice = if let Some(n) = declared_row_count(property) {
                    list_choice_from_index(
                        Select::new(
                            &format!("What should {label} contain?"),
                            list_choice_labels(n).to_vec(),
                        )
                        .raw_prompt()?
                        .index,
                    )
                } else if Confirm::new(&format!("Add an item to {label}?"))
                    .with_default(steps(&key).len() == 1)
                    .prompt()?
                {
                    ListChoice::Enter
                } else {
                    ListChoice::Keep
                };
                if choice != ListChoice::Keep {
                    write_at(input, &key, json!([]));
                    tasks.push(if choice == ListChoice::Enter {
                        Task::Add(key)
                    } else {
                        Task::Fill
                    });
                }
            }
            Task::Add(key) => {
                let rows = slot(input, &key).as_array_mut().expect("BUG: started list");
                rows.push(json!({}));
                let prefix = format!("{key}.{}.", rows.len());

                let row = row_schema(
                    &schema,
                    field_schema(&schema, &key).expect("BUG: list schema"),
                )
                .expect("BUG: row schema");
                tasks.push(Task::Again(key));
                tasks.extend(
                    list_prompts(target, &schema, row, rules, input, &prefix)
                        .into_iter()
                        .rev()
                        .map(Task::Offer),
                );
                tasks.push(Task::Fill);
            }
            Task::Again(key) => {
                if Confirm::new(&format!(
                    "Add another item to {}?",
                    step_label(&steps(&key))
                ))
                .with_default(false)
                .prompt()?
                {
                    tasks.push(Task::Add(key));
                }
            }
        }
    }
    Ok(())
}
fn constraints(target: &Target, key: &str, unit: Option<&str>) -> Result<NumericConstraints> {
    let mut limits = crate::unit_value_prompt::MagnitudeConstraints::default();
    for bound in target
        .plan
        .bounds(target.effective_at, key)
        .into_iter()
        .flatten()
    {
        let value = match &bound.value {
            ParsedValue::Number(n) => Some(n.clone()),
            ParsedValue::NumberWithUnit(..) => target
                .plan
                .constraint_magnitude(target.effective_at, key, &bound.value, unit)
                .map(|s| s.parse::<DecimalNumber>())
                .transpose()?,
            _ => None,
        };
        match bound.command {
            TypeConstraintCommand::Above => limits.above = limits.above.max(value),
            TypeConstraintCommand::Below => {
                if let Some(v) = value {
                    limits.below = Some(match limits.below {
                        Some(prior) => prior.min(v),
                        None => v,
                    });
                }
            }
            TypeConstraintCommand::Minimum => limits.minimum = value,
            TypeConstraintCommand::Maximum => limits.maximum = value,
            _ => {}
        }
    }
    Ok(NumericConstraints {
        magnitude: limits,
        help: target
            .plan
            .help(target.effective_at, key)
            .unwrap_or_default()
            .into(),
    })
}

fn input_label(target: &Target, key: &str, kind: PrimitiveKind) -> String {
    let base = target
        .spec()
        .declaration
        .data
        .iter()
        .find(|field| field.reference.name == key)
        .and_then(|field| match &field.value {
            DataValue::Definition {
                base: Some(ParentType::Custom { name }),
                ..
            } => Some(name.as_str()),
            _ => None,
        });
    let label = step_label(&steps(key));
    match base {
        Some(name) => format!("{label} [{name}]"),
        None => format!("{label} [{kind}]"),
    }
}

fn prompt_value(
    target: &Target,
    schema: &Value,
    key: &str,
    choices: Option<&[Choice]>,
) -> Result<Value> {
    let InputKind::Scalar(kind) = target.plan.input_kind(target.effective_at, key)? else {
        anyhow::bail!("Expected a scalar input at {key}")
    };
    let label = input_label(target, key, kind);
    if let Some(options) = choices.filter(|choices| !choices.is_empty()) {
        let names = options
            .iter()
            .map(|choice| match choice {
                Choice::Boolean(b) => b.to_string(),
                Choice::Literal(s) => s.clone(),
            })
            .collect();
        let index = Select::new(&label, names).raw_prompt()?.index;
        return Ok(serde_json::to_value(&options[index])?);
    }
    let suggested = target.plan.suggestion(target.effective_at, key);
    let default = suggested.map(ToString::to_string);
    let help = target
        .plan
        .help(target.effective_at, key)
        .unwrap_or_default();
    let text = match kind {
        PrimitiveKind::Boolean => prompt_boolean_data(&label, key, suggested)?,
        PrimitiveKind::Date => prompt_date_data(&label, key, suggested)?,
        PrimitiveKind::Number => prompt_decimal_input(
            &label,
            default.as_deref(),
            &constraints(target, key, None)?,
            "10",
        )?,
        PrimitiveKind::Text => {
            let length = target
                .plan
                .bounds(target.effective_at, key)
                .into_iter()
                .flatten()
                .find(|b| b.command == TypeConstraintCommand::Length)
                .map(|b| b.value.to_string().parse::<usize>())
                .transpose()?;
            prompt_text_data_with_constraints(
                &label,
                suggested,
                &TextConstraints {
                    length,
                    help: help.into(),
                },
            )?
        }
        PrimitiveKind::Time => prompt_simple_text(&label, default.as_deref(), help, "12:34:56")?,
        PrimitiveKind::Measure | PrimitiveKind::Ratio => {
            let units: Vec<String> =
                if let Some(names) = target.plan.units(target.effective_at, key) {
                    names.into_iter().map(str::to_owned).collect()
                } else if kind == PrimitiveKind::Ratio {
                    vec!["percent".into(), "permille".into()]
                } else {
                    field_schema(schema, key)
                        .and_then(|field| field["x-lemma-type"]["units"].as_array())
                        .into_iter()
                        .flatten()
                        .map(|unit| {
                            unit["name"]
                                .as_str()
                                .expect("BUG: planned unit name")
                                .to_owned()
                        })
                        .collect()
                };
            if units.is_empty() {
                return Ok(Value::String(prompt_simple_text(
                    &label,
                    default.as_deref(),
                    help,
                    "30 kilogram",
                )?));
            }
            let default_unit_index = match suggested {
                Some(ParsedValue::NumberWithUnit(_, unit)) => {
                    units.iter().position(|u| u == unit).unwrap_or(0)
                }
                _ => 0,
            };
            let default_magnitude = suggested.and_then(|v| {
                target.plan.constraint_magnitude(
                    target.effective_at,
                    key,
                    v,
                    Some(&units[default_unit_index]),
                )
            });
            let per_unit_constraints = units
                .iter()
                .map(|unit| Ok(constraints(target, key, Some(unit))?.magnitude))
                .collect::<Result<Vec<_>>>()?;
            let answer = crate::unit_value_prompt::prompt_unit_value(
                crate::unit_value_prompt::UnitValuePrompt {
                    message: &label,
                    help,
                    units: &units,
                    default_unit_index,
                    default_magnitude: default_magnitude.as_deref(),
                    per_unit_constraints: &per_unit_constraints,
                },
            )?;
            match units[answer.unit_index].as_str() {
                "percent" => format!("{}%", answer.magnitude),
                "permille" => format!("{}%%", answer.magnitude),
                unit => format!("{} {unit}", answer.magnitude),
            }
        }
        PrimitiveKind::DateRange
        | PrimitiveKind::NumberRange
        | PrimitiveKind::TimeRange
        | PrimitiveKind::MeasureRange
        | PrimitiveKind::RatioRange => {
            let sample = match kind {
                PrimitiveKind::DateRange => "2024-01-01",
                PrimitiveKind::TimeRange => "09:00",
                PrimitiveKind::NumberRange => "0",
                PrimitiveKind::MeasureRange => "30 kilogram",
                PrimitiveKind::RatioRange => "10%",
                _ => unreachable!("BUG: expected range"),
            };
            let (left, right) = match suggested {
                Some(ParsedValue::Range(left, right)) => {
                    (Some(left.to_string()), Some(right.to_string()))
                }
                _ => (None, None),
            };
            let start =
                prompt_simple_text(&format!("{label} › start"), left.as_deref(), help, sample)?;
            let end =
                prompt_simple_text(&format!("{label} › end"), right.as_deref(), help, sample)?;
            format!("{}...{}", start.trim(), end.trim())
        }
    };
    Ok(Value::String(text))
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ListChoice {
    Keep,
    Clear,
    Enter,
}

fn step_label(location: &[Step]) -> String {
    location
        .iter()
        .map(|step| match step {
            Step::Field(name) => name.clone(),
            Step::Row(index) => format!("item {}", index + 1),
        })
        .collect::<Vec<_>>()
        .join(" › ")
}

fn keep_default_label(count: usize) -> String {
    if count == 1 {
        "Keep the default item".to_string()
    } else {
        format!("Keep the {count} default items")
    }
}

fn list_choice_labels(count: usize) -> [String; 3] {
    [
        keep_default_label(count),
        "No items".to_string(),
        "Enter my own items".to_string(),
    ]
}

fn list_choice_from_index(index: usize) -> ListChoice {
    match index {
        0 => ListChoice::Keep,
        1 => ListChoice::Clear,
        2 => ListChoice::Enter,
        _ => panic!("BUG: list choice index {index} out of range"),
    }
}

#[derive(Clone, Debug)]
struct TextConstraints {
    length: Option<usize>,
    help: String,
}

#[derive(Clone, Debug)]
struct NumericConstraints {
    magnitude: crate::unit_value_prompt::MagnitudeConstraints,
    help: String,
}

fn prompt_date_data(
    prompt_title: &str,
    data_name: &str,
    suggestion: Option<&ParsedValue>,
) -> Result<String> {
    let help_message = if suggestion.is_some() {
        "Use arrow keys to navigate, Enter to select (or accept suggestion)"
    } else {
        "Use arrow keys to navigate, Enter to select"
    };

    let suggested = suggestion.map(|lit| match lit {
        ParsedValue::Date(d) => d,
        other => panic!("BUG: suggestion for date data '{data_name}' is not a date: {other:?}"),
    });

    let mut ds = DateSelect::new(prompt_title).with_help_message(help_message);
    if let Some(d) = suggested {
        let naive = NaiveDate::from_ymd_opt(d.year, d.month, d.day)
            .expect("BUG: suggested date literal is a valid calendar date");
        ds = ds.with_default(naive);
    }

    let date = ds
        .prompt()
        .context(format!("Failed to get date for {}", data_name))?;

    let default_timezone = match suggested.and_then(|d| d.timezone.as_ref()) {
        Some(timezone) => Some(timezone.to_string()),
        None => local_timezone_at_midnight(date).map(|timezone| timezone.to_string()),
    };
    let tz_title = format!("{prompt_title} (UTC offset)");
    let mut tz_prompt = Text::new(&tz_title)
        .with_validator(|input: &str| Ok(validate_timezone_input(input)))
        .with_help_message("UTC offset for this date, e.g. Z or +01:00");
    if let Some(default) = default_timezone.as_deref() {
        tz_prompt = tz_prompt.with_default(default);
    }
    let timezone_text = tz_prompt
        .prompt()
        .context(format!("Failed to get UTC offset for {}", data_name))?;
    let timezone = TimezoneValue::from_str(&timezone_text)
        .expect("BUG: UTC offset was accepted by validate_timezone_input");

    Ok(date_literal(date, &timezone))
}

/// The local UTC offset at midnight on `date`, as a prompt suggestion. `None` when the
/// local zone has no such midnight or its offset is not whole minutes.
fn local_timezone_at_midnight(date: NaiveDate) -> Option<TimezoneValue> {
    use chrono::{Offset, TimeZone};
    let midnight = date
        .and_hms_opt(0, 0, 0)
        .expect("BUG: 00:00:00 is a valid time");
    let local = chrono::Local.from_local_datetime(&midnight).earliest()?;
    TimezoneValue::from_offset_seconds(local.offset().fix().local_minus_utc())
}

fn validate_timezone_input(input: &str) -> Validation {
    match TimezoneValue::from_str(input) {
        Ok(_) => Validation::Valid,
        Err(message) => Validation::Invalid(message.into()),
    }
}

/// Date literal for a date picked in the prompt: midnight in `timezone`.
fn date_literal(date: NaiveDate, timezone: &TimezoneValue) -> String {
    format!("{}T00:00:00{}", date.format("%Y-%m-%d"), timezone)
}

fn prompt_boolean_data(
    prompt_title: &str,
    data_name: &str,
    suggestion: Option<&ParsedValue>,
) -> Result<String> {
    let options = vec!["true", "false"];

    let default_index = match suggestion.and_then(|lit| match lit {
        ParsedValue::Boolean(b) => Some(bool::from(*b)),
        _ => None,
    }) {
        Some(true) => 0,
        Some(false) => 1,
        None => 0,
    };

    let help_message = if suggestion.is_some() {
        format!(
            "Default: {} - Use arrow keys to change, Enter to confirm",
            options[default_index]
        )
    } else {
        "Use arrow keys to select, Enter to confirm".to_string()
    };

    let selected = Select::new(prompt_title, options)
        .with_help_message(&help_message)
        .with_starting_cursor(default_index)
        .prompt()
        .context(format!("Failed to get boolean value for {}", data_name))?;

    Ok(selected.to_string())
}

fn prompt_text_data_with_constraints(
    prompt_title: &str,
    suggestion: Option<&ParsedValue>,
    constraints: &TextConstraints,
) -> Result<String> {
    let default_str = suggestion.map(|l| l.to_string());

    let TextConstraints { length, help } = constraints.clone();

    let validator = move |input: &str| {
        let s = input.trim();
        if s.is_empty() {
            return Ok(Validation::Invalid("Value is required".into()));
        }
        if let Some(len) = length {
            if s.chars().count() != len {
                return Ok(Validation::Invalid(
                    format!("Must be exactly {} characters", len).into(),
                ));
            }
        }
        Ok(Validation::Valid)
    };

    let mut prompt = Text::new(prompt_title).with_validator(validator);
    let help_message = if help.is_empty() {
        "Enter text".to_owned()
    } else {
        help.clone()
    };
    prompt = prompt.with_help_message(&help_message);

    if let Some(default) = default_str.as_deref() {
        prompt = prompt.with_default(default);
    }

    prompt
        .prompt()
        .context(format!("Failed to get value for {}", prompt_title))
}

fn prompt_simple_text(
    prompt_title: &str,
    default_value: Option<&str>,
    help: &str,
    example: &str,
) -> Result<String> {
    let validator = |input: &str| {
        if input.trim().is_empty() {
            Ok(Validation::Invalid("Value is required".into()))
        } else {
            Ok(Validation::Valid)
        }
    };
    let mut prompt = Text::new(prompt_title).with_validator(validator);
    let help_message = if help.is_empty() {
        format!("Example: {}", example)
    } else {
        help.to_string()
    };
    prompt = prompt.with_help_message(&help_message);
    if let Some(default) = default_value {
        prompt = prompt.with_default(default);
    }
    prompt
        .prompt()
        .context(format!("Failed to get value for {}", prompt_title))
}

fn validate_decimal_input(input: &str, constraints: &NumericConstraints) -> Validation {
    use crate::unit_value_prompt::{normalize_magnitude, validate_magnitude};
    match normalize_magnitude(input)
        .and_then(|clean| validate_magnitude(&clean, &constraints.magnitude))
    {
        Ok(()) => Validation::Valid,
        Err(message) => Validation::Invalid(message.into()),
    }
}

fn prompt_decimal_input(
    prompt_message: &str,
    default_value: Option<&str>,
    constraints: &NumericConstraints,
    example: &str,
) -> Result<String> {
    let constraints_for_validator = constraints.clone();
    let validator =
        move |input: &str| Ok(validate_decimal_input(input, &constraints_for_validator));

    let mut prompt = Text::new(prompt_message).with_validator(validator);
    let help_message = if constraints.help.is_empty() {
        format!("Example: {}", example)
    } else {
        constraints.help.clone()
    };
    prompt = prompt.with_help_message(&help_message);

    if let Some(default) = default_value {
        prompt = prompt.with_default(default);
    }

    let raw = prompt.prompt().context(format!(
        "Failed to get numeric value for {}",
        prompt_message
    ))?;
    Ok(raw.trim().replace('_', ""))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::evaluation::Inputs;
    use lemma_engine::{parsing::DateTimeValue, Requirement};

    fn plan(source: &str, name: &str) -> Target {
        let mut engine = Engine::new();
        engine.load(source).unwrap();
        Target::new(&engine, name, "2026").unwrap()
    }
    /// A request at a fixed moment.
    fn bind(plan: &Target, mut input: Value, arguments: &[String]) -> Result<Inputs> {
        input["now"] = "2026-03-15".into();
        super::bind(plan, input, arguments)
    }
    fn eval<'a>(plan: &'a Target, input: Value, selected: &[&str]) -> Evaluation<'a> {
        Evaluation::run(
            plan,
            bind(plan, input, &[]).unwrap(),
            &selected
                .iter()
                .map(|name| name.to_string())
                .collect::<Vec<_>>(),
        )
        .unwrap()
    }
    fn colliding_alpha2_engine() -> Engine {
        let mut engine = Engine::new();
        engine
            .load_in(
                "@iso/countries",
                (
                    "@iso/countries",
                    "repo @iso/countries
spec alpha2
data code: text
",
                ),
            )
            .unwrap();
        engine
            .load(
                "spec alpha2
data local: number
rule out: local
",
            )
            .unwrap();
        engine
    }
    fn decimal_lit(s: &str) -> DecimalNumber {
        DecimalNumber::from_str(s).expect("test decimal")
    }

    fn validation_message(result: Validation) -> String {
        match result {
            Validation::Valid => String::new(),
            Validation::Invalid(inquire::validator::ErrorMessage::Custom(msg)) => msg,
            Validation::Invalid(inquire::validator::ErrorMessage::Default) => "default".to_string(),
        }
    }

    #[test]
    fn ratio_prompt_constraints_use_percent_unit_bounds() {
        let p = plan(
            "spec s
data p: ratio -> minimum 0% -> maximum 100% -> suggest 100%
rule out: p
",
            "s",
        );
        assert_eq!(
            constraints(&p, "p", None).unwrap().magnitude.maximum,
            Some(decimal_lit("1"))
        );
        let limits = constraints(&p, "p", Some("percent")).unwrap();
        assert_eq!(limits.magnitude.minimum, Some(decimal_lit("0")));
        assert_eq!(limits.magnitude.maximum, Some(decimal_lit("100")));
        assert!(matches!(
            validate_decimal_input("100", &limits),
            Validation::Valid
        ));
        assert_eq!(
            validation_message(validate_decimal_input("101", &limits)),
            format!("Must be <= {}", limits.magnitude.maximum.unwrap())
        );
    }

    #[test]
    fn strict_prompt_bounds_reject_equal_magnitudes_in_the_selected_unit() {
        let p = plan(
            "spec shipping
data mass: measure
  -> unit kilogram: 1
  -> unit gram: 0.001
  -> above 1 kilogram
  -> below 2 kilogram
rule weight: mass",
            "shipping",
        );
        let limits = constraints(&p, "mass", Some("gram")).unwrap();
        for (input, message) in [
            ("1000", "Must be > 1000"),
            ("1500", ""),
            ("2000", "Must be < 2000"),
        ] {
            assert_eq!(
                validation_message(validate_decimal_input(input, &limits)),
                message
            );
        }
    }

    #[test]
    fn measure_prompt_constraints_use_selected_unit_bounds() {
        let p = plan(
            r#"
spec s
data mass: measure
  -> unit kilogram: 1
  -> unit gram: 0.001
  -> maximum 10 kilogram
rule out: mass
"#,
            "s",
        );
        assert_eq!(
            constraints(&p, "mass", None).unwrap().magnitude.maximum,
            Some(decimal_lit("10"))
        );
        let limits = constraints(&p, "mass", Some("gram")).unwrap();

        assert_eq!(limits.magnitude.maximum, Some(decimal_lit("10000")));
        assert!(matches!(
            validate_decimal_input("10000", &limits),
            Validation::Valid
        ));
        assert_eq!(
            validation_message(validate_decimal_input("10001", &limits)),
            format!("Must be <= {}", limits.magnitude.maximum.unwrap())
        );
    }

    #[test]
    fn picker_label_omits_repo_for_default_when_dep_shares_spec_name() {
        let e = colliding_alpha2_engine();
        let p = select_plan(&e, &["alpha2".into()], Some(&"2026".into())).unwrap();
        assert_eq!(spec_picker_label(p.spec()), "alpha2 (1 data, 1 rules)");
    }

    #[test]
    fn picker_label_uses_named_repo_when_spec_name_is_unique() {
        let e = Engine::new();
        let std = e
            .specs_in("lemma")
            .find(|s| s.declaration.name == "std")
            .unwrap();
        assert!(std.declaration.rules.is_empty());
        assert!(std
            .declaration
            .data
            .iter()
            .any(|d| d.reference.name == "duration"));
        assert!(std.declaration.data.len() > 1);
        assert_eq!(
            spec_picker_label(std),
            format!("lemma std ({} data, 0 rules)", std.declaration.data.len())
        );
    }

    #[test]
    fn empty_spec_is_selectable_and_runnable() {
        let p = plan("spec empty_lib", "empty_lib");
        assert_eq!(spec_picker_label(p.spec()), "empty_lib (0 data, 0 rules)");
        assert!(select_rules(&p).unwrap().is_empty());
        let mut input = json!({"now":"2026-03-15"});
        prompt_data(&p, &[], &mut input).unwrap();
        assert_eq!(input, json!({"now":"2026-03-15"}));
        assert!(eval(&p, input, &[]).missing().is_empty());
    }

    /// Every key evaluation asks for has a slot, and a global is asked once, at the top.
    #[test]
    fn a_global_that_rows_read_is_prompted_once_at_the_top() {
        let p = plan(
            r#"
spec interval
data minutes: number

global spec settings
uses interval
data factor: number
data intervals: interval list
rule minutes: intervals -> sum intervals.minutes

spec line
uses settings
data amount: number
rule total: amount * settings.factor + settings.minutes

spec sheet
uses line
data lines: line list
rule overall: lines -> sum lines.total
"#,
            "sheet",
        );
        let schema = p
            .plan
            .input_schema(p.effective_at)
            .expect("BUG: validated target has a schema");
        assert_eq!(
            list_prompts(&p, &schema, &schema, &[], &json!({}), ""),
            ["lines", "settings.intervals"]
        );

        let row = row_schema(&schema, field_schema(&schema, "lines").unwrap()).unwrap();
        let nested = list_prompts(&p, &schema, row, &[], &json!({"lines":[{}]}), "lines.1.");
        assert!(nested.is_empty(), "{nested:?}");

        let missing = eval(&p, json!({"lines":[{}]}), &[]).missing();
        assert!(!missing.is_empty());
        for key in &missing {
            assert!(
                field_schema(&schema, key).is_some(),
                "no slot for '{key}': {schema}"
            );
            assert!(!key.contains(".1.settings"), "{key}");
        }
        assert!(field_schema(&schema, "settings.factor").is_some());
        assert!(field_schema(&schema, "lines.1.settings.factor").is_none());
    }

    #[test]
    fn prompt_data_skips_keys_already_bound() {
        let p = plan(
            r#"
spec bound
data a: number
data b: number
rule r: a + b
"#,
            "bound",
        );
        let mut input = json!({"a":"1","b":"2","now":"2026-03-15"});
        prompt_data(&p, &[], &mut input).unwrap();
        assert_eq!(input, json!({"a":"1","b":"2","now":"2026-03-15"}));
    }

    #[test]
    fn library_spec_with_data_and_no_rules_skips_rule_prompt() {
        let e = colliding_alpha2_engine();
        let p = Target::new(&e, ("@iso/countries", "alpha2"), "2026").unwrap();
        assert_eq!(
            spec_picker_label(p.spec()),
            "@iso/countries alpha2 (1 data, 0 rules)"
        );
        assert!(select_rules(&p).unwrap().is_empty());
        let mut input = json!({"now":"2026-03-15"});
        prompt_data(&p, &[], &mut input).unwrap();
        assert_eq!(input, json!({"now":"2026-03-15"}));
        assert!(eval(&p, input, &[]).missing().is_empty());
    }

    #[test]
    fn label_for_data_input_matches_show_types() {
        let p = plan(
            r#"
spec s
data age: number
data gender_code: text
data gender: gender_code
rule use_age: age
rule use_gender: gender
"#,
            "s",
        );
        assert_eq!(
            input_label(&p, "age", PrimitiveKind::Number),
            "age [number]"
        );
        assert_eq!(
            input_label(&p, "gender", PrimitiveKind::Text),
            "gender [gender_code]"
        );
    }

    #[test]
    fn list_prompts_skip_provided_and_unneeded() {
        let p = plan(
            r#"
spec line
data qty: number
spec order
uses line
data lines: line list
data extra: number
rule total: lines -> sum qty
rule other: extra
"#,
            "order",
        );
        let schema = p
            .plan
            .input_schema(p.effective_at)
            .expect("BUG: validated target has a schema");
        assert_eq!(
            list_prompts(&p, &schema, &schema, &[], &json!({}), ""),
            ["lines"]
        );
        assert!(list_prompts(&p, &schema, &schema, &["other".into()], &json!({}), "").is_empty());
        assert!(list_prompts(&p, &schema, &schema, &[], &json!({"lines":[]}), "").is_empty());
    }

    #[test]
    fn write_at_builds_row_tree() {
        let mut input = json!({"items":[{}]});
        write_at(&mut input, "items.1.weight", json!("20 kilogram"));
        assert_eq!(input, json!({"items":[{"weight":"20 kilogram"}]}));
    }

    #[test]
    fn declared_row_missing_key_resolves_to_declared_slot() {
        let p = plan(
            r#"
spec line
data price: number
data qty: number
spec order
uses line
data lines: line list
  -> with price: 2
rule total: lines -> sum qty
"#,
            "order",
        );
        let schema = p
            .plan
            .input_schema(p.effective_at)
            .expect("BUG: validated target has a schema");
        assert_eq!(
            declared_row_count(field_schema(&schema, "lines").unwrap()),
            Some(1)
        );
        let key = next_prompt(&eval(&p, json!({}), &[]), &json!({})).unwrap();
        assert_eq!(key, "lines.1.qty");
        assert_eq!(inherited_list(&json!({}), &key).as_deref(), Some("lines"));
        assert_eq!(steps("lines"), [Step::Field("lines".into())]);
    }

    #[test]
    fn enter_own_items_replaces_declared_slots_with_prompt() {
        let p = plan(
            r#"
spec item
data score: number
spec cart
uses item
data items: item list
  -> with score: 10
  -> with score: 11
rule average: items -> avg score
"#,
            "cart",
        );
        let schema = p
            .plan
            .input_schema(p.effective_at)
            .expect("BUG: validated target has a schema");
        assert_eq!(
            declared_row_count(field_schema(&schema, "items").unwrap()),
            Some(2)
        );
        assert!(field_schema(&schema, "items.1.score").is_some());
        let mut input = json!({"items":[{}]});
        let key = next_prompt(&eval(&p, input.clone(), &[]), &input).unwrap();
        assert_eq!(key, "items.1.score");
        assert_eq!(inherited_list(&input, &key), None);
        write_at(&mut input, &key, json!(7));
        assert_eq!(input, json!({"items":[{"score":7}]}));
    }
    #[test]
    fn step_label_builds_breadcrumb() {
        assert_eq!(
            super::step_label(&[super::Step::Field("items".into())]),
            "items"
        );
        assert_eq!(
            super::step_label(&[
                super::Step::Field("items".into()),
                super::Step::Row(0),
                super::Step::Field("processing".into()),
            ]),
            "items › item 1 › processing"
        );
        assert_eq!(
            super::step_label(&[
                super::Step::Field("items".into()),
                super::Step::Row(0),
                super::Step::Field("price".into()),
            ]),
            "items › item 1 › price"
        );
    }

    #[test]
    fn list_choice_labels_singular_and_plural() {
        assert_eq!(
            super::list_choice_labels(1),
            [
                "Keep the default item".to_string(),
                "No items".to_string(),
                "Enter my own items".to_string(),
            ]
        );
        assert_eq!(
            super::list_choice_labels(2),
            [
                "Keep the 2 default items".to_string(),
                "No items".to_string(),
                "Enter my own items".to_string(),
            ]
        );
        assert_eq!(super::list_choice_from_index(0), super::ListChoice::Keep);
        assert_eq!(super::list_choice_from_index(1), super::ListChoice::Clear);
        assert_eq!(super::list_choice_from_index(2), super::ListChoice::Enter);
    }

    #[test]
    fn declared_row_count_none_when_no_rows() {
        assert_eq!(super::declared_row_count(&Value::Null), None);
    }

    #[test]
    fn is_missing_data_only_for_missing_data_veto() {
        let p = plan(
            r#"
spec demo
data a: number
data age: number
data extra: number
rule need: a
rule base: veto "no rate"
  unless age < 70 then 10
rule premium: base * extra
"#,
            "demo",
        );
        assert_eq!(
            eval(&p, json!({}), &["need"])
                .missing()
                .into_iter()
                .collect::<Vec<_>>(),
            ["a"]
        );
        let high = json!({"age":"80"});
        assert_eq!(
            {
                let inputs = bind(&p, high.clone(), &[]).unwrap();
                p.plan
                    .evaluate(p.effective_at, &inputs.evaluation_at, inputs.data)
            }
            .unwrap()["base"]
                .violations()[0]
                .requirement,
            Requirement::Stated
        );
        assert!(eval(&p, high, &["base"]).missing().is_empty());
        let second = plan(
            r#"
spec demo2
data denom: number
data extra: number
rule premium: (1 / denom) * extra
"#,
            "demo2",
        );
        assert!(eval(&second, json!({"denom":"0"}), &["premium"])
            .missing()
            .is_empty());
        assert_eq!(
            {
                let inputs = bind(&second, json!({"denom":"0"}), &[]).unwrap();
                second
                    .plan
                    .evaluate(second.effective_at, &inputs.evaluation_at, inputs.data)
            }
            .unwrap()["premium"]
                .violations()[0]
                .requirement,
            Requirement::DivisorNotZero
        );
    }

    #[test]
    fn next_prompt_skips_settled_computation_leftover_missing_data() {
        let p = plan(
            r#"
spec demo
data denom: number
data is_smoker: boolean
data is_former_smoker: boolean
data years_since_quit: number
rule loading: 1
  unless is_former_smoker then years_since_quit + 1
  unless is_smoker then 2
rule premium: (1 / denom) * loading
"#,
            "demo",
        );
        let input = json!({"denom":"0"});
        let result = {
            let inputs = bind(&p, input.clone(), &[]).unwrap();
            p.plan
                .evaluate(p.effective_at, &inputs.evaluation_at, inputs.data)
        }
        .unwrap();
        assert!(result["premium"]
            .violations()
            .iter()
            .any(|v| v.requirement == Requirement::DivisorNotZero));
        let ev = eval(&p, input.clone(), &["premium"]);
        assert!(ev.missing().is_empty());
        assert_eq!(next_prompt(&ev, &input), None);
    }

    #[test]
    fn next_prompt_uses_only_unsettled_rule_missing_data() {
        let p = plan(
            r#"
spec demo
data denom: number
data need: number
data is_smoker: boolean
data is_former_smoker: boolean
data years_since_quit: number
rule loading: 1
  unless is_former_smoker then years_since_quit + 1
  unless is_smoker then 2
rule premium: (1 / denom) * loading
rule other: need
"#,
            "demo",
        );
        let input = json!({"denom":"0"});
        let result = {
            let inputs = bind(&p, input.clone(), &[]).unwrap();
            p.plan
                .evaluate(p.effective_at, &inputs.evaluation_at, inputs.data)
        }
        .unwrap();
        assert!(result["premium"]
            .violations()
            .iter()
            .any(|v| v.requirement == Requirement::DivisorNotZero));
        let ev = eval(&p, input.clone(), &["premium", "other"]);
        assert_eq!(ev.missing().into_iter().collect::<Vec<_>>(), ["need"]);
        assert_eq!(next_prompt(&ev, &input).as_deref(), Some("need"));
        let supplied = json!({"denom":"0","need":"12"});
        let after = {
            let inputs = bind(&p, supplied.clone(), &[]).unwrap();
            p.plan
                .evaluate(p.effective_at, &inputs.evaluation_at, inputs.data)
        }
        .unwrap();
        assert!(after["premium"]
            .violations()
            .iter()
            .any(|v| v.requirement == Requirement::DivisorNotZero));
        assert!(after["other"].violations().is_empty());
        assert_eq!(
            next_prompt(
                &eval(&p, supplied.clone(), &["premium", "other"]),
                &supplied
            ),
            None
        );
    }

    #[test]
    fn next_prompt_asks_for_dividend_then_stops_on_zero_divisor() {
        let p = plan(
            r#"
spec demo
data loading: number
data denom: number
rule premium: loading / denom
"#,
            "demo",
        );
        let input = json!({"denom":"0"});
        let ev = eval(&p, input.clone(), &["premium"]);
        assert_eq!(next_prompt(&ev, &input).as_deref(), Some("loading"));
        let input = json!({"denom":"0","loading":"1"});
        let result = {
            let inputs = bind(&p, input.clone(), &[]).unwrap();
            p.plan
                .evaluate(p.effective_at, &inputs.evaluation_at, inputs.data)
        }
        .unwrap();
        assert!(result["premium"]
            .violations()
            .iter()
            .any(|v| v.requirement == Requirement::DivisorNotZero));
        let ev = eval(&p, input.clone(), &["premium"]);
        assert!(ev.missing().is_empty());
        assert_eq!(next_prompt(&ev, &input), None);
    }

    #[test]
    #[should_panic(expected = "BUG: MissingData veto but no unbound key left to prompt")]
    fn next_prompt_panics_when_missing_data_but_all_keys_already_provided() {
        let p = plan(
            r#"
spec demo
data need: number
rule other: need
"#,
            "demo",
        );
        let ev = eval(&p, json!({}), &[]);
        assert_eq!(ev.missing().into_iter().collect::<Vec<_>>(), ["need"]);
        next_prompt(&ev, &json!({"need":8}));
    }

    #[test]
    fn next_prompt_asks_control_before_gated_body() {
        let p = plan(
            r#"
spec demo
data expensive: number
data flag: boolean
rule main: expensive unless flag then 0
"#,
            "demo",
        );
        assert_eq!(
            next_prompt(&eval(&p, json!({}), &[]), &json!({})).as_deref(),
            Some("flag")
        );
    }
    #[test]
    fn timezone_input_accepts_utc_and_offsets() {
        for input in ["Z", "+01:00", "-05:30"] {
            assert!(
                matches!(validate_timezone_input(input), Validation::Valid),
                "expected '{input}' to be a valid UTC offset"
            );
        }
    }

    #[test]
    fn timezone_input_rejects_malformed_offsets() {
        for input in ["", "+1", "01:00", "+24:00"] {
            let message = validation_message(validate_timezone_input(input));
            assert!(
                message.contains("Invalid timezone format"),
                "expected '{input}' to be rejected, got: '{message}'"
            );
        }
    }

    #[test]
    fn date_literal_is_midnight_in_the_entered_offset() {
        let date = chrono::NaiveDate::from_ymd_opt(2026, 11, 18).expect("test date");
        for (offset, minutes) in [("Z", 0), ("+02:00", 120), ("-05:30", -330)] {
            let timezone = TimezoneValue::from_str(offset).expect("test offset");
            let literal = date_literal(date, &timezone);
            let parsed = DateTimeValue::from_str(&literal).expect("date literal parses");
            assert_eq!(
                (parsed.year, parsed.month, parsed.day),
                (2026, 11, 18),
                "{literal}"
            );
            assert_eq!(
                (
                    parsed.hour,
                    parsed.minute,
                    parsed.second,
                    parsed.microsecond
                ),
                (0, 0, 0, 0),
                "{literal}"
            );
            assert_eq!(
                parsed.timezone.expect("offset is kept").offset_minutes,
                minutes,
                "{literal}"
            );
        }
    }
}
