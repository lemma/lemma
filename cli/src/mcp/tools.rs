use super::{
    documentation::{GuideTopic, EVALUATE_GUIDE},
    error::ToolError,
    quality::{quality, Recommendation},
};
use crate::{
    catalog,
    evaluation::{bind, Evaluation},
};
use lemma_engine::{
    parsing::{source::SourceType, DateTimeValue},
    Engine, SpecName,
};
use serde_json::Value;

fn target(args: &Value) -> Result<SpecName<'_>, ToolError> {
    let name = required_string(args, "spec")?;
    if name.is_empty() {
        return Err(ToolError::invalid_arguments("Spec set id cannot be empty"));
    }
    Ok(match optional_nonempty_string(args, "repository")? {
        Some(repo) => (repo, name).into(),
        None => name.into(),
    })
}

pub fn resolve_effective(args: &Value) -> Result<DateTimeValue, ToolError> {
    match args.get("effective") {
        None | Some(Value::Null) => Ok(crate::openapi::now()),
        Some(Value::String(raw)) => {
            lemma_engine::parsing::parser::selection_date(raw).map_err(|error| {
                ToolError::Diagnostics(
                    serde_json::json!([{"message":format!("Invalid effective date: {error}")}])
                        .to_string(),
                )
            })
        }
        Some(_) => Err(ToolError::invalid_arguments("'effective' must be a string")),
    }
}

fn plan(engine: &Engine, args: &Value) -> Result<crate::evaluation::Target, ToolError> {
    crate::evaluation::Target::new(engine, target(args)?, &resolve_effective(args)?.to_string())
        .map_err(|error| ToolError::diagnostics(error, &[]))
}

pub fn evaluate(engine: &Engine, args: &Value) -> Result<String, ToolError> {
    require_object(args)?;
    reject_explain_arg(args)?;
    if args.get("rule").is_some() {
        return Err(ToolError::invalid_arguments(
            "Unknown field 'rule'. Use 'rules' (string or string array).",
        ));
    }

    let plan = plan(engine, args)?;
    let names = match args.get("rules") {
        None | Some(Value::Null) => Vec::new(),
        Some(Value::String(name)) if !name.trim().is_empty() => vec![name.trim().to_owned()],
        Some(Value::Array(values)) if !values.is_empty() => values
            .iter()
            .enumerate()
            .map(|(i, value)| {
                value
                    .as_str()
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .map(str::to_owned)
                    .ok_or_else(|| {
                        ToolError::invalid_arguments(format!(
                            "rules[{i}] must be a non-empty string"
                        ))
                    })
            })
            .collect::<Result<_, _>>()?,
        _ => {
            return Err(ToolError::invalid_arguments(
                "rules must be a non-empty string or string array",
            ))
        }
    };
    let mut data = args
        .get("data")
        .filter(|v| !v.is_null())
        .cloned()
        .unwrap_or_else(|| serde_json::json!({}));
    // A model does not know the time, so this tool reads the clock for it.
    if let Value::Object(fields) = &mut data {
        if fields.get("now").is_none_or(Value::is_null) {
            fields.insert("now".into(), crate::openapi::now().to_string().into());
        }
    }
    let data =
        bind(&plan, data, &[]).map_err(|error| ToolError::invalid_arguments(error.to_string()))?;
    Evaluation::run(&plan, data, &names)
        .map(|result| result.explanations())
        .map_err(|error| ToolError::invalid_arguments(error.to_string()))
}

pub fn specs(engine: &Engine, args: &Value) -> Result<String, ToolError> {
    require_object(args)?;
    let all = optional_bool(args, "all")?;
    let groups = catalog::repositories(engine, all);
    if optional_bool(args, "text")? {
        return Ok(catalog::listing(&groups, all));
    }
    Ok(serde_json::to_string_pretty(&groups).expect("BUG: catalog must serialize"))
}

pub fn show(engine: &Engine, args: &Value) -> Result<String, ToolError> {
    let plan = plan(engine, args)?;
    if optional_bool(args, "text")? {
        return Ok(crate::catalog::show_text(&plan));
    }
    Ok(
        serde_json::to_string_pretty(&crate::openapi::show_document(&plan))
            .expect("BUG: schema must serialize"),
    )
}

pub fn source(engine: &Engine, args: &Value) -> Result<String, ToolError> {
    require_object(args)?;
    if optional_nonempty_string(args, "spec")?.is_some() {
        let spec = engine
            .declaration(target(args)?, &resolve_effective(args)?)
            .map_err(|error| ToolError::diagnostics(error, &[]))?;
        return Ok(lemma_engine::formatting::format_spec_refs(&[
            &spec.declaration
        ]));
    }
    let repo = optional_nonempty_string(args, "repository")?
        .ok_or_else(|| ToolError::invalid_arguments("Provide 'spec' or 'repository'"))?;
    let mut specs: Vec<_> = engine.specs_in(repo).collect();
    if specs.is_empty() {
        return Err(ToolError::not_found(format!(
            "Repository '{repo}' not found"
        )));
    }
    specs.sort_by_key(|s| (&s.location.file, s.location.start));
    let declarations = specs
        .into_iter()
        .map(|spec| &spec.declaration)
        .collect::<Vec<_>>();
    Ok(format!(
        "repo {repo}\n\n{}",
        lemma_engine::formatting::format_spec_refs(&declarations)
    ))
}

pub fn check(args: &Value) -> Result<String, ToolError> {
    let text = optional_bool(args, "text")?;
    let sources_value = args
        .get("sources")
        .ok_or_else(|| ToolError::invalid_arguments("Missing 'sources' array field"))?;
    let sources_arr = sources_value
        .as_array()
        .ok_or_else(|| ToolError::invalid_arguments("Missing 'sources' array field"))?;
    if sources_arr.is_empty() {
        return Err(ToolError::invalid_arguments(
            "'sources' must be a non-empty array of [label, code] pairs",
        ));
    }

    let mut sources: Vec<(SourceType, String)> = Vec::with_capacity(sources_arr.len());
    for (i, entry) in sources_arr.iter().enumerate() {
        let pair = entry.as_array().ok_or_else(|| {
            ToolError::invalid_arguments(format!("sources[{i}] must be a [label, code] array"))
        })?;
        if pair.len() != 2 {
            return Err(ToolError::invalid_arguments(format!(
                "sources[{i}] must have exactly 2 elements [label, code]"
            )));
        }
        let label = pair[0].as_str().ok_or_else(|| {
            ToolError::invalid_arguments(format!("sources[{i}][0] (label) must be a string"))
        })?;
        let code = pair[1].as_str().ok_or_else(|| {
            ToolError::invalid_arguments(format!("sources[{i}][1] (code) must be a string"))
        })?;
        let source_type =
            SourceType::from_binding_label(label).map_err(ToolError::invalid_arguments)?;
        sources.push((source_type, code.to_string()));
    }

    let mut engine = Engine::new();
    let mut labels = std::collections::BTreeMap::new();
    for (origin, code) in &sources {
        let label = origin.to_string();
        if labels.insert(label.clone(), code.as_str()).is_some() {
            return Err(ToolError::diagnostics(
                lemma_engine::Error::Source {
                    at: lemma_engine::Span {
                        file: label,
                        start: 0,
                        end: 0,
                    },
                    message: "Duplicate source label".into(),
                },
                &[],
            ));
        }
        let doc = (label.as_str(), code.as_str());
        match origin {
            SourceType::Dependency(id) => engine.load_in(id, doc),
            _ => engine.load(doc),
        }
        .map_err(|error| ToolError::diagnostics(error, &[doc]))?;
    }
    let documents = labels
        .iter()
        .map(|(id, code)| (id.as_str(), *code))
        .collect::<Vec<_>>();
    engine.validate().map_err(|errors| {
        ToolError::diagnostics(lemma_engine::Error::Multiple(errors), &documents)
    })?;
    let recommendations = quality(&engine);
    if text {
        return Ok(format_recommendations_text(&recommendations));
    }
    Ok(serde_json::to_string_pretty(&recommendations)
        .unwrap_or_else(|error| panic!("BUG: quality recommendations must serialize: {error}")))
}

fn format_recommendations_text(recommendations: &[Recommendation]) -> String {
    if recommendations.is_empty() {
        return "No recommendations.\n".to_string();
    }
    let mut output = String::new();
    for recommendation in recommendations {
        output.push_str(&recommendation.to_string());
        output.push('\n');
    }
    output
}

pub fn guide(args: &Value) -> Result<String, ToolError> {
    require_object(args)?;
    match args.get("topic") {
        None => Ok(EVALUATE_GUIDE.to_string()),
        Some(value) => {
            let topic_name = value
                .as_str()
                .ok_or_else(|| ToolError::invalid_arguments("topic must be a string"))?;
            let topic = GuideTopic::parse(topic_name).ok_or_else(|| {
                ToolError::invalid_arguments(format!(
                    "Unknown guide topic '{topic_name}'. Valid: {}",
                    GuideTopic::VALID_LIST
                ))
            })?;
            Ok(topic.section_text().to_string())
        }
    }
}

fn reject_explain_arg(args: &Value) -> Result<(), ToolError> {
    if args.get("explain").is_some() {
        return Err(ToolError::invalid_arguments(
            "MCP run always includes explanations; do not pass 'explain'",
        ));
    }
    Ok(())
}

fn require_object(args: &Value) -> Result<(), ToolError> {
    if args.is_object() || args.is_null() {
        Ok(())
    } else {
        Err(ToolError::invalid_arguments("arguments must be an object"))
    }
}

fn required_string<'a>(args: &'a Value, field: &str) -> Result<&'a str, ToolError> {
    match args.get(field) {
        Some(Value::String(value)) => Ok(value.trim()),
        Some(_) => Err(ToolError::invalid_arguments(format!(
            "'{field}' must be a string"
        ))),
        None => Err(ToolError::invalid_arguments(format!(
            "Missing '{field}' field"
        ))),
    }
}

fn optional_nonempty_string<'a>(
    args: &'a Value,
    field: &str,
) -> Result<Option<&'a str>, ToolError> {
    match args.get(field) {
        None => Ok(None),
        Some(Value::Null) => Ok(None),
        Some(Value::String(value)) => {
            let trimmed = value.trim();
            if trimmed.is_empty() {
                Ok(None)
            } else {
                Ok(Some(trimmed))
            }
        }
        Some(_) => Err(ToolError::invalid_arguments(format!(
            "'{field}' must be a string"
        ))),
    }
}

fn optional_bool(args: &Value, field: &str) -> Result<bool, ToolError> {
    match args.get(field) {
        None | Some(Value::Null) => Ok(false),
        Some(Value::Bool(value)) => Ok(*value),
        Some(_) => Err(ToolError::invalid_arguments(format!(
            "'{field}' must be a boolean"
        ))),
    }
}
