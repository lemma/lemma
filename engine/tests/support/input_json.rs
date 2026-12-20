//! Convert a Show document's JSON inputs to typed engine request data.
use lemma_engine::{Data, InputValue};
use rust_decimal::Decimal;
use serde_json::Value;

pub fn input_data(document: &Value, payload: Value) -> Result<Data, String> {
    object(document, document, payload)
}

fn object(document: &Value, schema: &Value, payload: Value) -> Result<Data, String> {
    let Value::Object(fields) = payload else {
        return Err("expected an input object".into());
    };
    let mut data = Data::new();
    for (name, value) in fields {
        let property = schema["properties"]
            .get(&name)
            .ok_or_else(|| format!("unknown input {name}"))?;
        let ty = &property["x-lemma-type"];
        let input = match (ty["kind"].as_str(), value) {
            (Some("list"), value) => list(document, property, value),
            // The plan resolves scalar unit spellings in the receiver's scope.
            // List items and range endpoints need typed values at intake.
            (Some("measure" | "ratio"), Value::String(text)) => Ok(InputValue::Text(text)),
            (Some(kind), value) => literal(kind, value),
            (None, _) => Err("missing input kind".into()),
        }
        .map_err(|error| format!("{name}: {error}"))?;
        data.insert(name, input);
    }
    Ok(data)
}

fn list(document: &Value, property: &Value, value: Value) -> Result<InputValue, String> {
    let Value::Array(items) = value else {
        return Err("expected an array".into());
    };
    if let Some(reference) = property["items"]["$ref"].as_str() {
        let schema = reference
            .strip_prefix('#')
            .and_then(|pointer| document.pointer(pointer))
            .ok_or_else(|| format!("unknown row schema {reference}"))?;
        let mut rows = Vec::with_capacity(items.len());
        for (index, row) in items.into_iter().enumerate() {
            rows.push(
                object(document, schema, row)
                    .map_err(|error| format!("row {}: {error}", index + 1))?,
            );
        }
        Ok(InputValue::Rows(rows))
    } else {
        let kind = property["x-lemma-type"]["element"]["kind"]
            .as_str()
            .ok_or("missing list element kind")?;
        let mut values = Vec::with_capacity(items.len());
        for (index, item) in items.into_iter().enumerate() {
            values
                .push(literal(kind, item).map_err(|error| format!("item {}: {error}", index + 1))?);
        }
        Ok(InputValue::List(values))
    }
}

fn literal(kind: &str, value: Value) -> Result<InputValue, String> {
    match value {
        Value::Bool(value) if kind == "boolean" => Ok(InputValue::Boolean(value)),
        Value::Number(_) => Err("pass numbers as exact decimal strings".into()),
        Value::String(text) => {
            if let Some(element) = kind.strip_suffix(" range") {
                let (lo, hi) = text.split_once("...").ok_or("expected a range")?;
                return Ok(InputValue::from(
                    scalar(element, lo.trim().into())?..scalar(element, hi.trim().into())?,
                ));
            }
            scalar(kind, text)
        }
        _ => Err(format!("expected a {kind} literal")),
    }
}

fn scalar(kind: &str, text: String) -> Result<InputValue, String> {
    let decimal = |s: &str| Decimal::from_str_exact(s).map_err(|e| e.to_string());
    match kind {
        "text" => Ok(InputValue::Text(text)),
        "date" => Ok(InputValue::Date(text)),
        "time" => Ok(InputValue::Time(text)),
        "number" => Ok(InputValue::Decimal(decimal(&text)?.into())),
        "measure" => {
            let (amount, unit) = text.split_once(' ').ok_or("expected a measure unit")?;
            Ok(InputValue::Amount(decimal(amount)?.into(), unit.into()))
        }
        "ratio" => {
            if let Some(amount) = text.strip_suffix("%%") {
                Ok(InputValue::Permille(decimal(amount)?.into()))
            } else if let Some(amount) = text.strip_suffix('%') {
                Ok(InputValue::Percent(decimal(amount)?.into()))
            } else {
                Err("expected percent or permille in a list or range".into())
            }
        }
        _ => Err(format!("unsupported string literal for {kind}")),
    }
}
