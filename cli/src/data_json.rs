use lemma_engine::Error;
use serde_json::Value;

pub fn parse(body: &[u8]) -> Result<Value, Error> {
    let value: Value = serde_json::from_slice(body)
        .map_err(|error| Error::invalid_argument(format!("Invalid JSON: {error}"), Some("data")))?;
    if !value.is_object() {
        return Err(crate::evaluation::invalid_option("data"));
    }
    Ok(value)
}

pub fn form_urlencoded_to_data_values(body: &[u8]) -> Result<Value, Error> {
    let fields: Vec<(String, String)> = serde_urlencoded::from_bytes(body)
        .map_err(|e| Error::invalid_argument(format!("Invalid form data: {e}"), Some("data")))?;
    let mut object = serde_json::Map::new();
    for (name, value) in fields {
        if object.insert(name.clone(), value.into()).is_some() {
            return Err(crate::evaluation::duplicate_input(&name));
        }
    }
    Ok(Value::Object(object))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn form_urlencoded_parsed_as_string_input() {
        let map = form_urlencoded_to_data_values(b"code=AD&quantity=3").unwrap();
        assert_eq!(map.get("code"), Some(&Value::String("AD".to_string())));
        assert_eq!(map.get("quantity"), Some(&Value::String("3".to_string())));
    }

    #[test]
    fn form_urlencoded_decodes_plus_and_percent() {
        let map = form_urlencoded_to_data_values(b"name=hello+world&city=S%C3%A3o+Paulo").unwrap();
        assert_eq!(
            map.get("name"),
            Some(&Value::String("hello world".to_string()))
        );
        assert_eq!(
            map.get("city"),
            Some(&Value::String("São Paulo".to_string()))
        );
    }
}
