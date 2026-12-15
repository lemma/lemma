use serde_json::Value;

pub fn form_urlencoded_to_data_values(body: &[u8]) -> Result<Value, String> {
    let fields: Vec<(String, String)> =
        serde_urlencoded::from_bytes(body).map_err(|e| format!("invalid form body: {e}"))?;
    let mut object = serde_json::Map::new();
    for (name, value) in fields {
        if object.insert(name.clone(), value.into()).is_some() {
            return Err(format!("Duplicate data key '{name}'"));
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
