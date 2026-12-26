pub struct FixtureTransport;
impl crate::install::HttpTransport for FixtureTransport {
    fn get(&self, book: &str) -> Result<String, String> {
        std::fs::read_to_string(
            std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../engine/tests/registry_fixtures")
                .join(format!("{book}.lemma")),
        )
        .map_err(|error| format!("{book}: {error}"))
    }
}
