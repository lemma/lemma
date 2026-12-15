//! Logistics ladder: pin source lengths and smoke-load the ground profile.

use crate::{
    cheapest,
    fixture::{self, LogisticsFixture, LADDER},
};
use lemma_engine::Engine;
#[test]
fn logistics_ladder_pins_and_ground_eval() {
    for rung in &LADDER {
        let fixture = fixture::logistics(rung.rate_cells);
        assert_eq!(
            fixture.rate_cells, rung.rate_cells,
            "{} rate_cells",
            fixture.profile
        );
    }

    let embedded = fixture::logistics(LADDER[0].rate_cells);
    assert!(
        embedded.catalog_json.is_none(),
        "embedded fixture keeps catalog in source"
    );
    let embedded_source_len = embedded.source.len();
    let mut engine = Engine::new();
    engine.load(&embedded.source).unwrap();
    let value = cheapest(&engine, LogisticsFixture::inputs());
    assert_eq!(value, "23.690115");
    let external = fixture::logistics_external_catalog(LADDER[0].rate_cells);
    assert!(external.catalog_json.is_some());
    assert!(external.source.len() < embedded_source_len);
}
