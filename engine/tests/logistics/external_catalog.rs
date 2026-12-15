use crate::{
    cheapest,
    fixture::{self, LogisticsFixture, LADDER},
};
use lemma_engine::Engine;
#[test]
fn external_ground_matches_embedded_cheapest() {
    let ground = LADDER[0].rate_cells;
    let embedded = fixture::logistics(ground);
    let external = fixture::logistics_external_catalog(ground);
    assert_eq!(external.profile, "ground");
    assert_eq!(external.rate_cells, ground);
    assert_eq!(embedded.rate_cells, ground);
    assert!(
        external.source.len() < embedded.source.len() / 4,
        "external source {} must be much smaller than embedded {}",
        external.source.len(),
        embedded.source.len()
    );

    let mut embedded_engine = Engine::new();
    embedded_engine
        .load(&embedded.source)
        .expect("embedded ground must load");
    let expected = cheapest(&embedded_engine, LogisticsFixture::inputs());

    let catalog = external
        .catalog_json
        .expect("external fixture must carry catalog_json");
    let data = fixture::catalog_inputs(&catalog);

    let mut external_engine = Engine::new();
    external_engine
        .load(&external.source)
        .expect("external ground must load");
    let actual = cheapest(&external_engine, data);
    assert_eq!(actual, expected);
}
#[test]
fn external_carrier_matches_embedded_cheapest() {
    let rate_cells = LADDER[1].rate_cells;
    let embedded = fixture::logistics(rate_cells);
    let external = fixture::logistics_external_catalog(rate_cells);

    let mut embedded_engine = Engine::new();
    embedded_engine
        .load(&embedded.source)
        .expect("embedded carrier must load");
    let expected = cheapest(&embedded_engine, LogisticsFixture::inputs());

    let data = fixture::catalog_inputs(external.catalog_json.as_ref().unwrap());
    let mut external_engine = Engine::new();
    external_engine
        .load(&external.source)
        .expect("external carrier must load");
    let actual = cheapest(&external_engine, data);
    assert_eq!(actual, expected);
}
#[test]
fn external_cells_above_1024_are_supported() {
    let fixture = fixture::logistics_external_catalog(LADDER[0].rate_cells);
    let catalog = fixture.catalog_json.unwrap();
    assert_eq!(catalog["q0.r.cells"].as_array().unwrap().len(), 1050);
    let mut engine = Engine::new();
    engine.load(&fixture.source).unwrap();
    assert_eq!(
        cheapest(&engine, fixture::catalog_inputs(&catalog)),
        "23.690115"
    );
}
