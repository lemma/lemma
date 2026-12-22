//! Exercise both source loading and plan creation at two catalog sizes.
use crate::fixture::{self, LogisticsFixture, LADDER};
use lemma_engine::Engine;
#[test]
fn logistics_load_and_plan_are_separate() {
    for rung in &LADDER[..2] {
        let fixture = fixture::logistics(rung.rate_cells);
        let mut engine = Engine::new();
        engine.load(&fixture.source).expect("load source");
        let count = engine.specs().count();
        let plan = engine
            .plan(LogisticsFixture::SPEC_NAME)
            .expect("plan rate shop");
        assert_eq!(
            plan.show("2026").unwrap().declaration.name,
            LogisticsFixture::SPEC_NAME
        );
        assert_eq!(engine.specs().count(), count);
        assert_eq!(
            plan.show("2026")
                .unwrap()
                .declaration
                .rules
                .last()
                .unwrap()
                .name,
            LogisticsFixture::TERMINAL_RULE
        );
    }
}
