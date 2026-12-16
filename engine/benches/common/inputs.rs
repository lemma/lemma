/// Spec metadata for the engine benchmark report.
/// Order here is the order rendered in the report.
pub const FIXTURES: &[Fixture] = &[
    Fixture {
        spec_name: "bench_shipping",
        lemma_path: "engine/benches/specs/shipping.lemma",
        python_module: "business_rules.shipping",
        inputs: &[
            ("weight", "3"),
            ("destination", "domestic"),
            ("is_member", "false"),
        ],
    },
    Fixture {
        spec_name: "bench_pricing",
        lemma_path: "engine/benches/specs/pricing.lemma",
        python_module: "business_rules.pricing",
        inputs: &[
            ("product_type", "premium"),
            ("quantity", "25"),
            ("unit_price", "100"),
            ("coupon_percent", "5"),
            ("loyalty_years", "2"),
            ("is_member", "true"),
            ("is_loyalty", "true"),
            ("is_tax_exempt", "false"),
        ],
    },
    Fixture {
        spec_name: "bench_order_pipeline",
        lemma_path: "engine/benches/specs/order_pipeline.lemma",
        python_module: "business_rules.order_pipeline",
        inputs: &[
            ("customer_tier", "gold"),
            ("payment_method", "credit"),
            ("shipping_zone", "national"),
            ("quantity", "12"),
            ("unit_price", "85"),
            ("package_weight", "3.5"),
            ("delivery_distance", "180"),
            ("loyalty_points", "6500"),
            ("coupon_percent", "10"),
            ("is_fragile", "true"),
            ("is_express", "true"),
            ("is_hazardous", "false"),
            ("is_gift", "false"),
            ("is_first_time", "false"),
        ],
    },
];

pub struct Fixture {
    pub spec_name: &'static str,
    pub lemma_path: &'static str,
    pub python_module: &'static str,
    pub inputs: &'static [(&'static str, &'static str)],
}
