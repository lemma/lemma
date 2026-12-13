use lemma_compiler::{compile, compile_plan, Selection};
use lemma_core::{
    eval::{heap::Seg, outcome::Outcome, request::ReqVal},
    math::{
        naturals::from_u128,
        rationals::{from_i64, ratio},
    },
    plan::reports::Limits,
};
use lemma_runtime::{ExecutionPlan, Input, Segment};

pub struct Fixture {
    pub spec_name: &'static str,
    pub lemma_path: &'static str,
    pub source: &'static str,
}

impl Fixture {
    pub fn plan(&self, direct: bool) -> ExecutionPlan {
        let limits = Limits {
            steps: 5000,
            rows: 5,
        };
        let selection = Selection {
            repository: None,
            name: self.spec_name,
            instant: 63_902_822_400_000_000,
        };
        if direct {
            return compile_plan(
                self.lemma_path,
                self.source,
                selection,
                limits,
                &lemma::ResourceLimits::default(),
            )
            .expect("benchmark must compile into a plan");
        }
        compile(
            self.lemma_path,
            self.source,
            selection,
            limits,
            &lemma::ResourceLimits::default(),
        )
        .expect("benchmark must compile")
        .load(limits)
        .expect("benchmark must load")
    }

    pub fn terminal(&self, plan: &ExecutionPlan) -> usize {
        let name = match self.spec_name {
            "bench_shipping" | "bench_pricing" => "total",
            "bench_order_pipeline" => "grand_total",
            other => panic!("BUG: no terminal for {other}"),
        };
        let key = plan
            .key(&[Segment::Member(name.into())])
            .expect("benchmark rule");
        let [Seg::Label(label)] = key.as_slice() else {
            panic!("BUG: expected root member")
        };
        *label
    }

    pub fn evaluate<'a>(
        &self,
        plan: &'a ExecutionPlan,
        terminal: usize,
        detailed: bool,
    ) -> lemma_runtime::Answer<'a> {
        let mut input = Input::default();
        let mut supply = |name: &str, value| {
            input.supply(
                plan.key(&[Segment::Member(name.into())])
                    .expect("benchmark data"),
                value,
            )
        };
        match self.spec_name {
            "bench_shipping" => {
                supply("weight", ReqVal::Num(from_i64(3)));
                supply(
                    "destination",
                    ReqVal::Text("domestic".chars().map(u32::from).collect()),
                );
                supply("is_member", ReqVal::Bool(false));
            }
            "bench_pricing" => {
                supply(
                    "product_type",
                    ReqVal::Text("premium".chars().map(u32::from).collect()),
                );
                supply("quantity", ReqVal::Num(from_i64(25)));
                supply("unit_price", ReqVal::Num(from_i64(100)));
                supply("coupon_percent", ReqVal::Num(from_i64(5)));
                supply("loyalty_years", ReqVal::Num(from_i64(2)));
                supply("is_member", ReqVal::Bool(true));
                supply("is_loyalty", ReqVal::Bool(true));
                supply("is_tax_exempt", ReqVal::Bool(false));
            }
            "bench_order_pipeline" => {
                supply(
                    "customer_tier",
                    ReqVal::Text("gold".chars().map(u32::from).collect()),
                );
                supply(
                    "payment_method",
                    ReqVal::Text("credit".chars().map(u32::from).collect()),
                );
                supply(
                    "shipping_zone",
                    ReqVal::Text("national".chars().map(u32::from).collect()),
                );
                supply("quantity", ReqVal::Num(from_i64(12)));
                supply("unit_price", ReqVal::Num(from_i64(85)));
                supply(
                    "package_weight",
                    ReqVal::Num(ratio(false, from_u128(7), from_u128(2))),
                );
                supply("delivery_distance", ReqVal::Num(from_i64(180)));
                supply("loyalty_points", ReqVal::Num(from_i64(6500)));
                supply("coupon_percent", ReqVal::Num(from_i64(10)));
                supply("is_fragile", ReqVal::Bool(true));
                supply("is_express", ReqVal::Bool(true));
                supply("is_hazardous", ReqVal::Bool(false));
                supply("is_gift", ReqVal::Bool(false));
                supply("is_first_time", ReqVal::Bool(false));
            }
            other => panic!("BUG: no inputs for {other}"),
        }
        let answer = if detailed {
            plan.evaluate_detailed(input)
        } else {
            plan.evaluate(input)
        }
        .expect("benchmark request");
        assert!(
            matches!(answer.outcome(terminal), Some(Outcome::Val(_))),
            "{} must produce a value",
            self.spec_name
        );
        std::hint::black_box(answer)
    }
}

pub fn fixtures() -> Vec<Fixture> {
    vec![
        Fixture {
            spec_name: "bench_shipping",
            lemma_path: "compiler/benches/specs/shipping.lemma",
            source: include_str!("../specs/shipping.lemma"),
        },
        Fixture {
            spec_name: "bench_pricing",
            lemma_path: "compiler/benches/specs/pricing.lemma",
            source: include_str!("../specs/pricing.lemma"),
        },
        Fixture {
            spec_name: "bench_order_pipeline",
            lemma_path: "compiler/benches/specs/order_pipeline.lemma",
            source: include_str!("../specs/order_pipeline.lemma"),
        },
    ]
}
