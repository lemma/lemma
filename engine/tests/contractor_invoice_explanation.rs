#![cfg(feature = "compiler")]

//! Structural explanation trees for the contractor invoice spec.

#[path = "support/explain.rs"]
mod fixture;

use lemma_engine::{data, Data, Outcome};

const CALC_SPEC: &str = r#"
spec calc

data money: measure
  -> unit eur: 1

data hourly_rate: 85.00 eur
data hours_worked: 37.5
data is_rush: boolean
data is_super_rush: boolean

rule labor: hourly_rate * hours_worked
rule rush_surcharge: 0 eur
  unless is_rush then labor * 25%
  unless is_super_rush then labor * 50%
rule subtotal: labor + rush_surcharge
rule vat: subtotal * 21%
rule total: subtotal + vat
"#;

fn evaluate_calc(data: Data) -> Outcome {
    fixture::evaluate(CALC_SPEC, "calc", "total", data, "2026")
}

const NEITHER_UNLESS_MATCHES: &str = "\
total: 3856.875 eur
└─ subtotal + vat
   ├─ subtotal: 3187.5 eur
   │  └─ labor + rush_surcharge
   │     ├─ labor: 3187.5 eur
   │     │  └─ hourly_rate * hours_worked
   │     │     ├─ hourly_rate: 85 eur
   │     │     └─ hours_worked: 37.5
   │     └─ rush_surcharge: 0 eur
   │        ├─ is_rush: false
   │        └─ is_super_rush: false
   └─ vat: 669.375 eur
      └─ subtotal * 21%
         └─ subtotal: 3187.5 eur (see above)";

const IS_RUSH_ONLY: &str = "\
total: 4821.09375 eur
└─ subtotal + vat
   ├─ subtotal: 3984.375 eur
   │  └─ labor + rush_surcharge
   │     ├─ labor: 3187.5 eur
   │     │  └─ hourly_rate * hours_worked
   │     │     ├─ hourly_rate: 85 eur
   │     │     └─ hours_worked: 37.5
   │     └─ rush_surcharge: 796.875 eur
   │        ├─ is_super_rush: false
   │        ├─ is_rush: true
   │        └─ labor * 25%
   │           └─ labor: 3187.5 eur (see above)
   └─ vat: 836.71875 eur
      └─ subtotal * 21%
         └─ subtotal: 3984.375 eur (see above)";

const IS_SUPER_RUSH: &str = "\
total: 5785.3125 eur
└─ subtotal + vat
   ├─ subtotal: 4781.25 eur
   │  └─ labor + rush_surcharge
   │     ├─ labor: 3187.5 eur
   │     │  └─ hourly_rate * hours_worked
   │     │     ├─ hourly_rate: 85 eur
   │     │     └─ hours_worked: 37.5
   │     └─ rush_surcharge: 1593.75 eur
   │        ├─ is_super_rush: true
   │        └─ labor * 50%
   │           └─ labor: 3187.5 eur (see above)
   └─ vat: 1004.0625 eur
      └─ subtotal * 21%
         └─ subtotal: 4781.25 eur (see above)";
#[test]
fn contractor_invoice_neither_unless_matches() {
    let data = data! { "is_rush": false, "is_super_rush": false };
    let explanation = evaluate_calc(data);
    assert_eq!(explanation.explain().to_string(), NEITHER_UNLESS_MATCHES);
}

#[test]
fn contractor_invoice_is_rush_only() {
    let data = data! { "is_rush": true, "is_super_rush": false };
    let explanation = evaluate_calc(data);
    assert_eq!(explanation.explain().to_string(), IS_RUSH_ONLY);
}

#[test]
fn contractor_invoice_is_super_rush() {
    let data = data! { "is_rush": true, "is_super_rush": true };
    let explanation = evaluate_calc(data);
    assert_eq!(explanation.explain().to_string(), IS_SUPER_RUSH);
}
