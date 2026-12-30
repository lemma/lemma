#![cfg(feature = "compiler")]

use lemma_engine::{data, Engine, Error, InputValue};

#[test]
fn standard_dimensions_and_compounds() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec trip
uses lemma units
data speed: measure -> unit mps: meter/second
data distance: 100 meter
data elapsed: 20 second
rule velocity: (distance / elapsed) as mps as number
rule length: 1 kilometer as meter as number
rule storage: 1 kibibyte as bit as number
rule energy: (2 kilowatt * 1 hour) as joule as number
rule mass: 3 kilogram as gram as number",
    )?;
    let a = engine.evaluate("trip", "2026", "2026", data! {})?;
    assert_eq!(a["velocity"], 5);
    assert_eq!(a["length"], 1000);
    assert_eq!(a["storage"], 8192);
    assert_eq!(a["energy"], 7200000);
    assert_eq!(a["mass"], 3000);
    Ok(())
}

#[test]
fn duration_and_calendar_are_distinct() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec trip
uses lemma units
data elapsed: units.duration -> default 2 hour
data period: units.calendar -> default 2 year
rule minutes: elapsed as minute as number
rule months: period as month as number",
    )?;
    let a = engine.evaluate("trip", "2026", "2026", data! {})?;
    assert_eq!(a["minutes"], 120);
    assert_eq!(a["months"], 24);
    Ok(())
}

#[test]
fn standard_amount_input() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec trip
uses lemma units
data distance: units.length
rule meters: distance as meter as number",
    )?;
    let plan = engine.plan("trip")?;
    for unit in ["kilometer", "units.kilometer", "units.length.kilometer"] {
        let a = plan.evaluate(
            "2026",
            "2026",
            data! {"distance":InputValue::Amount(2.into(),unit.into())},
        )?;
        assert_eq!(a["meters"], 2000);
    }
    assert!(plan
        .evaluate(
            "2026",
            "2026",
            data! {"distance":InputValue::Amount(2.into(),"units.mass.kilometer".into())}
        )
        .is_err());
    Ok(())
}

#[test]
fn import_aliases_and_extended_units() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec payroll
uses si: lemma units
data working_time: si.duration
  -> unit workday: 8 hour
rule shifts: 16 si.duration.hour as workday as number
rule volume: 2 si.liter as milliliter as number
rule power: 3 si.power.kilowatt as si.power.watt as number",
    )?;
    let a = engine.evaluate("payroll", "2026", "2026", data! {})?;
    assert_eq!(a["shifts"], 2);
    assert_eq!(a["volume"], 2000);
    assert_eq!(a["power"], 3000);
    Ok(())
}

#[test]
fn embedded_source_has_a_reserved_identity() -> Result<(), Error> {
    let mut engine = Engine::new();
    let standard = engine.plan(("lemma", "units"))?;
    assert_eq!(
        standard.show("2026").unwrap().book.as_deref(),
        Some("lemma")
    );
    assert!(standard
        .show("2026")
        .unwrap()
        .source
        .contains("trait duration"));
    assert!(engine
        .load("book lemma\nspec units\ndata weight: number")
        .is_err());
    engine.load("spec trip\nrule distance: 1 kilometer")?;
    assert!(engine
        .plan("trip")
        .and_then(|plan| plan.show("2026").map(drop))
        .is_err());
    Ok(())
}

#[test]
fn declared_duration_uses_its_own_sizes() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec timesheet
data duration: measure
  -> unit second: 1
  -> unit shift: 28800
  -> trait duration
data worked: duration
rule seconds: worked as second as number",
    )?;
    let a = engine.evaluate(
        "timesheet",
        "2026",
        "2026",
        data! {"worked":InputValue::Amount(2.into(),"shift".into())},
    )?;
    assert_eq!(a["seconds"], 57600);
    Ok(())
}

#[test]
fn copies_have_independent_duration_inputs() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec shift
uses lemma units
data duration: units.duration
spec shifts
uses day_shift: shift
uses night_shift: shift
rule total: (day_shift.duration + night_shift.duration) as day_shift.units.duration.hour as number",
    )?;
    let plan = engine.plan("shifts")?;
    let a = plan.evaluate(
        "2026",
        "2026",
        data! {
            "day_shift.duration":InputValue::Amount(6.into(),"hour".into()),
            "night_shift.duration":InputValue::Amount(120.into(),"minute".into())
        },
    )?;
    assert_eq!(a["total"], 8);
    let b = plan.evaluate(
        "2026",
        "2026",
        data! {"day_shift.duration":InputValue::Amount(6.into(),"hour".into())},
    )?;
    assert!(b["total"].open().contains("night_shift.duration"));
    Ok(())
}
