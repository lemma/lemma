//! Plan-time catalog of measure/ratio family units for rule results and Show rule schemas.
//!
//! Built once from the finalized expression-scope [`UnitIndex`]. Eval and show read the
//! catalog instead of re-walking the index.

use crate::literals::{MeasureUnits, RatioUnits};
use crate::planning::semantics::{LemmaType, TypeFamily, TypeSpecification};
use crate::planning::unit_index::UnitIndex;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::sync::Arc;

/// Precomputed units for one measure or ratio family in expression scope.
#[derive(Debug, Clone)]
pub(crate) struct FamilyUnitEntry {
    pub family_bare_names: Arc<[String]>,
    pub merged_measure_units: Option<MeasureUnits>,
    pub merged_ratio_units: Option<RatioUnits>,
}

/// Family-keyed unit expansion data for a plan slice.
#[derive(Debug, Clone, Default)]
pub(crate) struct FamilyUnitCatalog {
    by_family: BTreeMap<TypeFamily, FamilyUnitEntry>,
    /// Every ratio unit in scope, for a ratio result of the primitive `ratio` type
    /// (ratio arithmetic). `None` when no ratio type in scope declares a unit.
    scope_ratio: Option<FamilyUnitEntry>,
}

impl FamilyUnitCatalog {
    /// Units per family in unit-index order. Types resolve parent-first, so a family's
    /// inherited units precede the units its extensions add. A unit name whose owners
    /// in this scope disagree on its scale (two instances of one spec, each with its
    /// own factor) has no single factor here and is left out of the family entry; the
    /// declared units of a type still name it.
    #[must_use]
    pub(crate) fn build(unit_index: &UnitIndex) -> Self {
        use std::collections::btree_map::Entry;

        type MeasureScales = BTreeMap<(TypeFamily, String), Option<crate::literals::UnitScale>>;
        type RatioScales =
            BTreeMap<(TypeFamily, String), Option<crate::computation::rational::RationalInteger>>;

        fn record_unit(
            lemma_type: &LemmaType,
            family: &TypeFamily,
            bare: &str,
            measure_scales: &mut MeasureScales,
            ratio_scales: &mut RatioScales,
        ) {
            match &lemma_type.specifications {
                TypeSpecification::Measure { units, .. } => {
                    let Ok(unit) = units.get(bare) else {
                        return;
                    };
                    match measure_scales.entry((family.clone(), bare.to_string())) {
                        Entry::Vacant(vacant) => {
                            vacant.insert(Some(unit.scale.clone()));
                        }
                        Entry::Occupied(mut occupied) => {
                            if occupied
                                .get()
                                .as_ref()
                                .is_some_and(|scale| scale != &unit.scale)
                            {
                                occupied.insert(None);
                            }
                        }
                    }
                }
                TypeSpecification::Ratio { units, .. } => {
                    let Ok(unit) = units.get(bare) else {
                        return;
                    };
                    match ratio_scales.entry((family.clone(), bare.to_string())) {
                        Entry::Vacant(vacant) => {
                            vacant.insert(Some(unit.value.clone()));
                        }
                        Entry::Occupied(mut occupied) => {
                            if occupied
                                .get()
                                .as_ref()
                                .is_some_and(|scale| scale != &unit.value)
                            {
                                occupied.insert(None);
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        // Many owners share one type Arc (every route to an instance whose type has no
        // dynamic unit, every unit of one type): each loop below keeps the first
        // occurrence and a repeat changes nothing, so each pair and type is visited once.
        let mut seen_pairs: HashSet<(*const LemmaType, &str)> = HashSet::new();
        let owner_units: Vec<(&str, &Arc<LemmaType>)> = unit_index
            .iter_owners()
            .map(|(bare, owner)| (bare, owner.lemma_type()))
            .filter(|(bare, lemma_type)| seen_pairs.insert((Arc::as_ptr(lemma_type), *bare)))
            .collect();
        let mut seen_types: HashSet<*const LemmaType> = HashSet::new();
        let owner_types: Vec<&Arc<LemmaType>> = owner_units
            .iter()
            .map(|(_, lemma_type)| *lemma_type)
            .filter(|lemma_type| seen_types.insert(Arc::as_ptr(lemma_type)))
            .collect();

        let mut measure_scales: MeasureScales = BTreeMap::new();
        let mut ratio_scales: RatioScales = BTreeMap::new();
        for &(bare, lemma_type) in &owner_units {
            let Some(family) = lemma_type.unit_family() else {
                continue;
            };
            record_unit(
                lemma_type.as_ref(),
                family,
                bare,
                &mut measure_scales,
                &mut ratio_scales,
            );
        }
        for &lemma_type in &owner_types {
            let Some(family) = lemma_type.unit_family() else {
                continue;
            };
            let names: Vec<String> = match &lemma_type.specifications {
                TypeSpecification::Measure { units, .. } => {
                    units.iter().map(|unit| unit.name.clone()).collect()
                }
                TypeSpecification::Ratio { units, .. } => {
                    units.iter().map(|unit| unit.name.clone()).collect()
                }
                _ => continue,
            };
            for bare in names {
                record_unit(
                    lemma_type.as_ref(),
                    family,
                    &bare,
                    &mut measure_scales,
                    &mut ratio_scales,
                );
            }
        }

        let agreed = |key: &(TypeFamily, String)| {
            measure_scales.get(key).is_some_and(|scale| scale.is_some())
                || ratio_scales.get(key).is_some_and(|scale| scale.is_some())
        };

        let mut measure: BTreeMap<TypeFamily, MeasureUnits> = BTreeMap::new();
        let mut ratio: BTreeMap<TypeFamily, RatioUnits> = BTreeMap::new();
        let mut seen: BTreeSet<(TypeFamily, String)> = BTreeSet::new();
        for &(bare, lemma_type) in &owner_units {
            let Some(family) = lemma_type.unit_family() else {
                continue;
            };
            let key = (family.clone(), bare.to_string());
            if !seen.insert(key.clone()) || !agreed(&key) {
                continue;
            }
            match &lemma_type.specifications {
                TypeSpecification::Measure { units, .. } => {
                    let unit = units
                        .get(bare)
                        .expect("BUG: unit index owner must declare its bare unit");
                    measure
                        .entry(family.clone())
                        .or_default()
                        .push(unit.clone());
                }
                TypeSpecification::Ratio { units, .. } => {
                    let unit = units
                        .get(bare)
                        .expect("BUG: unit index owner must declare its bare unit");
                    ratio.entry(family.clone()).or_default().push(unit.clone());
                }
                _ => unreachable!("BUG: unit family owner must be a measure or ratio type"),
            }
        }
        for &lemma_type in &owner_types {
            let Some(family) = lemma_type.unit_family() else {
                continue;
            };
            match &lemma_type.specifications {
                TypeSpecification::Measure { units, .. } => {
                    for unit in units.iter() {
                        let key = (family.clone(), unit.name.clone());
                        if seen.insert(key.clone()) && agreed(&key) {
                            measure
                                .entry(family.clone())
                                .or_default()
                                .push(unit.clone());
                        }
                    }
                }
                TypeSpecification::Ratio { units, .. } => {
                    for unit in units.iter() {
                        let key = (family.clone(), unit.name.clone());
                        if seen.insert(key.clone()) && agreed(&key) {
                            ratio.entry(family.clone()).or_default().push(unit.clone());
                        }
                    }
                }
                _ => unreachable!("BUG: unit family owner must be a measure or ratio type"),
            }
        }

        // A ratio is a number in any ratio unit, so a ratio result reads in every
        // ratio unit in scope. A name two types in scope give different factors
        // reads under each instance's `alias.Type.unit` route instead.
        let mut scope_factors: BTreeMap<
            &str,
            Option<&crate::computation::rational::RationalInteger>,
        > = BTreeMap::new();
        let mut scope_order: Vec<&crate::literals::RatioUnit> = Vec::new();
        for units in ratio.values() {
            for unit in units.iter() {
                match scope_factors.entry(unit.name.as_str()) {
                    Entry::Vacant(vacant) => {
                        vacant.insert(Some(&unit.value));
                        scope_order.push(unit);
                    }
                    Entry::Occupied(mut occupied) => {
                        if occupied.get().is_some_and(|value| value != &unit.value) {
                            occupied.insert(None);
                        }
                    }
                }
            }
        }
        let mut scope_units = RatioUnits::new();
        for unit in scope_order {
            if scope_factors
                .get(unit.name.as_str())
                .is_some_and(|value| value.is_some())
            {
                scope_units.push(unit.clone());
                continue;
            }
            for (route, owner) in unit_index.instance_routes(&unit.name) {
                let TypeSpecification::Ratio { units, .. } = &owner.lemma_type().specifications
                else {
                    continue;
                };
                let declared = units
                    .get(&unit.name)
                    .expect("BUG: an instance route names an owner declaring the unit");
                let mut qualified = declared.clone();
                qualified.name = route;
                scope_units.push(qualified);
            }
        }
        for units in ratio.values_mut() {
            let own: BTreeSet<String> = units.iter().map(|unit| unit.name.clone()).collect();
            for unit in scope_units.iter() {
                if !own.contains(&unit.name) {
                    units.push(unit.clone());
                }
            }
        }
        let scope_ratio = (!scope_units.is_empty()).then(|| FamilyUnitEntry {
            family_bare_names: scope_units.iter().map(|unit| unit.name.clone()).collect(),
            merged_measure_units: None,
            merged_ratio_units: Some(scope_units),
        });

        let mut by_family = BTreeMap::new();
        for (family, units) in measure {
            let family_bare_names = units.iter().map(|unit| unit.name.clone()).collect();
            by_family.insert(
                family,
                FamilyUnitEntry {
                    family_bare_names,
                    merged_measure_units: Some(units),
                    merged_ratio_units: None,
                },
            );
        }
        for (family, units) in ratio {
            let family_bare_names = units.iter().map(|unit| unit.name.clone()).collect();
            let previous = by_family.insert(
                family,
                FamilyUnitEntry {
                    family_bare_names,
                    merged_measure_units: None,
                    merged_ratio_units: Some(units),
                },
            );
            assert!(
                previous.is_none(),
                "BUG: a type family is either measure or ratio"
            );
        }
        Self {
            by_family,
            scope_ratio,
        }
    }

    /// Family entry for `lemma_type`; measure and ratio ranges share their element's family.
    /// A ratio of the primitive `ratio` type takes every ratio unit in scope.
    #[must_use]
    pub(crate) fn entry_for_type(&self, lemma_type: &LemmaType) -> Option<&FamilyUnitEntry> {
        match &lemma_type.specifications {
            TypeSpecification::Measure { .. } | TypeSpecification::MeasureRange { .. } => {
                self.by_family.get(lemma_type.family()?)
            }
            TypeSpecification::Ratio { .. } | TypeSpecification::RatioRange { .. } => {
                match lemma_type.family() {
                    Some(family) => self.by_family.get(family),
                    None => self.scope_ratio.as_ref(),
                }
            }
            _ => None,
        }
    }

    /// Ordered bare unit names for rule-result maps: anchor declared units first, then family bares.
    ///
    /// Returns a shared [`Arc`] when the type's declared units are empty or identical to the
    /// family's precomputed list (the common percent/money paths).
    #[must_use]
    pub(crate) fn ordered_bare_names_for_type(&self, lemma_type: &LemmaType) -> Arc<[String]> {
        let Some(entry) = self.entry_for_type(lemma_type) else {
            return Arc::from(declared_bare_names_only(lemma_type));
        };
        let mut names = Vec::new();
        let mut seen = BTreeSet::new();
        append_declared_unit_names(lemma_type, &mut names, &mut seen);
        if names.is_empty() {
            return Arc::clone(&entry.family_bare_names);
        }
        if names.as_slice() == entry.family_bare_names.as_ref() {
            return Arc::clone(&entry.family_bare_names);
        }
        for bare in entry.family_bare_names.iter() {
            if seen.insert(bare.clone()) {
                names.push(bare.clone());
            }
        }
        Arc::from(names)
    }

    /// `rule_type` with family-merged unit metadata for Show rule schemas.
    #[must_use]
    pub(crate) fn rule_type_for_show(&self, rule_type: &LemmaType) -> LemmaType {
        let Some(entry) = self.entry_for_type(rule_type) else {
            return rule_type.clone();
        };
        let mut out = rule_type.clone();
        match &mut out.specifications {
            TypeSpecification::Measure { units, .. } => {
                if let Some(merged) = &entry.merged_measure_units {
                    *units = merged.clone();
                }
            }
            TypeSpecification::MeasureRange { units, .. } => {
                if let Some(merged) = &entry.merged_measure_units {
                    *units = merged.clone();
                }
            }
            TypeSpecification::Ratio { units, .. } => {
                if let Some(merged) = &entry.merged_ratio_units {
                    *units = merged.clone();
                }
            }
            TypeSpecification::RatioRange { units, .. } => {
                if let Some(merged) = &entry.merged_ratio_units {
                    *units = merged.clone();
                }
            }
            _ => {}
        }
        out
    }
}

/// Bare unit names declared on `lemma_type` only (Show data fill/suggestion).
#[must_use]
pub(crate) fn declared_bare_names_only(lemma_type: &LemmaType) -> Vec<String> {
    let mut names = Vec::new();
    let mut seen = BTreeSet::new();
    append_declared_unit_names(lemma_type, &mut names, &mut seen);
    names
}

pub(crate) fn append_declared_unit_names(
    lemma_type: &LemmaType,
    names: &mut Vec<String>,
    seen: &mut BTreeSet<String>,
) {
    if let Some(measure_names) = lemma_type.measure_unit_names() {
        for unit_name in measure_names {
            if seen.insert(unit_name.to_string()) {
                names.push(unit_name.to_string());
            }
        }
    } else if let Some(ratio_names) = lemma_type.ratio_unit_names() {
        for unit_name in ratio_names {
            if seen.insert(unit_name.to_string()) {
                names.push(unit_name.to_string());
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::computation::rational::rational_one;
    use crate::literals::{MeasureUnit, MeasureUnits};
    use crate::planning::semantics::{LemmaType, TypeExtends, TypeSpecification};
    use crate::planning::unit_index::UnitOwner;

    #[test]
    fn family_unit_names_union_across_extensions() {
        let mut money_units = MeasureUnits::new();
        money_units.push(MeasureUnit {
            name: "eur".into(),
            scale: crate::literals::UnitScale::Literal(rational_one()),
            derived_measure_factors: Vec::new(),
            decomposition: Default::default(),
            minimum: None,
            maximum: None,
            suggestion_magnitude: None,
        });
        money_units.push(MeasureUnit {
            name: "usd".into(),
            scale: crate::literals::UnitScale::Literal(rational_one()),
            derived_measure_factors: Vec::new(),
            decomposition: Default::default(),
            minimum: None,
            maximum: None,
            suggestion_magnitude: None,
        });
        let family = crate::planning::semantics::tests::test_type_family("money");
        let money = Arc::new(LemmaType::new(
            "money".into(),
            TypeSpecification::Measure {
                units: money_units,
                traits: vec![],
                decomposition: None,
                minimum: None,
                maximum: None,
                unit: None,
                help: String::new(),
            },
            TypeExtends::custom_local("measure".to_string(), family.clone()),
        ));
        let price = Arc::new(LemmaType::new(
            "price".into(),
            TypeSpecification::Measure {
                units: {
                    let mut units = MeasureUnits::new();
                    units.push(MeasureUnit {
                        name: "gbp".into(),
                        scale: crate::literals::UnitScale::Literal(rational_one()),
                        derived_measure_factors: Vec::new(),
                        decomposition: Default::default(),
                        minimum: None,
                        maximum: None,
                        suggestion_magnitude: None,
                    });
                    units
                },
                traits: vec![],
                decomposition: None,
                minimum: None,
                maximum: None,
                unit: None,
                help: String::new(),
            },
            TypeExtends::custom_local("money".to_string(), family),
        ));

        let mut index = UnitIndex::new();
        index.insert_owner(
            "eur".into(),
            UnitOwner::Named {
                import_path: Vec::new(),
                type_name: "money".into(),
                lemma_type: Arc::clone(&money),
            },
        );
        index.insert_owner(
            "usd".into(),
            UnitOwner::Named {
                import_path: Vec::new(),
                type_name: "money".into(),
                lemma_type: Arc::clone(&money),
            },
        );
        index.insert_owner(
            "gbp".into(),
            UnitOwner::Named {
                import_path: Vec::new(),
                type_name: "price".into(),
                lemma_type: Arc::clone(&price),
            },
        );

        let catalog = FamilyUnitCatalog::build(&index);
        let names = catalog.ordered_bare_names_for_type(money.as_ref());
        assert_eq!(
            names.as_ref(),
            &["eur".to_string(), "usd".to_string(), "gbp".to_string()][..]
        );
        let show_type = catalog.rule_type_for_show(money.as_ref());
        let show_units: Vec<&str> = show_type
            .measure_unit_names()
            .expect("measure units")
            .into_iter()
            .collect();
        assert_eq!(show_units, vec!["eur", "usd", "gbp"]);
    }

    #[test]
    fn family_catalog_includes_percent_with_dual_import_owners() {
        use crate::literals::{RatioUnit, RatioUnits};
        use crate::planning::semantics::TypeSpecification;

        let ratio = {
            let units = RatioUnits(vec![RatioUnit {
                name: "percent".into(),
                value: rational_one(),
                minimum: None,
                maximum: None,
                suggestion_magnitude: None,
            }]);
            Arc::new(LemmaType::new(
                "rate".into(),
                TypeSpecification::Ratio {
                    minimum: None,
                    maximum: None,
                    units,
                    unit: None,
                    help: String::new(),
                },
                TypeExtends::custom_local(
                    "ratio".to_string(),
                    crate::planning::semantics::tests::test_type_family("rate"),
                ),
            ))
        };
        let mut index = UnitIndex::new();
        index.insert_owner(
            "percent".into(),
            UnitOwner::Named {
                import_path: vec!["alpha".into()],
                type_name: "rate".into(),
                lemma_type: Arc::clone(&ratio),
            },
        );
        index.insert_owner(
            "percent".into(),
            UnitOwner::Named {
                import_path: vec!["beta".into()],
                type_name: "rate".into(),
                lemma_type: Arc::clone(&ratio),
            },
        );
        assert!(
            index.unique_owner("percent").is_none(),
            "dual import aliases must leave percent without a unique bare owner"
        );

        let catalog = FamilyUnitCatalog::build(&index);
        let entry = catalog
            .entry_for_type(ratio.as_ref())
            .expect("ratio family entry");
        let merged = entry
            .merged_ratio_units
            .as_ref()
            .expect("merged ratio units");
        assert!(merged.get("percent").is_ok());
        assert_eq!(
            entry.family_bare_names.as_ref(),
            &["percent".to_string()][..]
        );
    }
}
