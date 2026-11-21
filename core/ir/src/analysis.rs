//! Outcomes and analyses with their combinators (`CORE.md` 7 and 10).
//!
//! This module mirrors `LemmaCore.Analysis` (`core/lean/LemmaCore/Analysis.lean`)
//! definition by definition, and `core/verified/LemmaVerified` proves each
//! combinator equal to its model. Key lists keep the model's order: appending is
//! `List.++`, nothing is deduplicated.
//!
//! The combinators are generic over the value type `V` and the key type `K`. They
//! never inspect a key, and of a value they only ask whether it is a boolean
//! ([`Boolean`]). The model's `strict` takes the operator as a function; here
//! [`strict`] returns the parts the model assembles, and the caller applies the
//! operator to the values and finishes with [`mk`].

/// What the combinators need of a value: whether it is a boolean, and the boolean
/// values themselves.
pub trait Boolean: Sized {
    fn as_bool(&self) -> Option<bool>;
    fn from_bool(b: bool) -> Self;
}

/// `LemmaCore.Reason`: why an outcome is a veto.
#[cfg_attr(test, derive(Debug, PartialEq))]
pub enum Reason<K> {
    /// Data the request did not provide, with the keys that would provide it.
    Missing(Vec<K>),
    Computation,
    InvalidData(K),
    User(Option<String>),
    BadRequest(K),
    OutOfFuel,
    Bug,
}

impl<K> Reason<K> {
    pub fn is_missing(&self) -> bool {
        match self {
            Reason::Missing(_) => true,
            Reason::Computation
            | Reason::InvalidData(_)
            | Reason::User(_)
            | Reason::BadRequest(_)
            | Reason::OutOfFuel
            | Reason::Bug => false,
        }
    }
}

/// `LemmaCore.Outcome`: a value or a veto.
#[cfg_attr(test, derive(Debug, PartialEq))]
pub enum Outcome<V, K> {
    Val(V),
    Veto(Reason<K>),
}

impl<V, K> Outcome<V, K> {
    pub fn is_val(&self) -> bool {
        match self {
            Outcome::Val(_) => true,
            Outcome::Veto(_) => false,
        }
    }

    /// A veto whose reason is not missing data.
    pub fn definitive(&self) -> bool {
        match self {
            Outcome::Val(_) => false,
            Outcome::Veto(reason) => !reason.is_missing(),
        }
    }
}

impl<V: Boolean, K> Outcome<V, K> {
    /// Whether the outcome is the boolean `b`.
    pub fn is_bool(&self, b: bool) -> bool {
        match self {
            Outcome::Val(value) => match value.as_bool() {
                Some(x) => x == b,
                None => false,
            },
            Outcome::Veto(_) => false,
        }
    }
}

/// `LemmaCore.Analysis`: an outcome with its open keys, its asked keys, and the keys
/// whose absence evaluation read as a default.
#[cfg_attr(test, derive(Debug, PartialEq))]
pub struct Analysis<V, K> {
    pub outcome: Outcome<V, K>,
    pub opn: Vec<K>,
    pub ask: Vec<K>,
    pub dflt: Vec<K>,
}

impl<V, K> Analysis<V, K> {
    pub fn can_yield(&self) -> bool {
        self.outcome.is_val() || !self.ask.is_empty()
    }

    pub fn settled_definitive(&self) -> bool {
        self.outcome.definitive() && self.opn.is_empty()
    }
}

/// `LemmaCore.mk`: a value asks for nothing.
pub fn mk<V, K>(outcome: Outcome<V, K>, opn: Vec<K>, ask: Vec<K>, dflt: Vec<K>) -> Analysis<V, K> {
    if outcome.is_val() {
        Analysis {
            outcome,
            opn,
            ask: Vec::new(),
            dflt,
        }
    } else {
        Analysis {
            outcome,
            opn,
            ask,
            dflt,
        }
    }
}

/// `out ++ more`.
fn append<K: Clone>(out: Vec<K>, more: &[K]) -> Vec<K> {
    let mut out = out;
    out.extend_from_slice(more);
    out
}

/// `LemmaCore.allDflt`.
pub fn all_dflt<V, K: Clone>(analyses: &[Analysis<V, K>]) -> Vec<K> {
    let mut out = Vec::new();
    for item in analyses {
        out = append(out, &item.dflt);
    }
    out
}

/// The parts of a strict combination (`LemmaCore.strict`). The caller combines
/// them as `LemmaCore.combine` does: the veto if there is one, else the operator
/// applied to the values, and passes the outcome with the keys to [`mk`].
#[cfg_attr(test, derive(Debug, PartialEq))]
pub struct Strict<V, K> {
    /// `LemmaCore.vetoOf` of the outcomes.
    pub veto: Option<Reason<K>>,
    /// `LemmaCore.allVals` of the outcomes.
    pub vals: Option<Vec<V>>,
    /// `LemmaCore.strictOpen`.
    pub opn: Vec<K>,
    /// `LemmaCore.strictAsk`.
    pub ask: Vec<K>,
    /// `LemmaCore.allDflt`.
    pub dflt: Vec<K>,
}

pub fn strict<V, K: Clone>(analyses: Vec<Analysis<V, K>>) -> Strict<V, K> {
    let opn = strict_open(&analyses);
    let ask = strict_ask(&analyses);
    let dflt = all_dflt(&analyses);
    let (veto, vals) = strict_outcomes(analyses);
    Strict {
        veto,
        vals,
        opn,
        ask,
        dflt,
    }
}

/// The veto of `acc` followed by `reason`: the first veto that is not missing
/// data, else the missing keys in order.
fn join_veto<K: Clone>(acc: Option<Reason<K>>, reason: Reason<K>) -> Option<Reason<K>> {
    match acc {
        None => Some(reason),
        Some(Reason::Missing(keys)) => match reason {
            Reason::Missing(more) => Some(Reason::Missing(append(keys, &more))),
            other => Some(other),
        },
        Some(first) => Some(first),
    }
}

/// `LemmaCore.vetoOf` and `LemmaCore.allVals` of the outcomes.
fn strict_outcomes<V, K: Clone>(
    analyses: Vec<Analysis<V, K>>,
) -> (Option<Reason<K>>, Option<Vec<V>>) {
    let mut veto = None;
    let mut vals = Vec::new();
    let mut all = true;
    for item in analyses {
        match item.outcome {
            Outcome::Val(value) => {
                if all {
                    vals.push(value);
                }
            }
            Outcome::Veto(reason) => {
                all = false;
                veto = join_veto(veto, reason);
            }
        }
    }
    if all {
        (veto, Some(vals))
    } else {
        (veto, None)
    }
}

/// How far [`strict_open`] has come: before the first definitive operand, after
/// one with open keys (every key counts), or after one without (none counts).
#[derive(Clone, Copy)]
enum OpenScan {
    Before,
    All,
    Stopped,
}

/// `LemmaCore.strictOpen`.
pub fn strict_open<V, K: Clone>(analyses: &[Analysis<V, K>]) -> Vec<K> {
    let mut out = Vec::new();
    let mut scan = OpenScan::Before;
    for item in analyses {
        match scan {
            OpenScan::Before => {
                if item.outcome.definitive() {
                    if item.opn.is_empty() {
                        scan = OpenScan::Stopped;
                    } else {
                        out = append(out, &item.opn);
                        scan = OpenScan::All;
                    }
                } else {
                    out = append(out, &item.opn);
                }
            }
            OpenScan::All => {
                out = append(out, &item.opn);
            }
            OpenScan::Stopped => {}
        }
    }
    out
}

/// `LemmaCore.strictAsk`.
pub fn strict_ask<V, K: Clone>(analyses: &[Analysis<V, K>]) -> Vec<K> {
    let mut out = Vec::new();
    let mut settled = false;
    for item in analyses {
        if item.settled_definitive() {
            settled = true;
        }
        if item.outcome.is_val() {
            out = append(out, &item.opn);
        } else {
            out = append(out, &item.ask);
        }
    }
    if settled {
        Vec::new()
    } else {
        out
    }
}

/// The second part of a dependent term (`LemmaCore.restOf`): computed from the
/// selector's value, or the selector itself when it vetoes.
pub enum Rest<V, K> {
    Computed(Analysis<V, K>),
    SelectorVeto,
}

/// `LemmaCore.dependent sel (LemmaCore.restOf sel g)`, with `rest` the shape of
/// `restOf sel g`: `Computed (g v)` when the selector is the value `v`,
/// `SelectorVeto` when it vetoes.
pub fn dependent<V, K: Clone>(sel: Analysis<V, K>, rest: Rest<V, K>) -> Analysis<V, K> {
    match rest {
        Rest::Computed(rest) => {
            if !sel.outcome.is_val() {
                panic!("BUG: a dependent term computed its rest from a vetoed selector");
            }
            let opn = append(sel.opn.clone(), &rest.opn);
            let ask = append(sel.opn, &rest.ask);
            let dflt = append(sel.dflt, &rest.dflt);
            mk(rest.outcome, opn, ask, dflt)
        }
        Rest::SelectorVeto => {
            if sel.outcome.is_val() {
                panic!("BUG: a dependent term took the veto of a selector with a value");
            }
            let opn = append(sel.opn.clone(), &sel.opn);
            let dflt = append(sel.dflt.clone(), &sel.dflt);
            mk(sel.outcome, opn, sel.ask, dflt)
        }
    }
}

/// `LemmaCore.junctionOutcome`.
fn junction_outcome<V: Boolean, K>(
    absorbing: bool,
    analyses: Vec<Analysis<V, K>>,
) -> Outcome<V, K> {
    let mut absorbed = false;
    let mut found = None;
    for item in analyses {
        if item.outcome.is_bool(absorbing) {
            absorbed = true;
        } else if !item.outcome.is_bool(!absorbing) {
            match found {
                None => found = Some(item.outcome),
                Some(first) => found = Some(first),
            }
        }
    }
    if absorbed {
        Outcome::Val(V::from_bool(absorbing))
    } else {
        match found {
            Some(outcome) => outcome,
            None => Outcome::Val(V::from_bool(!absorbing)),
        }
    }
}

/// The keys of a junction: none if an operand is the absorbing boolean without
/// open keys, else all open keys.
fn junction_keys<V: Boolean, K: Clone>(absorbing: bool, analyses: &[Analysis<V, K>]) -> Vec<K> {
    let mut out = Vec::new();
    let mut settled = false;
    for item in analyses {
        if item.opn.is_empty() && item.outcome.is_bool(absorbing) {
            settled = true;
        }
        out = append(out, &item.opn);
    }
    if settled {
        Vec::new()
    } else {
        out
    }
}

/// `LemmaCore.junction`: `and` with `absorbing` false, `or` with it true.
pub fn junction<V: Boolean, K: Clone>(
    absorbing: bool,
    analyses: Vec<Analysis<V, K>>,
) -> Analysis<V, K> {
    let keys = junction_keys(absorbing, &analyses);
    let dflt = all_dflt(&analyses);
    let outcome = junction_outcome(absorbing, analyses);
    mk(outcome, keys.clone(), keys, dflt)
}

/// `LemmaCore.chooseOutcome`: `d unless c then b`.
fn choose_outcome<V: Boolean, K>(
    c: Outcome<V, K>,
    b: Outcome<V, K>,
    d: Outcome<V, K>,
) -> Outcome<V, K> {
    match c {
        Outcome::Val(value) => match value.as_bool() {
            Some(true) => b,
            Some(false) => d,
            None => Outcome::Veto(Reason::Bug),
        },
        Outcome::Veto(reason) => Outcome::Veto(reason),
    }
}

/// `LemmaCore.chooseA`: `d unless c then b`.
pub fn choose_a<V: Boolean, K: Clone>(
    c: Analysis<V, K>,
    b: Analysis<V, K>,
    d: Analysis<V, K>,
) -> Analysis<V, K> {
    let ds = append(append(c.dflt, &b.dflt), &d.dflt);
    if c.opn.is_empty() {
        match c.outcome {
            Outcome::Val(value) => match value.as_bool() {
                Some(true) => Analysis {
                    outcome: b.outcome,
                    opn: b.opn,
                    ask: b.ask,
                    dflt: ds,
                },
                Some(false) => Analysis {
                    outcome: d.outcome,
                    opn: d.opn,
                    ask: d.ask,
                    dflt: ds,
                },
                None => mk(Outcome::Veto(Reason::Bug), Vec::new(), Vec::new(), ds),
            },
            Outcome::Veto(reason) => mk(Outcome::Veto(reason), Vec::new(), Vec::new(), ds),
        }
    } else {
        let b_yields = b.can_yield();
        let d_yields = d.can_yield();
        let opn = append(append(c.opn.clone(), &b.opn), &d.opn);
        let yields = b_yields || d_yields;
        let ask = if yields {
            let ask = c.opn;
            let ask = if b_yields { append(ask, &b.ask) } else { ask };
            if d_yields {
                append(ask, &d.ask)
            } else {
                ask
            }
        } else {
            Vec::new()
        };
        mk(
            choose_outcome(c.outcome, b.outcome, d.outcome),
            opn,
            ask,
            ds,
        )
    }
}

/// `LemmaCore.isVetoA`: whether the operand vetoes.
pub fn is_veto_a<V: Boolean, K>(a: Analysis<V, K>) -> Analysis<V, K> {
    let vetoes = !a.outcome.is_val();
    mk(
        Outcome::Val(V::from_bool(vetoes)),
        a.opn,
        Vec::new(),
        a.dflt,
    )
}

/// `LemmaCore.noMatch`: no element of a `find` matches.
pub fn no_match<V, K>() -> Analysis<V, K> {
    mk(
        Outcome::Veto(Reason::Computation),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    )
}

/// `LemmaCore.findA`: the first element whose condition is true, as `choose` from
/// the first pair of condition and element, with [`no_match`] below the last.
pub fn find_a<V: Boolean, K: Clone>(
    pairs: Vec<(Analysis<V, K>, Analysis<V, K>)>,
) -> Analysis<V, K> {
    let mut pairs = pairs;
    pairs.reverse();
    let mut acc = no_match();
    for (condition, element) in pairs {
        acc = choose_a(condition, element, acc);
    }
    acc
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Debug, PartialEq)]
    enum Val {
        Bool(bool),
        Num(i64),
    }

    impl Boolean for Val {
        fn as_bool(&self) -> Option<bool> {
            match self {
                Val::Bool(b) => Some(*b),
                Val::Num(_) => None,
            }
        }

        fn from_bool(b: bool) -> Self {
            Val::Bool(b)
        }
    }

    type A = Analysis<Val, &'static str>;

    fn keys(ks: &[&'static str]) -> Vec<&'static str> {
        ks.to_vec()
    }

    fn val(v: Val, opn: &[&'static str], dflt: &[&'static str]) -> A {
        mk(Outcome::Val(v), keys(opn), Vec::new(), keys(dflt))
    }

    fn missing(ks: &[&'static str], opn: &[&'static str], ask: &[&'static str]) -> A {
        mk(
            Outcome::Veto(Reason::Missing(keys(ks))),
            keys(opn),
            keys(ask),
            Vec::new(),
        )
    }

    fn vetoed(reason: Reason<&'static str>, opn: &[&'static str], ask: &[&'static str]) -> A {
        mk(Outcome::Veto(reason), keys(opn), keys(ask), Vec::new())
    }

    #[test]
    fn mk_drops_the_asked_keys_of_a_value() {
        let a: A = mk(
            Outcome::Val(Val::Num(1)),
            keys(&["o"]),
            keys(&["a"]),
            keys(&["d"]),
        );
        assert_eq!(a.ask, Vec::<&str>::new());
        let v: A = mk(
            Outcome::Veto(Reason::Computation),
            keys(&["o"]),
            keys(&["a"]),
            keys(&["d"]),
        );
        assert_eq!(v.ask, keys(&["a"]));
    }

    #[test]
    fn strict_of_values_returns_them_in_order() {
        let parts = strict(vec![
            val(Val::Num(1), &["x"], &["d1"]),
            val(Val::Num(2), &["y"], &["d2"]),
        ]);
        assert_eq!(parts.veto, None);
        assert_eq!(parts.vals, Some(vec![Val::Num(1), Val::Num(2)]));
        assert_eq!(parts.opn, keys(&["x", "y"]));
        assert_eq!(parts.ask, keys(&["x", "y"]));
        assert_eq!(parts.dflt, keys(&["d1", "d2"]));
    }

    #[test]
    fn strict_joins_missing_keys_in_order_without_deduplication() {
        let parts = strict(vec![
            missing(&["a", "b"], &["a", "b"], &["a"]),
            val(Val::Num(1), &[], &[]),
            missing(&["a"], &["a"], &["a"]),
        ]);
        assert_eq!(parts.veto, Some(Reason::Missing(keys(&["a", "b", "a"]))));
        assert_eq!(parts.vals, None);
        assert_eq!(parts.opn, keys(&["a", "b", "a"]));
        assert_eq!(parts.ask, keys(&["a", "a"]));
    }

    #[test]
    fn strict_takes_the_first_definitive_veto() {
        let parts = strict(vec![
            missing(&["a"], &["a"], &["a"]),
            vetoed(Reason::Computation, &[], &[]),
            vetoed(Reason::OutOfFuel, &["z"], &["z"]),
        ]);
        assert_eq!(parts.veto, Some(Reason::Computation));
        assert_eq!(parts.vals, None);
        // Open keys stop at the settled definitive operand; it settles the ask too.
        assert_eq!(parts.opn, keys(&["a"]));
        assert_eq!(parts.ask, Vec::<&str>::new());
    }

    #[test]
    fn strict_open_keeps_every_key_after_an_open_definitive_operand() {
        let parts = strict(vec![
            val(Val::Num(1), &["a"], &[]),
            vetoed(Reason::Bug, &["b"], &["b"]),
            val(Val::Num(2), &["c"], &[]),
        ]);
        assert_eq!(parts.veto, Some(Reason::Bug));
        assert_eq!(parts.opn, keys(&["a", "b", "c"]));
        assert_eq!(parts.ask, keys(&["a", "b", "c"]));
    }

    #[test]
    fn dependent_on_a_value_appends_the_rest() {
        let sel = val(Val::Num(0), &["s"], &["sd"]);
        let rest = vetoed(Reason::Missing(keys(&["r"])), &["r"], &["r"]);
        let a = dependent(sel, Rest::Computed(rest));
        assert_eq!(a.outcome, Outcome::Veto(Reason::Missing(keys(&["r"]))));
        assert_eq!(a.opn, keys(&["s", "r"]));
        assert_eq!(a.ask, keys(&["s", "r"]));
        assert_eq!(a.dflt, keys(&["sd"]));
    }

    #[test]
    fn dependent_on_a_veto_is_the_selector_twice() {
        let sel = missing(&["s"], &["s"], &["s"]);
        let a = dependent(sel, Rest::SelectorVeto);
        assert_eq!(a.outcome, Outcome::Veto(Reason::Missing(keys(&["s"]))));
        assert_eq!(a.opn, keys(&["s", "s"]));
        assert_eq!(a.ask, keys(&["s"]));
    }

    #[test]
    #[should_panic(expected = "BUG: a dependent term computed its rest from a vetoed selector")]
    fn dependent_rejects_a_rest_computed_from_a_veto() {
        let sel = vetoed(Reason::Computation, &[], &[]);
        dependent(sel, Rest::Computed(val(Val::Num(1), &[], &[])));
    }

    #[test]
    #[should_panic(expected = "BUG: a dependent term took the veto of a selector with a value")]
    fn dependent_rejects_the_selector_veto_of_a_value() {
        dependent(val(Val::Num(1), &[], &[]), Rest::SelectorVeto);
    }

    #[test]
    fn junction_absorbs_a_settled_operand() {
        let a = junction(
            false,
            vec![
                missing(&["a"], &["a"], &["a"]),
                val(Val::Bool(false), &[], &["d"]),
            ],
        );
        assert_eq!(a.outcome, Outcome::Val(Val::Bool(false)));
        assert_eq!(a.opn, Vec::<&str>::new());
        assert_eq!(a.dflt, keys(&["d"]));
    }

    #[test]
    fn junction_returns_the_first_operand_that_is_not_the_identity() {
        let a = junction(
            true,
            vec![
                val(Val::Bool(false), &["x"], &[]),
                missing(&["a"], &["a"], &["a"]),
                vetoed(Reason::Computation, &[], &[]),
            ],
        );
        assert_eq!(a.outcome, Outcome::Veto(Reason::Missing(keys(&["a"]))));
        assert_eq!(a.opn, keys(&["x", "a"]));
        assert_eq!(a.ask, keys(&["x", "a"]));
    }

    #[test]
    fn junction_of_identities_is_the_identity() {
        let a = junction(
            false,
            vec![
                val(Val::Bool(true), &[], &[]),
                val(Val::Bool(true), &[], &[]),
            ],
        );
        assert_eq!(a.outcome, Outcome::Val(Val::Bool(true)));
        let empty: A = junction(true, Vec::new());
        assert_eq!(empty.outcome, Outcome::Val(Val::Bool(false)));
    }

    #[test]
    fn choose_with_a_settled_condition_takes_a_branch() {
        let a = choose_a(
            val(Val::Bool(true), &[], &["c"]),
            val(Val::Num(1), &["b"], &["bd"]),
            val(Val::Num(2), &["d"], &["dd"]),
        );
        assert_eq!(a.outcome, Outcome::Val(Val::Num(1)));
        assert_eq!(a.opn, keys(&["b"]));
        assert_eq!(a.dflt, keys(&["c", "bd", "dd"]));
        let bug = choose_a(
            val(Val::Num(0), &[], &[]),
            val(Val::Num(1), &[], &[]),
            val(Val::Num(2), &[], &[]),
        );
        assert_eq!(bug.outcome, Outcome::Veto(Reason::Bug));
    }

    #[test]
    fn choose_with_an_open_condition_asks_the_branches_that_can_yield() {
        let a = choose_a(
            missing(&["c"], &["c"], &["c"]),
            val(Val::Num(1), &["b"], &[]),
            vetoed(Reason::Computation, &["d"], &[]),
        );
        assert_eq!(a.outcome, Outcome::Veto(Reason::Missing(keys(&["c"]))));
        assert_eq!(a.opn, keys(&["c", "b", "d"]));
        assert_eq!(a.ask, keys(&["c"]));
    }

    #[test]
    fn is_veto_reports_whether_the_operand_vetoes() {
        let a = is_veto_a(missing(&["k"], &["k"], &["k"]));
        assert_eq!(a.outcome, Outcome::Val(Val::Bool(true)));
        assert_eq!(a.opn, keys(&["k"]));
        assert_eq!(a.ask, Vec::<&str>::new());
        let b = is_veto_a(val(Val::Num(1), &[], &[]));
        assert_eq!(b.outcome, Outcome::Val(Val::Bool(false)));
    }

    #[test]
    fn find_takes_the_first_matching_element() {
        let a = find_a(vec![
            (val(Val::Bool(false), &[], &[]), val(Val::Num(1), &[], &[])),
            (val(Val::Bool(true), &[], &[]), val(Val::Num(2), &[], &[])),
            (val(Val::Bool(true), &[], &[]), val(Val::Num(3), &[], &[])),
        ]);
        assert_eq!(a.outcome, Outcome::Val(Val::Num(2)));
    }

    #[test]
    fn find_without_a_match_vetoes() {
        let a = find_a(vec![(
            val(Val::Bool(false), &[], &[]),
            val(Val::Num(1), &[], &[]),
        )]);
        assert_eq!(a.outcome, Outcome::Veto(Reason::Computation));
        let empty: A = find_a(Vec::new());
        assert_eq!(empty, no_match());
    }

    #[test]
    fn find_vetoes_on_an_unknown_condition_before_a_match() {
        let a = find_a(vec![
            (missing(&["c"], &["c"], &["c"]), val(Val::Num(1), &[], &[])),
            (val(Val::Bool(true), &[], &[]), val(Val::Num(2), &[], &[])),
        ]);
        assert_eq!(a.outcome, Outcome::Veto(Reason::Missing(keys(&["c"]))));
        assert_eq!(a.opn, keys(&["c"]));
        assert_eq!(a.ask, keys(&["c"]));
    }
}
