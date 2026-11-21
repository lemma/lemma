import LemmaCore.Basic

/-!
# Combinators of analyses (`CORE.md` 7 and 10)

Each combinator mirrors a function of `core/src/eval.rs`: `strict`, `dependent`,
`junction` and `scan` (as `chooseA`, one branch at a time from the last). Each comes
with its part of theorem 7: if every input is stable between a request and an
extension, so is the combination.
-/

namespace LemmaCore

variable {S : Type}

/-- What theorem 7 says about one analysis under a request (`a`) and an extension (`a'`). -/
structure Stable (a a' : Analysis S) : Prop where
  /-- No open keys: the outcome does not change. -/
  stable : a.opn = [] → a'.outcome = a.outcome
  /-- A veto that asks for nothing stays a veto. -/
  intake : a.outcome.isVal = false → a.ask = [] → a'.outcome.isVal = false

theorem Stable.of_eq {a a' : Analysis S} (h : a'.outcome = a.outcome) : Stable a a' :=
  ⟨fun _ => h, fun hv _ => by rw [h]; exact hv⟩

theorem Stable.missing {a a' : Analysis S} (ho : a.opn ≠ []) (hk : a.ask ≠ []) : Stable a a' :=
  ⟨fun h => absurd h ho, fun _ h => absurd h hk⟩

def allOpn (as : List (Analysis S)) : List Key := (as.map Analysis.opn).flatten
def allDflt (as : List (Analysis S)) : List Key := (as.map Analysis.dflt).flatten

/-! ## Strict operators (`strict`, `CORE.md` 7.4) -/

/-- The veto of a strict combination: the first veto that is not missing data, else
the union of the missing keys. -/
def vetoOf : List (Outcome S) → Option Reason
  | [] => none
  | .val _ :: os => vetoOf os
  | .veto r :: os =>
    if r.isMissing then
      match vetoOf os with
      | some r' => if r'.isMissing then some (.missing (r.keys ++ r'.keys)) else some r'
      | none => some r
    else some r

def allVals : List (Outcome S) → Option (List (Value S))
  | [] => some []
  | .val v :: os => (allVals os).map (v :: ·)
  | .veto _ :: _ => none

def combine (os : List (Outcome S)) (f : List (Value S) → Outcome S) : Outcome S :=
  match vetoOf os with
  | some r => .veto r
  | none =>
    match allVals os with
    | some vs => f vs
    | none => .veto .bug

/-- Open keys of a strict operator (`CORE.md` 10.2): those before a settled stopping
operand, else all. -/
def strictOpen : List (Analysis S) → List Key
  | [] => []
  | a :: as =>
    if a.outcome.definitive then (if a.opn = [] then [] else a.opn ++ allOpn as)
    else a.opn ++ strictOpen as

/-- Asked keys of a strict operator (`CORE.md` 10.3). -/
def strictAsk (as : List (Analysis S)) : List Key :=
  if as.any Analysis.settledDefinitive then [] else (as.map Analysis.askOrOpen).flatten

def strict (as : List (Analysis S)) (f : List (Value S) → Outcome S) : Analysis S :=
  mk (combine (as.map Analysis.outcome) f) (strictOpen as) (strictAsk as) (allDflt as)

theorem vetoOf_none_iff (os : List (Outcome S)) :
    vetoOf os = none ↔ ∀ o ∈ os, o.isVal = true := by
  induction os with
  | nil => simp [vetoOf]
  | cons o os ih =>
    cases o with
    | val v => simp [vetoOf, ih, Outcome.isVal]
    | veto r =>
      simp only [vetoOf, List.mem_cons, forall_eq_or_imp, Outcome.isVal, Bool.false_eq_true,
        false_and, iff_false]
      split
      · split <;> (try split) <;> simp
      · simp

theorem allVals_of_vetoOf_none {os : List (Outcome S)} (h : vetoOf os = none) :
    ∃ vs, allVals os = some vs := by
  induction os with
  | nil => exact ⟨[], rfl⟩
  | cons o os ih =>
    cases o with
    | val v =>
      obtain ⟨vs, hvs⟩ := ih (by simpa [vetoOf] using h)
      exact ⟨v :: vs, by simp [allVals, hvs]⟩
    | veto r => exact absurd h (by rw [vetoOf_none_iff]; simp [Outcome.isVal])

theorem combine_not_val {os : List (Outcome S)} {f : List (Value S) → Outcome S}
    (h : vetoOf os ≠ none) : (combine os f).isVal = false := by
  unfold combine
  split
  · rfl
  · contradiction

theorem vetoOf_ne_none {os : List (Outcome S)} {o : Outcome S} (hm : o ∈ os)
    (hv : o.isVal = false) : vetoOf os ≠ none := by
  intro h
  have := (vetoOf_none_iff os).1 h o hm
  simp_all

/-- Strict combination over pairs of analyses: under the request (`.1`) and the extension (`.2`). -/
theorem strict_vetoOf_eq (ps : List (Analysis S × Analysis S)) (h : ∀ p ∈ ps, Stable p.1 p.2)
    (ho : strictOpen (ps.map (·.1)) = []) :
    vetoOf (ps.map (·.2.outcome)) = vetoOf (ps.map (·.1.outcome)) ∧
      (vetoOf (ps.map (·.1.outcome)) = none →
        allVals (ps.map (·.2.outcome)) = allVals (ps.map (·.1.outcome))) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := h p (by simp)
    have hrest : ∀ q ∈ ps, Stable q.1 q.2 := fun q hq => h q (by simp [hq])
    simp only [List.map_cons, strictOpen] at ho ⊢
    by_cases hd : p.1.outcome.definitive = true
    · simp only [hd, ite_true] at ho
      by_cases hz : p.1.opn = []
      · have he := hp.stable hz
        rw [he]
        cases hc : p.1.outcome with
        | val v => simp [hc, Outcome.definitive] at hd
        | veto r =>
          simp only [hc, Outcome.definitive, Bool.not_eq_true'] at hd
          simp [vetoOf, hd]
      · simp [hz] at ho
    · simp only [hd, Bool.false_eq_true, ite_false, List.append_eq_nil_iff] at ho
      have he := hp.stable ho.1
      obtain ⟨ih1, ih2⟩ := ih hrest ho.2
      rw [he]
      cases hc : p.1.outcome with
      | val v =>
        refine ⟨by simp [vetoOf, ih1], fun hn => ?_⟩
        simp only [vetoOf] at hn
        simp [allVals, ih2 hn]
      | veto r =>
        refine ⟨by simp [vetoOf, ih1], fun hn => ?_⟩
        exact absurd hn (vetoOf_ne_none (List.mem_cons_self) (by simp [Outcome.isVal]))

theorem strict_stable (ps : List (Analysis S × Analysis S)) (h : ∀ p ∈ ps, Stable p.1 p.2)
    (f : List (Value S) → Outcome S) :
    Stable (strict (ps.map (·.1)) f) (strict (ps.map (·.2)) f) where
  stable ho := by
    simp only [strict, mk] at ho ⊢
    obtain ⟨h1, h2⟩ := strict_vetoOf_eq ps h ho
    simp only [List.map_map] at h1 h2 ⊢
    unfold combine
    rw [show (Analysis.outcome ∘ fun x : Analysis S × Analysis S => x.2) = (·.2.outcome) from rfl,
      show (Analysis.outcome ∘ fun x : Analysis S × Analysis S => x.1) = (·.1.outcome) from rfl,
      h1]
    split
    · rfl
    · rename_i hn
      rw [h2 hn]
  intake hv hask := by
    simp only [strict, mk] at hv hask ⊢
    simp only [hv, Bool.false_eq_true, ite_false] at hask
    simp only [List.map_map] at hv ⊢
    unfold strictAsk at hask
    split at hask
    · rename_i hany
      obtain ⟨a, ha, hsd⟩ := List.any_eq_true.1 hany
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      simp only [Analysis.settledDefinitive, Bool.and_eq_true, List.isEmpty_iff] at hsd
      have he := (h p hp).stable hsd.2
      apply combine_not_val
      apply vetoOf_ne_none (o := p.2.outcome) (List.mem_map.2 ⟨p, hp, rfl⟩)
      rw [he]
      exact Outcome.not_isVal_of_definitive hsd.1
    · have hall : ∀ p ∈ ps, p.1.askOrOpen = [] := by
        intro p hp
        exact (List.flatten_eq_nil_iff.1 hask) _ (List.mem_map.2 ⟨p.1, List.mem_map.2 ⟨p, hp, rfl⟩, rfl⟩)
      by_cases hn : vetoOf (ps.map (·.1.outcome)) = none
      · have hval := (vetoOf_none_iff _).1 hn
        have heq : ps.map (·.2.outcome) = ps.map (·.1.outcome) := by
          apply List.map_congr_left
          intro p hp
          have hpv := hval _ (List.mem_map.2 ⟨p, hp, rfl⟩)
          have := hall p hp
          simp only [Analysis.askOrOpen, hpv, ite_true] at this
          exact (h p hp).stable this
        have e2 : (Analysis.outcome ∘ fun x : Analysis S × Analysis S => x.2) = (·.2.outcome) := rfl
        have e1 : (Analysis.outcome ∘ fun x : Analysis S × Analysis S => x.1) = (·.1.outcome) := rfl
        rw [e2, heq, ← e1]
        exact hv
      · obtain ⟨o, hom, hov⟩ : ∃ o ∈ ps.map (·.1.outcome), o.isVal = false := by
          rw [vetoOf_none_iff] at hn
          apply Classical.byContradiction
          intro hc
          apply hn
          intro o ho
          cases hf : o.isVal
          · exact absurd ⟨o, ho, hf⟩ hc
          · rfl
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hom
        have := hall p hp
        simp only [Analysis.askOrOpen, hov, Bool.false_eq_true, ite_false] at this
        apply combine_not_val
        exact vetoOf_ne_none (List.mem_map.2 ⟨p, hp, rfl⟩) ((h p hp).intake hov this)

/-! ## Dependent terms (`dependent`, `CORE.md` 10.2) -/

/-- A term whose second part depends on the value of the first: a projection, a
selection, the elements of a list. -/
def dependent (sel rest : Analysis S) : Analysis S :=
  mk rest.outcome (sel.opn ++ rest.opn)
    (if sel.outcome.isVal then sel.opn ++ rest.ask else sel.ask) (sel.dflt ++ rest.dflt)

/-- The second part: computed from the selector's value, or the selector's veto. -/
def restOf (sel : Analysis S) (g : Value S → Analysis S) : Analysis S :=
  match sel.outcome with
  | .val v => g v
  | .veto _ => sel

theorem dependent_stable {sel sel' : Analysis S} {g g' : Value S → Analysis S}
    (hs : Stable sel sel') (hg : ∀ v, sel.outcome = .val v → Stable (g v) (g' v)) :
    Stable (dependent sel (restOf sel g)) (dependent sel' (restOf sel' g')) where
  stable ho := by
    simp only [dependent, mk, List.append_eq_nil_iff] at ho ⊢
    have he := hs.stable ho.1
    cases hc : sel.outcome with
    | val v =>
      have hr : restOf sel g = g v := by simp [restOf, hc]
      have hr' : restOf sel' g' = g' v := by simp [restOf, he, hc]
      rw [hr] at ho
      rw [hr, hr']
      exact (hg v hc).stable ho.2
    | veto r =>
      have hr : restOf sel g = sel := by simp [restOf, hc]
      have hr' : restOf sel' g' = sel' := by simp [restOf, he, hc]
      rw [hr, hr', he]
  intake hv hask := by
    simp only [dependent, mk] at hv hask ⊢
    simp only [hv, Bool.false_eq_true, ite_false] at hask
    cases hc : sel.outcome with
    | val v =>
      simp only [hc, Outcome.isVal, ite_true, List.append_eq_nil_iff] at hask
      have he := hs.stable hask.1
      have hr : restOf sel g = g v := by simp [restOf, hc]
      have hr' : restOf sel' g' = g' v := by simp [restOf, he, hc]
      rw [hr] at hv hask
      rw [hr']
      exact (hg v hc).intake hv hask.2
    | veto r =>
      simp only [hc, Outcome.isVal, Bool.false_eq_true, ite_false] at hask
      have hi := hs.intake (by simp [hc, Outcome.isVal]) hask
      cases hc' : sel'.outcome with
      | val v => simp [hc', Outcome.isVal] at hi
      | veto r' =>
        have hr' : restOf sel' g' = sel' := by simp [restOf, hc']
        rw [hr', hc']
        rfl

/-! ## `and` and `or` (`junction`, `CORE.md` 7.5) -/

def junctionOutcome (absorbing : Bool) (os : List (Outcome S)) : Outcome S :=
  if os.any (·.isBool absorbing) then .val (.bool absorbing)
  else
    match os.find? (fun o => !o.isBool (!absorbing)) with
    | some o => o
    | none => .val (.bool (!absorbing))

def junction (absorbing : Bool) (as : List (Analysis S)) : Analysis S :=
  let keys := if as.any (fun a => a.opn.isEmpty && a.outcome.isBool absorbing) then [] else allOpn as
  mk (junctionOutcome absorbing (as.map Analysis.outcome)) keys keys (allDflt as)

theorem junction_stable (absorbing : Bool) (ps : List (Analysis S × Analysis S))
    (h : ∀ p ∈ ps, Stable p.1 p.2) :
    Stable (junction absorbing (ps.map (·.1))) (junction absorbing (ps.map (·.2))) := by
  have key : ∀ (hk : (if (ps.map (·.1)).any (fun a => a.opn.isEmpty && a.outcome.isBool absorbing)
      then [] else allOpn (ps.map (·.1))) = []),
      junctionOutcome absorbing ((ps.map (·.2)).map Analysis.outcome) =
        junctionOutcome absorbing ((ps.map (·.1)).map Analysis.outcome) := by
    intro hk
    split at hk
    · rename_i hany
      obtain ⟨a, ha, hab⟩ := List.any_eq_true.1 hany
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hab
      have he := (h p hp).stable hab.1
      have h1 : ((ps.map (·.1)).map Analysis.outcome).any (·.isBool absorbing) = true :=
        List.any_eq_true.2 ⟨p.1.outcome, List.mem_map.2 ⟨p.1, List.mem_map.2 ⟨p, hp, rfl⟩, rfl⟩, hab.2⟩
      have h2 : ((ps.map (·.2)).map Analysis.outcome).any (·.isBool absorbing) = true :=
        List.any_eq_true.2 ⟨p.2.outcome, List.mem_map.2 ⟨p.2, List.mem_map.2 ⟨p, hp, rfl⟩, rfl⟩,
          by rw [he]; exact hab.2⟩
      unfold junctionOutcome
      simp only [h1, h2, ite_true]
    · have hall : ∀ p ∈ ps, p.1.opn = [] := by
        intro p hp
        exact (List.flatten_eq_nil_iff.1 hk) _ (List.mem_map.2 ⟨p.1, List.mem_map.2 ⟨p, hp, rfl⟩, rfl⟩)
      have heq : (ps.map (·.2)).map Analysis.outcome = (ps.map (·.1)).map Analysis.outcome := by
        simp only [List.map_map]
        apply List.map_congr_left
        intro p hp
        exact (h p hp).stable (hall p hp)
      rw [heq]
  exact {
    stable := fun ho => by
      simp only [junction, mk] at ho ⊢
      exact key ho
    intake := fun hv hask => by
      simp only [junction, mk] at hv hask ⊢
      simp only [hv, Bool.false_eq_true, ite_false] at hask
      rw [key hask]
      exact hv }

/-! ## `choose` (`scan`, `CORE.md` 7.6) -/

/-- `d unless c then b`. -/
def chooseOutcome (c b d : Outcome S) : Outcome S :=
  match c with
  | .val (.bool true) => b
  | .val (.bool false) => d
  | .val _ => .veto .bug
  | .veto r => .veto r

def chooseA (c b d : Analysis S) : Analysis S :=
  let ds := c.dflt ++ b.dflt ++ d.dflt
  if c.opn = [] then
    match c.outcome with
    | .val (.bool true) => { b with dflt := ds }
    | .val (.bool false) => { d with dflt := ds }
    | .val _ => mk (.veto .bug) [] [] ds
    | .veto r => mk (.veto r) [] [] ds
  else
    mk (chooseOutcome c.outcome b.outcome d.outcome) (c.opn ++ b.opn ++ d.opn)
      (if b.canYield || d.canYield then
        c.opn ++ (if b.canYield then b.ask else []) ++ (if d.canYield then d.ask else [])
      else []) ds

theorem chooseA_outcome (c b d : Analysis S) :
    (chooseA c b d).outcome = chooseOutcome c.outcome b.outcome d.outcome := by
  unfold chooseA
  split
  · cases hc : c.outcome with
    | val v =>
      cases v with
      | bool x => cases x <;> simp [chooseOutcome]
      | _ => simp [chooseOutcome, mk]
    | veto r => simp [chooseOutcome, mk]
  · simp [mk]

theorem chooseOutcome_not_val {c b d : Outcome S} (hb : b.isVal = false) (hd : d.isVal = false) :
    (chooseOutcome c b d).isVal = false := by
  unfold chooseOutcome
  split <;> simp_all [Outcome.isVal]

theorem chooseA_stable {c c' b b' d d' : Analysis S}
    (hc : Stable c c') (hb : Stable b b') (hd : Stable d d') :
    Stable (chooseA c b d) (chooseA c' b' d') where
  stable h := by
    rw [chooseA_outcome, chooseA_outcome]
    unfold chooseA at h
    by_cases ho : c.opn = []
    · rw [hc.stable ho]
      simp only [ho, ite_true] at h
      cases hco : c.outcome with
      | val v =>
        cases v with
        | bool x =>
          cases x
          · simp only [hco] at h
            simp [chooseOutcome, hd.stable h]
          · simp only [hco] at h
            simp [chooseOutcome, hb.stable h]
        | _ => simp [chooseOutcome]
      | veto r => simp [chooseOutcome]
    · simp_all [mk]
  intake hv hask := by
    rw [chooseA_outcome] at hv ⊢
    unfold chooseA at hask
    by_cases ho : c.opn = []
    · rw [hc.stable ho]
      simp only [ho, ite_true] at hask
      cases hco : c.outcome with
      | val v =>
        cases v with
        | bool x =>
          cases x
          · simp only [hco] at hask
            rw [hco] at hv
            simp only [chooseOutcome] at hv ⊢
            exact hd.intake hv hask
          · simp only [hco] at hask
            rw [hco] at hv
            simp only [chooseOutcome] at hv ⊢
            exact hb.intake hv hask
        | _ => simp [chooseOutcome, Outcome.isVal]
      | veto r => simp [chooseOutcome, Outcome.isVal]
    · simp only [ho, ite_false, mk] at hask
      simp only [hv, Bool.false_eq_true, ite_false] at hask
      by_cases hy : (b.canYield || d.canYield) = true
      · simp_all
      · simp only [Bool.or_eq_true, not_or, Analysis.canYield, Bool.not_eq_true,
          Bool.not_eq_false', List.isEmpty_iff] at hy
        exact chooseOutcome_not_val (hb.intake hy.1.1 hy.1.2) (hd.intake hy.2.1 hy.2.2)

/-! ## The veto probe (`CORE.md` 7.7) -/

def isVetoA (a : Analysis S) : Analysis S := mk (.val (.bool !a.outcome.isVal)) a.opn [] a.dflt

theorem isVetoA_stable {a a' : Analysis S} (h : Stable a a') : Stable (isVetoA a) (isVetoA a') where
  stable ho := by
    simp only [isVetoA, mk] at ho ⊢
    rw [h.stable ho]
  intake hv _ := by simp [isVetoA, mk, Outcome.isVal] at hv

/-! ## `find` (`CORE.md` 7.10)

The first element whose condition is true. A condition that vetoes, missing data
included, vetoes the result: an element further on cannot be the first match while
an earlier condition is unknown. This is `choose` from the first element, with "no
element matches" below the last. -/

def noMatch : Analysis S := mk (.veto .computation) [] [] []

def findA : List (Analysis S × Analysis S) → Analysis S
  | [] => noMatch
  | (c, e) :: rest => chooseA c e (findA rest)

/-- `find` over quadruples: the condition and the element, under the request and the extension. -/
theorem findA_stable (qs : List ((Analysis S × Analysis S) × (Analysis S × Analysis S)))
    (h : ∀ q ∈ qs, Stable q.1.1 q.2.1 ∧ Stable q.1.2 q.2.2) :
    Stable (findA (qs.map (·.1))) (findA (qs.map (·.2))) := by
  induction qs with
  | nil => exact Stable.of_eq rfl
  | cons q qs ih =>
    have hq := h q (by simp)
    have hr := ih (fun q' hq' => h q' (by simp [hq']))
    simp only [List.map_cons, findA]
    exact chooseA_stable hq.1 hq.2 hr

end LemmaCore
