module

public import Proofs.Query.RustLists2LookRows

/-! `lookup` of `astep/lists.rs` with a key place that
may have a `present` source and a table that may not (the branch `any_top`).

Every place read has an outcome there (else `any_empty`). Then a run passes on the `present`
source of the key, so the outcomes spread and their closure is every violation and rigid value,
and the values are instances (`lookup_val_table`): the rep `topR` joined with the instances of the
rows that `lookup_row` keeps (`LTabs`) is exact for the closure of the outcomes of the abstract
step (`lookup_keyTop_exact`). The instances are those of `lookup_rows` over the one table of a
pinned table place (`lookup_tabs_one`), and none when the table place has no table
(`lookup_tabs_none`). -/

@[expose] public section

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Decide
open Classical

variable {w : Late.World} {Φ : Frame} {tb : Expr} {ks : List Expr}

/-- A value of `lookup` is the instance of a row of a table that the table place may be. -/
theorem lookup_val_row {u : Value} (h : StepOut w ⟨Φ, .lookup tb ks⟩ (.val u)) :
    ∃ rows i, Late.MayOut w ⟨Φ, tb⟩ (.val (.keyed rows)) ∧ u = .inst i ∧
      Thunk.ready (.inst i) ∈ rows.map fun r => Thunk.ready (.inst r.1) := by
  obtain ⟨M, rs, hA, hV⟩ := h
  obtain ⟨rfl, ⟨os, hg, ho⟩, -⟩ := (lookup_astep_iff M rs _).mp hA
  obtain ⟨vs, hvs, hf⟩ := strict_val_of ho
  cases hg with
  | cons hM hr =>
    rename_i o0 os0
    cases o0 with
    | violation s hs => simp [List.mapM_cons, Outcome.value?] at hvs
    | val v0 =>
      obtain ⟨vs', rfl⟩ : ∃ vs', vs = v0 :: vs' := by
        cases h : os0.mapM Outcome.value? with
        | none => simp [List.mapM_cons, Outcome.value?, h] at hvs
        | some vs' =>
          simp only [List.mapM_cons, Outcome.value?, h] at hvs
          exact ⟨vs', by simpa using hvs.symm⟩
      obtain ⟨rows, rfl⟩ : ∃ rows, v0 = .keyed rows := by
        cases v0 <;> first | exact ⟨_, rfl⟩ | simp [lookupOut] at hf
      have hm := hV _ List.mem_cons_self _ hM
      simp only [lookupOut, Option.map_eq_some_iff] at hf
      obtain ⟨ks', -, hf⟩ := hf
      split at hf
      · rename_i hx
        cases hf
        obtain ⟨key, hk, -⟩ := hx.choose_spec
        exact ⟨rows, _, hm, rfl, List.mem_map.mpr ⟨_, hk, rfl⟩⟩
      · cases hf

/-- The step of `lookup` gives no value over a table place whose rows are read late. -/
theorem lookup_val_cut (hc : w.CutAt Φ tb) {u : Value} (h : StepOut w ⟨Φ, .lookup tb ks⟩ (.val u)) :
    False := by
  obtain ⟨_, i, -, rfl, -⟩ := lookup_val_row h
  obtain ⟨M, rs, hA, -⟩ := h
  exact Lemma.Ir.Decide.inst_not_rigid i (((lookup_astep_iff M rs _).mp hA).2.2 hc _ rfl)

/-- A value of `lookup` is an instance, and the table place may be a table. -/
theorem lookup_val_table {u : Value} (h : StepOut w ⟨Φ, .lookup tb ks⟩ (.val u)) :
    ∃ rows i, Late.MayOut w ⟨Φ, tb⟩ (.val (.keyed rows)) ∧ u = .inst i :=
  let ⟨rows, i, h1, h2, _⟩ := lookup_val_row h
  ⟨rows, i, h1, h2⟩

/-- **The branch `any_top`**: with every place read with an outcome and one that may have a
`present` source, a rep exact for every violation and rigid value and for the instances `L` of the
step is exact for the closure of the outcomes of the step. -/
theorem lookup_keyTop_exact (hall : ∀ ρ ∈ lookupPs Φ tb ks, ∃ x, Late.MayOut w ρ x)
    (hm : ∃ ρ ∈ lookupPs Φ tb ks, Late.MayBePresent w ρ) {L : Outcome → Prop}
    (hL : ∀ o, L o → ∃ i, o = .val (.inst i))
    (hinst : ∀ i, StepOut w ⟨Φ, .lookup tb ks⟩ (.val (.inst i)) ↔ L (.val (.inst i)))
    {C : ARep} (hC : Exact (Clo (Union RV L)) C) :
    Exact (Clo (StepOut w ⟨Φ, .lookup tb ks⟩)) C := by
  obtain ⟨M, o0, h0, hV0, hp0⟩ := lookup_present_run hall hm
  have hs1 : Spread (StepOut w ⟨Φ, .lookup tb ks⟩) := Or.inl ⟨o0, ⟨M, _, h0, hV0⟩, hp0⟩
  have hs2 : Spread (Union RV L) := Or.inl ⟨presentOut, Or.inl presentOut_rv, presentOut_has⟩
  refine exact_congr (fun o => ?_) hC
  simp only [Clo, hs1, hs2, true_and, RecordJoin.Union]
  cases o with
  | val u =>
    by_cases hu : ∃ i, u = .inst i
    · obtain ⟨i, rfl⟩ := hu
      have hnr : ¬ RV (.val (.inst i)) := fun h => Lemma.Ir.Decide.inst_not_rigid i (val_rv h)
      simp only [hnr, false_or, or_false]
      exact (hinst i).symm
    · have h1 : ¬ StepOut w ⟨Φ, .lookup tb ks⟩ (.val u) := fun h => by
        obtain ⟨-, i, -, rfl⟩ := lookup_val_table h
        exact hu ⟨i, rfl⟩
      have h2 : ¬ L (.val u) := fun h => by
        obtain ⟨i, hi⟩ := hL _ h
        cases hi
        exact hu ⟨i, rfl⟩
      simp only [h1, h2, false_or, or_false, or_self]
  | violation s h =>
    have hr : RV (.violation s h) := fun v hv => by cases hv
    simp only [hr, true_or, or_true]

/-- The instances of `LTabs`. -/
theorem lTabs_inst {aps : List ARep} {K : List Nat} {tabs : List (List (Instance × List Value))}
    (o : Outcome) (h : LTabs aps K tabs o) : ∃ i, o = .val (.inst i) := by
  obtain ⟨-, -, i, -, -, -, rfl⟩ := h
  exact ⟨i, rfl⟩

/-- **A pinned table place**: the instances of the step are those that `LTabs` keeps from its one
table. -/
theorem lookup_tabs_one (hcut : ¬ w.CutAt Φ tb) {rows : List (Instance × List Value)}
    (hpin : ∀ o, Late.MayOut w ⟨Φ, tb⟩ o ↔ o = .val (.keyed rows)) (hD : Distinct rows)
    {A : Place → ARec} (hA : ∀ e ∈ (lookupKeys ks).1, Late.ARec.Rep w ⟨Φ, e⟩ (A ⟨Φ, e⟩)) (i : Instance) :
    StepOut w ⟨Φ, .lookup tb ks⟩ (.val (.inst i)) ↔
      LTabs ((lookupKeys ks).1.map fun e => (A ⟨Φ, e⟩).rep) (lookupKeys ks).2 [rows]
        (.val (.inst i)) := by
  refine (lookup_rows hpin hcut hD hA i).trans ?_
  simp only [LTabs, LRows, List.mem_singleton, exists_eq_left, Outcome.val.injEq,
    Value.inst.injEq]
  constructor
  · rintro ⟨key, hk, hr⟩
    exact ⟨i, key, hk, hr, rfl⟩
  · rintro ⟨i', key, hk, hr, rfl⟩
    exact ⟨key, hk, hr⟩

/-- **A table place with no table**: the step has no instance. -/
theorem lookup_tabs_none (hnt : ∀ rows, ¬ Late.MayOut w ⟨Φ, tb⟩ (.val (.keyed rows))) (i : Instance) :
    ¬ StepOut w ⟨Φ, .lookup tb ks⟩ (.val (.inst i)) := by
  intro h
  obtain ⟨rows, -, hm, -⟩ := lookup_val_table h
  exact hnt rows hm

end Lemma.Link.QueryLists
