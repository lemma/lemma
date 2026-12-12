module
public import Specification.Link.Plan
public import Proofs.Reasons.AssembleTable

/-! `plan::holds_size`: the premises of one kind at the size of a unit of a definition. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

theorem holds_size_eq (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (rl : plan.reports.Limits) (sh : plan.Shared) (d m u : Usize) (k : plan.reports.Rejection) :
    plan.holds_size rp ra rl sh (d, m, u) k =
      plan.holds_size_loop rp ra sh.facts.sealed sh.frames k d m u rp ra
        (alloc.vec.Vec.deref sh.facts.applications) rl.rows 0#usize := rfl

theorem holds_size_loop_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} {L : Limits} {rl : plan.reports.Limits} {sh : plan.Shared}
    (E : Env rp ra P A L rl sh) (d m u : Usize) (dl ml ul : Nat) (D : Definition) (rd : ir.program.Definition)
    (hd : NatRep d dl) (hm : NatRep m ml) (hu : NatRep u ul) (hD : P.definitions[dl]? = some D)
    (hrd : rp.definitions.val[d.val]? = some rd) (hdr : DefRep rp.exprs.nodes.val rd D)
    (k : plan.reports.Rejection)
    (hprev : ∀ k', KindBefore k' (rejectionIr k) → ∀ T ∈ D.tables,
      TableHolds P A L dl ml ul T k') :
    plan.holds_size_loop rp ra sh.facts.sealed sh.frames k d m u rp ra
      (alloc.vec.Vec.deref sh.facts.applications) rl.rows 0#usize ⦃ b =>
      b = true ↔ ∀ T ∈ D.tables, TableHolds P A L dl ml ul T (rejectionIr k) ⦄ := by
  unfold plan.holds_size_loop plan.holds_size_loop.body
  have htlen : rd.tables.val.length = D.tables.length := hdr.2.2.length_eq
  have hlens : LengthsRep ⟨rp, ra, alloc.vec.Vec.deref sh.facts.applications, rl.rows⟩
      rp ra P A L.rows := ⟨rfl, rfl, by simpa using E.hsh.apps, E.hL.2⟩
  have hdlt : dl < P.definitions.length := (List.getElem?_eq_some_iff.mp hD).1
  obtain ⟨Fv, hFv, hFvv⟩ := forall₂_getElem?' E.hsh.frames (i := dl) (b := dl) (by simp [hdlt])
  apply loop.spec_decr_nat
    (measure := fun (t : Usize) => D.tables.length - t.val)
    (inv := fun t => t.val ≤ D.tables.length ∧ ∀ j, j < t.val → ∀ T, D.tables[j]? = some T →
      TableHolds P A L dl ml ul T (rejectionIr k))
  · intro t ⟨ht, hinv⟩
    simp only at ht hinv ⊢
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    by_cases hlt : t < alloc.vec.Vec.len rd.tables
    · simp only [hlt, ↓reduceIte]
      have ht' : t.val < D.tables.length := by
        have := (vec_len_lt rd.tables t).mp hlt; omega
      obtain ⟨T, hT⟩ : ∃ T, D.tables[t.val]? = some T := ⟨D.tables[t.val], by simp [ht']⟩
      have hTmem : T ∈ D.tables := List.mem_of_getElem? hT
      rw [vec_idx d (by rw [hd.1]; exact hFv)]
      simp only [bind_ok]
      obtain ⟨b, hb, hbi⟩ := holds_table_spec E (alloc.vec.Vec.deref sh.facts.sealed)
        (by simpa using E.hsh.sealed) ⟨rp, ra, alloc.vec.Vec.deref sh.facts.applications,
        rl.rows⟩ hlens Fv d m u t dl ml ul D T hd hm hu hD hT hFvv k
        (fun k' hk' => hprev k' hk' T hTmem)
      rw [hb]
      simp only [bind_ok]
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        step as ⟨t1, ht1⟩
        refine ⟨by omega, ?_, by omega⟩
        intro j hj T' hT'
        rcases Nat.lt_succ_iff_lt_or_eq.mp (ht1 ▸ hj) with h | h
        · exact hinv j h T' hT'
        · subst h; rw [hT] at hT'; cases hT'; exact hbi.mp hbt
      · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok]
        constructor
        · intro h; exact absurd h (by simp)
        · intro h; exact absurd (hbi.mpr (h T hTmem)) hbt
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : t.val = D.tables.length := by
        have : ¬ t.val < rd.tables.val.length := fun h => hlt ((vec_len_lt rd.tables t).mpr h)
        omega
      constructor
      · intro _ T hT
        obtain ⟨j, hjl, hj⟩ := List.getElem_of_mem hT
        exact hinv j (by omega) T (by rw [List.getElem?_eq_getElem hjl, hj])
      · intro _; trivial
  · exact ⟨by simp, fun j hj => by simp at hj⟩

/-- `holds_size`: the premises of a kind at the size of a unit, as `Spot.Holds`. -/
theorem holds_size_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} {L : Limits} {rl : plan.reports.Limits} {sh : plan.Shared}
    (E : Env rp ra P A L rl sh) (d m u : Usize) (dl ml ul : Nat) (D : Definition)
    (hd : NatRep d dl) (hm : NatRep m ml) (hu : NatRep u ul) (hD : P.definitions[dl]? = some D)
    (k : plan.reports.Rejection)
    (hprev : ∀ k', KindBefore k' (rejectionIr k) → Spot.Holds P A L k' (Spot.size dl ml ul)) :
    ∃ b, plan.holds_size rp ra rl sh (d, m, u) k = ok b ∧
      (b = true ↔ Spot.Holds P A L (rejectionIr k) (Spot.size dl ml ul)) := by
  obtain ⟨hprog, -⟩ := E.hin
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hprog hd hD
  have key : ∀ k', Spot.Holds P A L k' (Spot.size dl ml ul) ↔
      ∀ T ∈ D.tables, TableHolds P A L dl ml ul T k' := by
    intro k'
    rw [holds_size_iff]
    constructor
    · intro h T hT hTm R hR hRn
      exact h D T R hD hT hTm hR hRn
    · intro h D' T R hD' hT hTm hR hRn
      rw [hD] at hD'; cases hD'
      exact h T hT hTm R hR hRn
  rw [holds_size_eq, key]
  obtain ⟨b, hb, hbi⟩ := Lemma.Proofs.spec_imp_exists
    (holds_size_loop_spec E d m u dl ml ul D rd hd hm hu hD hrd hdr k
      (fun k' hk' => (key k').mp (hprev k' hk')))
  exact ⟨b, hb, hbi⟩

end Lemma.Link
