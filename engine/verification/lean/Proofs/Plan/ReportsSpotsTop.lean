module
public import Specification.Link.Plan
public import Proofs.Plan.ReportsSpotsAll

/-! `plan::spots`: the program, the measures, and for each definition its spot, its members and its
sizes. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

theorem sum_range_add_le (f : Nat → Nat) (d n : Nat) (h : d < n) :
    ((List.range d).map f).sum + f d ≤ ((List.range n).map f).sum := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | rfl
    · have := ih h'; omega
    · omega

/-- The loop that pushes the measures. -/
theorem spots_measures_spec (rp : ir.program.Program) (out : alloc.vec.Vec plan.reports.Spot)
    (L0 : List Spot) (hout : List.Forall₂ SpotRep out.val L0)
    (hb : L0.length + rp.measures.val.length ≤ Usize.max)
    (hnm : rp.measures.val.length ≤ nameLimit) :
    plan.spots_loop0 rp out 0#usize ⦃ r =>
      r.1 = rp.exprs ∧ r.2.1 = rp.definitions ∧ r.2.2.1 = rp.measures ∧ r.2.2.2.1 = rp.root ∧
        List.Forall₂ SpotRep r.2.2.2.2.val
          (L0 ++ (List.range rp.measures.val.length).map Spot.measure) ⦄ := by
  unfold plan.spots_loop0 plan.spots_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.reports.Spot × Usize) =>
      rp.measures.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rp.measures.val.length ∧
      List.Forall₂ SpotRep q.1.val (L0 ++ (List.range q.2.val).map Spot.measure))
  · rintro ⟨cur, i⟩ ⟨hi, hcur⟩
    simp only at hi hcur ⊢
    by_cases hlt : i < alloc.vec.Vec.len rp.measures
    · simp only [hlt, ↓reduceIte]
      have hi' : i.val < rp.measures.val.length := (vec_len_lt rp.measures i).mp hlt
      have hlen : cur.val.length = L0.length + i.val := by
        rw [hcur.length_eq]; simp
      have hpush : cur.val.length < Usize.max := by omega
      step with alloc.vec.Vec.push_spec cur (plan.reports.Spot.Measure i) hpush as ⟨cur1, hcur1⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hcur1, hi2, List.range_succ, List.map_append, ← List.append_assoc]
      exact List.rel_append hcur (List.Forall₂.cons ⟨rfl, by omega⟩ List.Forall₂.nil)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = rp.measures.val.length := by
        have : ¬ i.val < rp.measures.val.length := fun h => hlt ((vec_len_lt rp.measures i).mpr h)
        omega
      refine ⟨trivial, trivial, trivial, trivial, ?_⟩
      rw [this] at hcur
      exact hcur
  · exact ⟨by simp, by simpa using hout⟩

/-- The loop over the definitions. -/
theorem spots_defs_spec (rp : ir.program.Program) (P : Program) (hprog : ProgramRep rp P)
    (members : eval.table.KeyTable) (ht : KeyTableRep members (onTwo (memberAt rp)))
    (out : alloc.vec.Vec plan.reports.Spot) (L1 : List Spot)
    (hout : List.Forall₂ SpotRep out.val L1)
    (hb : L1.length + ((List.range P.definitions.length).map (spotCountAt P)).sum ≤ Usize.max)
    (hnd : P.definitions.length ≤ nameLimit) :
    plan.spots_loop1 rp.exprs rp.definitions rp.measures rp.root members out 0#usize ⦃ r =>
      List.Forall₂ SpotRep r.val (L1 ++ defsSpotsL P P.definitions.length) ⦄ := by
  unfold plan.spots_loop1 plan.spots_loop1.body
  have hpl : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.reports.Spot × Usize) =>
      P.definitions.length - q.2.val)
    (inv := fun q => q.2.val ≤ P.definitions.length ∧
      List.Forall₂ SpotRep q.1.val (L1 ++ defsSpotsL P q.2.val))
  · rintro ⟨cur, d⟩ ⟨hd, hcur⟩
    simp only at hd hcur ⊢
    by_cases hlt : d < alloc.vec.Vec.len rp.definitions
    · simp only [hlt, ↓reduceIte]
      have hd' : d.val < P.definitions.length := by
        have := (vec_len_lt rp.definitions d).mp hlt; omega
      obtain ⟨D, hD⟩ : ∃ D, P.definitions[d.val]? = some D := ⟨P.definitions[d.val], by simp [hd']⟩
      obtain ⟨rd, hrd, hdr⟩ := forall₂_getElem?' hprog.1 hD
      have hdn : NatRep d d.val := ⟨rfl, by omega⟩
      have hsum := sum_range_add_le (spotCountAt P) d.val P.definitions.length hd'
      have hcnt : spotCountAt P d.val = spotCount D := by unfold spotCountAt; simp [hD]
      have hdl := defsSpotsL_length_le P d.val
      have hlen : cur.val.length ≤ L1.length + ((List.range d.val).map (spotCountAt P)).sum := by
        rw [hcur.length_eq, List.length_append]
        omega
      have hcD : spotCount D = 1 + D.members.length + (D.tables.flatMap tablePairs).length := rfl
      have hp1 : cur.val.length < Usize.max := by omega
      step with alloc.vec.Vec.push_spec cur (plan.reports.Spot.Definition d) hp1 as ⟨c1, hc1⟩
      have hL0 : List.Forall₂ SpotRep c1.val ((L1 ++ defsSpotsL P d.val) ++ [Spot.definition d.val]) := by
        rw [hc1]; exact List.rel_append hcur (List.Forall₂.cons hdn List.Forall₂.nil)
      step with member_spots_spec rp members ht d d.val rd D hdn hrd hdr c1 _ hL0 (by
        simp only [List.length_append, List.length_singleton]; omega) as ⟨c2, hc2⟩
      have hml : (memberSpotsL d.val D D.members.length).length ≤ D.members.length :=
        memberSpotsL_length_le _ _ _
      have hc2' : List.Forall₂ SpotRep c2.val
          (((L1 ++ defsSpotsL P d.val) ++ [Spot.definition d.val]) ++
            memberSpotsL d.val D D.members.length ++ sizeSpotsOf d.val []) := by
        simpa [sizeSpotsOf] using hc2
      unfold plan.size_spots
      step with size_spots_tables_spec rp d d.val rd D hdn hrd hdr c2 (alloc.vec.Vec.len c2)
        (((L1 ++ defsSpotsL P d.val) ++ [Spot.definition d.val]) ++
            memberSpotsL d.val D D.members.length) [] hc2' (by simpa using hc2.length_eq) (by
          simp only [List.length_append, List.length_singleton, List.length_nil]; omega)
        as ⟨c3, hc3⟩
      step as ⟨d1, hd1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hd1, defsSpotsL_succ]
      have : defSpotsAt P d.val = defSpots d.val D := by unfold defSpotsAt; simp [hD]
      rw [this, ← List.append_assoc]
      unfold defSpots
      have e : sizeSpotsOf d.val ((D.tables.flatMap tablePairs).foldl ddStep []) =
          sizeSpotsOf d.val (sizePairs D.tables) := rfl
      rw [e] at hc3
      simpa [List.append_assoc] using hc3
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : d.val = P.definitions.length := by
        have : ¬ d.val < rp.definitions.val.length := fun h => hlt ((vec_len_lt rp.definitions d).mpr h)
        omega
      rw [this] at hcur
      exact hcur
  · exact ⟨by simp, by simpa [defsSpotsL] using hout⟩

/-- `spots`: every spot of the program, each once. -/
theorem spots_spec (rp : ir.program.Program) (P : Program) (hprog : ProgramRep rp P)
    (members : eval.table.KeyTable) (ht : KeyTableRep members (onTwo (memberAt rp)))
    (hb : 1 + P.measures.length + ((List.range P.definitions.length).map (spotCountAt P)).sum ≤
      Usize.max)
    (hnm : P.measures.length ≤ nameLimit) (hnd : P.definitions.length ≤ nameLimit) :
    plan.spots rp members (alloc.vec.Vec.new _) ⦃ r => List.Forall₂ SpotRep r.val P.spots ⦄ := by
  have hml : rp.measures.val.length = P.measures.length := hprog.2.1.length_eq
  unfold plan.spots
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new plan.reports.Spot) plan.reports.Spot.Program
    (by simp; scalar_tac) as ⟨o0, ho0⟩
  have hL0 : List.Forall₂ SpotRep o0.val [Spot.program] := by
    rw [ho0]; exact List.Forall₂.cons trivial List.Forall₂.nil
  obtain ⟨res, hres, h⟩ := Lemma.Proofs.spec_imp_exists
    (spots_measures_spec rp o0 [Spot.program] hL0 (by simp; omega) (by omega))
  rw [hres]
  simp only [bind_ok]
  obtain ⟨e, v, v1, i, o1⟩ := res
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only at h1 h2 h3 h4 h5 ⊢
  subst h1 h2 h3 h4
  rw [hml] at h5
  step with spots_defs_spec rp P hprog members ht o1 ([Spot.program] ++
    (List.range P.measures.length).map Spot.measure) h5 (by simp; omega) hnd as ⟨o2, ho2⟩
  unfold Program.spots
  exact ho2

end Lemma.Link
