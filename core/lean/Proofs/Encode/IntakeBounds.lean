module
public import Proofs.Encode.IntakeFinal

/-! The sizes that the search of `application` needs, from the plan of the program. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

theorem partsOut_sub (n : ir.program.Node) : ∀ j ∈ partsOut n, j ∈ nodeParts n := by
  cases n
  case Given l fb => cases fb <;> simp [partsOut, nodeParts]
  all_goals simp [partsOut, nodeParts]

theorem parts_length_le (e : Expr) : e.parts.length ≤ 1 + 2 * e.operandCount := by
  cases e <;> simp [Expr.parts, Expr.operandCount, List.length_flatMap]
  all_goals omega

theorem partsEarlier_of_wf {nodes : List ir.program.Node} (hw : WfExprs nodes) :
    PartsEarlier nodes := by
  intro i n hn j hj
  exact hw.1 i n hn j (partsOut_sub n j hj)

theorem partsOut_length_le {nodes : List ir.program.Node} {i : Nat} {e : Expr} {n : ir.program.Node}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some n) :
    (partsOut n).length ≤ 1 + 2 * e.operandCount := by
  obtain ⟨n', hn', hnone, hsome⟩ := exprRep_partsOut h
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  cases hb : e.bodyOp? with
  | none =>
    have := (hnone hb).length_eq
    have h2 := parts_length_le e
    omega
  | some lb =>
    obtain ⟨l, b⟩ := lb
    obtain ⟨j, hj, _⟩ := hsome l b hb
    rw [hj]; simp

theorem outReach_sub {e x : Expr} (h : OutReach e x) : x.Sub e := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | part hn hp _ ih => exact Relation.ReflTransGen.tail ih hp
  | operand hb _ ih =>
    refine Relation.ReflTransGen.tail ih ?_
    rw [Expr.bodyOp_parts hb]; simp

theorem root_hasExpr {P : Program} {A : Annotations} {d : Nat} {Dl : Definition}
    (hD : P.definitions[d]? = some Dl) {r : Option Nat × Expr × Ann} (hr : r ∈ Dl.rootsOf A d)
    {x : Expr} (hx : x.Sub r.2.1) : P.HasExpr x := by
  have hDm : Dl ∈ P.definitions := List.mem_of_getElem? hD
  refine ⟨Dl, hDm, ?_⟩
  simp only [Definition.rootsOf, List.mem_append, List.mem_map, List.mem_flatMap] at hr
  rcases hr with ⟨m, hm, rfl⟩ | ⟨t, ht, row, hrow, rfl⟩
  · exact Or.inl ⟨m, hm, hx⟩
  · exact Or.inr ⟨t, ht, row, hrow, Or.inl hx⟩

open Classical in
/-- The search from the expression of a root is within the sizes the Rust needs, in a planned
program. -/
theorem rootOk_of_plan {nodes : List ir.program.Node} {P : Program} {A : Annotations}
    (hP : P.Representable) (hwe : WfExprs nodes) (hsmall : ¬ TooLarge P A) (hfit : Shaped P A)
    (hplat : Usize.max = 2 ^ 64 - 1) {d : Nat} {Dl : Definition}
    (hD : P.definitions[d]? = some Dl) {r : Option Nat × Expr × Ann} (hr : r ∈ Dl.rootsOf A d)
    {i : Nat} (hi : ExprRep nodes i r.2.1) : RootOk nodes i := by
  have hilt : i < nodes.length := by
    generalize r.2.1 = e0 at hi
    cases hi <;> rename_i hn <;> exact (List.getElem?_eq_some_iff.mp hn).1
  have hfitr : Ann.Fits r.2.2 r.2.1 :=
    hfit d Dl hD r.2 (List.mem_map.mpr ⟨r, hr, rfl⟩)
  -- every expression reachable outside bodies is a small occurrence
  have hocc : ∀ x, OutReach r.2.1 x → x.operandCount ≤ largest := by
    intro x hx
    obtain ⟨o, ho, hflag, hox⟩ := (occ_outreach (F := 0) hfitr x).mpr hx
    by_contra hbig
    have hoD : o ∈ Dl.occs A d 0 := by
      simp only [Definition.occs, List.mem_flatMap]
      exact ⟨r.2, List.mem_map.mpr ⟨r, hr, rfl⟩, ho⟩
    apply hsmall
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, Dl, hD, Or.inr (Or.inr (Or.inl ⟨o, hoD, ?_⟩))⟩))))
    rw [hox]; omega
  have hreach : ∀ k, NodeReach nodes i k → ∃ x, ExprRep nodes k x ∧ OutReach r.2.1 x ∧
      x.operandCount ≤ largest := fun k hk => by
    obtain ⟨x, hx, hox⟩ := nodeReach_outreach hi hk
    exact ⟨x, hx, hox, hocc x hox⟩
  have hlg : largest = 1048576 := rfl
  refine ⟨hilt, ?_, ?_⟩
  · intro k n hk hn
    obtain ⟨x, hx, _, hxs⟩ := hreach k hk
    have := partsOut_length_le hx hn
    rw [hplat]; omega
  · -- the number of nodes reached
    obtain ⟨es, hes, hlen, -⟩ := hP.2.2.1.2.2.2.2.2.2.2.2
    have hsub : ∀ k ∈ reachSet nodes i, ∃ x, ExprRep nodes k x ∧ x ∈ es := by
      intro k hk
      have hk' : NodeReach nodes i k := (Finset.mem_filter.mp hk).2
      obtain ⟨x, hx, hox, _⟩ := hreach k hk'
      exact ⟨x, hx, hes x (root_hasExpr hD hr (outReach_sub hox))⟩
    let f : Nat → Expr := fun k => if h : ∃ x, ExprRep nodes k x ∧ x ∈ es then h.choose
      else Expr.boolean true
    have hf : ∀ k ∈ reachSet nodes i, ExprRep nodes k (f k) ∧ f k ∈ es := by
      intro k hk
      have h : ∃ x, ExprRep nodes k x ∧ x ∈ es := hsub k hk
      simp only [f, h, ↓reduceDIte]
      exact h.choose_spec
    have hcard : (reachSet nodes i).card ≤ es.toFinset.card := by
      apply Finset.card_le_card_of_injOn f
      · intro k hk; exact List.mem_toFinset.mpr (hf k hk).2
      · intro k hk k' hk' heq
        exact hwe.2.1 k k' (f k) (hf k hk).1 (heq ▸ (hf k' hk').1)
    have hcard' : es.toFinset.card ≤ es.length := List.toFinset_card_le es
    have hw : ∀ k ∈ reachSet nodes i, nodeWeight nodes k ≤ 2 + 2 * largest := by
      intro k hk
      have hk' : NodeReach nodes i k := (Finset.mem_filter.mp hk).2
      obtain ⟨x, hx, _, hxs⟩ := hreach k hk'
      obtain ⟨n, hn, _⟩ := exprRep_partsOut hx
      have := partsOut_length_le hx hn
      unfold nodeWeight
      rw [hn]; simp only []; omega
    have hs := Finset.sum_le_card_nsmul _ _ _ hw
    simp only [smul_eq_mul] at hs
    have hnl : nameLimit = 4294967296 := rfl
    have : (reachSet nodes i).card * (2 + 2 * largest) ≤ 4294967296 * (2 + 2 * largest) :=
      Nat.mul_le_mul_right _ (by omega)
    have hs' : (∑ k ∈ reachSet nodes i, nodeWeight nodes k) ≤
        (reachSet nodes i).card * (2 + 2 * largest) := hs
    rw [hplat]
    omega

end Lemma.Link.Encode
