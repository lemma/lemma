module
public import Specification.Link.Plan
public import Proofs.Plan.Pl2Base
public import Proofs.Plan.OccRep
public import Proofs.Plan.OccAnn
public import Proofs.Plan.BoundArith
public import Proofs.Plan.BoundFrames
public import Proofs.Plan.BoundFramesAll
public import Proofs.Plan.PremisesBasic

/-! `plan::bound::index_pairs`: the sum over the occurrences of the definitions of the length times
the total of the one part of an `index`, saturated at `2^100` (`Program.indexPairs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

/-- What an occurrence gives to `Program.indexPairs`. -/
def idxPairs (o : Expr × Nat × Bool × Ann) : Nat :=
  match o.1, o.2.2.2.parts with
  | .index _, [ax] => ax.length * ax.total
  | _, _ => 0

theorem idxPairs_nonindex (x : Expr × Nat × Bool × Ann) (hne : ∀ y, x.1 ≠ .index y) :
    idxPairs x = 0 := by
  obtain ⟨e, f, b, a⟩ := x
  simp only at hne
  unfold idxPairs
  simp only
  cases e <;> first | rfl | exact absurd rfl (hne _)

theorem idxPairs_parts_ne (x : Expr × Nat × Bool × Ann) (hne : x.2.2.2.parts.length ≠ 1) :
    idxPairs x = 0 := by
  obtain ⟨e, f, b, a⟩ := x
  simp only at hne
  unfold idxPairs
  simp only
  rcases hp : a.parts with _ | ⟨c, _ | ⟨d, t⟩⟩
  · cases e <;> rfl
  · simp [hp] at hne
  · cases e <;> rfl

theorem idxPairs_index (x : Expr × Nat × Bool × Ann) (y : Expr) (hy : x.1 = .index y) (ax : Ann)
    (hp : x.2.2.2.parts = [ax]) : idxPairs x = ax.length * ax.total := by
  unfold idxPairs
  rw [hy, hp]

/-- A node is an `index` exactly when the expression it stands for is. -/
theorem ExprRep.index_iff {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (h : ExprRep nodes i e) {n : ir.program.Node} (hn : nodes[i]? = some n) :
    (∃ a, n = ir.program.Node.Index a) ↔ (∃ x, e = .index x) := by
  cases h <;> simp_all <;> first | exact ⟨_, hn.symm⟩ | (intro x h; rw [h] at hn; cases hn)

theorem index_pairs_of_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hw : WfAnnotations ra) (o : plan.occurrences.Occurrence) (x : Expr × Nat × Bool × Ann)
    (hrep : OccurrenceRep rp ra o x) :
    plan.bound.index_pairs_of rp ra o ⦃ r => r.val = min (idxPairs x) planCap ⦄ := by
  obtain ⟨hr1, -, -, hr4⟩ := hrep
  obtain ⟨n, hn⟩ := PremNode_of_rep hr1
  unfold plan.bound.index_pairs_of
  simp only [alloc.vec.Vec.index_slice_index]
  rw [vec_idx o.expr hn]
  simp only [bind_ok]
  by_cases hI : ∃ a, n = ir.program.Node.Index a
  · obtain ⟨a, rfl⟩ := hI
    obtain ⟨y, hy⟩ := (ExprRep.index_iff hr1 hn).mp ⟨a, rfl⟩
    have hy' : x.1 = .index y := hy
    obtain ⟨pl, hpl, hpv⟩ := AnnRefRep.parts_len hr4
    simp only [hpl, bind_ok]
    by_cases h1 : pl = 1#usize
    · simp only [h1, ↓reduceIte]
      have hlen : x.2.2.2.parts.length = 1 := by rw [← hpv, h1]; rfl
      obtain ⟨ax, hax⟩ := List.length_eq_one_iff.mp hlen
      obtain ⟨p, hp, hprep⟩ := AnnRefRep.part hw hr4 0#usize (by simp [hlen])
      rw [hp]
      simp only [bind_ok]
      have hax0 : ∀ h : (0#usize).val < x.2.2.2.parts.length,
          x.2.2.2.parts[(0#usize).val]'h = ax := by
        intro h; simp [hax]
      rw [hax0] at hprep
      obtain ⟨l, hl, hlv⟩ := AnnRefRep.length hprep
      obtain ⟨t, ht, htv⟩ := AnnRefRep.total hprep
      rw [hl]
      simp only [lift, bind_ok]
      rw [ht]
      simp only [bind_ok]
      step with sat_mul_spec as ⟨m, hm⟩
      rw [hm, idxPairs_index x y hy' ax hax, cast_usize_u128, cast_usize_u128, hlv, htv]
    · simp only [h1, ↓reduceIte, spec_ok]
      have hne : x.2.2.2.parts.length ≠ 1 := by
        intro h; apply h1; apply UScalar.eq_of_val_eq; rw [hpv, h]; rfl
      rw [idxPairs_parts_ne x hne]
      simp
  · have hne : ∀ y, x.1 ≠ .index y := fun y h => hI ((ExprRep.index_iff hr1 hn).mpr ⟨y, h⟩)
    rw [idxPairs_nonindex x hne]
    cases n <;> first | exact absurd ⟨_, rfl⟩ hI | simp [spec_ok]

/-- The loop over the occurrences of one definition. -/
theorem ip_inner_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hw : WfAnnotations ra)
    (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence)) (p : Usize)
    (v2 : alloc.vec.Vec plan.occurrences.Occurrence) (ls : List (Expr × Nat × Bool × Ann))
    (S0 : Nat) (sum : U128)
    (hocc : occs.val[p.val]? = some v2) (hrep : List.Forall₂ (OccurrenceRep rp ra) v2.val ls)
    (hs : sum.val = min S0 planCap) :
    plan.bound.index_pairs_loop0_loop0 rp.exprs rp.definitions rp.measures rp.root ra occs sum p
      0#usize ⦃ r => r.val = min (S0 + (ls.map idxPairs).sum) planCap ⦄ := by
  unfold plan.bound.index_pairs_loop0_loop0 plan.bound.index_pairs_loop0_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : U128 × Usize) => ls.length - q.2.val)
    (inv := fun q => q.2.val ≤ ls.length ∧
      q.1.val = min (S0 + ((ls.take q.2.val).map idxPairs).sum) planCap)
  · rintro ⟨s, j⟩ ⟨hj, hsv⟩
    simp only at hj hsv ⊢
    rw [slice_at p hocc]
    simp only [bind_ok]
    by_cases hjl : j.val < ls.length
    · have hjl' : j < alloc.vec.Vec.len v2 := (vec_len_lt v2 j).mpr (by have := hrep.length_eq; omega)
      simp only [hjl', ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, ls[j.val]? = some x := ⟨ls[j.val], by simp [hjl]⟩
      obtain ⟨o, ho, hro⟩ := forall₂_getElem?' hrep hx
      simp only [alloc.vec.Vec.index_slice_index]
      rw [vec_idx j ho]
      simp only [bind_ok]
      step with index_pairs_of_spec rp ra hw o x hro as ⟨v, hv⟩
      have hvle : v.val ≤ planCap := by rw [hv]; exact Nat.min_le_right _ _
      step with sat_add_spec s v hvle as ⟨s1, hs1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hs1, hsv, hv, hj1, take_succ_sum idxPairs ls j.val x hx]
      omega
    · have hjl' : ¬ j < alloc.vec.Vec.len v2 := by
        rw [vec_len_lt]; have := hrep.length_eq; omega
      simp only [hjl', ↓reduceIte, spec_ok]
      have : j.val = ls.length := by omega
      rw [hsv, this, List.take_length]
  · exact ⟨by simp, by simpa using hs⟩

/-- What the definitions before `p` add to the pairs. -/
def ipBefore (Lq : Nat → List (Expr × Nat × Bool × Ann)) (p : Nat) : Nat :=
  ((List.range p).map fun q => ((Lq q).map idxPairs).sum).sum

/-- The loop over the definitions. -/
theorem ip_outer_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hw : WfAnnotations ra)
    (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence))
    (Lq : Nat → List (Expr × Nat × Bool × Ann))
    (hocc : ∀ q, q < rp.definitions.val.length → ∃ v2, occs.val[q]? = some v2 ∧
      List.Forall₂ (OccurrenceRep rp ra) v2.val (Lq q)) (sum : U128) (S0 : Nat)
    (hs : sum.val = min S0 planCap) :
    plan.bound.index_pairs_loop0 rp ra occs sum 0#usize ⦃ r =>
      r.val = min (S0 + ipBefore Lq rp.definitions.val.length) planCap ⦄ := by
  unfold plan.bound.index_pairs_loop0 plan.bound.index_pairs_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : U128 × Usize) => rp.definitions.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rp.definitions.val.length ∧
      q.1.val = min (S0 + ipBefore Lq q.2.val) planCap)
  · rintro ⟨s, p⟩ ⟨hp, hsv⟩
    simp only at hp hsv ⊢
    have hlen : (alloc.vec.Vec.len rp.definitions).val = rp.definitions.val.length :=
      alloc.vec.Vec.len_val _
    by_cases hpn : p < alloc.vec.Vec.len rp.definitions
    · simp only [hpn, ↓reduceIte]
      have hpn' : p.val < rp.definitions.val.length := by scalar_tac
      obtain ⟨v2, hv2, hrep⟩ := hocc p.val hpn'
      step with ip_inner_spec rp ra hw occs p v2 (Lq p.val) (S0 + ipBefore Lq p.val) s hv2 hrep
        hsv as ⟨s1, hs1⟩
      step as ⟨p1, hp1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hs1, hp1]
      unfold ipBefore
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
    · simp only [hpn, ↓reduceIte, spec_ok]
      have : p.val = rp.definitions.val.length := by
        have : ¬ p.val < rp.definitions.val.length := fun h => hpn (by scalar_tac)
        omega
      rw [hsv, this]
  · refine ⟨by simp, ?_⟩
    simpa [ipBefore] using hs

/-- `index_pairs`: the pairs of all the occurrences, saturated. -/
theorem index_pairs_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hw : WfAnnotations ra)
    (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence))
    (Lq : Nat → List (Expr × Nat × Bool × Ann))
    (hocc : ∀ q, q < rp.definitions.val.length → ∃ v2, occs.val[q]? = some v2 ∧
      List.Forall₂ (OccurrenceRep rp ra) v2.val (Lq q)) :
    plan.bound.index_pairs rp ra occs ⦃ r =>
      r.val = min (ipBefore Lq rp.definitions.val.length) planCap ⦄ := by
  unfold plan.bound.index_pairs
  have := ip_outer_spec rp ra hw occs Lq hocc 0#u128 0 (by simp)
  simpa using this

theorem flatMap_map_sum {α β : Type} (l : List α) (g : α → List β) (h : β → Nat) :
    ((l.flatMap g).map h).sum = (l.map fun a => ((g a).map h).sum).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- `Program.indexPairs` as the sum over the definitions of the pairs of their occurrences. -/
theorem indexPairs_eq (P : Program) (A : Annotations) :
    P.indexPairs A = ipBefore (occsAt P A) P.definitions.length := by
  have hD : ∀ (D : Definition) (q : Nat),
      ((D.roots A q).map fun r => ((Expr.occ 0 r.2 r.1).map idxPairs).sum).sum =
        ((D.occs A q 0).map idxPairs).sum := by
    intro D q
    unfold Definition.occs
    rw [flatMap_map_sum]
  unfold ipBefore
  have h := zipIdx_map_range P.definitions
    (fun D q => ((D.roots A q).map fun r => ((Expr.occ 0 r.2 r.1).map idxPairs).sum).sum) 0
  have h2 : P.indexPairs A = ((P.definitions.zipIdx).map fun p =>
        ((p.1.roots A p.2).map fun r => ((Expr.occ 0 r.2 r.1).map idxPairs).sum).sum).sum := rfl
  rw [h2, h]
  congr 1
  apply List.map_congr_left
  intro q _
  unfold occsAt
  cases hq : P.definitions[q]? with
  | none => simp
  | some D => simp only [Option.elim, hD]

end Lemma.Link
