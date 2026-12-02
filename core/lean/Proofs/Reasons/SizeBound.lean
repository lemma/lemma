module
public import Specification.Link.Plan
public import Proofs.Plan.Pl2Base
public import Proofs.Plan.OccRep
public import Proofs.Plan.OccParts
public import Proofs.Plan.BoundArith
public import Proofs.Plan.BoundRep
public import Proofs.Plan.BoundIndex
public import Proofs.Plan.PremisesBasic

/-! The specifications of the helpers of `plan::bound` that the reasons of the size read
(`operand_count`, `counts`, `bodies`), copied from `Proofs/Plan/BoundSize.lean`, which does not build
(`RootRep` of `Proofs/Plan/Pl2Roots.lean` is also `RootRep` of the reports). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link.RS

theorem BranchesRep.length_eq {nodes : List ir.program.Node} {bs : List ir.program.Branch}
    {bl : List (Expr × Expr)} (h : BranchesRep nodes bs bl) : bs.length = bl.length := by
  induction bs generalizing bl with
  | nil => cases h; rfl
  | cons a xs ih => cases h with | cons hc hv hr => simp [ih hr]

theorem operand_count_nonchoose (n : ir.program.Node) (hfit : (nodeParts n).length ≤ Usize.max)
    (hnc : ∀ t bs ty, n ≠ ir.program.Node.Choose t bs ty) :
    plan.bound.operand_count n ⦃ r => r.val = (nodeParts n).length ⦄ := by
  obtain ⟨v, hv, hids⟩ := node_parts_ids n hfit
  have hlen : v.val.length = (nodeParts n).length := by
    have := congrArg List.length hids; simpa [ids] using this
  cases n <;>
    first
    | exact absurd rfl (hnc _ _ _)
    | (simp only [plan.bound.operand_count, hv, bind_ok]
       rw [spec_ok, alloc.vec.Vec.len_val]; exact hlen)

theorem operand_count_spec {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    {n : ir.program.Node} (hrep : ExprRep nodes i e) (hn : nodes[i]? = some n)
    (hfit : (∀ t bs ty, n ≠ ir.program.Node.Choose t bs ty) → (nodeParts n).length ≤ Usize.max) :
    plan.bound.operand_count n ⦃ r => r.val = e.operandCount ⦄ := by
  have hparts := ExprRep.parts_rep hrep hn
  by_cases hch : ∃ d bs t, n = ir.program.Node.Choose d bs t
  · obtain ⟨d, bs, t, rfl⟩ := hch
    cases hrep with
    | choose h' hd hb ht =>
      rw [h'] at hn; cases hn
      simp [plan.bound.operand_count, Expr.operandCount, spec_ok,
        BranchesRep.length_eq hb]
    | _ => rename_i h'; rw [h'] at hn; cases hn
  · have hnc : ∀ t bs ty, n ≠ ir.program.Node.Choose t bs ty := fun t bs ty h => hch ⟨t, bs, ty, h⟩
    have hnce : ∀ x bl ty, e ≠ .choose x bl ty := by
      intro x bl ty he
      subst he
      cases hrep with
      | choose h' _ _ _ => rw [h'] at hn; cases hn; exact hnc _ _ _ rfl
    have hop : e.operandCount = e.parts.length := by
      cases e with
      | choose x bl ty => exact absurd rfl (hnce x bl ty)
      | _ => rfl
    have := operand_count_nonchoose n (hfit hnc) hnc
    refine spec_mono this ?_
    intro r hr
    rw [hr, hop, hparts.length_eq]

/-- The parts of a node that is no `choose` are as many as a `Vec` holds, but for a `lookup`, whose
keys the program counts. -/
theorem nodeParts_fit (n : ir.program.Node)
    (hnc : ∀ t bs ty, n ≠ ir.program.Node.Choose t bs ty)
    (hlk : ∀ t ks, n = ir.program.Node.Lookup t ks → (nodeParts n).length ≤ Usize.max) :
    (nodeParts n).length ≤ Usize.max := by
  cases n with
  | Choose t bs ty => exact absurd rfl (hnc _ _ _)
  | Lookup t ks => exact hlk _ _ rfl
  | Given l fb =>
    cases fb with
    | none => simp [nodeParts]
    | some j => simp [nodeParts]; scalar_tac
  | Apply d nn args => simp [nodeParts]
  | Unit fs => simp [nodeParts]
  | Prim o es => simp [nodeParts, ids]
  | And es => simp [nodeParts, ids]
  | Or es => simp [nodeParts, ids]
  | Violate g es t => simp [nodeParts, ids]
  | List es t => simp [nodeParts, ids]
  | _ => first | (simp [nodeParts]; done) | (simp [nodeParts]; scalar_tac)

theorem LARGEST_val : plan.bound.LARGEST.val = largest := by
  unfold plan.bound.LARGEST largest; rfl

theorem LONGEST_val : plan.bound.LONGEST.val = longest := by
  unfold plan.bound.LONGEST longest; rfl

theorem INDEX_LIMIT_val : plan.bound.INDEX_LIMIT.val = indexLimit := by
  unfold plan.bound.INDEX_LIMIT indexLimit; rfl


theorem usize_max_ge_32' : 4294967295 ≤ Usize.max := by scalar_tac

/-- The parts of an expression that the program counts are as many as a `Vec` holds, so the
operands of its node can be listed. -/
theorem nodeParts_fit_of_counted {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    {n : ir.program.Node} (hrep : ExprRep nodes i e) (hn : nodes[i]? = some n)
    (hc : e.parts.length < nameLimit) : (nodeParts n).length ≤ Usize.max := by
  have hparts := ExprRep.parts_rep hrep hn
  have := hparts.length_eq
  have := usize_max_ge_32'
  unfold nameLimit at hc
  omega


/-- The number of occurrences of a list operator with a body. -/
theorem bodies_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (occs : Slice plan.occurrences.Occurrence) (ls : List (Expr × Nat × Bool × Ann))
    (hrep : List.Forall₂ (OccurrenceRep rp ra) occs.val ls) :
    plan.bound.bodies rp occs ⦃ r =>
      r.val = (ls.filter fun x => x.1.bodyOp?.isSome).length ⦄ := by
  unfold plan.bound.bodies plan.bound.bodies_loop plan.bound.bodies_loop.body
  have hlen : occs.val.length = ls.length := hrep.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : Usize × Usize) => ls.length - q.2.val)
    (inv := fun q => q.2.val ≤ ls.length ∧
      q.1.val = ((ls.take q.2.val).filter fun x => x.1.bodyOp?.isSome).length)
  · rintro ⟨cnt, i⟩ ⟨hi, hc⟩
    simp only at hi hc ⊢
    simp only [alloc.vec.Vec.index_slice_index]
    by_cases hlt : i < Slice.len occs
    · simp only [hlt, ↓reduceIte]
      have hi' : i.val < ls.length := by
        have := (slice_len_lt occs i).mp hlt; omega
      obtain ⟨x, hx⟩ : ∃ x, ls[i.val]? = some x := ⟨ls[i.val], by simp [hi']⟩
      obtain ⟨o, ho, hro⟩ := forall₂_getElem?' hrep hx
      rw [slice_at i ho]
      simp only [bind_ok]
      obtain ⟨hr1, -, -, -⟩ := hro
      obtain ⟨n, hn⟩ := PremNode_of_rep hr1
      rw [vec_idx o.expr hn]
      simp only [bind_ok]
      obtain ⟨bo, hbo, hmatch⟩ := ExprRep.body_op_rep hr1 hn
      rw [hbo]
      simp only [bind_ok]
      have hcnt : cnt.val ≤ i.val := by
        have := List.length_filter_le (fun x : Expr × Nat × Bool × Ann => x.1.bodyOp?.isSome) (ls.take i.val)
        simp at this; omega
      have hisome : (core.option.Option.is_some bo) = x.1.bodyOp?.isSome := by
        cases bo <;> cases hb : x.1.bodyOp? <;> simp_all [core.option.Option.is_some]
      have hsum := take_succ_filter (fun x : Expr × Nat × Bool × Ann => x.1.bodyOp?.isSome) ls i.val x hx
      by_cases hb : x.1.bodyOp?.isSome = true
      · rw [hisome]
        simp only [hb, ↓reduceIte]
        step as ⟨n2, hn2⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hn2, hi1, hsum]
        simp [hb, hc]
      · rw [hisome]
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi1, hsum]
        simp [hb, hc]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = ls.length := by
        have : ¬ i.val < occs.val.length := fun h => hlt ((slice_len_lt occs i).mpr h)
        omega
      rw [hc, this, List.take_length]
  · exact ⟨by simp, by simp⟩


/-- What the definitions before `p` give to the counts of the occurrences. -/
def tlCount (Lq : Nat → List (Expr × Nat × Bool × Ann)) (p : Nat) : Nat :=
  ((List.range p).map fun q => (Lq q).length).sum

def tlBodies (Lq : Nat → List (Expr × Nat × Bool × Ann)) (p : Nat) : Nat :=
  ((List.range p).map fun q => ((Lq q).filter fun x => x.1.bodyOp?.isSome).length).sum

/-- The counts of the occurrences and of those of a list operator with a body. -/
theorem counts_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence))
    (Lq : Nat → List (Expr × Nat × Bool × Ann))
    (hocc : ∀ q, q < rp.definitions.val.length → ∃ v2, occs.val[q]? = some v2 ∧
      List.Forall₂ (OccurrenceRep rp ra) v2.val (Lq q)) :
    plan.bound.counts rp occs ⦃ r =>
      r.1.val = min (tlCount Lq rp.definitions.val.length) planCap ∧
      r.2.val = min (tlBodies Lq rp.definitions.val.length) planCap ⦄ := by
  unfold plan.bound.counts plan.bound.counts_loop plan.bound.counts_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : U128 × U128 × Usize) => rp.definitions.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ rp.definitions.val.length ∧
      q.1.val = min (tlCount Lq q.2.2.val) planCap ∧
      q.2.1.val = min (tlBodies Lq q.2.2.val) planCap)
  · rintro ⟨ex, sc, d⟩ ⟨hd, hex, hsc⟩
    simp only at hd hex hsc ⊢
    by_cases hlt : d < alloc.vec.Vec.len rp.definitions
    · simp only [hlt, ↓reduceIte]
      have hd' : d.val < rp.definitions.val.length := (vec_len_lt rp.definitions d).mp hlt
      obtain ⟨v2, hv2, hrep⟩ := hocc d.val hd'
      rw [slice_at d hv2]
      simp only [bind_ok, lift]
      have hc1 : (UScalar.cast UScalarTy.U128 (alloc.vec.Vec.len v2)).val ≤ planCap := by
        rw [cast_usize_u128]; exact usize_le_cap _
      step with sat_add_spec ex _ hc1 as ⟨ex1, hex1⟩
      step with bodies_spec rp ra (alloc.vec.Vec.deref v2) (Lq d.val)
        (by simpa using hrep) as ⟨bn, hbn⟩
      have hc2 : (UScalar.cast UScalarTy.U128 bn).val ≤ planCap := by
        rw [cast_usize_u128]; exact usize_le_cap _
      step with sat_add_spec sc _ hc2 as ⟨sc1, hsc1⟩
      step as ⟨d1, hd1⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · have hl : v2.length = (Lq d.val).length := hrep.length_eq
        rw [hex1, hex, cast_usize_u128, alloc.vec.Vec.len_val, hl, hd1]
        unfold tlCount
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        omega
      · rw [hsc1, hsc, cast_usize_u128, hbn, hd1]
        unfold tlBodies
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : d.val = rp.definitions.val.length := by
        have : ¬ d.val < rp.definitions.val.length := fun h => hlt ((vec_len_lt rp.definitions d).mpr h)
        omega
      rw [this] at hex hsc
      exact ⟨hex, hsc⟩
  · exact ⟨by simp, by simp [tlCount], by simp [tlBodies]⟩



theorem sum_zipIdx_occs (P : Program) (A : Annotations) (f : List (Expr × Nat × Bool × Ann) → Nat) :
    (P.definitions.zipIdx.map fun p => f (p.1.occs A p.2 0)).sum =
      ((List.range P.definitions.length).map fun q => f (occsAt P A q)).sum := by
  have h := zipIdx_map_range P.definitions (fun D q => f (D.occs A q 0)) (f [])
  rw [h]
  congr 1
  apply List.map_congr_left
  intro q _
  unfold occsAt
  cases P.definitions[q]? <;> simp


end Lemma.Link.RS
