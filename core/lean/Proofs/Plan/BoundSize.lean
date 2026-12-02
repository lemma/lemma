module
public import Specification.Link.Plan
public import Proofs.Plan.Pl2Base
public import Proofs.Plan.OccRep
public import Proofs.Plan.OccParts
public import Proofs.Plan.Pl2Roots
public import Proofs.Plan.BoundWithin
public import Proofs.Plan.BoundSum
public import Proofs.Plan.Pl2Occ
public import Proofs.Plan.BoundFramesAll
public import Proofs.Plan.PremisesBasic
public import Proofs.Plan.BoundIndex

/-! `plan::bound::too_large` and `steps_hold`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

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

/-- No table of the definition has more than `largest` units. -/
theorem tables_small_spec (rp : ir.program.Program) (d : Usize) (rd : ir.program.Definition)
    (D : Definition) (hrd : rp.definitions.val[d.val]? = some rd)
    (hdr : DefRep rp.exprs.nodes.val rd D) :
    plan.bound.tables_small rp d ⦃ r => r = true ↔ ∀ t ∈ D.tables, t.rows.length ≤ largest ⦄ := by
  unfold plan.bound.tables_small plan.bound.tables_small_loop plan.bound.tables_small_loop.body
  have htlen : rd.tables.val.length = D.tables.length := hdr.2.2.length_eq
  apply loop.spec_decr_nat
    (measure := fun (t : Usize) => D.tables.length - t.val)
    (inv := fun t => t.val ≤ D.tables.length ∧ ∀ k, k < t.val → ∀ tl, D.tables[k]? = some tl →
      tl.rows.length ≤ largest)
  · intro t ⟨ht, hinv⟩
    simp only at ht hinv ⊢
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    by_cases hlt : t < alloc.vec.Vec.len rd.tables
    · simp only [hlt, ↓reduceIte]
      have ht' : t.val < D.tables.length := by
        have := (vec_len_lt rd.tables t).mp hlt; omega
      obtain ⟨tl, htl⟩ : ∃ tl, D.tables[t.val]? = some tl := ⟨D.tables[t.val], by simp [ht']⟩
      obtain ⟨rt, hrt, hrep⟩ := PremTable_of_rep hdr htl
      rw [vec_idx t hrt]
      simp only [bind_ok]
      have hrl : rt.rows.val.length = tl.rows.length := hrep.2.length_eq
      by_cases hgt : alloc.vec.Vec.len rt.rows > plan.bound.LARGEST
      · simp only [hgt, ↓reduceIte, spec_ok]
        have hgt' : rt.rows.val.length > largest := by
          have := alloc.vec.Vec.len_val rt.rows
          have h2 := LARGEST_val
          scalar_tac
        constructor
        · intro h; exact absurd h (by simp)
        · intro h
          have := h tl (List.mem_of_getElem? htl)
          omega
      · simp only [hgt, ↓reduceIte]
        have hle : tl.rows.length ≤ largest := by
          have := alloc.vec.Vec.len_val rt.rows
          have h2 := LARGEST_val
          scalar_tac
        step as ⟨t1, ht1⟩
        refine ⟨by omega, ?_, by omega⟩
        intro k hk tl' htl'
        rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : k < t.val + 1) with h | h
        · exact hinv k h tl' htl'
        · subst h; rw [htl] at htl'; cases htl'; exact hle
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : t.val = D.tables.length := by
        have : ¬ t.val < rd.tables.val.length := fun h => hlt ((vec_len_lt rd.tables t).mpr h)
        omega
      refine ⟨fun _ tl htl => ?_, fun _ => trivial⟩
      obtain ⟨k, hk⟩ := List.getElem?_of_mem htl
      exact hinv k (by have := (List.getElem?_eq_some_iff.mp hk).1; omega) tl hk
  · exact ⟨by simp, by simp⟩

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

/-- No expression of the occurrences has more than `largest` operands. -/
theorem operands_small_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (occs : Slice plan.occurrences.Occurrence) (ls : List (Expr × Nat × Bool × Ann))
    (hrep : List.Forall₂ (OccurrenceRep rp ra) occs.val ls)
    (hcnt : ∀ x ∈ ls, x.1.parts.length < nameLimit) :
    plan.bound.operands_small rp occs ⦃ r =>
      r = true ↔ ∀ x ∈ ls, x.1.operandCount ≤ largest ⦄ := by
  unfold plan.bound.operands_small plan.bound.operands_small_loop
    plan.bound.operands_small_loop.body
  have hlen : occs.val.length = ls.length := hrep.length_eq
  apply loop.spec_decr_nat
    (measure := fun (i : Usize) => ls.length - i.val)
    (inv := fun i => i.val ≤ ls.length ∧ ∀ x ∈ ls.take i.val, x.1.operandCount ≤ largest)
  · intro i ⟨hi, hinv⟩
    simp only at hi hinv ⊢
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
      have hfit := nodeParts_fit_of_counted hr1 hn (hcnt x (List.mem_of_getElem? hx))
      step with operand_count_spec hr1 hn (fun _ => hfit) as ⟨c, hc⟩
      by_cases hgt : c > plan.bound.LARGEST
      · simp only [hgt, ↓reduceIte, spec_ok]
        have hgt' : x.1.operandCount > largest := by
          have := LARGEST_val; scalar_tac
        constructor
        · intro h; exact absurd h (by simp)
        · intro h
          have := h x (List.mem_of_getElem? hx)
          omega
      · simp only [hgt, ↓reduceIte]
        have hle : x.1.operandCount ≤ largest := by
          have := LARGEST_val; scalar_tac
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        intro y hy
        rw [hi1, List.take_add_one, hx] at hy
        simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hy
        rcases hy with h | rfl
        · exact hinv y h
        · exact hle
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = ls.length := by
        have : ¬ i.val < occs.val.length := fun h => hlt ((slice_len_lt occs i).mpr h)
        omega
      rw [this, List.take_length] at hinv
      exact ⟨fun _ => hinv, fun _ => trivial⟩
  · exact ⟨by simp, by simp⟩

/-- Every annotation of the roots of the definition has a length at most `longest`. -/
theorem roots_short_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hin : PlanInputs rp ra P A) (d : Usize) (dl : Nat)
    (D : Definition) (hd : NatRep d dl) (hD : P.definitions[dl]? = some D) :
    plan.bound.roots_short rp ra d ⦃ r =>
      r = true ↔ ∀ x ∈ D.roots A dl, Ann.Within longest x.2 ⦄ := by
  unfold plan.bound.roots_short
  obtain ⟨hprog, hwp, hann, hwa, hrep, harep⟩ := hin
  have hroots := roots_of_spec rp ra P A ⟨hprog, hwp, hann, hwa, hrep, harep⟩ d dl D hd hD
  obtain ⟨roots, hr, hrr⟩ := Lemma.Proofs.spec_imp_exists hroots
  rw [hr]
  simp only [bind_ok]
  unfold plan.bound.roots_short_loop plan.bound.roots_short_loop.body
  have hlen : roots.val.length = (D.rootsOf A dl).length := hrr.length_eq
  apply loop.spec_decr_nat
    (measure := fun (i : Usize) => (D.rootsOf A dl).length - i.val)
    (inv := fun i => i.val ≤ (D.rootsOf A dl).length ∧
      ∀ x ∈ (D.rootsOf A dl).take i.val, Ann.Within longest x.2.2)
  · intro i ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    simp only [alloc.vec.Vec.index_slice_index]
    by_cases hlt : i < alloc.vec.Vec.len roots
    · simp only [hlt, ↓reduceIte]
      have hi' : i.val < (D.rootsOf A dl).length := by
        have := (vec_len_lt roots i).mp hlt; omega
      obtain ⟨x, hx⟩ : ∃ x, (D.rootsOf A dl)[i.val]? = some x := ⟨(D.rootsOf A dl)[i.val], by simp [hi']⟩
      obtain ⟨o, ho, hro⟩ := forall₂_getElem?' hrr hx
      rw [vec_idx i ho]
      simp only [bind_ok]
      have hw := within_spec ra hwa plan.bound.LONGEST o.ann x.2.2 hro.2
      step with hw as ⟨b, hb⟩
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        intro y hy
        rw [hi1, List.take_add_one, hx] at hy
        simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hy
        rcases hy with h | rfl
        · exact hinv y h
        · rw [← LONGEST_val]; exact hb.mp hbt
      · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok]
        have hnw : ¬ Ann.Within plan.bound.LONGEST.val x.2.2 := fun h => hbt (hb.mpr h)
        rw [LONGEST_val] at hnw
        constructor
        · intro h; exact absurd h (by simp)
        · intro h
          apply hnw
          apply h
          unfold Definition.roots
          exact List.mem_map.mpr ⟨x, List.mem_of_getElem? hx, rfl⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = (D.rootsOf A dl).length := by
        have : ¬ i.val < roots.val.length := fun h => hlt ((vec_len_lt roots i).mpr h)
        omega
      rw [this, List.take_length] at hinv
      constructor
      · intro _ y hy
        unfold Definition.roots at hy
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact hinv z hz
      · intro _; trivial
  · exact ⟨by simp, by simp⟩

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

/-- The Lean proposition that one definition is too large. -/
def DefTooLarge (A : Annotations) (d : Nat) (D : Definition) : Prop :=
  largest < D.members.length ∨
     (∃ t ∈ D.tables, largest < t.rows.length) ∨
     (∃ o ∈ D.occs A d 0, largest < o.1.operandCount) ∨
     (∃ r ∈ D.roots A d, ¬ Ann.Within longest r.2)

/-- `definition_too_large`. -/
theorem definition_too_large_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hin : PlanInputs rp ra P A)
    (occs : Slice plan.occurrences.Occurrence) (d : Usize) (dl : Nat) (D : Definition)
    (hd : NatRep d dl) (hD : P.definitions[dl]? = some D)
    (hocc : List.Forall₂ (OccurrenceRep rp ra) occs.val (D.occs A dl 0)) :
    plan.bound.definition_too_large rp ra occs d ⦃ r => r = true ↔ DefTooLarge A dl D ⦄ := by
  have hin' := hin
  obtain ⟨hprog, hwp, hann, hwa, hrep, harep⟩ := hin
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hprog hd hD
  have hcnt : ∀ x ∈ D.occs A dl 0, x.1.parts.length < nameLimit := by
    intro x hx
    obtain ⟨_, _, _, _, _, _, hcE, _⟩ := hrep.2.2.1
    exact (hcE x.1 (occs_hasExpr P A dl D 0 hD x hx)).1
  unfold plan.bound.definition_too_large
  simp only [alloc.vec.Vec.index_slice_index]
  rw [vec_idx d hrd]
  simp only [bind_ok]
  unfold DefTooLarge
  by_cases hm : alloc.vec.Vec.len rd.members > plan.bound.LARGEST
  · simp only [hm, ↓reduceIte, spec_ok]
    have : D.members.length > largest := by
      have := alloc.vec.Vec.len_val rd.members
      have := LARGEST_val
      have := hdr.1.length_eq
      scalar_tac
    exact ⟨fun _ => Or.inl this, fun _ => trivial⟩
  · simp only [hm, ↓reduceIte]
    have hm' : D.members.length ≤ largest := by
      have := alloc.vec.Vec.len_val rd.members
      have := LARGEST_val
      have := hdr.1.length_eq
      scalar_tac
    step with tables_small_spec rp d rd D hrd hdr as ⟨b, hb⟩
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte]
      step with operands_small_spec rp ra occs (D.occs A dl 0) hocc hcnt as ⟨b1, hb1⟩
      by_cases hb1t : b1 = true
      · simp only [hb1t, ↓reduceIte]
        step with roots_short_spec rp ra P A hin' d dl D hd hD as ⟨b2, hb2⟩
        simp only [decide_eq_true_eq]
        have ht := hb.mp hbt
        have ho := hb1.mp hb1t
        constructor
        · intro h2
          right; right; right
          by_contra hcon
          push Not at hcon
          exact h2 (hb2.mpr hcon)
        · rintro (h | ⟨t, htm, h⟩ | ⟨o, hom, h⟩ | ⟨r, hrm, h⟩)
          · omega
          · exact absurd (ht t htm) (by omega)
          · exact absurd (ho o hom) (by omega)
          · intro hb2t; exact h ((hb2.mp hb2t) r hrm)
      · simp only [hb1t, Bool.false_eq_true, ↓reduceIte, spec_ok]
        refine ⟨fun _ => Or.inr (Or.inr (Or.inl ?_)), fun _ => trivial⟩
        by_contra hcon
        push Not at hcon
        exact hb1t (hb1.mpr hcon)
    · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨fun _ => Or.inr (Or.inl ?_), fun _ => trivial⟩
      by_contra hcon
      push Not at hcon
      exact hbt (hb.mpr hcon)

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

/-- The loop over the definitions of `too_large`. -/
theorem too_large_loop_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hin : PlanInputs rp ra P A)
    (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence))
    (hocc : ∀ q, q < rp.definitions.val.length → ∃ v2, occs.val[q]? = some v2 ∧
      List.Forall₂ (OccurrenceRep rp ra) v2.val (occsAt P A q)) :
    plan.bound.too_large_loop rp.exprs rp.definitions rp.measures rp.root ra occs 0#usize ⦃ r =>
      r = true ↔ (∃ d D, P.definitions[d]? = some D ∧ DefTooLarge A d D) ∨
        indexLimit < P.indexPairs A ⦄ := by
  have hin' := hin
  obtain ⟨hprog, hwp, hann, hwa, hrep, harep⟩ := hin
  have hpl : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  unfold plan.bound.too_large_loop plan.bound.too_large_loop.body
  apply loop.spec_decr_nat
    (measure := fun (d : Usize) => rp.definitions.val.length - d.val)
    (inv := fun d => d.val ≤ rp.definitions.val.length ∧
      ∀ q, q < d.val → ∀ D, P.definitions[q]? = some D → ¬ DefTooLarge A q D)
  · intro d ⟨hd, hinv⟩
    simp only at hd hinv ⊢
    by_cases hlt : d < alloc.vec.Vec.len rp.definitions
    · simp only [hlt, ↓reduceIte]
      have hd' : d.val < rp.definitions.val.length := (vec_len_lt rp.definitions d).mp hlt
      have hdP : d.val < P.definitions.length := by omega
      obtain ⟨D, hD⟩ : ∃ D, P.definitions[d.val]? = some D := ⟨P.definitions[d.val], by simp [hdP]⟩
      obtain ⟨v2, hv2, hrepo⟩ := hocc d.val hd'
      rw [slice_at d hv2]
      simp only [bind_ok]
      have hocc2 : List.Forall₂ (OccurrenceRep rp ra) (alloc.vec.Vec.deref v2).val (D.occs A d.val 0) := by
        simp only [Lemma.Proofs.deref_val]
        unfold occsAt at hrepo
        rw [hD] at hrepo
        exact hrepo
      have hdn : NatRep d d.val := ⟨rfl, by
        have := hrep.2.2.1.1; unfold nameLimit at *; omega⟩
      step with definition_too_large_spec rp ra P A hin' (alloc.vec.Vec.deref v2) d d.val D hdn hD
        hocc2 as ⟨b, hb⟩
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte, spec_ok]
        exact ⟨fun _ => Or.inl ⟨d.val, D, hD, hb.mp hbt⟩, fun _ => trivial⟩
      · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
        step as ⟨d1, hd1⟩
        refine ⟨by omega, ?_, by omega⟩
        intro q hq D' hD'
        rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : q < d.val + 1) with h | h
        · exact hinv q h D' hD'
        · subst h; rw [hD] at hD'; cases hD'; exact fun h => hbt (hb.mpr h)
    · simp only [hlt, ↓reduceIte]
      step with index_pairs_spec rp ra hwa occs (occsAt P A) hocc as ⟨v, hv⟩
      have hcap : indexLimit < planCap := by unfold indexLimit planCap; omega
      have hlim := INDEX_LIMIT_val
      have hip := indexPairs_eq P A
      rw [← hpl] at hip
      constructor
      · intro h
        right
        have h' : v.val > plan.bound.INDEX_LIMIT.val := by simpa using h
        rw [hip]
        rw [hv, hlim] at h'
        omega
      · rintro (⟨q, D, hD, hq⟩ | h)
        · have hdl : d.val = rp.definitions.val.length := by
            have : ¬ d.val < rp.definitions.val.length :=
              fun h => hlt ((vec_len_lt rp.definitions d).mpr h)
            omega
          exact absurd hq (hinv q (by have := (List.getElem?_eq_some_iff.mp hD).1; omega) D hD)
        · rw [hip] at h
          have : v.val > plan.bound.INDEX_LIMIT.val := by
            rw [hv, hlim]
            omega
          simpa using this
  · exact ⟨by simp, by simp⟩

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

/-- `too_large`. -/
theorem Decide.tooLarge_proof : Decide.tooLarge := by
  intro rp ra P A occs hin hocc
  have hin' := hin
  obtain ⟨hprog, hwp, hann, hwa, hrep, harep⟩ := hin
  have hpl : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  have hml : rp.measures.val.length = P.measures.length := hprog.2.1.length_eq
  have hocc' : ∀ q, q < rp.definitions.val.length → ∃ v2, occs.val[q]? = some v2 ∧
      List.Forall₂ (OccurrenceRep rp ra) v2.val (occsAt P A q) := by
    intro q hq
    have hq' : q < P.definitions.length := by omega
    obtain ⟨D, hD⟩ : ∃ D, P.definitions[q]? = some D := ⟨P.definitions[q], by simp [hq']⟩
    have hz : P.definitions.zipIdx[q]? = some (D, q) := by simp [hD]
    obtain ⟨v2, hv2, hr⟩ := forall₂_getElem?' hocc hz
    refine ⟨v2, hv2, ?_⟩
    unfold occsAt
    rw [hD]
    exact hr
  apply PremDecides_of_spec
  unfold plan.bound.too_large TooLarge
  have hL := LARGEST_val
  have hlen1 := alloc.vec.Vec.len_val rp.definitions
  have hlen2 := alloc.vec.Vec.len_val rp.measures
  by_cases h1 : alloc.vec.Vec.len rp.definitions > plan.bound.LARGEST
  · simp only [h1, ↓reduceIte, spec_ok]
    have : largest < P.definitions.length := by scalar_tac
    exact ⟨fun _ => Or.inl this, fun _ => trivial⟩
  · simp only [h1, ↓reduceIte]
    have h1' : P.definitions.length ≤ largest := by scalar_tac
    by_cases h2 : alloc.vec.Vec.len rp.measures > plan.bound.LARGEST
    · simp only [h2, ↓reduceIte, spec_ok]
      have : largest < P.measures.length := by scalar_tac
      exact ⟨fun _ => Or.inr (Or.inl this), fun _ => trivial⟩
    · simp only [h2, ↓reduceIte]
      have h2' : P.measures.length ≤ largest := by scalar_tac
      step with counts_spec rp ra occs (occsAt P A) hocc' as ⟨ex, sc, hcnt1, hcnt2⟩
      simp only [lift, bind_ok]
      rw [hpl] at hcnt1 hcnt2
      have hs1 := sum_zipIdx_occs P A (fun l => l.length)
      have hs2 := sum_zipIdx_occs P A (fun l => (l.filter fun x => x.1.bodyOp?.isSome).length)
      unfold tlCount at hcnt1
      unfold tlBodies at hcnt2
      have hcast : ∀ x : Usize, (UScalar.cast UScalarTy.U128 x).val = x.val := cast_usize_u128
      have hcap : largest < planCap := by unfold largest planCap; omega
      by_cases h3 : ex > UScalar.cast UScalarTy.U128 plan.bound.LARGEST
      · simp only [h3, ↓reduceIte, spec_ok]
        have : largest < ((P.definitions.zipIdx).map fun p => (p.1.occs A p.2 0).length).sum := by
          have h3' : ex.val > largest := by have := hcast plan.bound.LARGEST; scalar_tac
          rw [hs1]
          omega
        exact ⟨fun _ => Or.inr (Or.inr (Or.inl this)), fun _ => trivial⟩
      · simp only [h3, ↓reduceIte]
        have h3' : ¬ largest < ((P.definitions.zipIdx).map fun p => (p.1.occs A p.2 0).length).sum := by
          have : ex.val ≤ largest := by have := hcast plan.bound.LARGEST; scalar_tac
          rw [hs1]
          omega
        by_cases h4 : sc > UScalar.cast UScalarTy.U128 plan.bound.LARGEST
        · simp only [h4, ↓reduceIte, spec_ok]
          have : largest < ((P.definitions.zipIdx).map fun p =>
              ((p.1.occs A p.2 0).filter fun o => o.1.bodyOp?.isSome).length).sum := by
            have h4' : sc.val > largest := by have := hcast plan.bound.LARGEST; scalar_tac
            rw [hs2]
            omega
          exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inl this))), fun _ => trivial⟩
        · simp only [h4, ↓reduceIte]
          have h4' : ¬ largest < ((P.definitions.zipIdx).map fun p =>
              ((p.1.occs A p.2 0).filter fun o => o.1.bodyOp?.isSome).length).sum := by
            have : sc.val ≤ largest := by have := hcast plan.bound.LARGEST; scalar_tac
            rw [hs2]
            omega
          step with too_large_loop_spec rp ra P A hin' occs hocc' as ⟨b, hb⟩
          constructor
          · intro hbt
            exact Or.inr (Or.inr (Or.inr (Or.inr (hb.mp hbt))))
          · rintro (h | h | h | h | h)
            · omega
            · omega
            · exact absurd h h3'
            · exact absurd h h4'
            · exact hb.mpr h

/-- `steps_hold`. -/
theorem Decide.stepsHold_proof : Decide.stepsHold := by
  intro b rl L B hrep hb
  apply PremDecides_of_spec
  unfold plan.bound.steps_hold
  simp only [lift, bind_ok]
  have hsteps : rl.steps.val = L.steps := hrep.1.1
  have hlt : L.steps < nameLimit := hrep.1.2
  have hcast : ∀ x : Usize, (UScalar.cast UScalarTy.U128 x).val = x.val := cast_usize_u128
  have hl := LONGEST_val
  have hcap : longest < planCap := by unfold longest planCap; omega
  have hcap2 : nameLimit < planCap := by unfold nameLimit planCap; omega
  have hb' : b.val = min B planCap := hb
  have c1 := hcast rl.steps
  have c2 := hcast plan.bound.LONGEST
  by_cases h1 : b ≤ UScalar.cast UScalarTy.U128 rl.steps
  · simp only [h1, ↓reduceIte, spec_ok]
    have h1' : b.val ≤ L.steps := by scalar_tac
    have hB : B ≤ L.steps := by omega
    by_cases h2 : b ≤ UScalar.cast UScalarTy.U128 plan.bound.LONGEST
    · simp only [h2, decide_true]
      have h2' : b.val ≤ longest := by scalar_tac
      exact ⟨fun _ => ⟨hB, by omega⟩, fun _ => trivial⟩
    · simp only [h2, decide_false]
      have h2' : ¬ b.val ≤ longest := by scalar_tac
      constructor
      · intro h; exact absurd h (by simp)
      · rintro ⟨-, h⟩; omega
  · simp only [h1, ↓reduceIte, spec_ok]
    have h1' : ¬ b.val ≤ L.steps := by scalar_tac
    constructor
    · intro h; exact absurd h (by simp)
    · rintro ⟨h, -⟩; omega

end Lemma.Link
