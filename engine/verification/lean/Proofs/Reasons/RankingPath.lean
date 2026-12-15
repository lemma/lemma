module
public import Proofs.Reasons.RankingFrom
public import Proofs.Reasons.RankingKids

/-! The items of the walk of `rank_paths` (`engine/src/core/plan/ranking_reasons.rs`): the copy of a path, and
the node of the walk that stands for a position `RPos`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem rr_copy_path_loop (s : Slice Usize) (out : alloc.vec.Vec Usize) (i : Usize)
    (hi : i.val ≤ s.val.length) (ho : out.val = s.val.take i.val) :
    plan.ranking_reasons.copy_path_loop s out i ⦃ r => r.val = s.val ⦄ := by
  unfold plan.ranking_reasons.copy_path_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => s.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ s.val.length ∧ q.1.val = s.val.take q.2.val)
  · rintro ⟨o, j⟩ ⟨hj, he⟩
    simp only at hj he ⊢
    unfold plan.ranking_reasons.copy_path_loop.body
    by_cases hlt : j.val < s.val.length
    · have hlt' : j < Slice.len s := (slice_len_lt s j).mpr hlt
      simp only [hlt', ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, s.val[j.val]? = some p := ⟨_, List.getElem?_eq_getElem hlt⟩
      rw [slice_at j hp]
      simp only [bind_ok]
      have hcap : o.val.length < Usize.max := by
        have := s.property
        have : o.val.length = j.val := by rw [he]; simp; omega
        omega
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, he, hj1, List.take_add_one, hp]
      simp
    · have hlt' : ¬ j < Slice.len s := fun h => hlt ((slice_len_lt s j).mp h)
      simp only [hlt', ↓reduceIte, spec_ok]
      rw [he, List.take_of_length_le (by omega)]
  · exact ⟨hi, ho⟩

/-- `copy_path` copies the path. -/
theorem rr_copy_path (s : Slice Usize) :
    plan.ranking_reasons.copy_path s ⦃ r => r.val = s.val ⦄ := by
  unfold plan.ranking_reasons.copy_path
  exact rr_copy_path_loop s _ 0#usize (by simp) (by simp [alloc.vec.Vec.new])

/-- The node of the walk stands for the position of the Lean: its item for the expression, the
evidence, and a tree of its shape, the scope and the operands; its path and its bit of the names. The positions
have at most `nameLimit` nodes and binders and operands and path together. -/
def WRep (P : Program) (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (w : plan.ranking_reasons.Walked) (p : RPos) : Prop :=
  RkItemRep P rp ra w.item ⟨p.e, p.Γ, p.ops, p.a, p.t⟩ ∧ w.path.val.map (·.val) = p.path ∧
    w.named = p.named

/-- The binders, the operands and the path of the position, with the nodes of its evidence, are at
most `S`. -/
def RPos.Within (S : Nat) (p : RPos) : Prop :=
  p.Γ.binders.length + p.t.size ≤ S ∧ p.ops.length + p.t.size ≤ S ∧ p.path.length + p.t.size ≤ S

end Lemma.Link
