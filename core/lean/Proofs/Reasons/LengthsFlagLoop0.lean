module
public import Proofs.Reasons.LengthsFlagTrail
public import Proofs.Reasons.TypingNoTypeBase

/-! `FlagLengths`: `reachable_loop0` collects the chain of a position. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

theorem reachable_loop0_spec (rp : ir.program.Program) (e0 : Expr)
    (nodes : Slice plan.lengths_reasons.Walked) (k0 : Usize) (e : Expr) (ns ch : List Nat)
    (h : Trail rp nodes.val e0 k0.val e ns ch) :
    Spec' (plan.lengths_reasons.reachable_loop0 nodes (alloc.vec.Vec.new Usize) k0)
      (fun r => r.val.map (·.val) = ch) := by
  unfold plan.lengths_reasons.reachable_loop0
  apply loop_spec' (measure := fun (q : alloc.vec.Vec Usize × Usize) => q.2.val)
    (inv := fun q => ∃ e' ns' ch', Trail rp nodes.val e0 q.2.val e' ns' ch' ∧
      q.1.val.map (·.val) ++ ch' = ch)
    (post := fun r : alloc.vec.Vec Usize => r.val.map (·.val) = ch)
  · rintro ⟨chain, k⟩ ⟨e', ns', ch', ht, hc⟩
    simp only at ht hc ⊢
    unfold plan.lengths_reasons.reachable_loop0.body
    by_cases hk : k > 0#usize
    · simp only [hk, ↓reduceIte]
      have hk' : 0 < k.val := by scalar_tac
      rcases ht.cases' with ⟨h0, -⟩ | ⟨w, pj, pe, ns'', ch'', hw, hj, hpar, hlt, hp, hpart, he, hns, hch⟩
      · omega
      · subst hch
        have hlen : chain.val.length < Usize.max := by
          have h1 := congrArg List.length hc
          simp only [List.length_append, List.length_map, List.length_cons] at h1
          have h2 := h.length_le
          have h3 : k0.val ≤ Usize.max := by scalar_tac
          omega
        refine Spec'.bind (Spec'.push chain k hlen) ?_
        intro chain1 hchain1
        rw [slice_at k hw]
        simp only [bind_ok]
        refine Spec'.of_ok ⟨⟨pe, ns'', ch'', ?_, ?_⟩, ?_⟩
        · show Trail rp nodes.val e0 w.parent.val pe ns'' ch''
          rw [hpar]; exact hp
        · show chain1.val.map (·.val) ++ ch'' = ch
          rw [hchain1, List.map_append]
          simpa using hc
        · show w.parent.val < k.val
          omega
    · simp only [hk, ↓reduceIte]
      have hk' : k.val = 0 := by scalar_tac
      rcases ht.cases' with ⟨-, -, -, hch⟩ | ⟨w, pj, pe, ns'', ch'', hw, hj, hpar, hlt, hp, hpart, he, hns, hch⟩
      · subst hch
        exact Spec'.of_ok (by simpa using hc)
      · omega
  · exact ⟨e, ns, ch, h, by simp [alloc.vec.Vec.new]⟩

end Lemma.Link
