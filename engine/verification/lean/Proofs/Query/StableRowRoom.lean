module
public import Proofs.Query.StableRowCaps

/-! A conservative numerical bound suffices to check the original work premise. -/

@[expose] public section
namespace Lemma.Ir.RowFork
open Lemma.Link Lemma.Link.QueryContract Lemma.Size

theorem rounds_bound {C : Caps} {e q t P N W K Q : Nat}
    (i : C.insts ≤ 2) (l : C.len = 0) (lists : C.lists = 1) (elts : C.elems ≤ 11)
    (keys : C.keys = 0) (tree : C.tree = 0) (units : C.units = 0)
    (parts : e ≤ 3) (path : q ≤ 1) (value : t = 0) (places : P ≤ 9)
    (runs : N ≤ 8^9 * 29) (width : W ≤ 2) (cost : K = 0) (asks : Q ≤ 81) :
    roundAdds C e q t P N W K Q ≤ 2^44 := by
  have met : metLen W K ≤ 27 := by unfold metLen; omega
  have run : runLen C e P N ≤ 2^36 := by
    simp only [runLen,astepLen,keyedLen,overLen,l,Nat.zero_mul]
    omega
  have step : stepAdds C e q t P N W K ≤ 2^37 := by
    simp only [stepAdds,advanceLen,computeLen,namedLen,stepOfLen,givenRules,ruleLen,
      keyRules,keyReads,elementRules,unitWays,l,keys,units,lists,Nat.mul_zero,Nat.zero_mul]
    omega
  unfold roundAdds
  have first := Nat.mul_le_mul (Nat.mul_le_mul_left 3 places) step
  have second := Nat.mul_le_mul places met
  have third := Nat.mul_le_mul asks run
  omega

theorem rounds {n : Nat} (small : n ≤ 62) :
    roundsCost (context n) (wide n) (start n) ≤ 2^44 :=
  rounds_bound (C := capsOf (context n) (wide n) (start n))
    (forms n) (lengths n) rfl (elems n) (keys n) (value_sizes n).1 (value_sizes n).2.2
    (parts small) (request_paths n) (value_sizes n).1 (slots_bound n).2
    (runs n) (width n) (cost n) (asks n)

theorem old_bound {n : Nat} (small : n ≤ 62) :
    wideningCost (context n) (place n) ≤ 2^45 := by
  simp only [wideningCost,traversalCost,show (context n).prog = program n from rfl,
    show (context n).ann = annotations n from rfl,show (place n).frame.start = start n from rfl,
    show (context n).widening (annotations n) = wide n from rfl,units,length,closeAdds,
    walkAdds,readsAdds,ite_true,Nat.add_zero,Nat.mul_one,(value_sizes n).1]
  have count := (counts n).1
  have extra := sites n
  have scale := Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.add_le_add count extra))
    (show n+2+1 ≤ 65 by omega)
  have := (slots_bound n).2
  have := rounds small
  omega

theorem old_room {n : Nat} (small : n ≤ 62) :
    64 * (totalWork (context n) + wideningCost (context n) (place n)) < 2 ^ 64 := by
  have := old_bound small
  have := total_cost n
  omega

end Lemma.Ir.RowFork
