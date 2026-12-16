module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q19Pop

/-! `plan::room` (`query_room`), the walk of `walk_root`: every occurrence has its segment
(`SegOK`), by induction on its expression: the children one after the other, then the pop. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program) [policy : ReadPolicy P]
  (A : Annotations) (N : Nat) (reg : Bool) (n : Nat) (M : Nat → Nat → Nat) (e1 mm : Nat)
  (E0 : Env)

theorem chain_last_mem {anc : List Expr} {a b : Expr}
    (h : (anc ++ [a] ++ [b]).IsChain (fun x y => y ∈ x.parts)) : b ∈ a.parts := by
  rw [List.isChain_append] at h
  exact h.2.2 a (by simp) b (by simp)

/-- The children of the item, one after the other, given the segment of each child. -/
theorem mid_run (hin : BudgetInputs rp ra P A) (w : plan.room.Walk)
    (hw : WalkRep ra P A N reg M e1 mm w) (d : Usize) (anc : List Expr) (o : Occ) (X : FoldsN)
    (s0 : WS) (pre : List plan.room.Visit) (V : plan.room.Visit) (post : plan.room.Folds → Prop)
    (hkid : ∀ c : Occ, c.e ∈ o.e.parts → SegOK rp ra P A N reg n M e1 mm E0 w d c)
    (hend : ∀ t : WS, MidI rp ra P A N reg n M e1 mm E0 anc o X s0 pre V V.count.val t →
      loop (WB rp ra w d) t.tup ⦃ post ⦄) :
    ∀ m j (s : WS), V.count.val - j = m →
      MidI rp ra P A N reg n M e1 mm E0 anc o X s0 pre V j s → loop (WB rp ra w d) s.tup ⦃ post ⦄ := by
  intro m
  induction m with
  | zero =>
    intro j s hm hM
    have hj : j = V.count.val := by have := hM.jle; omega
    subst hj
    exact hend s hM
  | succ m ih =>
    intro j s hm hM
    have hj : j < V.count.val := by omega
    apply loop_cont _ _ post _ (down_spec rp ra P A N reg n M e1 mm E0 hin w hw.reg d anc o X s0 pre
      V j s hM hj)
    rintro y ⟨t, rfl, c, V2, g, hFr, hback⟩
    exact hkid c (chain_last_mem hFr.chain) _ _ t _ _ post hFr
      (fun t' hp => ih (j + 1) t' (by omega) (hback t' hp))

/-- Every occurrence of an expression smaller than `k` has its segment. -/
theorem seg_lt (hin : BudgetInputs rp ra P A) (w : plan.room.Walk)
    (hw : WalkRep ra P A N reg M e1 mm w) (d : Usize)
    (henv : EnvRep rp ra P N ⟨rp, ra, w.rows, d, w.low, w.row, w.arg⟩ E0) (k : Nat) :
    ∀ o : Occ, SizeOf.sizeOf o.e < k → SegOK rp ra P A N reg n M e1 mm E0 w d o := by
  induction k with
  | zero => intro o h; omega
  | succ k ih =>
    intro o ho anc X s pre V post hF hk
    have hM := fresh_mid rp ra P A N reg n M e1 mm E0 anc o X s pre V hF
    refine mid_run rp ra P A N reg n M e1 mm E0 hin w hw d anc o X s pre V post
      (fun c hc => ih c (by have := Expr.sizeOf_lt_of_mem_parts hc; omega)) ?_ (V.count.val - 0) 0 s
      rfl hM
    intro t hMt
    apply loop_cont _ _ post _ (pop_spec rp ra P A N reg n M e1 mm E0 hin w hw d henv anc o X s pre
      V t hMt)
    rintro y ⟨t', rfl, hP⟩
    exact hk t' hP

theorem seg_all (hin : BudgetInputs rp ra P A) (w : plan.room.Walk)
    (hw : WalkRep ra P A N reg M e1 mm w) (d : Usize)
    (henv : EnvRep rp ra P N ⟨rp, ra, w.rows, d, w.low, w.row, w.arg⟩ E0) (o : Occ) :
    SegOK rp ra P A N reg n M e1 mm E0 w d o :=
  seg_lt rp ra P A N reg n M e1 mm E0 hin w hw d henv _ o (Nat.lt_succ_self _)

end Lemma.Link.RoomQ
