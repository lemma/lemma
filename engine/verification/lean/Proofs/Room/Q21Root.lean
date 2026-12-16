module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q20Seg

/-! `plan::room` (`query_room`), `walk_root`: the occurrences of a root (`occO`, `Room.occWF`)
folded into `out`; `out.root` is the `rrOne` and the families of the root. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) [policy : ReadPolicy P] (A : Annotations) (N : Nat) (n : Nat) (M : Nat → Nat → Nat) (e1 mm : Nat)

theorem walk_root_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations} {reg : Bool}
    (hin : BudgetInputs rp ra P A) (w : plan.room.Walk) (hw : WalkRep ra P A N reg M e1 mm w)
    (hwp : w.program = rp) (d : Usize) (E0 : Env)
    (henv : EnvRep rp ra P N ⟨rp, ra, w.rows, d, w.low, w.row, w.arg⟩ E0) (hE0 : E0.ops = [])
    (root : plan.occurrences.Occurrence) (o : Occ) (hk : KRep rp ra root o) (hhas : P.HasExpr o.e)
    (hW : o.W = E0) (hC : o.C = E0) (habs : o.abs = []) (hprod : o.prod = false)
    (out : plan.room.Folds) (X : FoldsN) (hX : FoldsRep P out n X) :
    plan.room.walk_root w d root out ⦃ r =>
      FoldsRep P r n (stepL P A N reg n M e1 mm X (occO P A N reg o)) ∧
      r.root.val = cl (o.rrOne P A N + (cnt P A N o.W o.e o.a).fa) ⦄ := by
  have hrep : Walkable P := hin.2.2.2.2.1
  have hword : 4294967295 ≤ Usize.max := by scalar_tac
  subst hwp
  have hann := hw.ann
  subst hann
  have hreg := hw.reg
  subst hreg
  have hpl : o.e.parts.length ≤ Usize.max := by have := hasExpr_parts_28 hrep hhas; omega
  have hcl : (kidOccs P A N w.reg o).length ≤ 2 ^ 28 := kidOccs_length_le P A N w.reg hrep o hhas
  unfold plan.room.walk_root
  apply spec_bind (kids_of_spec P A N w.reg hin root o hk hpl)
  intro first hfirst
  step with extend_occ_spec (alloc.vec.Vec.new plan.occurrences.Occurrence)
    (alloc.vec.Vec.deref first) (by rw [deref_val, hfirst.length_eq]; simp; omega) as ⟨kids, hkids⟩
  rw [deref_val] at hkids
  simp [alloc.vec.Vec.new] at hkids
  step as ⟨stack, hstack⟩
  simp [alloc.vec.Vec.new] at hstack
  let V0 : plan.room.Visit := ⟨root, 0#usize, alloc.vec.Vec.len first, 0#usize, 0#usize, false,
    0#usize, false⟩
  let s : WS := ⟨out, alloc.vec.Vec.new plan.room.Cnt, alloc.vec.Vec.new plan.room.Cnt,
    alloc.vec.Vec.new plan.room.Abs, alloc.vec.Vec.new plan.room.Abs, kids,
    alloc.vec.Vec.new plan.room.Cnt, alloc.vec.Vec.new plan.room.Cnt, stack, 1#usize⟩
  change loop (WB w.program w.annotations w d) s.tup ⦃ _ ⦄
  have hlen : (alloc.vec.Vec.len first).val = (kidOccs P A N w.reg o).length := by
    rw [alloc.vec.Vec.len_val]; exact hfirst.length_eq
  have hF : FreshI w.program w.annotations P A N w.reg n E0 [] o X s [] V0 := by
    refine ⟨by simp [s, hstack, V0], by simp [s, hstack], by simp [s, hstack], by simp [s], hk,
      hhas, hlen, rfl, rfl, by rw [hprod], by simp [s, V0], by simp [s], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by simp [s], by simp [s], by simp [s], by simp [s], ?_, by simp [s, pathSlots], by simp, by simp, hX,
      by simp [s], ?_⟩
    · simp only [s, V0, hkids]; rw [hlen, hfirst.length_eq]; simp
    · simp only [s, V0, hkids]; simpa using hfirst
    · rw [hW]
    · rw [hC]
    · simp only [s]; rw [hW, hE0]; exact List.Forall₂.nil
    · simp only [s]; rw [hC, hE0]; exact List.Forall₂.nil
    · simp only [s]; rw [habs]; exact List.Forall₂.nil
    · simp only [s, hkids]; rw [hfirst.length_eq]
      simpa [pathSlots] using kidOccs_len_parts P A N w.reg o
    · exact (hrep.1).imp_right fun hn => hn.scopes o.e hhas
  apply seg_all w.program w.annotations P A N w.reg n M e1 mm E0 hin w hw d henv o [] X s [] V0 _ hF
  intro t hP
  have ht0 : t.top.val = 0 := by have := hP.top; simp [s] at this; omega
  obtain ⟨hv1, hv2, hroot⟩ := hP.root0 ht0
  unfold loop
  simp only [WB, WS.tup]
  unfold plan.room.walk_root_loop0.body
  have hnt : ¬ t.top > 0#usize := by scalar_tac
  simp only [hnt, ↓reduceIte, bind_ok]
  exact (spec_ok _).mpr ⟨hP.folds, hroot⟩

end Lemma.Link.RoomQ
