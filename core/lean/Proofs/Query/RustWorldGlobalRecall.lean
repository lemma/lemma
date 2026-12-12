module
public import Proofs.Query.RustWorldGlobalBase
public import Proofs.Query.RustWorldEnsure

/-! Part C9d of goal 5: `World::recall` and `World::rep` (`world.rs`) as the functions of the walk
use them: besides the exact record of `recall_spec`, the world keeps what `ensure` relies on
(`Stp`), and an `Err` names the place itself, which is not finished (`Unfin`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-- Setting a place finished keeps what `ensure` relies on. -/
theorem keeps_finish (W : eval.query.world.World) (t : eval.query.table.PlaceTable) (i : Usize) :
    Keeps W { W with table := t, finished := W.finished.set i true } := by
  refine ⟨fun j hj => ?_, fun j c hj => hj, ⟨0, by simp⟩, rfl⟩
  show (alloc.vec.Vec.set W.finished i true).val[j]? = some true
  rw [alloc.vec.Vec.set_val_eq]
  by_cases h : i.val = j
  · subst h
    have : i.val < W.finished.val.length := (List.getElem?_eq_some_iff.mp hj).1
    simp [List.getElem?_set_self this]
  · rw [List.getElem?_set_ne h]
    exact hj

/-- What a call of `recall` gives: the world keeps what the walk keeps, the place is in the table,
the load grows by at most `recF g`, an `Ok` is the exact record of the place, and an `Err` names the
place, which is not finished. (`recall_walk` gives more: the record of an `Ok` is that of the place,
finished, in the world after it, `FinRec`.) -/
def RecallPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key) (g : Nat → Nat)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (p : eval.outcome.Place) (π : Place) {α : Type} (P : α → Prop)
    (q : core.result.Result α eval.outcome.Place × eval.query.world.World × eval.heap.Heap) :
    Prop :=
  ∃ ps', Stp nodes w wid T W heap ps q.2.1 q.2.2 ps' ∧ π ∈ ps' ∧
    load q.2.1 q.2.2 ps' ≤ recF g (load W heap ps) ∧
    (∀ r, q.1 = .Ok r → P r) ∧ (∀ e, q.1 = .Err e → e = p ∧ Unfin q.2.1 ps' π)

/-- The padding of `World::id` keeps the finished bits of the places before it. -/
theorem finished_padded {W W' : eval.query.world.World} {k : Nat} (h : Padded W W' k) {i : Nat}
    {b : Bool} (hi : W.finished.val[i]? = some b) : W'.finished.val[i]? = some b := by
  obtain ⟨t, c, s, f, wt, a, rfl, -, -, hf, -⟩ := h
  exact getElem?_of_prefix (by rw [hf]; exact List.prefix_append _ _) hi

/-- A grown world keeps the finished bits of the places before it. -/
theorem finished_grown {W W' : eval.query.world.World} (h : Grown W W') {i : Nat} {b : Bool}
    (hi : W.finished.val[i]? = some b) : W'.finished.val[i]? = some b := by
  obtain ⟨t, c, s, f, wt, a, r, rfl, -, -, hf, -⟩ := h
  exact getElem?_of_prefix hf hi

/-- **`World::recall`** in the walk: besides the record, the only place that it finishes is the
place itself, and it keeps the heap small (`CellsSmall`). -/
theorem recall_walk {nodes : List ir.program.Node} {w : World} {A : Annotations} {L : Limits}
    (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g) (hK : KidsSpec nodes g)
    (hwe : WfExprs nodes) {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π)
    (hroom : recF g (load W heap ps) + 2 ≤ Usize.max) :
    eval.query.world.World.recall W heap p ⦃ q => ∃ ps', Stp nodes w wid T W heap ps q.2.1 q.2.2 ps' ∧
      π ∈ ps' ∧ load q.2.1 q.2.2 ps' ≤ recF g (load W heap ps) ∧
      (∀ r, q.1 = .Ok r → ∃ a, RecordRep nodes q.2.2 ps' r a ∧ ARec.Rep w π a ∧
        FinRec nodes q.2.1 q.2.2 ps' π a) ∧
      (∀ e, q.1 = .Err e → e = p ∧ Unfin q.2.1 ps' π) ∧
      (∀ i : Nat, W.finished.val[i]? = some false → q.2.1.finished.val[i]? = some true →
        ps'[i]? = some π) ∧
      (CellsSmall heap → CellsSmall q.2.2) ⦄ := by
  unfold recF at hroom
  have hS := grows_stepF hg
  have hpl : ps.length ≤ load W heap ps := by unfold load; omega
  have hB := iterate_le_iterate hS (show 3 ≤ load W heap ps * (4 * (load W heap ps + 1)) + 6 by omega)
    (load W heap ps + 1)
  have h3 := iterate_three (g := g) (load W heap ps + 1)
  have hB3 : (stepF g)^[3] ((stepF g)^[load W heap ps * (4 * (load W heap ps + 1)) + 3] (load W heap ps + 1))
      = (stepF g)^[load W heap ps * (4 * (load W heap ps + 1)) + 6] (load W heap ps + 1) := by
    rw [← Function.iterate_add_apply,
      show 3 + (load W heap ps * (4 * (load W heap ps + 1)) + 3) = load W heap ps * (4 * (load W heap ps + 1)) + 6 by omega]
  have h3' := iterate_three (g := g)
    ((stepF g)^[load W heap ps * (4 * (load W heap ps + 1)) + 3] (load W heap ps + 1))
  have hle3 := le_iterate hS (load W heap ps * (4 * (load W heap ps + 1)) + 3) (load W heap ps + 1)
  have hle6 : (stepF g)^[load W heap ps * (4 * (load W heap ps + 1)) + 3] (load W heap ps + 1) ≤
      recF g (load W heap ps) :=
    iterate_le_iterate hS (by omega) _
  unfold eval.query.world.World.recall
  step with world_id_spec hwe hw h hp (by omega) as ⟨id, W1, ps1, hps1, hid, h1, hpad, hpre⟩
  have hL1 : load W1 heap ps1 ≤ load W heap ps + 1 := by
    have hps1l : ps1.length ≤ ps.length + 1 := by
      rcases hps1 with e | ⟨-, e⟩ <;> subst e <;> simp
    obtain ⟨t, cc, ss, ff, wt, aa, rfl, -⟩ := hpad
    show heap.cells.val.length + kidsSum heap heap.cells.val.length +
      W.renamer.memo.entries.val.length + ps1.length ≤ _
    unfold load
    omega
  have hst1 : Stp nodes w wid T W heap ps W1 heap ps1 := by
    obtain ⟨t, cc, ss, ff, wt, aa, rfl, -⟩ := _root_.id hpad
    exact ⟨heapExtends_refl _, hw, rfl, keepsR_padded hpad, rfl, rfl, hpre, h1⟩
  have hc1 : heap.cells.val.length + ps1.length ≤ load W1 heap ps1 := by unfold load; omega
  have hidl : id.val < ps1.length := (List.getElem?_eq_some_iff.mp hid).1
  have hmem : π ∈ ps1 := List.mem_of_getElem? hid
  have hfl : id.val < W1.finished.val.length := by rw [h1.finishedLen]; exact hidl
  obtain ⟨b, hb⟩ : ∃ b, W1.finished.val[id.val]? = some b := ⟨_, List.getElem?_eq_getElem hfl⟩
  rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hb, bind_ok]
  have hnd : ps1.Nodup := h1.table.2.1
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hcl : id.val < W1.canon.val.length := by rw [h1.canonLen]; exact hidl
    obtain ⟨o, ho⟩ : ∃ o, W1.canon.val[id.val]? = some o := ⟨_, List.getElem?_eq_getElem hcl⟩
    rw [(vec_index_usize_eq_ok_iff _ _ _).mpr ho, bind_ok]
    cases o with
    | none =>
      refine (spec_ok _).mpr ⟨ps1, hst1, hmem, (hL1.trans hle3).trans hle6, fun r e => ?_,
        fun e he => ?_, fun i h0 h1 => ?_, fun h => h⟩
      · cases e
      · injection he with he
        exact ⟨he.symm, unfin_of hnd hid hb⟩
      · rw [finished_padded hpad h0] at h1
        cases h1
    | some c =>
      dsimp only
      obtain ⟨π0, π', v, ks, hπ0, hπ', hv, -, -, -, -, -⟩ := h1.canon id.val c ho
      have hcl2 : c.val < W1.finished.val.length := by
        rw [h1.finishedLen]; exact (List.getElem?_eq_some_iff.mp hπ').1
      obtain ⟨b1, hb1⟩ : ∃ b, W1.finished.val[c.val]? = some b :=
        ⟨_, List.getElem?_eq_getElem hcl2⟩
      rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hb1, bind_ok]
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine (spec_ok _).mpr ⟨ps1, hst1, hmem, (hL1.trans hle3).trans hle6, fun r e => ?_,
          fun e he => ?_, fun i h0 h1 => ?_, fun h => h⟩
        · cases e
        · injection he with he
          exact ⟨he.symm, unfin_of hnd hid hb⟩
        · rw [finished_padded hpad h0] at h1
          cases h1
      · simp only [↓reduceIte]
        have hvS : v.val.length ≤ load W heap ps := by
          have h1 := h1.swapsLe id.val π v hid hv
          have h2 := placeRep_path_lt hw hp
          have h3 : heap.cells.val.length ≤ load W heap ps := by unfold load; omega
          omega
        have hk : v.val.length * (4 * load W1 heap ps1) + 3 ≤
            load W heap ps * (4 * (load W heap ps + 1)) + 3 := by
          have := Nat.mul_le_mul hvS (Nat.mul_le_mul_left 4 hL1)
          omega
        have hm3 : (stepF g)^[v.val.length * (4 * load W1 heap ps1) + 3] (load W1 heap ps1) ≤
            (stepF g)^[load W heap ps * (4 * (load W heap ps + 1)) + 3] (load W heap ps + 1) :=
          (iterate_mono hS _ hL1).trans (iterate_le_iterate hS hk _)
        refine spec_bind (materialize_spec E hg hK hwe hw h1 ho hb1 hv (by omega)) ?_
        rintro ⟨W2, heap2⟩ ⟨he2, hw2, hcs2, ⟨W', t, hgr, hW2, -, -, r', hrec⟩, ps2, hps2, h2, hl2,
          hf2⟩
        dsimp only at he2 hw2 hcs2 hps2 h2 hl2 hf2 hW2
        have hid2 : ps2[id.val]? = some π := getElem?_of_prefix hps2 hid
        have hidl2 : id.val < ps2.length := (List.getElem?_eq_some_iff.mp hid2).1
        have hfW' : W'.finished.val[id.val]? = some false := by
          obtain ⟨t', c', s', f', wt', a', r'', hW', -, -, hf', -⟩ := hgr
          rw [hW']
          exact getElem?_of_prefix hf' hb
        have hst2 : Stp nodes w wid T W1 heap ps1 W2 heap2 ps2 := by
          have hk := keepsR_trans (keepsR_grown hgr) (keepsR_finish hfW' hrec)
          rw [← hW2] at hk
          obtain ⟨t', c', s', f', wt', a', r', rfl, -⟩ := _root_.id hgr
          subst hW2
          exact ⟨he2, hw2, rfl, hk, rfl, rfl, hps2, h2⟩
        refine spec_bind (placeTable_record_spec h2.table hidl2) ?_
        intro r hr
        obtain ⟨a, hra, har⟩ := h2.finished id.val π r hid2 hf2 hr
        obtain ⟨hsz, hsz'⟩ := recSize_le hra
        have hc2 : heap2.cells.val.length + ps2.length ≤ load W2 heap2 ps2 := by
          unfold load; omega
        refine spec_bind (record_copy_spec hra (by omega)) ?_
        intro r1 hr1
        refine (spec_ok _).mpr ⟨ps2, hst1.trans hst2, List.mem_of_getElem? hid2,
          (hl2.trans hm3).trans hle6, fun r' e => ?_, fun e he => ?_, fun i h0 h1 => ?_, hcs2⟩
        · injection e with e
          subst e
          exact ⟨a, hr1, har, id.val, r, hid2, hf2, hr, hra⟩
        · cases he
        · have h0' := finished_grown hgr (finished_padded hpad h0)
          by_cases e : id.val = i
          · subst e
            exact hid2
          · rw [hW2] at h1
            simp only [alloc.vec.Vec.set_val_eq] at h1
            rw [List.getElem?_set_ne e, h0'] at h1
            cases h1
  · simp only [↓reduceIte]
    refine spec_bind (placeTable_record_spec h1.table hidl) ?_
    intro r hr
    obtain ⟨a, hra, har⟩ := h1.finished id.val π r hid hb hr
    obtain ⟨hsz, hsz'⟩ := recSize_le hra
    refine spec_bind (record_copy_spec hra (by omega)) ?_
    intro r1 hr1
    refine (spec_ok _).mpr ⟨ps1, hst1, hmem, (hL1.trans hle3).trans hle6, fun r' e => ?_,
      fun e he => ?_, fun i h0 h1 => ?_, fun h => h⟩
    · injection e with e
      subst e
      exact ⟨a, hr1, har, id.val, r, hid, hb, hr, hra⟩
    · cases he
    · rw [finished_padded hpad h0] at h1
      cases h1

/-- **`World::rep`** in the walk: the rep of the exact record of the place. -/
theorem rep_walk {nodes : List ir.program.Node} {w : World} {A : Annotations} {L : Limits}
    (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g) (hK : KidsSpec nodes g)
    (hwe : WfExprs nodes) {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π)
    (hroom : recF g (load W heap ps) + 2 ≤ Usize.max) :
    eval.query.world.World.rep W heap p ⦃ q => ∃ ps', Stp nodes w wid T W heap ps q.2.1 q.2.2 ps' ∧
      π ∈ ps' ∧ load q.2.1 q.2.2 ps' ≤ recF g (load W heap ps) ∧
      (∀ r, q.1 = .Ok r → ∃ a, RepRep nodes q.2.2 r a.rep ∧ ARec.Rep w π a ∧
        FinRec nodes q.2.1 q.2.2 ps' π a) ∧
      (∀ e, q.1 = .Err e → e = p ∧ Unfin q.2.1 ps' π) ∧ (CellsSmall heap → CellsSmall q.2.2) ⦄ := by
  unfold eval.query.world.World.rep
  step with recall_walk E hg hK hwe hw h hp hroom as
    ⟨r, W1, heap1, ps1, hst, hmem, hl, hok, herr, _, hsm⟩
  cases r with
  | Ok v =>
    rw [branch_ok', bind_ok]
    obtain ⟨a, hra, har, hfin⟩ := hok v rfl
    refine (spec_ok _).mpr ⟨ps1, hst, hmem, hl, fun r e => ?_, fun e he => ?_, hsm⟩
    · injection e with e
      subst e
      exact ⟨a, hra.1, har, hfin⟩
    · cases he
  | Err e =>
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok]
    refine (spec_ok _).mpr ⟨ps1, hst, hmem, hl, fun r e => ?_, fun e' he => ?_, hsm⟩
    · cases e
    · injection he with he
      subst he
      exact herr e rfl

end Lemma.Link.QueryWorld
