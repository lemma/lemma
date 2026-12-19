module
public import Proofs.Machine.TreeRoom

/-! `Request::step_room` of a well formed request (`WfRequest`): it returns, and when it stops it
stops for the indices. Every value it reads is one of the table, as the parts of a value are earlier
values, and the units it adds are each at most a 64th of the indices, so no sum overflows. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- What a check of the room of a request returns: room, or a stop for the indices. -/
def RoomOut : core.result.Result Unit eval.storage.Stop → Prop
  | .Ok _ => True
  | .Err s => s = .Index

/-- The parts of a value of a well formed request are values of its table. -/
theorem parts_lt {heap : eval.heap.Heap} {rq : eval.request.Request} (hw : WfRequest heap rq)
    {i : Nat} {v : eval.request.ReqVal} (hv : rq.values.val[i]? = some v) {j : Nat}
    (hj : j ∈ reqValParts v) : j < rq.values.val.length :=
  ((hw.1 i v hv j hj).trans (List.getElem?_eq_some_iff.mp hv).1)

/-- `amount_units` of a value of the table: its units, at most a 64th of the indices, or a stop for
the indices. -/
theorem amount_units_wf {rq : eval.request.Request} {v : Usize}
    (hv : v.val < rq.values.val.length) :
    eval.request.Request.amount_units rq v ⦃ r => match r with
      | .Ok n => n.val ≤ Usize.max / 64
      | .Err s => s = .Index ⦄ := by
  unfold eval.request.Request.amount_units
  obtain ⟨x, hx⟩ : ∃ x, rq.values.val[v.val]? = some x := ⟨_, List.getElem?_eq_getElem hv⟩
  rw [vec_index_ok _ _ _ hx]
  simp only [bind_ok]
  cases x with
  | Amount r fs =>
    simp only
    refine spec_bind (step_room_spec _) ?_
    intro r1 hr1
    cases r1 with
    | Err s =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact hr1.1
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact hr1
  | _ => simp

/-- `item_units` of a value of the table: at most two 64ths of the indices, or a stop for the
indices. -/
theorem item_units_wf {heap : eval.heap.Heap} {rq : eval.request.Request} (hw : WfRequest heap rq)
    {v : Usize} (hv : v.val < rq.values.val.length) :
    eval.request.Request.item_units rq v ⦃ r => match r with
      | .Ok n => n.val ≤ 2 * (Usize.max / 64)
      | .Err s => s = .Index ⦄ := by
  have plain : eval.request.Request.amount_units rq v ⦃ r => match r with
      | .Ok n => n.val ≤ 2 * (Usize.max / 64)
      | .Err s => s = .Index ⦄ := by
    refine spec_mono (amount_units_wf hv) ?_
    intro r hr
    cases r with
    | Ok n => have : n.val ≤ _ := hr; omega
    | Err s => exact hr
  unfold eval.request.Request.item_units
  obtain ⟨x, hx⟩ : ∃ x, rq.values.val[v.val]? = some x := ⟨_, List.getElem?_eq_getElem hv⟩
  rw [vec_index_ok _ _ _ hx]
  simp only [bind_ok]
  cases x with
  | Range a b =>
    simp only
    have ha : a.val < rq.values.val.length := parts_lt hw hx (by simp [reqValParts])
    have hb : b.val < rq.values.val.length := parts_lt hw hx (by simp [reqValParts])
    refine spec_bind (amount_units_wf ha) ?_
    intro r1 hr1
    cases r1 with
    | Err s =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact hr1
    | Ok n1 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      refine spec_bind (amount_units_wf hb) ?_
      intro r2 hr2
      cases r2 with
      | Err s =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact hr2
      | Ok n2 =>
        have h1 : n1.val ≤ Usize.max / 64 := hr1
        have h2 : n2.val ≤ Usize.max / 64 := hr2
        have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
        simp only [bind_ok]
        step as ⟨i, hi⟩
        omega
  | _ => exact plain

/-- `items_room` of the items of a value of the table. -/
theorem items_room_wf {heap : eval.heap.Heap} {rq : eval.request.Request} (hw : WfRequest heap rq)
    {items : Slice Usize} (hit : ∀ x ∈ items.val, x.val < rq.values.val.length) :
    eval.request.Request.items_room rq items ⦃ RoomOut ⦄ := by
  have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold eval.request.Request.items_room
  refine spec_bind (step_room_spec _) ?_
  intro r0 hr0
  cases r0 with
  | Err s =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, RoomOut]
    exact hr0.1
  | Ok u =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  unfold eval.request.Request.items_room_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Usize × Usize) => items.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ items.val.length ∧ q.1.val ≤ Usize.max / 64)
  · rintro ⟨units, i⟩ ⟨hi, hu64⟩
    simp only at hi hu64 ⊢
    unfold eval.request.Request.items_room_loop.body
    by_cases hlt : i < Slice.len items
    · have hi' : i.val < items.val.length := by simpa using hlt
      simp only [hlt, ite_true]
      step as ⟨it, hit'⟩
      have hitv : it.val < rq.values.val.length := by
        have h2 : it = items.val[i.val] := hit'
        rw [h2]
        exact hit _ (List.getElem_mem _)
      refine spec_bind (item_units_wf hw hitv) ?_
      intro r1 hr1
      cases r1 with
      | Err s =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, RoomOut]
        exact hr1
      | Ok n =>
        have hn : n.val ≤ 2 * (Usize.max / 64) := hr1
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step as ⟨units1, hunits1⟩
        refine spec_bind (step_room_spec _) ?_
        intro r2 hr2
        cases r2 with
        | Err s =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, RoomOut]
          exact hr2.1
        | Ok u2 =>
          have h64 : units1.val ≤ Usize.max / 64 := hr2
          simp only [bind_ok]
          step as ⟨i3, hi3⟩
          exact ⟨by omega, h64, by omega⟩
    · simp only [hlt, ite_false, spec_ok, RoomOut]
  · exact ⟨by simp, by simp⟩

/-- `value_room` of a value of the table. -/
theorem value_room_wf {heap : eval.heap.Heap} {rq : eval.request.Request} (hw : WfRequest heap rq)
    {i : Nat} {v : eval.request.ReqVal} (hv : rq.values.val[i]? = some v) :
    eval.request.Request.value_room rq v ⦃ RoomOut ⦄ := by
  unfold eval.request.Request.value_room
  split
  · simp [RoomOut]
  · simp [RoomOut]
  · simp [RoomOut]
  · refine spec_mono (step_room_spec _) ?_
    intro r hr
    cases r with
    | Ok u => trivial
    | Err s => exact hr.1
  · simp [RoomOut]
  · simp [RoomOut]
  · rename_i items
    refine items_room_wf hw fun x hx => parts_lt hw hv ?_
    simp only [reqValParts, ids, List.mem_map]
    exact ⟨x, by simpa [alloc.vec.Vec.deref] using hx, rfl⟩
  · refine spec_mono (step_room_spec _) ?_
    intro r hr
    cases r with
    | Ok u => trivial
    | Err s => exact hr.1

/-- **`Request::step_room`** of a well formed request: room for a step, or a stop for the
indices. -/
theorem request_step_room_wf {heap : eval.heap.Heap} {rq : eval.request.Request}
    (hw : WfRequest heap rq) :
    eval.request.Request.step_room rq ⦃ RoomOut ⦄ := by
  unfold eval.request.Request.step_room eval.request.Request.step_room_loop
  apply loop.spec_decr_nat
    (measure := fun (i : Usize) => rq.values.val.length - i.val)
    (inv := fun i => i.val ≤ rq.values.val.length)
  · intro i hi
    unfold eval.request.Request.step_room_loop.body
    by_cases hlt : i < alloc.vec.Vec.len rq.values
    · have hi' : i.val < rq.values.val.length := by simpa using hlt
      simp only [hlt, ite_true]
      have hx : rq.values.val[i.val]? = some rq.values.val[i.val] := List.getElem?_eq_getElem hi'
      rw [vec_index_ok _ _ _ hx]
      simp only [bind_ok]
      refine spec_bind (value_room_wf hw hx) ?_
      intro r hr
      cases r with
      | Err s =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, RoomOut]
        exact hr
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step as ⟨i2, hi2⟩
        exact ⟨by omega, by omega⟩
    · simp only [hlt, ite_false, spec_ok, RoomOut]
  · simp

end Lemma.Machine
