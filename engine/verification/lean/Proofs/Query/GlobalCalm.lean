module
public import Proofs.Query.DirectInputs
public import Proofs.Query.RuleTry
public import Proofs.Query.WalkCalls
public import Proofs.Query.SizeWalkInputs
public import Proofs.Query.DirectChildren

public import Proofs.Query.WalkSame
public import Proofs.Heap.Frame
import all Aeneas.Data.Coinductive.ITreeWP.DWLP

/-! **A step of the global walk asks for nothing itself** (`world.rs`): in a world in which no place
is wanted and none has asked for places (`Idle`), `try_global_children` ends in such a world, with or
without its result. So the place that it needs first can be computed with `ensure`. It is shown
apart from what the step computes, for every result it returns (`Ret`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open plan.occurrences.Direct.Insts
open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lean.Order Aeneas.Data.Coinductive

/-- What a round keeps, or what the loop gives at its end. -/
def After {α β : Type} (inv : α → Prop) (Q : β → Prop) : ControlFlow α β → Prop
  | .cont y => inv y
  | .done b => Q b

unseal Result in
/-- A loop: what every round keeps holds at its end. -/
theorem Ret.loop {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} (inv : α → Prop)
    {Q : β → Prop} (h0 : inv x) (hb : ∀ x, inv x → Ret (body x) fun r => match r with
      | .cont y => inv y
      | .done b => Q b) : Ret (Aeneas.Std.loop body x) Q := by
  have hb' : ∀ x, inv x → ∀ r, body x = Result.ok r → After inv Q r := by
    intro x hi r hr
    have := hb x hi r hr
    cases r <;> exact this
  clear hb
  have key : ∀ x, inv x → DWLP failFree (Aeneas.Std.loop body x) (fun z _ => Q z) () := by
    refine Aeneas.Std.loop.fixpoint_induct body
      (fun F => ∀ x, inv x → DWLP failFree (F x) (fun z _ => Q z) ()) ?_ ?_
    · exact Lean.Order.admissible_pi_apply _ fun x => Lean.Order.admissible_pi _ fun _ =>
        DWLP.admissible failFree (fun z _ => Q z) ()
    · intro F hF x hi
      refine DWLP.bind (Q₁ := fun r _ => After inv Q r) (dwlp_of_ok (body x) _ (hb' x hi)) ?_
      rintro r ⟨⟩ hr
      cases r with
      | cont y => exact hF y hr
      | done b => exact DWLP.ret_iff.mpr hr
  exact fun r hr => ok_of_dwlp (key x h0) hr

/-- No place is wanted and none has asked for places. -/
def Idle (W : eval.query.world.World) : Prop := W.wanted.val = [] ∧ ∀ v ∈ W.asked.val, v.val = []

/-- What `f` gives is idle when `W` is. -/
abbrev Idles {α : Type} (W : eval.query.world.World) (x : Result α) (g : α →
    eval.query.world.World) : Prop :=
  Idle W → Ret x fun r => Idle (g r)

theorem id_calm (W : eval.query.world.World) (p : eval.outcome.Place)
    : Idles W (eval.query.world.World.id W p) (·.2) := by
  intro hW
  rw [Lemma.Link.WorldStorage.id_eq]
  refine (Ret.any _).bind fun i _ => (Ret.any _).bind fun r _ => (Ret.any _).bind fun cf _ => ?_
  cases cf with
  | Continue _ =>
    refine (Ret.any _).bind fun x _ => ?_
    obtain ⟨i, pt⟩ := x
    refine Ret.bind (P := fun x => ∀ v ∈ x.2.2.2.val, v.val = []) ?_ fun x hx => ?_
    · unfold Lemma.Link.WorldStorage.pad
      refine (Ret.any _).bind fun n _ => ?_
      split
      · refine (Ret.any _).bind fun a _ => (Ret.any _).bind fun a1 _ => (Ret.any _).bind
          fun a2 _ => (Ret.any _).bind fun a3 _ => Ret.bind (P := fun a => ∀ v ∈ a.val, v.val = []) ?_ fun a ha => Ret.ok ha
        intro a ha
        have h := ha
        unfold alloc.vec.Vec.push at h
        dsimp only at h
        split at h
        · rw [← show _ = a by simpa using h]
          intro v hv
          rcases List.mem_append.mp (by simpa using hv :
              v ∈ W.asked.val ++ [alloc.vec.Vec.new eval.outcome.Place]) with hv | hv
          · exact hW.2 v hv
          · rw [List.mem_singleton.mp hv]; simp [alloc.vec.Vec.new]
        · simp at h
      · exact Ret.ok hW.2
    · obtain ⟨v, v1, v2, v3⟩ := x
      exact Ret.ok ⟨hW.1, hx⟩
  | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hW

theorem rule_id_calm (W : eval.query.world.World) (p : eval.outcome.Place) :
    Idles W (eval.query.world.World.rule_id W p) (·.2) := by
  intro hW
  rw [Lemma.Link.WorldStorage.rule_eq]
  refine (id_calm W p hW).bind fun x hx => ?_
  obtain ⟨r, W1⟩ := x
  cases r <;> exact Ret.ok hx

theorem insert_id_calm (W : eval.query.world.World)
    (p : eval.outcome.Place) (s : eval.query.table.IdSet) :
    Idles W (Lemma.Link.WorldStorage.directInsert W p s) (·.2.1) := by
  intro hW
  rw [Lemma.Link.WorldStorage.insert_eq]
  refine (rule_id_calm W p hW).bind fun x hx => ?_
  obtain ⟨r, W1⟩ := x
  refine (Ret.any _).bind fun cf _ => ?_
  cases cf with
  | Continue v => exact (Ret.any _).bind fun _ _ => Ret.ok hx
  | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hx

theorem recall_calm (W : eval.query.world.World) (p : eval.outcome.Place) :
    Idles W (Lemma.Link.WorldStorage.directRecall W p) (·.2) := by
  intro hW
  rw [Lemma.Link.WorldStorage.recall_eq]
  refine (rule_id_calm W p hW).bind fun x hx => ?_
  obtain ⟨r, W1⟩ := x
  refine (Ret.any _).bind fun cf _ => ?_
  cases cf with
  | Continue v =>
    refine (Ret.any _).bind fun b _ => ?_
    cases b with
    | false => exact Ret.ok hx
    | true =>
      exact (Ret.any _).bind fun r1 _ => (Ret.any _).bind fun r2 _ => (Ret.any _).bind fun _ _ => Ret.ok hx
  | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hx

theorem rep_calm (W : eval.query.world.World) (p : eval.outcome.Place)
    : Idles W (Lemma.Link.WorldStorage.directRep W p) (·.2) := by
  intro hW
  unfold Lemma.Link.WorldStorage.directRep
  refine (recall_calm W p hW).bind fun x hx => ?_
  obtain ⟨r, W1⟩ := x
  refine (Ret.any _).bind fun cf _ => ?_
  cases cf with
  | Continue v => exact Ret.ok hx
  | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hx

theorem size_read_calm (W : eval.query.world.World) (heap : eval.heap.Heap) (i e : Usize)
    (s : eval.query.table.IdSet) : Idles W (Lemma.Link.WorldStorage.directSize W heap i e s)
      (·.2.1) := by
  intro hW
  unfold Lemma.Link.WorldStorage.directSize eval.query.world.World.try_size_read
  simp only [plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer.frame,
    Link.WorldStorage.try_insert_eq,Std.bind_assoc,uncurry,bind_ok,eval.query.astep.lists.allocated]
  refine (Ret.any _).bind fun r _ => (Ret.any _).bind fun cf _ => ?_
  cases cf with
  | Continue v =>
    simp only [Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    exact (Ret.any _).bind fun x _ => (insert_id_calm W _ _ hW).bind fun y hy => Ret.ok hy
  | Break _ => simp only [Std.bind_assoc,uncurry,bind_ok]; exact (Ret.any _).bind fun _ _ => Ret.ok hW

theorem site_sizes_calm (W : eval.query.world.World) (heap : eval.heap.Heap) (i sd : Usize)
    (units : Slice (Usize × Usize × Usize)) (s : eval.query.table.IdSet) :
    Idles W (eval.query.world.World.site_sizes Lemma_irEvalQueryWorldRoundBuffer W heap i sd units s ()) (·.2.1) := by
  intro hW
  unfold eval.query.world.World.site_sizes eval.query.world.World.site_sizes_loop
  refine Ret.loop (fun x => Idle x.1) hW ?_
  rintro ⟨W1, heap1, s1, ⟨⟩, u⟩ hi
  unfold eval.query.world.World.site_sizes_loop.body
  dsimp only

  split
  · refine (Ret.any _).bind fun x _ => ?_
    obtain ⟨x1, x2, x3⟩ := x
    simp only [uncurry]
    split
    · refine (Ret.any _).bind fun e _ => ?_
      rw [Lemma.Link.WorldStorage.try_size_eq, Std.bind_assoc]
      refine (size_read_calm _ _ _ _ _ hi).bind fun y hy => ?_
      simp only [uncurry,bind_ok]
      obtain ⟨r, W2, h2, s2⟩ := y
      refine (Ret.any _).bind fun cf _ => ?_
      cases cf with
      | Continue v => exact (Ret.any _).bind fun _ _ => Ret.ok hy
      | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hy
    · exact (Ret.any _).bind fun _ _ => Ret.ok hi
  · exact Ret.ok hi

open WorldStorage QueryTable

theorem app_children_calm (W : eval.query.world.World) (heap : eval.heap.Heap) (s :
    eval.query.world.Reached) (n : Usize) :
    Idles W (Lemma.Link.WorldStorage.directApps W heap s n) (·.2.1) := by
  intro hW
  unfold Lemma.Link.WorldStorage.directApps
  refine Ret.bind (P := fun x => Idle x.2.1) ?_ fun x hx => Ret.ok hx
  unfold eval.query.world.try_app_children
  simp only [Lemma_irEvalCellsFrameBuffer.frame,Lemma_irEvalStepsApplicationBuffer.extend,
    Lemma.Size.direct_instances,try_recall_eq,try_rule_eq,eval.query.astep.lists.allocated,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine (Ret.any _).bind fun d _ => (Ret.any _).bind fun o _ => ?_
  cases o with
  | none => exact Ret.ok hW
  | some x =>
    obtain ⟨o, e⟩ := x
    refine (Ret.any _).bind fun x _ => ?_
    obtain ⟨f, heap1⟩ := x
    refine (recall_calm _ _ hW).bind fun x hx => ?_
    obtain ⟨r, W1⟩ := x
    refine (Ret.any _).bind fun cf _ => ?_
    cases cf with
    | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hx
    | Continue v =>
      refine (Ret.any _).bind fun b _ => (Ret.any _).bind fun x _ => ?_
      obtain ⟨path, heap2⟩ := x
      refine (Ret.any _).bind fun js _ => (rule_id_calm _ _ hx).bind fun x hx => ?_
      obtain ⟨r1, W2⟩ := x
      refine (Ret.any _).bind fun cf _ => ?_
      cases cf with
      | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hx
      | Continue v1 =>
        refine (Ret.any _).bind fun x _ => ?_
        obtain ⟨r2,out,u⟩ := x
        refine (Ret.any _).bind fun cf _ => ?_
        cases cf with
        | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hx
        | Continue _ => exact Ret.ok hx

theorem forced_insts_calm (W : eval.query.world.World) (heap : eval.heap.Heap) (t : Usize) :
    Idles W (Lemma.Link.WorldStorage.directForced W heap t) (·.2.1) := by
  intro hW
  unfold Lemma.Link.WorldStorage.directForced
  refine Ret.bind (P := fun x => Idle x.2.1) ?_ fun x hx => Ret.ok hx
  unfold eval.query.world.World.try_forced_insts
  simp only [try_recall_eq, Lemma.Size.direct_instances, Lemma_irPlanTypingSlot.store,
    Std.bind_assoc,core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,eval.query.astep.lists.allocated]
  refine (Ret.any _).bind fun c _ => ?_
  cases c with
  | Ready v =>
    refine (Ret.any _).bind fun o _ => ?_
    cases o with
    | none => exact Ret.ok hW
    | some j => exact (Ret.any _).bind fun _ _ => Ret.ok hW
  | Pending e f =>
    refine (recall_calm _ _ hW).bind fun x hx => ?_
    obtain ⟨r, W2⟩ := x
    refine (Ret.any _).bind fun cf _ => ?_
    cases cf with
    | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hx
    | Continue v =>
      refine (Ret.any _).bind fun js _ => ?_
      have same := post_iff.mp
        (Lemma.Size.eval_query_world_World_try_forced_insts_loop W2 (alloc.vec.Vec.new _) f e js
          0#usize (by simp) (by simp))
      refine Ret.bind same fun x h => ?_
      exact Ret.ok (by rw [h.1]; exact hx)
  | _ => exact Ret.fail

theorem rows_of_element_calm (W : eval.query.world.World) (heap : eval.heap.Heap) (s :
    eval.query.world.Reached) (a : eval.query.world.RowsAt)
    (fs : Slice (Usize × Option eval.outcome.Place))
    (out : alloc.vec.Vec eval.query.world.Reached) :
    Idles W (eval.query.world.World.rows_of_element Lemma_irEvalQueryWorldRecordBuffer
      Lemma_irEvalTableIndexBuffer (Lemma_irPlanTypingSlot _) W heap s a fs out ()) (·.2.1) := by
  intro hW
  unfold eval.query.world.World.rows_of_element eval.query.world.World.rows_of_element_loop
  refine Ret.bind (P := fun x => Idle x.2.1) ?_ fun x hx => Ret.ok hx
  refine Ret.loop (fun x => Idle x.1) hW ?_
  rintro ⟨W1, out1, ⟨⟩, j⟩ hi
  simp only [eval.query.world.World.rows_of_element_loop.body,try_copy_eq,direct_insert_id,
    try_insert_eq,Lemma_irPlanTypingSlot.store,eval.query.astep.lists.allocated,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  split
  · refine (Ret.any _).bind fun x _ => ?_
    obtain ⟨i1, o⟩ := x
    refine (Ret.any _).bind fun b _ => ?_
    cases b with
    | false => exact (Ret.any _).bind fun _ _ => Ret.ok hi
    | true =>
      refine (Ret.any _).bind fun rd _ => (Ret.any _).bind fun x _ => ?_
      obtain ⟨_, rd1⟩ := x
      cases o with
      | none => exact (Ret.any _).bind fun _ _ => (Ret.any _).bind fun _ _ => Ret.ok hi
      | some p =>
        refine (insert_id_calm _ _ _ hi).bind fun x hx => ?_
        obtain ⟨r, W2, rd2⟩ := x
        refine (Ret.any _).bind fun cf _ => ?_
        cases cf with
        | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hx
        | Continue _ => exact (Ret.any _).bind fun _ _ => (Ret.any _).bind fun _ _ => Ret.ok hx
  · exact Ret.ok hi

theorem row_children_calm (W : eval.query.world.World) (heap : eval.heap.Heap) (s :
    eval.query.world.Reached) (l : Usize)
    (k : Option Usize) : Idles W (Lemma.Link.WorldStorage.directRows W heap s l k) (·.2.1) := by
  intro hW
  unfold Lemma.Link.WorldStorage.directRows
  refine Ret.bind (P := fun x => Idle x.2.1) ?_ fun x hx => Ret.ok hx
  unfold eval.query.world.try_row_children
  simp only [Lemma.Size.direct_rows_place,try_recall_eq,try_rule_eq,Lemma_irEvalStepsApplicationBuffer.extend,
    eval.query.astep.lists.allocated,Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine (Ret.any _).bind fun x _ => ?_
  obtain ⟨o, heap1⟩ := x
  cases o with
  | none => exact Ret.ok hW
  | some p =>
    refine (recall_calm _ _ hW).bind fun x hx => ?_
    obtain ⟨r, W1⟩ := x
    refine (Ret.any _).bind fun cf _ => ?_
    cases cf with
    | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hx
    | Continue v =>
      refine (rule_id_calm _ _ hx).bind fun x hx => ?_
      obtain ⟨r1, W2⟩ := x
      refine (Ret.any _).bind fun cf _ => ?_
      cases cf with
      | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hx
      | Continue v1 =>
        refine (Ret.any _).bind fun b _ => (Ret.any _).bind fun x _ => ?_
        obtain ⟨key, heap2⟩ := x
        unfold eval.query.world.try_row_children_loop
        refine Ret.loop (fun x => Idle x.1) hx ?_
        rintro ⟨W3, heap3, ⟨⟩, out, need, i1⟩ hi
        unfold eval.query.world.try_row_children_loop.body
        simp only [try_forced_eq,Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
        split
        · split
          · refine (Ret.any _).bind fun r1 _ => ?_
            refine (Ret.any _).bind fun cf _ => ?_
            cases cf with
            | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hi
            | Continue v =>
              refine (Ret.any _).bind fun i4 _ => (forced_insts_calm _ _ _ hi).bind fun x hx => ?_
              obtain ⟨r2, W4, heap4⟩ := x
              cases r2 with
              | Err q => exact (Ret.any _).bind fun _ _ => Ret.ok hx
              | Ok fs =>
                refine (rows_of_element_calm _ _ _ _ _ _ hx).bind fun x hx => ?_
                obtain ⟨r3, W5, heap5, out1, ⟨⟩⟩ := x
                refine (Ret.any _).bind fun cf _ => ?_
                cases cf with
                | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hx
                | Continue v => exact (Ret.any _).bind fun _ _ => Ret.ok hx
          · cases need <;> exact Ret.ok hi
        · cases need <;> exact Ret.ok hi

theorem global_rows_calm (W : eval.query.world.World) (heap : eval.heap.Heap) (i mi : Usize)
    (leads : Slice Bool)
    (s : eval.query.table.IdSet) : Idles W (eval.query.world.World.global_rows Lemma_irEvalQueryWorldRoundBuffer W heap i mi leads
      s ()) (·.2.1) := by
  intro hW
  have hf : ∀ (label : Usize) (b : Bool),
      Ret (eval.query.world.World.first_rows Lemma_irEvalQueryWorldRoundBuffer W heap i label b s ()) fun r => Idle r.2.1 := by
    intro label b
    unfold eval.query.world.World.first_rows
    simp only [Lemma.Size.direct_rows_place,
      Std.bind_assoc,
      uncurry,
      bind_ok,
      eval.query.astep.lists.allocated,
      Lemma.Link.QueryWorld.branch_ok']
    split
    · refine (Ret.any _).bind fun x _ => ?_
      obtain ⟨o, heap1⟩ := x
      cases o with
      | none => exact Ret.ok hW
      | some p =>
        unfold eval.query.world.World.lead_rows
        simp only [Lemma.Link.WorldStorage.try_insert_eq,
          Lemma.Link.QueryTable.direct_new_ids,
          Lemma.Link.WorldStorage.try_row_eq,
          Std.bind_assoc,
          uncurry,
          bind_ok,
          eval.query.astep.lists.allocated,
          Lemma.Link.QueryWorld.branch_ok']
        refine (insert_id_calm _ _ _ hW).bind fun x hx => ?_
        obtain ⟨r, W1, s1⟩ := x
        refine (Ret.any _).bind fun cf _ => ?_
        cases cf with
        | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hx
        | Continue v =>
          exact (Ret.any _).bind fun s2 _ => (row_children_calm _ _ _ _ _ hx).bind
            fun y hy => Ret.ok hy
    · exact Ret.ok hW
  unfold eval.query.world.World.global_rows
  refine (Ret.any _).bind fun d _ => (Ret.any _).bind fun x _ => ?_
  obtain ⟨label, b, first⟩ := x
  simp only [uncurry]
  split
  · exact hf _ _
  · exact hf _ _

theorem global_member_rows_calm (W : eval.query.world.World) (heap : eval.heap.Heap) (i sd : Usize)
    (leads : Slice Bool) (s : eval.query.table.IdSet) :
    Idles W (eval.query.world.World.global_member_rows Lemma_irEvalQueryWorldRoundBuffer W heap i sd leads s ()) (·.2.1) := by
  intro hW
  unfold eval.query.world.World.global_member_rows
  refine (Ret.any _).bind fun n _ => ?_
  unfold eval.query.world.World.global_member_rows_loop
  refine Ret.loop (fun x => Idle x.1) hW ?_
  rintro ⟨W1, heap1, s1, ⟨⟩, out, mi⟩ hi
  unfold eval.query.world.World.global_member_rows_loop.body
  dsimp only

  split
  · refine (Ret.any _).bind fun r _ => (Ret.any _).bind fun cf _ => ?_
    cases cf with
    | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hi
    | Continue v =>
      refine (Ret.any _).bind fun r _ => (Ret.any _).bind fun cf _ => ?_
      cases cf with
      | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hi
      | Continue v =>
        refine (global_rows_calm _ _ _ _ _ _ hi).bind fun x hx => ?_
        obtain ⟨r, W2, heap2, s2, ⟨⟩⟩ := x
        refine (Ret.any _).bind fun cf _ => ?_
        cases cf with
        | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hx
        | Continue v =>
          simp only [Lemma.Size.direct_push_reached,Std.bind_assoc,uncurry,bind_ok,
            eval.query.astep.lists.allocated,Lemma.Link.QueryWorld.branch_ok']
          exact (Ret.any _).bind fun _ _ => (Ret.any _).bind fun _ _ => Ret.ok hx
  · exact Ret.ok hi

theorem global_apps_calm (W : eval.query.world.World) (heap : eval.heap.Heap) (sd : Usize) (s :
    eval.query.world.Reached)
    (leads : Slice Bool) (out : alloc.vec.Vec eval.query.world.Reached) :
    Idles W (eval.query.world.World.global_apps Lemma_irEvalQueryWorldRoundBuffer W heap sd s leads out ()) (·.2.1) := by
  intro hW
  unfold eval.query.world.World.global_apps eval.query.world.World.global_apps_loop
  refine Ret.loop (fun x => Idle x.1) hW ?_
  rintro ⟨W1, heap1, out1, ⟨⟩, a⟩ hi
  unfold eval.query.world.World.global_apps_loop.body
  dsimp only

  split
  · refine (Ret.any _).bind fun ke _ => ?_
    simp only [uncurry]
    split
    · refine (Ret.any _).bind fun b _ => ?_
      cases b with
      | false => exact (Ret.any _).bind fun _ _ => Ret.ok hi
      | true =>
        refine (Ret.any _).bind fun r _ => (Ret.any _).bind fun cf _ => ?_
        cases cf with
        | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hi
        | Continue v =>
          refine (Ret.any _).bind fun r _ => (Ret.any _).bind fun cf _ => ?_
          cases cf with
          | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hi
          | Continue v =>
            simp only [try_app_eq,Lemma.Size.direct_push_reached,Std.bind_assoc,uncurry,bind_ok,
              eval.query.astep.lists.allocated,Lemma.Link.QueryWorld.branch_ok']
            refine (app_children_calm _ _ _ _ hi).bind fun x hx => ?_
            obtain ⟨r, W2, heap2⟩ := x
            refine (Ret.any _).bind fun cf _ => ?_
            cases cf with
            | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hx
            | Continue v => exact (Ret.any _).bind fun _ _ => (Ret.any _).bind fun _ _ => Ret.ok hx
    · exact (Ret.any _).bind fun _ _ => Ret.ok hi
  · exact Ret.ok hi

/-- **`World::try_global_children`** ends in a calm world. -/
theorem global_children_calm (W : eval.query.world.World) (heap : eval.heap.Heap) (i : Usize)
    (units : Slice (Usize × Usize × Usize)) (leads : Slice Bool) (s : eval.query.table.IdSet) :
    Idles W (eval.query.world.World.try_global_children Lemma_irEvalQueryWorldRoundBuffer W heap i units leads s ()) (·.2.1) := by
  intro hW
  unfold eval.query.world.World.try_global_children
  refine (Ret.any _).bind fun r _ => (Ret.any _).bind fun cf _ => ?_
  cases cf with
  | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hW
  | Continue v =>
    refine (Ret.any _).bind fun sd _ => (site_sizes_calm _ _ _ _ _ _ hW).bind fun x hx => ?_
    obtain ⟨r, W1, heap1, s1, ⟨⟩⟩ := x
    refine (Ret.any _).bind fun cf _ => ?_
    cases cf with
    | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hx
    | Continue v =>
      simp only [direct_new_ids,Std.bind_assoc,uncurry,bind_ok,eval.query.astep.lists.allocated,Lemma.Link.QueryWorld.branch_ok']
      refine (Ret.any _).bind fun s0 _ => (global_apps_calm _ _ _ _ _ _ hx).bind fun x hx => ?_
      obtain ⟨r, W2, heap2, out, ⟨⟩⟩ := x
      refine (Ret.any _).bind fun cf _ => ?_
      cases cf with
      | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hx
      | Continue v =>
        refine (global_member_rows_calm _ _ _ _ _ _ hx).bind fun x hx => ?_
        obtain ⟨r, W3, heap3, s3, ⟨⟩⟩ := x
        refine (Ret.any _).bind fun cf _ => ?_
        cases cf with
        | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hx
        | Continue v =>
          simp only [Lemma.Size.direct_push_reached,Std.bind_assoc,uncurry,bind_ok,Lemma.Link.QueryWorld.branch_ok']
          exact (Ret.any _).bind fun _ _ => Ret.ok hx

end Lemma.Link.WorldEnsure
