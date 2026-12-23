module
public import Proofs.Query.DirectLate

@[expose] public section
open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link.WorldStorage
namespace Lemma.Size
variable {C : Caps} {ctx : eval.context.Ctx}

theorem eval_query_world_World_project_member {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (j l row : Usize) (a : eval.query.astep.AResult) :
    Post (eval.query.world.World.project_member projection w h j l row a ()) fun r =>
      Adds C ctx w h 2 r.1 r.2.1 r.2.2.1 ∧
        r.2.2.2.1.reads.val.length ≤ a.reads.val.length + 1 := by
  rw [member_eq]
  world_auto

theorem eval_query_world_World_late_project_loop {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (l row : Usize) (a : eval.query.astep.AResult)
    (js : Slice Usize) (hj : js.val.length ≤ C.insts) :
    Post (eval.query.world.World.late_project_loop projection w h l () row a js 0#usize) fun r =>
      Adds C ctx w h (2 * C.insts) r.1 r.2.1 r.2.2.1 ∧
        OnOk r.1 fun t => t.reads.val.length ≤ a.reads.val.length + C.insts := by
  unfold eval.query.world.World.late_project_loop
  refine post_loop (fun x => x.2.2.2.2.val ≤ js.val.length ∧
    Fit C ctx w h (x.2.2.2.2.val * 2) x.1 x.2.1 ∧
    x.2.2.2.1.reads.val.length ≤ a.reads.val.length + x.2.2.2.2.val)
    ⟨by simp, .refl hw _, by simp⟩ ?_
  rintro ⟨w1, h1, ⟨⟩, a1, j⟩ ⟨hj, hf, hr⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.late_project_loop.body]
  world_auto

theorem eval_query_world_World_late_project {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (l : Usize) (o : eval.query.table.Rep)
    (ho : RepCap C h.cells.val o) :
    Post (eval.query.world.World.late_project projection w h p l o ()) fun r =>
      Adds C ctx w h (2 * C.insts + 1) r.1 r.2.1 r.2.2.1 ∧
        OnOk r.1 fun t => t.reads.val.length ≤ 1 + C.insts := by
  have push := fun x => post_mono (Aeneas_Std_alloc_vec_Vec_push
    (alloc.vec.Vec.new eval.outcome.Place) x) (Q := fun v => v.val.length = 1) fun v hv => by
      rw [hv, vec_new]; rfl
  have instances : Post o.instances fun v => v.val.length ≤ C.insts := by
    cases o <;> simp only [eval.query.table.Rep.instances,post_ok,deref_val]
    · exact ho
    · exact Nat.zero_le _
    · exact ho.1
  rw [project_eq]
  world_auto

end Lemma.Size
