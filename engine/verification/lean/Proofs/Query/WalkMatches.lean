module
public import Proofs.Query.WalkReadWrites
public import Proofs.Query.WalkChildren

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry stride : Usize} {bound : Nat}

/-- A nonmatching instance consumes no slots. A match copies the inherited
    reads, records the application and publishes the child in that order. -/
theorem MergeHost.walk_matches {state : M} {prior : List Event}
    (b : MergeHost host m live word entry) (slots : SlotsAt eval.query.world.Reached host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {s : eval.query.world.Reached} {xs : List Nat} (rep : IdSetRep s.reads xs) (pid path : Usize)
    {h : heap.Heap} {js : Slice Usize} (paths : ∀ j ∈ js.val, ∃ p, cells.instance_path h j = ok p)
    {out : alloc.vec.Vec eval.query.world.Reached} {i : Usize} (small : out.val.length + (js.val.length - i.val) ≤ bound)
    (few : xs.length < bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * stride.val < 2 ^ (m.bits - 1)) :
    matching_applications_loop (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
      h s path js pid out state i ⦃ r => WorldEnded m live prior Halt.Stop (do
        let (res,v,_) ← matching_applications_loop directIds (Lemma_irPlanTypingSlot _)
          h s path js pid out () i
        ok (res,v)) r ⦄ := by
  unfold matching_applications_loop
  conv in (loop _ (out, (), i)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  conv in (matching_applications_loop.body _ _ _ _ _ _ _ out () i) => unfold matching_applications_loop.body
  conv in (matching_applications_loop.body _ _ _ _ _ _ _ out state i) => unfold matching_applications_loop.body
  by_cases lt : i < Slice.len js
  case neg =>
    simp only [lt,↓reduceIte,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hi : i.val < js.val.length := by simpa using lt
  let j := js.val[i.val]
  have pick : js.val[i.val]? = some j := List.getElem?_eq_getElem hi
  have idx := slice_index_ok (v := js) (u := i) (x := j) pick
  obtain ⟨p,read⟩ := paths j (List.getElem_mem hi)
  obtain ⟨k,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by have := js.property; scalar_tac)
  have hk : k.val = i.val + 1 := by simpa using step
  simp only [lt,↓reduceIte,idx,read,bind_ok]
  by_cases hit : p = path
  case neg =>
    simp only [hit,↓reduceIte,inc,bind_ok]
    exact b.walk_matches slots width here paid rep pid path paths (out := out) (i := k)
      (by omega) few room cells start bytes
  obtain ⟨as',a,mid,⟨temp,t,added,dst,copy,insert,active,pass,dc,di,-⟩ |
      ⟨reason,stop,denied⟩⟩ := b.walk_reads width here paid rep pid few room cells start
  case inr =>
    rcases denied with copy | ⟨temp,t,dst,copy,insert⟩
    · simp only [hit,↓reduceIte,copy,uncurry,bind_ok,query.astep.lists.allocated,
        core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
    · simp only [hit,↓reduceIte,copy,insert,uncurry,bind_ok,query.astep.lists.allocated,
        core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
  obtain ⟨bs,c,next,result⟩ := slots.write_bounded width active pass (v := out)
    ⟨j,dst⟩ (by omega) room bytes
  simp only [hit,↓reduceIte,copy,insert,dc,di,uncurry,bind_ok,query.astep.lists.allocated,
    core.result.Result.Insts.CoreOpsTry.branch,Lemma_irPlanTypingSlot.store]
  rcases result with ⟨v,write,push,ready,passed⟩ | ⟨reason,write,stop⟩
  · simp only [write,push,uncurry,bind_ok,
      inc]
    obtain ⟨v',eq,len⟩ := gv_push_ok out ⟨j,dst⟩ (by omega)
    rw [push,ok.injEq] at eq
    cases eq
    exact spec_mono (b.walk_matches slots width ready passed rep pid path paths (out := v) (i := k)
      (by rw [len]; simp; omega) few room cells start bytes) fun r later =>
        WorldEnded.prepend (WorldEnded.prepend later c pass) a paid
  · simp only [write,uncurry,bind_ok,
      from_halt,spec_ok]
    exact WorldEnded.prepend (WorldEnded.stopped pass c stop rfl) a paid
termination_by js.val.length - i.val
decreasing_by all_goals omega

end Lemma.Ir.Execution
