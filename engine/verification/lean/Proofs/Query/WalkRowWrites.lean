module
public import Proofs.Query.WalkReadWrites
public import Proofs.Query.WalkRows

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry stride : Usize} {bound : Nat}


/-- Only a ready element can occur in an instance list. Its single result,
    if it has one, has no additional place to force. -/
theorem SlotsAt.walk_ready {state : M} {prior : List Event}
    (slots : SlotsAt (Usize × Option outcome.Place) host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} {h : heap.Heap} {t : Usize} {x : Value}
    (ht : ThunkRep nodes h t.val (.ready x)) (W : eval.query.world.World)
    (bytes : stride.val < 2 ^ (m.bits - 1)) :
    eval.query.world.World.try_forced_insts (RecordBuffer.Blanket host)
      (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host) W h t state
      ⦃ r => WorldEnded m live prior Halt.Stop (do let v ← Lemma.Link.WorldStorage.directForced W h t; ok (v.1,v.2.1)) r ⦄ := by
  unfold Lemma.Link.WorldStorage.directForced eval.query.world.World.try_forced_insts
  cases ht with
  | @ready _ v x hc hv =>
    have read : ∃ o, cells.instance_of_value h v = ok o := by
      by_cases hx : ∃ I, x = .inst I
      · obtain ⟨I,rfl⟩ := hx
        obtain ⟨o,call,-⟩ := spec_imp_exists (gv_instance_of_value hv)
        exact ⟨o,call⟩
      · refine ⟨none,?_⟩
        cases hv <;> first
          | exact absurd ⟨_,rfl⟩ hx
          | exact given_instance_of_value_other _ _ _ (by assumption) (by intro i h; cases h)
    obtain ⟨o,call⟩ := read
    simp only [given_index_cell h t _ hc,call,bind_ok]
    cases o with
    | none =>
      simp only [bind_ok,uncurry,spec_ok]
      exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
        (by simpa using paid) rfl
    | some j =>
      obtain ⟨as',a,mid,result⟩ := slots.write_bounded width here paid
        (v := alloc.vec.Vec.new _) (j,none) (bound := 1) (by simp)
        (by have := usize_big; omega) (by simpa using bytes)
      rcases result with ⟨v1,write,push,ready,passed⟩ | ⟨reason,write,stop⟩
      · simp only [Lemma_irPlanTypingSlot.store,write,push,
          query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,spec_ok]
        exact .granted a ready passed rfl
      · simp only [write,query.astep.lists.allocated,
          core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,from_halt,spec_ok]
        exact WorldEnded.stopped paid a stop rfl


/-- A ready row cannot introduce a pending operand while copying its read set. -/
theorem MergeHost.walk_rows {state : M} {prior : List Event}
    (b : MergeHost host m live word entry) (slots : SlotsAt eval.query.world.Reached host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {s : eval.query.world.Reached} {xs : List Nat} (rep : IdSetRep s.reads xs)
    (W : eval.query.world.World) (atRow : RowsAt)
    {h : heap.Heap} {js : Slice (Usize × Option outcome.Place)}
    (ready : ∀ y ∈ js.val, y.2 = none)
    (paths : ∀ y ∈ js.val, ∃ p, row_at h y.1 atRow.key atRow.k = ok p)
    {out : alloc.vec.Vec eval.query.world.Reached} {i : Usize} (small : out.val.length + (js.val.length - i.val) ≤ bound)
    (few : xs.length < bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * stride.val < 2 ^ (m.bits - 1)) :

    eval.query.world.World.rows_of_element_loop (RecordBuffer.Blanket host)
      (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
      W h s atRow js out state i ⦃ r => ReadEnded m live prior
        (eval.query.world.World.rows_of_element_loop Lemma_irEvalQueryWorldRecordBuffer
          directIds (Lemma_irPlanTypingSlot _) W h s atRow js out () i) r ⦄ := by
  unfold ReadEnded
  unfold eval.query.world.World.rows_of_element_loop
  conv in (loop _ (W, out, (), i)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  conv in (eval.query.world.World.rows_of_element_loop.body _ _ _ _ _ _ _ W out () i) => unfold eval.query.world.World.rows_of_element_loop.body
  conv in (eval.query.world.World.rows_of_element_loop.body _ _ _ _ _ _ _ W out state i) => unfold eval.query.world.World.rows_of_element_loop.body
  by_cases lt : i < Slice.len js
  case neg =>
    simp only [lt,↓reduceIte,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hi : i.val < js.val.length := by simpa using lt
  let j := js.val[i.val].1
  have pick : js.val[i.val]? = some (j,none) := by
    rw [List.getElem?_eq_getElem hi,← ready _ (List.getElem_mem hi)]
  have idx := slice_index_ok (v := js) (u := i) (x := (j,none)) pick
  obtain ⟨p,read⟩ := paths _ (List.getElem_mem hi)
  change row_at h j atRow.key atRow.k = ok p at read
  obtain ⟨k,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by have := js.property; scalar_tac)
  have hk : k.val = i.val + 1 := by simpa using step
  simp only [lt,↓reduceIte,idx,read,bind_ok,uncurry]
  by_cases hit : p = true
  case neg =>
    simp only [hit,Bool.false_eq_true,↓reduceIte,inc,bind_ok]
    exact b.walk_rows slots width here paid rep W atRow ready paths (out := out) (i := k)
      (by omega) few room cells start bytes
  obtain ⟨as',a,mid,⟨temp,t,added,dst,copy,insert,active,pass,dc,di,-⟩ |
      ⟨reason,stop,denied⟩⟩ := b.walk_reads width here paid rep atRow.lid few room cells start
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
  rcases result with ⟨v,write,push,done,passed⟩ | ⟨reason,write,stop⟩
  · simp only [write,push,uncurry,bind_ok,
      inc]
    obtain ⟨v',eq,len⟩ := gv_push_ok out ⟨j,dst⟩ (by omega)
    rw [push,ok.injEq] at eq
    cases eq
    exact spec_mono (b.walk_rows slots width done passed rep W atRow ready paths (out := v) (i := k)
      (by rw [len]; simp; omega) few room cells start bytes) fun r later =>
        WorldEnded.prepend (WorldEnded.prepend later c pass) a paid
  · simp only [write,uncurry,bind_ok,
      from_halt,spec_ok]
    exact WorldEnded.prepend (WorldEnded.stopped pass c stop rfl) a paid
termination_by js.val.length - i.val
decreasing_by all_goals omega

end Lemma.Ir.Execution
