module
public import Proofs.Query.WalkRowWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure
open plan.occurrences.Direct.Insts QuerySearch

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry stride pair : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {heap : heap.Heap} {ps : List Place}

/-- The ready list elements each contribute at most one row. A refusal while
    forcing one element is saved in the loop's need field until its next guard. -/
theorem MergeHost.walk_row_loop {state : M} {prior : List Event}
    (b : MergeHost host m live word entry)
    (slots : SlotsAt eval.query.world.Reached host m live stride)
    (pairs : SlotsAt (Usize × Option outcome.Place) host m live pair)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hw : WfHeap nodes heap) (hroom : ps.length ≤ heapRoom + 1)
    (W : eval.query.world.World) (i : Usize) {is : IdSet} {S0 : Place → Prop}
    (hs : PlacesOf ps is S0) {lid key : Usize} {K : Key} (hK : PathRep heap key.val K)
    (k : Option Usize) {ρ : Place} (hlid : ps[lid.val]? = some ρ)
    (r : eval.query.table.Record) {j : Usize} {out : alloc.vec.Vec eval.query.world.Reached}
    (ready : ∀ t ∈ r.elems.items.val, ∃ x, ThunkRep nodes heap t.val (.ready x))
    {C : Instance → Place → Prop} (kids : Kids nodes heap ps S0 C out.val)
    (small : out.val.length + (r.elems.items.val.length - j.val) ≤ bound)
    (few : ps.length < bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * stride.val < 2 ^ (m.bits - 1)) (one : pair.val < 2 ^ (m.bits - 1)) :
    try_row_children_loop (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
      (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      W heap i is k state out r lid key none j ⦃ z => ReadEnded m live prior
        (try_row_children_loop Lemma_irEvalQueryWorldRecordBuffer directIds
          (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
          W heap i is k () out r lid key none j) z ⦄ := by
  unfold ReadEnded try_row_children_loop
  conv in (loop _ (W,heap,(),out,none,j)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  conv in (try_row_children_loop.body _ _ _ _ _ _ _ _ _ _ W heap () out none j) =>
    unfold try_row_children_loop.body
  conv in (try_row_children_loop.body _ _ _ _ _ _ _ _ _ _ W heap state out none j) =>
    unfold try_row_children_loop.body
  simp only [core.option.Option.is_none,Option.isNone_none,↓reduceIte]
  by_cases lt : j < r.elems.items.len
  case neg =>
    simp only [lt,↓reduceIte,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hj : j.val < r.elems.items.val.length := by simpa using lt
  obtain ⟨roomResult,check,extent⟩ := spec_imp_exists (table_room_spec out.len)
  simp only [lt,↓reduceIte,check,bind_ok]
  cases roomResult
  case Err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hout : out.val.length ≤ heapRoom := by simpa using extent
  let t := r.elems.items.val[j.val]
  have pick : r.elems.items.val[j.val]? = some t := List.getElem?_eq_getElem hj
  obtain ⟨x,ht⟩ := ready t (List.getElem_mem hj)
  obtain ⟨n,inc,step⟩ := usize_add_ok (x := j) (y := 1#usize) (by scalar_tac)
  have hn : n.val = j.val + 1 := by simpa using step
  simp only [core.result.Result.Insts.CoreOpsTry.branch,vec_index_ok pick,bind_ok,Std.bind_assoc]
  refine spec_bind (pairs.walk_ready width here paid ht W one) ?_
  rintro ⟨decision,W1,u⟩ ⟨as',a,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,inc,bind_ok]
    rw [loop.eq_1]
    simp only [try_row_children_loop.body,core.option.Option.is_none,Option.isNone_some,
      Bool.false_eq_true,↓reduceIte,bind_ok,spec_ok]
    exact WorldEnded.stopped paid a stop rfl
  obtain ⟨_,force,fs,rfl,h1,h2,h3,h4⟩ := spec_imp_exists (forced_ready_spec (W := W) ht)
  simp only [Lemma.Link.WorldStorage.directForced,force,bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl⟩ := same
  have dv := deref_val fs
  let s : eval.query.world.Reached := ⟨i,is⟩
  let atRow : RowsAt := ⟨lid,key,k⟩
  have paths : ∀ y ∈ (alloc.vec.Vec.deref fs).val, ∃ p, row_at heap y.1 key k = ok p := by
    rw [dv]
    intro y hy
    obtain ⟨J,-,rep⟩ := h3 y hy
    obtain ⟨p,call,-⟩ := spec_imp_exists (row_at_spec hw rep hK k)
    exact ⟨p,call⟩
  obtain ⟨ids,rep,valid,-⟩ := id hs
  have count := (nodup_lt_length rep.2.1 valid).trans_lt few
  simp only [force,uncurry,bind_ok,eval.query.world.World.rows_of_element,Std.bind_assoc]
  refine spec_bind (b.walk_rows slots width active pass (s := s) rep W atRow
    (by rw [dv]; exact h2) paths (i := 0#usize) (out := out)
    (by rw [dv]; simp; omega) count room cells start bytes) ?_
  rintro ⟨res,W2,out2,u2⟩ ⟨bs,c,result⟩
  dsimp only at result ⊢
  rcases result with ⟨alive,passed,equal⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [from_halt,bind_ok,spec_ok]
    exact WorldEnded.prepend (WorldEnded.stopped pass c stop rfl) a paid
  obtain ⟨_,run,out3,rfl,nextKids,len⟩ := spec_imp_exists (rows_of_element_spec
    (W := W) (s := s) (fs := alloc.vec.Vec.deref fs) hw hroom hs hK k hlid
    (by rw [dv]; exact h1) (by rw [dv]; exact h2) (by rw [dv]; exact h3)
    (by rw [dv]; exact h4) hout kids)
  unfold eval.query.world.World.rows_of_element at run
  obtain ⟨⟨z,w3,v3,⟨⟩⟩,loopRun,answer⟩ := (bind_eq_ok ..).mp run
  simp only [uncurry,ok.injEq,Prod.mk.injEq] at answer
  rcases answer with ⟨az,aw,_,av,_⟩
  subst z w3 v3
  simp only [s,atRow,loopRun,bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at equal
  obtain ⟨ar,aw,av⟩ := equal
  subst res W2 out2
  simp only [s,loopRun,bind_ok,inc]
  exact spec_mono (b.walk_row_loop slots pairs width alive passed hw hroom W i hs hK k hlid r
    ready nextKids (j := n) (by omega) few room cells start bytes one) fun z later =>
      WorldEnded.prepend (WorldEnded.prepend later c pass) a paid
termination_by r.elems.items.val.length - j.val
decreasing_by omega

end Lemma.Ir.Execution
