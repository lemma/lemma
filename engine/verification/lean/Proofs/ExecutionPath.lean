module
public import Proofs.ExecutionHeap

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lemma.Bytes

variable {M : Type} {host : storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {word cell : Usize} {g : Growth}

variable {capacity : Nat}

/-- The slot buffer is observed after the cell reservation, so a host can
decide at the prefix that includes any request for the cell itself. -/
def IndexCapacity (capacity : Nat) (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (word : Usize) (h : heap.Heap) (prior : List Event) : Prop :=
  ∀ s, live s prior → AtCapacity capacity host m live word s prior h.index.slots
    (grownSlots h.index.slots.val.length - 1)

noncomputable def newCellEvents (capacity : Nat) (g : Growth) (cell word : Usize)
    (h : heap.Heap) : List Event :=
  g.push cell.val h.cells.val.length ++
    if h.cells.val.length + 1 > h.index.slots.val.length / 2 then
      bufferEvents capacity word.val (grownSlots h.index.slots.val.length) else []

noncomputable def bareEvents (capacity : Nat) (payload : List Event) (g : Growth) (cell word : Usize)
    (h : heap.Heap) (d : heap.Draft) : List Event :=
  cellStorage payload g cell.val word.val h.cells.val.length h.index.slots.val.length capacity
    (grownSlots h.index.slots.val.length) ((okOpt (h.find d)).join.map UScalar.val)

noncomputable def pathEvents (capacity : Nat) (g : Growth) (cell word : Usize) (h : heap.Heap)
    (parent : Usize) (part : heap.Seg) : List Event :=
  bareEvents capacity [] g cell word h (.PathPush parent part)

/-- The cell and its index are reserved after the payload is available.
No slot is published if either reservation fails. -/
theorem reserve_cell_same
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    {h out : heap.Heap} {id : Usize} {d : heap.Draft}
    (ordinary : h.intern d = ok (id,out)) (find : h.find d = ok none)
    (slots : IndexCapacity capacity host m live word h
      (prior ++ g.push cell.val h.cells.val.length))
    (physical : g.At host m live cell state prior h.cells) :
    let history := prior ++ newCellEvents capacity g cell word h
    ∃ next, (∃ grow ready, h.try_reserve_cell host state = ok (.Ok grow,h,next) ∧
      (if grow then h.grow else ok h) = ok ready ∧ ready.insert_new d = ok (id,out) ∧ live next history ∧ Passed m history) ∨
      ∃ reason, h.try_reserve_cell host state = ok (.Err reason,h,next) ∧
        GrowthStop m history reason := by
  unfold heap.Heap.intern at ordinary
  rw [find, bind_ok] at ordinary
  have run := ordinary
  unfold heap.Heap.try_reserve_cell newCellEvents
  dsimp only at run ⊢
  obtain ⟨n,inc,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨half,div,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨idx,resize,done⟩ := (bind_eq_ok ..).mp run
  have hn : n.val = h.cells.val.length + 1 := (usize_add_eq_ok.mp inc).2
  have small : h.cells.val.length < Usize.max := by scalar_tac
  obtain ⟨q,hq,hval⟩ := UScalar.div_spec h.index.slots.len (y := 2#usize) (by simp)
  rw [div,ok.injEq] at hq
  subst q
  have hh : half.val = h.index.slots.val.length / 2 := hval
  have active : (n > half) = (h.cells.val.length + 1 > h.index.slots.val.length / 2) := by
    change (n.val > half.val) = _
    rw [hn,hh]
  obtain ⟨⟨decision,s,v⟩,reserve,same,status⟩ := spec_imp_exists
    (Growth.reserve_next physical here passed width small)
  change v = h.cells at same
  subst v
  simp only [reserve,uncurry,bind_ok,← List.append_assoc]
  cases decision with
  | Err reason =>
    refine ⟨s,.inr ⟨reason,?_,growthStop_of status.1 (status.2 _)⟩⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok =>
    obtain ⟨alive,pass,backed⟩ := status
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,inc,div]
    split at resize
    next grow =>
      obtain ⟨count,size,countEq⟩ := spec_imp_exists (grown_count_spec h.index.slots.len)
      rw [alloc.vec.Vec.len_val,alloc.vec.Vec.length] at countEq
      have observed : AtCapacity capacity host m live word s
          (prior ++ g.push cell.val h.cells.val.length) h.index.slots (count.val - 1) := by
        rw [countEq]
        exact slots s alive
      obtain ⟨⟨decision,t,v⟩,growCall,same,status⟩ := spec_imp_exists
        (AtCapacity.reserve_count (count := count) observed alive pass width)
      change v = h.index.slots at same
      subst v
      simp only [grow,ite_true,← active,← countEq,size,growCall,uncurry,bind_ok]
      cases decision with
      | Err reason =>
        refine ⟨t,.inr ⟨reason,?_,growthStop_of status.1 (by simpa using status.2 [])⟩⟩
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok =>
        refine ⟨t,.inl ⟨true,idx,?_,resize,done,status.1,status.2.1⟩⟩
        simp
    next kept =>
      have same := ok_injective resize
      subst idx
      simp only [← active,kept,ite_false,List.append_nil]
      exact ⟨s,.inl ⟨false,h,by simp,rfl,done,alive,pass⟩⟩

theorem cell_space_same
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    {h out : heap.Heap} {id : Usize} {d : heap.Draft}
    (ordinary : h.intern d = ok (id,out)) (find : h.find d = ok none)
    (slots : IndexCapacity capacity host m live word h
      (prior ++ g.push cell.val h.cells.val.length))
    (physical : g.At host m live cell state prior h.cells) :
    let history := prior ++ newCellEvents capacity g cell word h
    ∃ next, (∃ ready, h.try_cell_space host state = ok (.Ok (),ready,next) ∧
      (ready = h ∨ h.grow = ok ready) ∧ ready.insert_new d = ok (id,out) ∧ live next history ∧ Passed m history) ∨
      ∃ reason, h.try_cell_space host state = ok (.Err reason,h,next) ∧
        GrowthStop m history reason := by
  obtain ⟨t,⟨grow,ready,reserved,resize,done,alive,pass⟩ | ⟨reason,denied,stop⟩⟩ :=
    reserve_cell_same width here passed ordinary find slots physical
  · refine ⟨t,.inl ⟨ready,?_,?_,done,alive,pass⟩⟩
    · cases grow <;> simp [heap.Heap.try_cell_space,reserved,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at resize ⊢
      · rw [resize]
      · rw [resize,bind_ok]
    · cases grow
      · exact Or.inl (ok_injective resize).symm
      · exact Or.inr resize
  · refine ⟨t,.inr ⟨reason,?_,stop⟩⟩
    simp [heap.Heap.try_cell_space,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

theorem insert_new_same
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    {h out : heap.Heap} {id : Usize} {d : heap.Draft}
    (ordinary : h.intern d = ok (id,out)) (find : h.find d = ok none)
    (slots : IndexCapacity capacity host m live word h
      (prior ++ g.push cell.val h.cells.val.length))
    (physical : g.At host m live cell state prior h.cells) :
    let history := prior ++ newCellEvents capacity g cell word h
    ∃ next, (h.try_insert_new host d state = ok (.Ok id,out,next) ∧
      live next history ∧ Passed m history) ∨
      ∃ reason, h.try_insert_new host d state = ok (.Err reason,h,next) ∧
        GrowthStop m history reason := by
  obtain ⟨next,⟨ready,start,_,finish,alive,pass⟩ | ⟨reason,stop,failure⟩⟩ :=
    cell_space_same width here passed ordinary find slots physical
  · refine ⟨next,.inl ⟨?_,alive,pass⟩⟩
    simp [heap.Heap.try_insert_new,start,finish,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  · refine ⟨next,.inr ⟨reason,?_,failure⟩⟩
    simp [heap.Heap.try_insert_new,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

/-- Drafts whose insertion writes no variable-length payload. -/
def BareDraft (h : heap.Heap) (d : heap.Draft) : Prop :=
  match d with
  | .PathPush .. | .FrameRoot .. | .Inst .. | .Pending .. | .Ready .. | .Frame ..
  | .Range .. | .Bool .. | .Num (.Small _) | .Amount (.Small _) .Ratio => True
  | .Source _ (.ScalePositive _ _ (.Small _)) | .Source _ .Present
  | .Source _ (.KeyContainsValue _)
  | .Source _ .DivisorNotZero | .Source _ (.StepPositive _)
  | .Source _ (.WithinExactLimit _) | .Source _ .ListNotEmpty | .Source _ (.CountWhole _) => True
  | .Violation ss => SourceSuffix h.ids.val ss.val
  | _ => False

/-- A miss needs just one cell and, at half occupancy, a replacement index.
The old heap stays available on both refusal paths. A hit does not observe
the layout or request a buffer. -/
theorem bare_same
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    {h out : heap.Heap} {id : Usize} {d : heap.Draft}
    (bare : BareDraft h d)
    (ordinary : h.intern d = ok (id,out))
    (slots : h.find d = ok none → IndexCapacity capacity host m live word h
      (prior ++ g.push cell.val h.cells.val.length))
    (miss : h.find d = ok none → g.At host m live cell state prior h.cells) :
    let history := prior ++ bareEvents capacity [] g cell word h d
    ∃ next, (h.try_bare host d state = ok (.Ok id,out,next) ∧
      live next history ∧ Passed m history) ∨
      ∃ reason, h.try_bare host d state = ok (.Err reason,h,next) ∧
        GrowthStop m history reason := by
  have run := ordinary
  unfold heap.Heap.intern at run
  obtain ⟨hit,find,run⟩ := (bind_eq_ok ..).mp run
  dsimp only
  unfold heap.Heap.try_bare bareEvents cellStorage
  rw [find,bind_ok,show okOpt (ok hit) = some hit from rfl]
  cases hit with
  | some k =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective run)
    exact ⟨state,.inl ⟨rfl,by simpa using here,by simpa using passed⟩⟩
  | none =>
    have step := insert_new_same width here passed ordinary find (slots find) (miss find)
    cases d <;> try contradiction
    all_goals simpa [newCellEvents] using step

theorem path_push_same
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    {h out : heap.Heap} {parent id : Usize} {part : heap.Seg}
    (ordinary : cells.path_push h parent part = ok (id,out))
    (slots : IndexCapacity capacity host m live word h
      (prior ++ g.push cell.val h.cells.val.length))
    (miss : h.find (.PathPush parent part) = ok none → g.At host m live cell state prior h.cells) :
    let history := prior ++ pathEvents capacity g cell word h parent part
    ∃ next, (h.try_path_push host parent part state = ok (.Ok id,out,next) ∧
      live next history ∧ Passed m history) ∨
      ∃ reason, h.try_path_push host parent part state = ok (.Err reason,h,next) ∧
        GrowthStop m history reason := by
  exact bare_same (d := .PathPush parent part) width here passed trivial ordinary (fun _ => slots) miss

theorem frame_same
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    {h out : heap.Heap} {inst id : Usize} {owner : Option Usize}
    (ordinary : cells.make_frame h inst owner = ok (id,out))
    (slots : IndexCapacity capacity host m live word h
      (prior ++ g.push cell.val h.cells.val.length))
    (miss : h.find (.FrameRoot inst owner) = ok none → g.At host m live cell state prior h.cells) :
    let history := prior ++ bareEvents capacity [] g cell word h (.FrameRoot inst owner)
    ∃ next, (h.try_frame host inst owner state = ok (.Ok id,out,next) ∧
      live next history ∧ Passed m history) ∨
      ∃ reason, h.try_frame host inst owner state = ok (.Err reason,h,next) ∧
        GrowthStop m history reason := by
  exact bare_same (d := .FrameRoot inst owner) width here passed trivial ordinary (fun _ => slots) miss

noncomputable def argumentEvents (ag : Growth) (chunk : Usize) (h : heap.Heap) : List Event :=
  emptyArgumentStorage ag chunk.val h.args.val.length (h.args.val.getLast?.map (·.val.length))

/-- The extra slot is for the outer vector. The inner vector is empty and
needs no allocation even when there was no argument storage at all. -/
private theorem argument_chunk {h : heap.Heap} {α : Type} (yes no : Result α) :
    (if h.args.len = 0#usize then yes else do
      let i ← h.args.len - 1#usize
      let last ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) h.args i
      if last.len > heap.CHUNK then yes else no) =
    if (h.args.val.getLast?.map (·.val.length)).any (· ≤ 65536) then no else yes := by
  split
  next zero =>
    have len : h.args.val.length = 0 := by
      scalar_tac
    simp [List.length_eq_zero_iff.mp len]
  next nonzero =>
    have pos : 0 < h.args.val.length := by scalar_tac
    obtain ⟨i,sub,isub⟩ := usize_sub_ok (x := h.args.len) (y := 1#usize) (by scalar_tac)
    have num : i.val = h.args.val.length - 1 := by scalar_tac
    obtain ⟨last,hv⟩ : ∃ v, h.args.val[i.val]? = some v :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    rw [sub,bind_ok,vec_index_ok hv,bind_ok,List.getLast?_eq_getElem?,← num,hv]
    have bound := chunk_val
    simp [UScalar.lt_equiv,bound]
    split <;> split <;> first | rfl | omega

theorem root_same
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    {h out : heap.Heap} {defn id chunk : Usize} {ag : Growth}
    (ordinary : cells.make_instance h defn 0#usize (alloc.vec.Vec.new heap.Arg) = ok (id,out))
    (small : h.args.val.length < Usize.max)
    (args : ag.At host m live chunk state prior h.args)
    (slots : IndexCapacity capacity host m live word h
      (prior ++ argumentEvents ag chunk h ++ g.push cell.val h.cells.val.length))
    (space : ∀ t, live t (prior ++ argumentEvents ag chunk h) →
      g.At host m live cell t (prior ++ argumentEvents ag chunk h) h.cells) :
    let d := heap.Draft.Instance defn 0#usize (Array.to_slice (Std.Array.empty heap.Arg))
    let history := prior ++ bareEvents capacity (argumentEvents ag chunk h) g cell word h d
    ∃ next, (h.try_root host defn state = ok (.Ok id,out,next) ∧
      live next history ∧ Passed m history) ∨
      ∃ reason, h.try_root host defn state = ok (.Err reason,h,next) ∧
        GrowthStop m history reason := by
  let d := heap.Draft.Instance defn 0#usize (Array.to_slice (Std.Array.empty heap.Arg))
  have plain : h.intern d = ok (id,out) := ordinary
  have run := plain
  unfold heap.Heap.intern at run
  obtain ⟨hit,find,run⟩ := (bind_eq_ok ..).mp run
  dsimp only
  unfold heap.Heap.try_root
  rw [lift_ok,bind_ok]
  unfold heap.Heap.try_bare bareEvents cellStorage
  rw [find,bind_ok,show okOpt (ok hit) = some hit from rfl]
  cases hit with
  | some k =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective run)
    exact ⟨state,.inl ⟨rfl,by simpa using here,by simpa using passed⟩⟩
  | none =>
    dsimp only [d]
    rw [argument_chunk]
    unfold argumentEvents emptyArgumentStorage at space slots ⊢
    split
    next reuse =>
      simp only [reuse,ite_true,List.append_nil] at space slots
      simpa [newCellEvents] using insert_new_same width here passed plain find slots (space state here)
    next needed =>
      simp only [needed] at space slots
      obtain ⟨⟨decision,s,v⟩,reserve,same,status⟩ := spec_imp_exists
        (Growth.reserve_next args here passed width small)
      change v = h.args at same
      subst v
      simp only [reserve,uncurry,bind_ok,
        show ((some (none : Option Usize)).join.map UScalar.val).isSome = false from rfl,
        Bool.false_eq_true,ite_false,← List.append_assoc]
      cases decision with
      | Err reason =>
        refine ⟨s,.inr ⟨reason,?_,(growthStop_of status.1 (status.2 _)).extend _⟩⟩
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok =>
        obtain ⟨alive,pass,backed⟩ := status
        simpa [core.result.Result.Insts.CoreOpsTry.branch,newCellEvents] using
          insert_new_same width alive pass plain find slots (space s alive)

/-- Starting with the empty path, each completed insertion can be replayed
and the returned id is in range. The failure alternative preserves every id. -/
theorem RequestPaths.checked_push {h : heap.Heap} (before : RequestPaths h)
    (parent : Usize) (part : heap.Seg) (inside : parent.val < h.cells.val.length)
    (room : h.cells.val.length + 2 ≤ Usize.max)

    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    (slots : IndexCapacity capacity host m live word h
      (prior ++ g.push cell.val h.cells.val.length))
    (miss : h.find (.PathPush parent part) = ok none → g.At host m live cell state prior h.cells) :
    let history := prior ++ pathEvents capacity g cell word h parent part
    ∃ next, (∃ id out, h.try_path_push host parent part state = ok (.Ok id,out,next) ∧
      cells.path_push h parent part = ok (id,out) ∧ RequestPaths out ∧
      id.val < out.cells.val.length ∧ out.cells.val.length ≤ h.cells.val.length + 1 ∧
      live next history ∧ Passed m history) ∨
      ∃ reason, h.try_path_push host parent part state = ok (.Err reason,h,next) ∧
        GrowthStop m history reason := by
  obtain ⟨⟨id,out⟩,call,valid,bound,size⟩ := spec_imp_exists (before.push parent part inside room)
  obtain ⟨next,⟨okCall,alive,pass⟩ | failure⟩ := path_push_same width here passed call slots miss
  · exact ⟨next,.inl ⟨id,out,okCall,call,valid,bound,size,alive,pass⟩⟩
  · exact ⟨next,.inr failure⟩

end Lemma.Ir.Execution
