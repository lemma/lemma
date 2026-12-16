module
public import Proofs.Machine.BytesHeapVisit
public import Proofs.Machine.BytesGraphFinish
public import Proofs.Steps.ReplayRuns

/-! Strict violations collect sources directly into one growing index.
Each occurrence reaches insert, including repeated outcomes and shared sources. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.eval.outcomes Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

abbrev SourceCursor := alloc.vec.Vec Usize × KeyTable × Usize

/-- A source precedes its enclosing violation, which in turn precedes the heap index limit. -/
def sourceBound := min (2^56) (Usize.max - 2)

def SourceSet (first : KeyTable) (v : alloc.vec.Vec Usize) (t : KeyTable) :=
  S1Seen t v.val ∧ Inserts first t ∧ v.val.Nodup ∧ ∀ x ∈ v.val, x.val < sourceBound

def SourceRoom (first : KeyTable) (z : SourceCursor) :=
  SourceSet first z.1 z.2.1 ∧ GraphRoom z.1.val.length idBytes ∧ IndexHistory first z.2.1

theorem sourceRoom {first v t i} (new : KeyTable.new = ok first)
    (st : SourceSet first v t) : SourceRoom first (v,t,i) := by
  have count := s1_nodup_length st.2.2.1 st.2.2.2
  have lim : v.val.length ≤ graphLimit := count.trans ((min_le_left _ _).trans (by decide))
  have spare : t.entries.val.length + 1 ≤ Usize.max := by
    have := st.1.2.1
    have : 2 ≤ Usize.max := by scalar_tac
    unfold sourceBound at count
    omega
  exact ⟨st,graphRoomOf lim (by decide),indexHistoryOfRoom spare new st.2.1 (st.1.2.1.le.trans lim)⟩

abbrev collectBody (ss : Slice Usize) (z : SourceCursor) :=
  all_sources_loop0_loop0.body ss z.1 z.2.1 z.2.2

def SourceVisit (ss : Slice Usize) (first : KeyTable) (z : SourceCursor)
    (r : ControlFlow SourceCursor (alloc.vec.Vec Usize × KeyTable)) :=
  SourceRoom first z ∧ match r with
  | .done y => ss.val.length ≤ z.2.2.val ∧ y = (z.1,z.2.1)
  | .cont (v,t,i) => ∃ x b, ss.val[z.2.2.val]? = some x ∧
      z.2.1.insert (x,0#usize,0#usize) 0#usize = ok (b,t) ∧
      (b = true ↔ x ∉ z.1.val) ∧ (if b then z.1.push x else ok z.1) = ok v ∧
      v.val = S1Keep z.1.val x ∧ i.val = z.2.2.val+1

/-- Both source collectors execute this transition. Only the return
value at exhaustion differs between the two generated loops. -/
theorem sourceTransition {first ss a u j next}
    (new : KeyTable.new = ok first) (prev : SourceSet first a u)
    (ids : ∀ x ∈ (ss : Slice Usize).val, x.val < sourceBound)
    (body : collectBody ss (a,u,j) = ok (.cont next)) :
    SourceVisit ss first (a,u,j) (.cont next) ∧ SourceSet first next.1 next.2.1 := by
  dsimp only [collectBody,all_sources_loop0_loop0.body] at body
  split at body
  · obtain ⟨x,idx,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨b,t'⟩,ins,body⟩ := (bind_eq_ok ..).mp body
    simp only [Std.uncurry_apply_pair] at body
    obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨k,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have le := s1_nodup_length prev.2.2.1 prev.2.2.2
    have : 2 ≤ Usize.max := by scalar_tac
    unfold sourceBound at le
    obtain ⟨hit,seen⟩ := spec_at (s1_seen_insert u a.val x prev.1 (by omega)) ins
    have eq : w.val = S1Keep a.val x := by
      split at push
      · rename_i yes
        simp [S1Keep,hit.mp yes,Replay.vec_push_ok_val push]
      · rename_i no
        cases Result.ok_injective push
        simp [S1Keep,not_not.mp (mt hit.mpr no)]
    refine ⟨⟨sourceRoom new prev, x,b,QueryCanon.slice_index_eq_ok idx,ins,hit,push,eq,
      by simpa using (usize_add_eq_ok.mp inc).2⟩,?_⟩
    change SourceSet first w t'
    unfold SourceSet
    rw [eq]
    refine ⟨seen,.step prev.2.1 ins,s1_keep_nodup prev.2.2.1 x,?_⟩
    intro z hz
    rcases s1_mem_keep hz with mem | rfl
    · exact prev.2.2.2 z mem
    exact ids _ (List.mem_of_getElem? (QueryCanon.slice_index_eq_ok idx))
  · cases Result.ok_injective body

theorem collectSources {first v t ss y}
    (new : KeyTable.new = ok first) (st : SourceSet first v t)
    (ids : ∀ x ∈ (ss : Slice Usize).val, x.val < sourceBound)
    (call : all_sources_loop0_loop0 v t ss 0#usize = ok y) :
    History (collectBody ss) (SourceVisit ss first) (v,t,0#usize) y ∧ SourceSet first y.1 y.2 := by
  refine historyOfCall (fun z : SourceCursor => SourceSet first z.1 z.2.1)
    (fun p => SourceSet first p.1 p.2) call st ?_
  rintro ⟨a,u,j⟩ prev r body
  change SourceSet first a u at prev
  cases r with
  | cont next => exact sourceTransition new prev ids body
  | done y =>
    dsimp only [collectBody,all_sources_loop0_loop0.body] at body
    split at body
    · simp [bind_eq_ok,uncurry] at body
    cases Result.ok_injective body
    exact ⟨⟨sourceRoom new prev,by dsimp only; scalar_tac,rfl⟩,prev⟩

/-- The order on cell parts still bounds a source slice read before extension.
A value contributes the empty slice. -/
theorem sourceIds {h h' nodes o ss} (ext : HeapExtends h h') (wf : WfHeap nodes h')
    (cap : h'.cells.val.length ≤ 2^56) (read : sources_of h o = ok ss) :
    ∀ x ∈ ss.val, x.val < sourceBound := by
  cases o with
  | Val => cases Result.ok_injective read; change ∀ x ∈ ([] : List Usize), x.val < sourceBound; simp
  | Violation v =>
    have call := Replay.rx_heap_sources_of ext (v := v) read
    unfold eval.heap.Heap.sources_of at call
    obtain ⟨c,idx,call⟩ := (bind_eq_ok ..).mp call
    have pos := QueryCanon.vec_index_eq_ok idx
    cases c <;> simp at call
    rename_i s
    have eq := ((range_of_eq_ok_iff h'.ids s ss).mp call).2
    intro x hx
    rw [eq] at hx
    have lt := wf.2.1 _ _ pos x.val (List.mem_map_of_mem (f := fun u : Usize => u.val) hx)
    have room := Replay.wf_room wf
    have inside := (List.getElem?_eq_some_iff.mp pos).1
    unfold sourceBound
    omega

abbrev sourceBody (h : eval.heap.Heap) (os : Slice eval.outcome.Outcome) (z : SourceCursor) :=
  all_sources_loop0.body h os z.1 z.2.1 z.2.2

def SourceBatch (h : eval.heap.Heap) (os : Slice eval.outcome.Outcome) (first : KeyTable)
    (z : SourceCursor) (r : ControlFlow SourceCursor (alloc.vec.Vec Usize)) :=
  SourceRoom first z ∧ match r with
  | .done v => v = z.1
  | .cont (v,t,i) => ∃ o ss, os.val[z.2.2.val]? = some o ∧ sources_of h o = ok ss ∧
      History (collectBody ss) (SourceVisit ss first) (z.1,z.2.1,0#usize) (v,t) ∧
      i.val = z.2.2.val+1

def SourcePath (h : eval.heap.Heap) (os : Slice eval.outcome.Outcome) (v : alloc.vec.Vec Usize) :=
  ∃ first, KeyTable.new = ok first ∧
    History (sourceBody h os) (SourceBatch h os first) (alloc.vec.Vec.new _,first,0#usize) v ∧
    v.val.Nodup ∧ GraphRoom v.val.length idBytes

theorem sourcePath {h h' nodes os v}
    (ext : HeapExtends h h') (wf : WfHeap nodes h') (cap : h'.cells.val.length ≤ 2^56)
    (call : all_sources h os = ok v) : SourcePath h os v := by
  unfold all_sources at call
  obtain ⟨first,new,run⟩ := (bind_eq_ok ..).mp call
  obtain ⟨u,init,empty⟩ := spec_imp_exists s1_seen_new
  cases Result.ok_injective (init.symm.trans new)
  refine ⟨first,new,historyOfCall (fun z : SourceCursor => SourceSet first z.1 z.2.1)
    (fun y => y.val.Nodup ∧ GraphRoom y.val.length idBytes) run
    ⟨empty,.refl,by simp,by simp⟩ ?_⟩
  rintro ⟨a,t,i⟩ prev r body
  have room := sourceRoom (i := i) new prev
  dsimp only [sourceBody,all_sources_loop0.body] at body
  split at body
  · obtain ⟨o,idx,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨ss,read,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨w,u⟩,build,body⟩ := (bind_eq_ok ..).mp body
    simp only [Std.uncurry_apply_pair] at body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    obtain ⟨path,next⟩ := collectSources new prev (sourceIds ext wf cap read) build
    exact ⟨⟨room,o,ss,QueryCanon.slice_index_eq_ok idx,read,path,
      by simpa using (usize_add_eq_ok.mp inc).2⟩,next⟩
  · cases Result.ok_injective body
    exact ⟨⟨room,rfl⟩,prev.2.2.1,room.2.1⟩

def StrictSources (h : eval.heap.Heap) (os : Slice eval.outcome.Outcome)
    (result : Strict) (hv : eval.heap.Heap) :=
  ∀ o, result = .Violation o → ∃ v id, all_val os = ok false ∧ combined h os = ok (some o,hv) ∧
    all_sources h os = ok v ∧ SourcePath h os v ∧ violation_of h v.deref = ok (some o,hv) ∧
    o = .Violation id ∧ DraftCall h (.Violation v.deref) id hv

theorem strictSources {h os result hv}
    (call : strict h os = ok (result,hv))
    (bounds : ∀ o, result = .Violation o → ∃ nodes h', HeapExtends h h' ∧ WfHeap nodes h' ∧
      h'.cells.val.length ≤ 2^56 ∧
      (StoreBytes hv ∨ (WfHeap nodes h ∧ CellsSmall h ∧ h.cells.val.length ≤ visitCells ∧
       h.cells.val.length + 2 ≤ Usize.max))) : StrictSources h os result hv := by
  rintro o rfl
  obtain ⟨nodes,h',ext,wf,cap,paid⟩ := bounds o rfl
  unfold strict at call
  obtain ⟨b,check,call⟩ := (bind_eq_ok ..).mp call
  cases b with
  | true =>
    obtain ⟨v,-,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
  | false =>
    obtain ⟨⟨opt,h1⟩,comb,call⟩ := (bind_eq_ok ..).mp call
    cases opt with
    | none => simp [uncurry] at call
    | some out =>
      cases Result.ok_injective call
      have run := comb
      unfold combined at run
      obtain ⟨v,build,finish⟩ := (bind_eq_ok ..).mp run
      have put := finish
      unfold violation_of at put
      obtain ⟨b,-,put⟩ := (bind_eq_ok ..).mp put
      split at put
      · cases Result.ok_injective put
      obtain ⟨⟨id,h2⟩,intern,put⟩ := (bind_eq_ok ..).mp put
      cases Result.ok_injective put
      have path := sourcePath ext wf cap build
      refine ⟨v,id,check,comb,build,path,finish,rfl,draftCall intern ?_⟩
      rcases paid with room | ⟨pre,small,bound,spare⟩
      · exact room
      obtain ⟨first,-,-,-,room⟩ := path
      exact violationStore spare pre small bound (by simpa using room.1) intern

/-- On a size violation the returned heap is the strict result itself.
Recover the extension from the actual size builder and strict call. -/
theorem sizeSources {ctx h names os ps h1 all result hv nodes}
    (wf : WfHeap nodes h)
    (build : eval.units.size_places ctx h names os = ok (ps,h1))
    (test : strict h1 all = ok (result,hv))
    (post : ∀ o, result = .Violation o → WfHeap nodes hv ∧ hv.cells.val.length ≤ 2^56 ∧ HeapBytes hv) :
    StrictSources h1 all result hv := by
  refine strictSources test ?_
  intro o eq
  obtain ⟨wf',cap,bytes⟩ := post o eq
  have before := Replay.runs_size_places (nodes := nodes) ctx names os (fun _ => True) h _ build
  have after := Replay.runs_strict (nodes := nodes) all (fun _ => True) h1 _ test
  have le : h1.cells.val.length ≤ hv.cells.val.length := after.2.1
  have room := Replay.wf_room wf'
  have light := (before.2.2 (Replay.lightInv_of_wf wf) (by change h1.cells.val.length < _; omega)).1
  exact ⟨nodes,hv,(after.2.2 light (by change hv.cells.val.length < _; omega)).2.1,wf',cap,.inl (storePrefix (heapExtends_refl _) bytes)⟩

end Lemma.Machine.GlobalBytes
