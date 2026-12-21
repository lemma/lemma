module
public import Proofs.Machine.RootRoom
public import Proofs.ExecutionRestart
public import Proofs.Query.GlobalMarks

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval Lemma.Bytes Lemma.Machine

/-- The outstanding reservations at any stage of building the root. The
number of occupied cells includes the request paths. The index maintains
its load factor and its final slot count throughout construction. -/
structure RootBatch (h : heap.Heap) (count slots : Nat) : Prop where
  valid : WfHeap [] h
  left : h.cells.val.length ≤ count
  doubled : Doubled h.cells.val.length h.index.slots.val.length
  target : rootSlots h.index.slots.val.length count = slots
  room : 4 * count ≤ Usize.max

variable {h : heap.Heap} {count slots : Nat}

theorem RootBatch.fits (batch : RootBatch h count slots) :
    h.cells.val.length ≤ count ∧ h.index.slots.val.length ≤ slots := by
  have pos := batch.valid.inv.index.1
  exact ⟨batch.left,batch.target ▸ (root_slots_bounds _ count (by omega)).2.1⟩

theorem RootBatch.finish (batch : RootBatch h count slots) (done : h.cells.val.length = count) :
    h.index.slots.val.length = slots := by
  have := batch.doubled.1
  rw [← batch.target,root_slots_final (by omega)]

theorem RootBatch.append (batch : RootBatch h count slots) (more : h.cells.val.length < count)
    (d : heap.Draft) (bare : ¬NeedsExprs d) (valid : DraftValid h d)
    (inside : ∀ j ∈ draftParts d, j < h.cells.val.length)
    (range : DraftInRange 0 d) (keys : KeysFit d)
    (fresh : ∀ c ∈ h.cells.val, ¬CellDraft h c d) :
    h.intern d ⦃ r => RootBatch r.2 count slots ∧ r.1.val = h.cells.val.length ∧
      ∃ c, r.2.cells.val = h.cells.val ++ [c] ∧ CellDraft r.2 c d ⦄ := by
  have room := batch.room
  have next : h.cells.val.length + 2 ≤ Usize.max := by omega
  obtain ⟨id,out,call,_,wf,_,⟨c,atId,view⟩,_,added⟩ :=
    heap_intern_spec h d batch.valid (fun needs => (bare needs).elim)
      next valid inside range keys
  rw [call,spec_ok]
  have draft := (view_eq_ok_iff _ _ _).mp view
  have changed : out ≠ h := by
    intro eq
    subst out
    exact fresh c (List.mem_of_getElem? atId) draft
  obtain ⟨new,write,pos⟩ := added.resolve_left changed
  rw [write,pos,List.getElem?_append_right (le_refl _),Nat.sub_self,
    List.getElem?_cons_zero,Option.some.injEq] at atId
  subst new
  obtain ⟨r,returned,_,growth,_⟩ := spec_imp_exists (intern_slots_spec h d
    batch.valid.inv.index batch.valid.inv.few next (draftFits_of valid keys))
  obtain rfl := ok_injective (returned.symm.trans call)
  have step := growth.resolve_left changed
  have posSlots : 0 < h.index.slots.val.length := Nat.zero_lt_of_lt batch.valid.inv.index.1
  have size : out.cells.val.length = h.cells.val.length + 1 := by simp [write]
  refine ⟨⟨wf,by dsimp only; omega,?_,?_,room⟩,pos,c,write,draft⟩
  · rw [size]
    exact batch.doubled.add posSlots step (by omega)
  · exact (root_slots_step posSlots more room step).1.symm.trans batch.target

/-- Paths contain no instance and no frame. The first call therefore
consumes one cell and the header for its empty argument vector. -/
theorem RequestPaths.start_roots (before : RequestPaths h)
    (defn : Usize) (more : h.cells.val.length < count) (room : 4 * count ≤ Usize.max) :
    cells.make_instance h defn 0#usize (alloc.vec.Vec.new heap.Arg) ⦃ r =>
      RootBatch r.2 count (rootSlots h.index.slots.val.length count) ∧
      r.2.cells.val.length = h.cells.val.length + 1 ∧
      r.1.val = h.cells.val.length ∧ r.2.args.val.length = 1 ∧
      ∀ i o, heap.Cell.FrameRoot i o ∉ r.2.cells.val ⦄ := by
  let d := heap.Draft.Instance defn 0#usize (Array.to_slice (Std.Array.empty heap.Arg))
  have start : RootBatch h count (rootSlots h.index.slots.val.length count) :=
    ⟨before.valid,by omega,before.doubled (by omega),rfl,room⟩
  have inside : ∀ j ∈ draftParts d, j < h.cells.val.length := by
    have := lt_of_cell before.valid.pathEnd
    change ∀ j ∈ ([0] : List Nat), j < h.cells.val.length
    simpa using this
  have absent : ∀ c ∈ h.cells.val, ¬CellDraft h c d := by
    intro c member
    rcases before.paths c member with rfl | ⟨_,_,rfl⟩ <;> simp [CellDraft,d]
  obtain ⟨⟨id,out⟩,call,batch,pos,c,write,view⟩ := spec_imp_exists
    (start.append more d (by simp [NeedsExprs,d]) trivial inside trivial trivial absent)
  change h.intern d ⦃ _ ⦄
  rw [call,spec_ok]
  have size : out.cells.val.length = h.cells.val.length + 1 := by simp [write]
  have zero := before.args
  dsimp only [d] at view
  cases c <;> simp only [CellDraft] at view
  obtain ⟨_,_,⟨chunk,atChunk,_⟩,_⟩ := view
  refine ⟨batch,size,pos,?_,?_⟩
  · have next : h.cells.val.length + 2 ≤ Usize.max := by omega
    rcases intern_args before.valid.inv.index next call with eq | ⟨ix,c,v,place,args⟩
    · change out = h at eq
      rw [eq] at size
      omega
    have few : ChunksFew { h with index := ix } := before.valid.inv.few
    obtain ⟨r,placed,⟨_,_,_,_,_,lengths⟩,_⟩ := spec_imp_exists
      (place_spec {h with index := ix} d trivial (ChunksFew.room few (by dsimp only; omega)))
    obtain rfl := ok_injective (placed.symm.trans place)
    have upper : v.args.val.length ≤ h.args.val.length + 1 := lengths.2.2.2.2.1
    have lower := (List.getElem?_eq_some_iff.mp atChunk).1
    change out.args = v.args at args
    dsimp only at lower ⊢
    rw [zero,List.length_nil] at upper
    rw [args] at lower ⊢
    omega
  · intro i o mem
    rw [write,List.mem_append,List.mem_singleton] at mem
    rcases mem with first | bad
    · rcases before.paths _ first with bad | ⟨_,_,bad⟩ <;> contradiction
    · contradiction

/-- Each as yet unvisited label has no corresponding frame. -/
def FreshFrames (h : heap.Heap) (inst : Usize) (ms : List Lemma.ir.program.Member) : Prop :=
  (ms.map (fun m => m.label.val)).Nodup ∧
  ∀ m ∈ ms, heap.Cell.FrameRoot inst (some m.label) ∉ h.cells.val

theorem RootBatch.frame (batch : RootBatch h count slots) (more : h.cells.val.length < count)
    {inst : Usize} (inside : inst.val < h.cells.val.length)
    {m : Lemma.ir.program.Member} {ms : List Lemma.ir.program.Member}
    (unseen : FreshFrames h inst (m :: ms)) :
    cells.member_place h inst m.label m.expr ⦃ r =>
      RootBatch r.2 count slots ∧ r.2.cells.val.length = h.cells.val.length + 1 ∧
      r.2.args = h.args ∧ FreshFrames r.2 inst ms ⦄ := by
  let d := heap.Draft.FrameRoot inst (some m.label)
  have fresh : ∀ c ∈ h.cells.val, ¬CellDraft h c d := by
    intro c member view
    dsimp only [d] at view
    cases c <;> simp only [CellDraft] at view
    obtain ⟨rfl,rfl⟩ := view
    exact unseen.2 m (by simp) member
  obtain ⟨⟨id,out⟩,call,next,pos,c,write,view⟩ := spec_imp_exists
    (batch.append more d (by simp [NeedsExprs,d]) trivial
      (by simpa [d,draftParts] using inside) trivial trivial fresh)
  unfold cells.member_place cells.make_frame
  dsimp only [d] at call
  simp only [call,bind_ok,spec_ok,uncurry]
  have size : out.cells.val.length = h.cells.val.length + 1 := by simp [write]
  refine ⟨next,size,?_,?_⟩
  · have := batch.room
    rcases intern_args batch.valid.inv.index (by omega) call with eq | ⟨ix,cell,v,place,args⟩
    · change out = h at eq
      rw [eq] at size
      omega
    simp only [heap.Heap.place,ok.injEq,Prod.mk.injEq] at place
    change out.args = h.args
    change out.args = v.args at args
    rw [args,← place.2]
  · have diff := unseen.1
    rw [List.map_cons,List.nodup_cons] at diff
    refine ⟨diff.2,?_⟩
    intro other tail present
    dsimp only [d] at view
    cases c <;> simp only [CellDraft] at view
    obtain ⟨rfl,rfl⟩ := view
    rw [write,List.mem_append,List.mem_singleton] at present
    rcases present with old | same
    · exact unseen.2 other (List.mem_cons_of_mem _ tail) old
    have eq := Option.some.inj (heap.Cell.FrameRoot.inj same).2
    exact diff.1 (List.mem_map.mpr ⟨other,tail,by rw [eq]⟩)

/-- The member loop consumes exactly its share of the cells, places and
hash slots. At each push the output prefix has length equal to the cursor. -/
theorem RootBatch.frames (batch : RootBatch h count slots)
    (inst : Usize) (inside : inst.val < h.cells.val.length)
    (d : Lemma.ir.program.Definition)
    (labels : FreshFrames h inst d.members.val)
    (total : h.cells.val.length + d.members.val.length = count)
    (header : h.args.val.length = 1) :
    context.Ctx.root_places_in_loop h (alloc.vec.Vec.new outcome.Place) inst d 0#usize
      ⦃ r => r.1.val.length = d.members.val.length ∧ r.2.cells.val.length = count ∧
        r.2.args.val.length = 1 ∧ r.2.index.slots.val.length = slots ⦄ := by
  have room := batch.room
  unfold context.Ctx.root_places_in_loop
  apply loop.spec_decr_nat
    (measure := fun q : heap.Heap × alloc.vec.Vec outcome.Place × Usize =>
      d.members.val.length - q.2.2.val)
    (inv := fun q =>
      RootBatch q.1 count slots ∧ q.1.cells.val.length = h.cells.val.length + q.2.2.val ∧
      q.2.2.val ≤ d.members.val.length ∧ q.2.1.val.length = q.2.2.val ∧
      q.1.args.val.length = 1 ∧ FreshFrames q.1 inst (d.members.val.drop q.2.2.val))
  · rintro ⟨w,ps,i⟩ ⟨b,n,le,num,args,absent⟩
    dsimp only at b n le num args absent ⊢
    unfold context.Ctx.root_places_in_loop.body
    dsimp only
    split
    next active =>
      have lt : i.val < d.members.val.length := active
      rw [List.drop_eq_getElem_cons lt] at absent
      obtain ⟨⟨p,v⟩,call,next,size,kept,rest⟩ := spec_imp_exists
        (b.frame (by omega) (by omega) absent)
      dsimp only at size
      rw [vec_index_ok (List.getElem?_eq_getElem lt),bind_ok,call,bind_ok]
      obtain ⟨ps',push,eq⟩ := spec_imp_exists (alloc.vec.Vec.push_spec ps p (by omega))
      obtain ⟨j,inc,jv⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      have cursor : j.val = i.val + 1 := jv
      simp only [push,inc,bind_ok,spec_ok,uncurry]
      refine ⟨⟨next,by omega,by omega,?_,by rw [kept,args],by rwa [cursor]⟩,by omega⟩
      simp [eq,num,cursor]
    next done =>
      have eq : i.val = d.members.val.length := by
        have : ¬ i.val < d.members.val.length := done
        omega
      simp only [spec_ok]
      exact ⟨by omega,by omega,args,b.finish (by omega)⟩
  · exact ⟨batch,by simp,by simp,by simp,header,by simpa using labels⟩

private theorem label_order {nodes : List Lemma.ir.program.Node}
    {members : List Lemma.ir.program.Member} {ms : List MemberDecl}
    (rep : List.Forall₂ (MemberRep nodes) members ms) :
    members.map (fun m => m.label.val) = ms.map (·.label) := by
  induction rep with
  | nil => rfl
  | cons head _ tail => rw [List.map_cons,List.map_cons,head.1.1,tail]

/-- Every part of the batch is needed. The returned heap uses the entire
requested cell and slot counts, including the case of an empty root. -/
theorem RequestPaths.root_places (before : RequestPaths h)
    {ctx : context.Ctx} {c : Ctx} (rep : CtxRep ctx h c) (setup : Setup c c.ann)
    (room : 4 * (h.cells.val.length + rootMembers c + 1) ≤ Usize.max) :
    let count := h.cells.val.length + rootMembers c + 1
    ctx.root_places_in h (alloc.vec.Vec.new outcome.Place) ⦃ r =>
      r.1.val.length = rootMembers c ∧ r.2.cells.val.length = count ∧
      r.2.args.val.length = 1 ∧
      r.2.index.slots.val.length = rootSlots h.index.slots.val.length count ⦄ := by
  have root := setup.planned.htyped.1
  have hd := List.getElem?_eq_getElem root
  have rootEq := rep.1.2.2.1.1
  obtain ⟨_,get,d,rfl,_,link⟩ := spec_imp_exists
    (Globals.ctx_definition_spec rep.1 ctx.program.root (by rw [rootEq]; exact hd))
  have distinct := (setup.planned.htyped.2.2 _ _ hd).1.1
  have length : d.members.val.length = rootMembers c := by
    simpa [rootMembers,hd] using List.Forall₂.length_eq link.1
  obtain ⟨⟨inst,first⟩,create,batch,used,index,header,unused⟩ :=
    spec_imp_exists (before.start_roots ctx.program.root (by omega) room)
  have fresh : FreshFrames first inst d.members.val := by
    refine ⟨?_,fun m _ => unused inst (some m.label)⟩
    rw [label_order link.1]
    exact distinct
  dsimp only at used index header batch
  have run := batch.frames inst (by omega) d fresh (by omega) header
  simp only [context.Ctx.root_places_in,create,bind_ok,uncurry,get]
  rwa [length] at run

end Lemma.Ir.Execution
