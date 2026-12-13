module
public import Proofs.Machine.BytesEnsure

/-! Creation histories along the private stack. A call may suspend after
changing any of the indices. Its successor starts at those exact tables. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.QueryWorld Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

/-- Each prefix has its own actual slot length. In particular a hit can
retain a buffer allocated many calls before this one. -/
theorem CanonHistory.slots {W} (run : CanonHistory W) :
    ∀ t ∈ [W.classes,W.reached,W.renamer.memo], GraphRoom t.slots.val.length slotBytes := by
  obtain ⟨_,_,a,b,c⟩ := run
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact a.2.1.slots
  · exact b.2.1.slots
  exact c.2.1.slots

/-- The state between two insert paths inherits creation and every earlier
allocation, without assuming a capacity bound for that intermediate state. -/
theorem CanonHistory.between {W V X : eval.query.world.World} (start : CanonHistory W) (finish : CanonHistory X)
    (classes : Inserts W.classes V.classes) (moreClasses : Inserts V.classes X.classes)
    (reached : Inserts W.reached V.reached) (moreReached : Inserts V.reached X.reached)
    (memo : Inserts W.renamer.memo V.renamer.memo) (moreMemo : Inserts V.renamer.memo X.renamer.memo) :
    CanonHistory V := by
  obtain ⟨first,new,a,b,c⟩ := start
  obtain ⟨last,eq,d,e,f⟩ := finish
  cases Result.ok_injective (new.symm.trans eq)
  have part {t u v} (before : IndexHistory first t) (after : IndexHistory first v)
      (pre : Inserts t u) (post : Inserts u v) : IndexHistory first u :=
    ⟨before.1.trans pre,after.2.2 _ (before.1.trans pre) post,
      fun x left right => after.2.2 x left (right.trans post)⟩
  exact ⟨first,new,part a d classes moreClasses,part b e reached moreReached,
    part c f memo moreMemo⟩

theorem PaidCanon.steps {W h id q} (paid : PaidCanon W h id q) :
    IndexSteps (indices W) (indices q.2.1) := by
  obtain ⟨cur,_,path⟩ := paid.2.2.2
  suffices ∀ z t, History (visitBody id) ScanStep z t →
      IndexSteps (indices (scanWorld z)) (indices t.2.1) from this _ _ path
  intro z t run
  induction run with
  | stop _ step => exact step.1
  | more _ step _ ih => exact step.1.trans ih

theorem scanCreated {id z q} (path : History (visitBody id) ScanStep z q)
    (prior : CanonHistory (scanWorld z)) :
    History (visitBody id) (fun s r =>
      ScanStep s r ∧ CanonHistory (scanWorld s) ∧ CanonHistory (scanTarget r)) z q := by
  induction path with
  | stop eq tag => exact .stop eq ⟨tag,prior,tag.1.keep prior⟩
  | more eq tag tail ih =>
    have next := tag.1.keep prior
    exact .more eq ⟨tag,prior,next⟩ (ih next)

def CreatedCanon (W : eval.query.world.World) (h : eval.heap.Heap) (i : Usize)
    (q : CanonAnswer) : Prop :=
  PaidCanon W h i q ∧ CanonHistory W ∧ CanonHistory q.2.1 ∧
    ∃ cur, W.table.place i = ok cur ∧
      History (visitBody i) (fun s r =>
        ScanStep s r ∧ CanonHistory (scanWorld s) ∧ CanonHistory (scanTarget r))
        (ctup W h cur (alloc.vec.Vec.new _) 0#usize true) q

theorem PaidCanon.created {W h id q} (paid : PaidCanon W h id q) (prior : CanonHistory W) :
    CreatedCanon W h id q := by
  obtain ⟨cur,slot,trace⟩ := paid.2.2.2
  exact ⟨paid,prior,paid.steps.keep prior,cur,slot,scanCreated trace prior⟩

/-- At the dispatch boundary the nested reads start with the memo returned
by the last scan. A compute return may precede the record write and reset. -/
def createdCheck (n : Nat) : PrivateCheck :=
  { physicalCheck n with
    canon := CreatedCanon
    image := fun W h i c q =>
      (physicalCheck n).image W h i c q ∧ CanonHistory W ∧ CanonHistory q.1
    reads := fun a b => FundedReads a b ∧ IndexSteps a b ∧
      ∀ W V, indices W = a → indices V = b → CanonHistory W → CanonHistory V }

theorem readySteps {n W h i V hv} (ready : ReadyAt (physicalCheck n) W h i V hv)
    (prior : CanonHistory W) :
    IndexSteps (indices W) (indices V) ∧ ReadyAt (createdCheck n) W h i V hv := by
  rcases ready with ⟨rfl,rfl⟩ | ⟨u,slot,call,paid⟩
  · exact ⟨.refl,.inl ⟨rfl,rfl⟩⟩
  exact ⟨PaidCanon.steps paid,.inr ⟨u,slot,call,PaidCanon.created paid prior⟩⟩

theorem dispatchSteps (word : Usize.max = 2^64-1) {n V hv i q}
    (run : Dispatch (physicalCheck n) V hv i q) (prior : CanonHistory V) :
    IndexSteps (indices V) (indices q.2.1) ∧ Dispatch (createdCheck n) V hv i q := by
  cases run with
  | wait c ne f p => exact ⟨.refl,.wait c ne f p⟩
  | inverse c ne f call image =>
    exact ⟨ImageHistory.steps image.2 (materialRecords call image.1),.inverse c ne f call ⟨image,prior,ImageHistory.keep image.2 prior⟩⟩
  | @compute p r q nodes w wid T src old out c place call heap asked slot size bound reads work chain after =>
    have steps := readSteps word chain
    refine ⟨?_,.compute c place call heap asked slot size bound reads work ⟨chain,steps,?_⟩ ?_⟩
    · obtain ⟨result,X,hx⟩ := r
      cases result with
      | Err => rw [show q = _ from after]; exact steps
      | Ok rc =>
        obtain ⟨t,write,small,replace,rfl⟩ := after
        exact ⟨steps.tables,steps.memo,steps.records.trans
          (.set write replace (.computed call write) (computedRecord word call small) trivial)⟩
    · intro W X before later
      rw [← before,← later] at steps
      exact steps.keep
    unfold ComputedAt at after ⊢
    split <;> rename_i eq <;> rw [eq] at after <;> exact after

theorem advanceSteps (word : Usize.max = 2^64-1) {n W h i q}
    (run : AdvanceRun (physicalCheck n) W h i q) (prior : CanonHistory W) :
    IndexSteps (indices W) (indices q.2.1) ∧ AdvanceRun (createdCheck n) W h i q := by
  cases run with
  | hit eq => exact ⟨.refl,.hit eq⟩
  | suspend test slot call paid =>
    exact ⟨PaidCanon.steps paid,.suspend test slot call (PaidCanon.created paid prior)⟩
  | decide test ready heap dispatch =>
    obtain ⟨a,scan⟩ := readySteps ready prior
    obtain ⟨b,work⟩ := dispatchSteps word dispatch (a.keep prior)
    exact ⟨a.trans b,.decide test scan heap work⟩

theorem padIndices {W V} (pad : Padded W V 0) : indices V = indices W :=
  congrArg indices (padded_zero pad)

theorem pushIndices {check more W st k V a j} (path : PushPrefix check more W st k V a j) :
    indices V = indices W := by
  induction path with
  | start => rfl
  | next _ _ _ pad _ _ ih => exact (padIndices pad).trans ih

theorem afterIndices {check st i top q z} (after : AfterAdvance check st i top q z) :
    indices z.1 = indices q.2.1 := by
  unfold AfterAdvance at after
  split at after
  · obtain ⟨_,_,_,rfl⟩ := after
    rfl
  obtain ⟨_,_,_,_,_,_,_,path,_,pad,_⟩ := after
  have same := pushIndices path
  exact (padIndices pad).trans same

def CreatedTurn (n : Nat) (z : EnsureState) (r : ControlFlow EnsureState EnsureEnd) : Prop :=
  CanonHistory z.1 ∧ EnsureTurn (createdCheck n) z r ∧
    match r with
    | .done t => t = tup z.1 z.2.1
    | .cont u => IndexSteps (indices z.1) (indices u.1) ∧ CanonHistory u.1

theorem ensureNext (word : Usize.max = 2^64-1) {n z u}
    (tag : EnsureTurn (physicalCheck n) z (.cont u)) (prior : CanonHistory z.1) :
    CreatedTurn n z (.cont u) := by
  obtain ⟨heap,stack,i,top,q,sub,slot,call,run,after⟩ := tag
  obtain ⟨advance,checked⟩ := advanceSteps word run prior
  have steps : IndexSteps (indices z.1) (indices u.1) := by
    rw [afterIndices after]
    exact advance
  refine ⟨prior,⟨heap,stack,i,top,q,sub,slot,call,checked,?_⟩,steps,steps.keep prior⟩
  unfold AfterAdvance at after ⊢
  split
  · rename_i eq
    rw [eq] at after
    exact after
  rename_i eq
  rw [eq] at after
  obtain ⟨more,V,a,j,copy,same,bound,path,last⟩ := after
  exact ⟨more,V,a,j,copy,same,bound,mapPush (src := physicalCheck n) (dst := createdCheck n) (fun _ h => h) path,last⟩

theorem ensureCreated (word : Usize.max = 2^64-1) {n z t}
    (path : History ensureBody (EnsureTurn (physicalCheck n)) z t)
    (prior : CanonHistory z.1) :
    History ensureBody (CreatedTurn n) z t ∧
    ∀ V hv, t = tup V hv → IndexSteps (indices z.1) (indices V) := by
  induction path with
  | stop eq tag =>
    have last := tag.2.2.2
    refine ⟨.stop eq ⟨prior,⟨tag.1,tag.2.1,tag.2.2⟩,last⟩,?_⟩
    intro V hv done
    have same := last.symm.trans done
    simp only [tup,Prod.mk.injEq] at same
    obtain ⟨_,_,_,_,_,_,_,table,_,_,_,_,_,_,_,_,cl,re,rn,_⟩ := same
    unfold indices
    rw [cl,re,rn,table]
    exact .refl
  | more eq tag tail ih =>
    have turn := ensureNext word tag prior
    obtain ⟨steps,later⟩ := turn.2.2
    obtain ⟨rest,finish⟩ := ih later
    exact ⟨.more eq turn rest,fun V hv done => steps.trans (finish V hv done)⟩

def CreatedEnsure : EnsureCheck := fun W h p id V hv =>
  PaidEnsure W h p id V hv ∧ CanonHistory W ∧ CanonHistory V ∧ IndexSteps (indices W) (indices V) ∧
    ∃ n X st, GraphRoom n idBytes ∧ GraphRoom n placeBytes ∧ n ≤ Lemma.Ir.Room.roomCap / Lemma.Ir.Room.bRecord ∧
      W.id p = ok (id,X) ∧ (alloc.vec.Vec.new Usize).push id = ok st ∧
      st.val = [id] ∧ History ensureBody (CreatedTurn n) (X,h,st) (tup V hv)

theorem ensureHistory (word : Usize.max = 2^64-1) {W h p id V hv}
    (prior : CanonHistory W) (paid : PaidEnsure W h p id V hv) : CreatedEnsure W h p id V hv := by
  refine ⟨paid,prior,?_⟩
  obtain ⟨n,ids,places,cap,_,X,st,lookup,push,one,path⟩ := paid
  have start := idSteps lookup
  obtain ⟨turns,finish⟩ := ensureCreated word path (start.keep prior)
  have steps := start.trans (finish V hv rfl)
  exact ⟨steps.keep prior,steps,n,X,st,ids,places,cap,lookup,push,one,turns⟩

end Lemma.Machine.GlobalBytes
