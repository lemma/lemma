module
public import Proofs.Machine.BytesRecords
public import Proofs.Query.ComputeReads

/-! Storage of the growing ReadReps table, the complete records consumed
by give, and the set of physical ids passed into the rule helpers. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Room
open Lemma.Link.QuerySearch Lemma.Link.RoomLedger Lemma.Link.QueryWorld Lemma.Link.QueryAStep
open Lemma.eval.query.astep Lemma.eval.query.table Lemma.eval.table

namespace Lemma.Machine

def SeenRoom (v : alloc.vec.Vec eval.outcome.Place) (t : eval.table.KeyTable) : Prop :=
  VecFits v.val.length placeBytes ∧ IndexRoom t

theorem seenRoom {nodes heap v t ps} (h : QuerySearch.SeenRep nodes heap v.val t ps)
    (len : ps.length ≤ 2 ^ 56) : SeenRoom v t := by
  refine ⟨?_, indexRoom_of_count ((seenRep_entries h).trans len)⟩
  rw [h.1.length_eq]
  unfold VecFits placeBytes isizeMax
  omega

/-- The inline reps of the given records have 224 bytes each. A witness
vector contains at most the three sets of ids and three extra outcomes. -/
def ReadBuffers (rr : eval.query.astep.ReadReps) : Prop :=
  SeenRoom rr.places rr.index ∧ VecFits rr.reps.val.length 224 ∧
  ∀ r ∈ rr.reps.val, RepRoom r ∧ VecFits (3 + repLen r) outcomeBytes

theorem readBuffersOf {nodes heap rr gs R} (rep : ReadRepsRep nodes heap rr gs R)
    {P : Program} {A : Annotations} {N : Nat} (plan : P.queryRoom A N ≤ roomCap)
    (places : gs.length ≤ Pid P A N) (cells : heap.cells.val.length ≤ 2^55) :
    ReadBuffers rr := by
  obtain ⟨-,-,hp,-⟩ := RoomCount.queryRoom_terms P A N
  have bytes := recordVecFits ((Nat.mul_le_mul_right _ places).trans (hp.trans plan))
  simp only [bRecord,roomCap] at hp plan
  refine ⟨seenRoom rep.1 (by omega),VecFits.mono bytes rep.2.length_eq.le (by decide),?_⟩
  intro r mem
  obtain ⟨ρ,-,hr⟩ := QuerySearch.forall₂_mem_left rep.2 mem
  have := repLen_le hr
  refine ⟨repRoom_of_rep hr (by omega),?_⟩
  unfold VecFits outcomeBytes isizeMax
  omega

theorem readBuffers {nodes heap rr gs R} (rep : ReadRepsRep nodes heap rr gs R)
    {P : Program} {A : Annotations} {N : Nat} (plan : P.queryRoom A N ≤ roomCap)
    (places : gs.length ≤ Pid P A N) (cells : heap.cells.val.length ≤ Hcells P A N) :
    ReadBuffers rr := by
  exact readBuffersOf rep plan places (recordCounts plan cells places).1

namespace GlobalBytes

structure GivenStorage (rr : ReadReps) : Prop where
  reads : ReadBuffers rr
  places : GraphRoom rr.places.val.length placeBytes
  reps : GraphRoom rr.reps.val.length 224
  index : ∃ t, KeyTable.new = ok t ∧ IndexHistory t rr.index
  nested : ∀ r ∈ rr.reps.val, RepSets Retained r

theorem givenNew (word : Usize.max = 2^64-1) {rr} (call : ReadReps.new = ok rr) :
    GivenStorage rr := by
  obtain ⟨t,new,empty,-⟩ := keyTable_new_ok
  simp only [ReadReps.new,new,bind_ok] at call
  cases Result.ok_injective call
  have path := indexHistory word new .refl (by rw [empty]; exact Nat.zero_le _)
  have places : GraphRoom 0 placeBytes := graphRoom (by unfold VecFits; decide) (by decide)
  have reps : GraphRoom 0 224 := graphRoomWide (by unfold VecFits; decide) (by decide)
  exact ⟨⟨⟨places.1,path.2.1.room⟩,reps.1,fun _ h => nomatch h⟩,places,reps,
    ⟨t,new,path⟩,fun _ h => nomatch h⟩

def RuleStorage (z : RuleCursor) : Prop :=
  RepRoom z.rep ∧ RepSets Retained z.rep ∧ Retained z.reads ∧
    Retained z.el.elems ∧ Retained z.el.families

theorem retainedBuilt {s} (stored : Retained s) : Built s := by
  obtain ⟨-,t,new,path⟩ := stored
  exact ⟨t,new,path.1⟩

theorem ruleBuilt {p step a z b y e} (prior : RuleStorage z)
    (call : RuleCall p step a z b y e) :
    RepSets Built y.rep ∧ Built y.reads ∧ Creator.BuiltElems y.el := by
  obtain ⟨-,sets,d,el,fam⟩ := prior
  have rep : RepSets Built z.rep := by
    generalize z.rep = r at sets ⊢
    cases r with
    | Single => trivial
    | Plain | Top => exact ⟨retainedBuilt sets.1,retainedBuilt sets.2.1,retainedBuilt sets.2.2⟩
  have reads := retainedBuilt d
  have elems : Creator.BuiltElems z.el := ⟨retainedBuilt el,retainedBuilt fam⟩
  cases call with
  | given run => exact Creator.given_rules rep reads elems _ run
  | element run =>
    have made := Creator.element_rules rep reads _ run
    exact ⟨made.1,made.2,elems⟩
  | pick run =>
    have made := Creator.pick_rules rep reads _ run
    exact ⟨made.1,made.2,elems⟩
  | body run => exact Creator.body_rules rep reads elems _ run
  | key run => exact ⟨rep,Creator.key_rules reads _ run,elems⟩
  | elements run => exact ⟨rep,reads,Creator.elements elems _ run⟩

def readCosts : ReadCosts where
  places n := GraphRoom n placeBytes
  table := GivenStorage
  copied V r := RecordStorage V r ∧ RecordSets Retained r
  result src r := RepRoom src ∧ RepRoom r ∧ RepSets Retained r
  ids := Retained
  rule := RuleStorage

variable {P : Program} {A : Annotations} {N : Nat}

theorem givenPush (word : Usize.max = 2^64-1) (plan : P.queryRoom A N ≤ roomCap)
    {rr V h rc p next nodes gs R} (prior : GivenStorage rr) (child : ChildRecord V h rc)
    (call : ReadReps.give rr p rc.rep = ok next) (rep : ReadRepsRep nodes h next gs R)
    (count : gs.length ≤ Pid P A N) : readCosts.copied V rc ∧ GivenStorage next := by
  have copy := copiedRecord word child
  have buffers := readBuffersOf rep plan count child.1
  obtain ⟨first,new,path⟩ := prior.index
  have cap := (seenRep_entries rep.1).trans (count.trans (limitsFit plan).places)
  unfold ReadReps.give at call
  obtain ⟨⟨added,t⟩,ins,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨u,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨places,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨reps,push,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  refine ⟨copy,buffers,graphRoom buffers.1.1 (by decide),graphRoomWide buffers.2.1 (by decide),
    ⟨first,new,indexHistory word new (.step path.1 ins) (cap.trans (by decide))⟩,?_⟩
  intro r mem
  change r ∈ reps.val at mem
  rw [Replay.vec_push_ok_val push] at mem
  rcases List.mem_append.mp mem with old | given
  · exact prior.nested r old
  cases List.mem_singleton.mp given
  exact copy.2.1

theorem readFunding (word : Usize.max = 2^64-1) (plan : P.queryRoom A N ≤ roomCap) :
    ReadFunding P A N readCosts where
  plan := plan
  places le := wideRoomOf (le.trans (limitsFit plan).places) (by decide)
  fresh := givenNew word
  give := givenPush word plan
  result source cells copy rep := by
    have cap := (recordCounts plan cells (Nat.zero_le _)).1
    have room := repRoom_of_rep rep (cap.trans (by decide))
    exact ⟨repRoom_of_rep source (cap.trans (by decide)),room,retainRep word room (repStart copy)⟩
  empty new := (freshReads word new).2
  insert prior call rep count := by
    obtain ⟨first,new,path⟩ := prior.2
    obtain ⟨xs,ids,bound,-⟩ := rep
    exact retained word (count.trans (limitsFit plan).places) ⟨xs,ids,bound⟩
      ⟨first,new,path.1.trans (single call)⟩
  start rep reads fresh := ⟨rep.2.1,rep.2.2,reads,fresh,fresh⟩
  next prior call size := by
    obtain ⟨rep,reads,elems⟩ := ruleBuilt prior call
    obtain ⟨cells,nodes,ps,C,S,E,F,count,hr,⟨xs,hs,ids,-⟩,⟨ts,ht,bound,-⟩,⟨fs,hf,fids,-⟩⟩ := size
    have cap := (recordCounts plan cells count).1
    have room := repRoom_of_rep hr (cap.trans (by decide))
    have slots := count.trans (limitsFit plan).places
    exact ⟨room,retainRep word room rep,retained word slots ⟨xs,hs,ids⟩ reads,
      retainSet word (setRoom_of_count ht ((thunksOf_length ht bound).trans (cap.trans (by decide)))) elems.1,
      retained word slots ⟨fs,hf,fids⟩ elems.2⟩

end GlobalBytes
end Lemma.Machine
