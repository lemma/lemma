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

theorem builtRepOfRetained {r} (sets : RepSets Retained r) : RepSets Built r := by
  cases r with
  | Single => trivial
  | Plain | Top => exact ⟨retainedBuilt sets.1,retainedBuilt sets.2.1,retainedBuilt sets.2.2⟩

theorem ruleBuilt {givenWork p step a z b y e} (prior : RuleStorage z)
    (call : RuleCall givenWork p step a z b y e) :
    RepSets Built y.rep ∧ Built y.reads ∧ Creator.BuiltElems y.el := by
  obtain ⟨-,sets,d,el,fam⟩ := prior
  have rep := builtRepOfRetained sets
  have reads := retainedBuilt d
  have elems : Creator.BuiltElems z.el := ⟨retainedBuilt el,retainedBuilt fam⟩
  cases call with
  | given run _ => exact Creator.given_rules rep reads elems _ run
  | element run =>
    have made := Creator.element_rules rep reads _ run
    exact ⟨made.1,made.2,elems⟩
  | pick run =>
    have made := Creator.pick_rules rep reads _ run
    exact ⟨made.1,made.2,elems⟩
  | body run => exact Creator.body_rules rep reads elems _ run
  | key run => exact ⟨rep,Creator.key_rules reads _ run,elems⟩
  | elements run => exact ⟨rep,reads,Creator.elements elems _ run⟩

end GlobalBytes
end Lemma.Machine
