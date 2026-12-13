module
public import Proofs.Machine.BytesMatch

/-! A lookup without a point keeps one lower endpoint. Record the two
scalars supplied to each comparison, including the endpoint discarded. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.eval.query.decide Lemma.eval.query.table Lemma.eval.orders

namespace Lemma.Machine.GlobalBytes

abbrev FreeCursor := Option primitives.Sc × Usize
abbrev freeBody (h : eval.heap.Heap) (ps : Slice Usize) (z : FreeCursor) :=
  free_candidate_loop1.body h ps z.1 z.2

def CandidateValid (o : Option primitives.Sc) := ∀ x, o = some x → ScalarValid x

def FreeVisit (h : eval.heap.Heap) (ps : Slice Usize) (z : FreeCursor)
    (r : ControlFlow FreeCursor (Option primitives.Sc)) :=
  CandidateValid z.1 ∧ match r with
  | .done o => o = z.1
  | .cont t => ∃ i c, ps.index_usize z.2 = ok i ∧ h.cells.val[i.val]? = some c ∧
      match c with
      | .Range lo _ => ∃ o, ScalarRead h lo o ∧ (t.1 = z.1 ∨ t.1 = o) ∧
          ∀ x y, z.1 = some x → o = some y → ∃ cmp, ScalarOrder x y cmp
      | _ => t.1 = z.1

theorem freeVisit {h ps z r} (reads : MatchReads h) (valid : CandidateValid z.1)
    (call : freeBody h ps z = ok r) : FreeVisit h ps z r ∧
      match r with | .cont t => CandidateValid t.1 | .done o => CandidateValid o := by
  obtain ⟨acc,j⟩ := z
  dsimp only [freeBody,free_candidate_loop1.body] at call
  split at call
  case isFalse =>
    cases Result.ok_injective call
    exact ⟨⟨valid,rfl⟩,valid⟩
  obtain ⟨i,get,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨c,idx,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨next,choose,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨k,-,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  have pos := QueryCanon.vec_index_eq_ok idx
  cases c <;> try
    cases Result.ok_injective choose
    exact ⟨⟨valid,i,_,get,pos,rfl⟩,valid⟩
  obtain ⟨o,read,choose⟩ := (bind_eq_ok ..).mp choose
  have work := reads.1 _ _ read
  cases acc with
  | none =>
    cases o <;> cases Result.ok_injective choose <;>
      exact ⟨⟨valid,i,_,get,pos,_,work,.inr rfl,by intro x y eq; cases eq⟩,work.2.1⟩
  | some a =>
    obtain ⟨s,select,choose⟩ := (bind_eq_ok ..).mp choose
    cases Result.ok_injective choose
    cases o with
    | none =>
      cases Result.ok_injective select
      exact ⟨⟨valid,i,_,get,pos,_,work,.inl rfl,by intro x y eq bad; cases bad⟩,valid⟩
    | some l =>
      obtain ⟨cmp,test,select⟩ := (bind_eq_ok ..).mp select
      obtain ⟨b,-,select⟩ := (bind_eq_ok ..).mp select
      have order := reads.2.1 _ _ _ (valid a rfl) (work.2.1 l rfl) test
      have both : ∀ x y, some a = some x → some l = some y → ∃ o, ScalarOrder x y o := by
        rintro x y eq eq'
        cases eq
        cases eq'
        exact ⟨cmp,order⟩
      split at select <;> cases Result.ok_injective select
      · exact ⟨⟨valid,i,_,get,pos,_,work,.inr rfl,both⟩,work.2.1⟩
      exact ⟨⟨valid,i,_,get,pos,_,work,.inl rfl,both⟩,valid⟩

def FreePath (h : eval.heap.Heap) (ps : Slice Usize) (o : Option primitives.Sc) :=
  free_candidate h ps = ok o ∧ CandidateValid o ∧
    ∃ point, free_candidate_loop0 h ps none 0#usize = ok point ∧
      match point with
      | some v => ScalarRead h v o
      | none => History (freeBody h ps) (FreeVisit h ps) (none,0#usize) o

theorem freePath {h ps o} (reads : MatchReads h) (call : free_candidate h ps = ok o) :
    FreePath h ps o := by
  have run := call
  unfold free_candidate at run
  obtain ⟨point,init,run⟩ := (bind_eq_ok ..).mp run
  cases point with
  | some v =>
    have read := reads.1 v o run
    exact ⟨call,read.2.1,_,init,read⟩
  | none =>
    obtain ⟨hist,valid⟩ := historyOfCall (fun z : FreeCursor => CandidateValid z.1)
      CandidateValid (body := freeBody h ps) (work := FreeVisit h ps) (s := (none,0#usize))
      run (by intro x eq; cases eq) (by
        intro z good r body
        cases r <;> exact freeVisit reads good body)
    exact ⟨call,valid,_,init,hist⟩

def AllMatchVisit (h : eval.heap.Heap) (ps : Slice Usize) (x : primitives.Sc) (z : Bool × Usize)
    (r : ControlFlow (Bool × Usize) Bool) :=
  match r with
  | .done result => result = z.1
  | .cont t => ∃ i, ps.index_usize z.2 = ok i ∧ part_matches h i x = ok t.1 ∧ PartPath h i x

abbrev allMatchBody (h : eval.heap.Heap) (ps : Slice Usize) (x : primitives.Sc) (z : Bool × Usize) :=
  all_match_loop.body h ps x z.1 z.2

def AllMatchPath (h : eval.heap.Heap) (ps : Slice Usize) (x : primitives.Sc) (b : Bool) :=
  all_match h ps x = ok b ∧ ScalarValid x ∧
  History (allMatchBody h ps x) (AllMatchVisit h ps x) (true,0#usize) b

theorem allMatchPath {h ps x b} (reads : MatchReads h) (valid : ScalarValid x)
    (call : all_match h ps x = ok b) : AllMatchPath h ps x b := by
  refine ⟨call,valid,?_⟩
  refine (historyOfCall (fun _ => True) (fun _ => True) (body := allMatchBody h ps x)
    (s := (true,0#usize)) (t := b) (work := AllMatchVisit h ps x)
    call True.intro ?_).1
  rintro ⟨go,j⟩ - r body
  dsimp only [allMatchBody,all_match_loop.body] at body
  split_ifs at body <;> try cases Result.ok_injective body; exact ⟨rfl,True.intro⟩
  obtain ⟨i,get,body⟩ := (bind_eq_ok ..).mp body
  obtain ⟨hit,test,body⟩ := (bind_eq_ok ..).mp body
  obtain ⟨k,-,body⟩ := (bind_eq_ok ..).mp body
  cases Result.ok_injective body
  exact ⟨⟨i,get,test,reads.2.2 i x hit valid test⟩,True.intro⟩

def PlaceMatchPath (h : eval.heap.Heap) (r : Rep) (ps : Slice Usize) (b : Bool) :=
  place_matches h r ps = ok b ∧
  match r with
  | .Top _ => core.slice.Slice.is_empty ps = ok false → ∃ o, FreePath h ps o ∧
      ∀ x, o = some x → AllMatchPath h ps x b
  | .Single i => ∃ o, ScalarRead h i o ∧ ∀ x, o = some x → AllMatchPath h ps x b
  | .Plain .. => True

theorem placeMatchPath {h r ps b} (reads : MatchReads h)
    (call : place_matches h r ps = ok b) : PlaceMatchPath h r ps b := by
  refine ⟨call,?_⟩
  cases r with
  | Plain => trivial
  | Single i =>
    obtain ⟨o,get,call⟩ := (bind_eq_ok ..).mp call
    refine ⟨o,reads.1 _ _ get,?_⟩
    rintro x rfl
    exact allMatchPath reads ((reads.1 _ _ get).2.1 _ rfl) call
  | Top =>
    intro nonempty
    simp only [place_matches,nonempty,bind_ok,Bool.false_eq_true,↓reduceIte] at call
    obtain ⟨o,get,call⟩ := (bind_eq_ok ..).mp call
    have path := freePath reads get
    refine ⟨o,path,?_⟩
    rintro x rfl
    exact allMatchPath reads (path.2.1 _ rfl) call

end Lemma.Machine.GlobalBytes
