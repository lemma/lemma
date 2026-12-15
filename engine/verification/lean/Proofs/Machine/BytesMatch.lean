module
public import Proofs.Machine.BytesCanonCalls
public import Proofs.Machine.BytesScalar

/-! Matching reads point and range payloads without changing the heap.
The two endpoints are fetched before testing the lower bound. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.orders Lemma.eval.keyed

namespace Lemma.Machine.GlobalBytes

def ScalarOrder (x y : primitives.Sc) (o : Option math.orders.Order) :=
  sc_cmp x y = ok o ∧
  match x,y with
  | .Num a,.Num b | .Ratio a,.Ratio b =>
      ∃ r, o = some r ∧ math.rationals.compare a b = ok r ∧ ComparePath a b r
  | _,_ => True

theorem scalarOrder {x y o} (a : ScalarValid x) (b : ScalarValid y)
    (call : sc_cmp x y = ok o) : ScalarOrder x y o := by
  refine ⟨call,?_⟩
  cases x <;> cases y <;> try trivial
  all_goals
    obtain ⟨r,cmp,done⟩ := (bind_eq_ok ..).mp call
    exact ⟨r,(Result.ok_injective done).symm,cmp,comparePath a b cmp⟩

def PartPath (h : eval.heap.Heap) (i : Usize) (x : primitives.Sc) :=
  ∃ ends, range_ends h i = ok ends ∧
  match ends with
  | none => ∃ a, ScalarRead h i a ∧ ∀ y, a = some y → ∃ o, ScalarOrder y x o
  | some (lo,hi) => ∃ a b, ScalarRead h lo a ∧ ScalarRead h hi b ∧
    ∀ l u, a = some l → b = some u → ∃ o pass,
      ScalarOrder l x o ∧ is_le o = ok pass ∧ (pass = true → ∃ r, ScalarOrder x u r)

theorem partPath {nodes h i x hit} (wf : WfHeap nodes h) (small : CellsSmall h)
    (valid : ScalarValid x) (call : part_matches h i x = ok hit) : PartPath h i x := by
  unfold part_matches at call
  obtain ⟨ends,get,call⟩ := (bind_eq_ok ..).mp call
  refine ⟨ends,get,?_⟩
  cases ends with
  | none =>
    obtain ⟨a,read,call⟩ := (bind_eq_ok ..).mp call
    have paid := scalarRead wf small read
    refine ⟨a,paid,?_⟩
    rintro y rfl
    obtain ⟨o,cmp,-⟩ := (bind_eq_ok ..).mp call
    exact ⟨o,scalarOrder (paid.2.1 _ rfl) valid cmp⟩
  | some pair =>
    obtain ⟨lo,hi⟩ := pair
    obtain ⟨a,left,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨b,right,call⟩ := (bind_eq_ok ..).mp call
    have lower := scalarRead wf small left
    have upper := scalarRead wf small right
    refine ⟨a,b,lower,upper,?_⟩
    rintro l u rfl rfl
    obtain ⟨o,cmp,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨pass,test,call⟩ := (bind_eq_ok ..).mp call
    refine ⟨o,pass,scalarOrder (lower.2.1 _ rfl) valid cmp,test,?_⟩
    rintro rfl
    simp only [↓reduceIte] at call
    obtain ⟨r,last,-⟩ := (bind_eq_ok ..).mp call
    exact ⟨r,scalarOrder valid (upper.2.1 _ rfl) last⟩

/-- All private reads of a decision on this heap, including candidates
discarded while searching for the largest lower endpoint. -/
def MatchReads (h : eval.heap.Heap) :=
  (∀ i o, sc_of h i = ok o → ScalarRead h i o) ∧
  (∀ x y o, ScalarValid x → ScalarValid y → sc_cmp x y = ok o → ScalarOrder x y o) ∧
  ∀ i x b, ScalarValid x → part_matches h i x = ok b → PartPath h i x

theorem matchReads {nodes h} (wf : WfHeap nodes h) (small : CellsSmall h) : MatchReads h :=
  ⟨fun _ _ => scalarRead wf small, fun _ _ _ => scalarOrder, fun _ _ _ => partPath wf small⟩

abbrev keyMatchBody (h : eval.heap.Heap) (key : Slice Usize) (ks : Slice primitives.Sc)
    (z : Bool × Usize) := key_matches_loop.body h key ks z.1 z.2

def KeyMatchPath (h : eval.heap.Heap) (key : Slice Usize) (ks : Slice primitives.Sc) (b : Bool) :=
  History (keyMatchBody h key ks) (fun z out => match out with
    | .done hit => hit = z.1
    | .cont (hit,_) => ∃ i x, key.val[z.2.val]? = some i ∧ ks.val[z.2.val]? = some x ∧
      part_matches h i x = ok hit ∧ PartPath h i x)
    (decide (key.len = ks.len),0#usize) b

theorem keyMatchPath {h key ks b} (reads : MatchReads h)
    (valid : ∀ x ∈ (ks : Slice primitives.Sc).val, ScalarValid x)
    (call : key_matches h key ks = ok b) : KeyMatchPath h key ks b := by
  unfold KeyMatchPath
  refine okHistory call ?_
  rintro ⟨go,i⟩ out body
  dsimp only [keyMatchBody,key_matches_loop.body] at body
  split at body
  · split at body
    · obtain ⟨j,part,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨x,sc,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨hit,test,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨k,-,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      have slot := QueryCanon.slice_index_eq_ok sc
      exact ⟨j,x,QueryCanon.slice_index_eq_ok part,slot,test,
        reads.2.2 _ _ _ (valid x (List.mem_of_getElem? slot)) test⟩
    · cases Result.ok_injective body; rfl
  · cases Result.ok_injective body; rfl

end Lemma.Machine.GlobalBytes
