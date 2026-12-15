module
public import Proofs.Steps.ListsSrcFun
public import Proofs.Heap.Mono

/-! Package S3: the representations of the heap do not change when the heap is extended
(`HeapExtends`). The proofs are those of `Proofs.Heap.Mono`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir Lemma.Link.HeapSpec

theorem getElem?_ext {cs cs' : List eval.heap.Cell} (hp : cs <+: cs') {i : Nat}
    {c : eval.heap.Cell} (h : cs[i]? = some c) : cs'[i]? = some c := by
  obtain ⟨t, rfl⟩ := hp
  have := (List.getElem?_eq_some_iff.mp h)
  rw [List.getElem?_append_left this.1]; exact h

theorem pathMono {h h' : eval.heap.Heap} (hp : HeapExtends h h') {i : Nat} {k : Key}
    (hk : PathRep h i k) : PathRep h' i k :=
  pathRep_mono hp hk

/-- Representations are kept when the heap is extended. -/
theorem repMono {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hp : HeapExtends h h') {i : Nat} {v : Value} (hv : ValueRep nodes h i v) :
    ValueRep nodes h' i v :=
  heapExtends_value hp hv

theorem thunkMono {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hp : HeapExtends h h') {i : Nat} {v : Ir.Thunk} (hv : ThunkRep nodes h i v) :
    ThunkRep nodes h' i v :=
  heapExtends_thunk hp hv

theorem instanceMono {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hp : HeapExtends h h') {i : Nat} {v : Instance} (hv : InstanceRep nodes h i v) :
    InstanceRep nodes h' i v :=
  heapExtends_instance hp hv

theorem frameMono {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hp : HeapExtends h h') {i : Nat} {v : Frame} (hv : FrameRep nodes h i v) :
    FrameRep nodes h' i v :=
  heapExtends_frame hp hv

theorem valuesMono {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hp : HeapExtends h h') {l : List Nat} {a : List Value}
    (hv : List.Forall₂ (ValueRep nodes h) l a) : List.Forall₂ (ValueRep nodes h') l a :=
  heapExtends_values hp hv

theorem thunksMono {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hp : HeapExtends h h') {l : List Nat} {a : List Ir.Thunk}
    (hv : List.Forall₂ (ThunkRep nodes h) l a) : List.Forall₂ (ThunkRep nodes h') l a :=
  heapExtends_thunks hp hv

theorem subjectMono {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hp : HeapExtends h h') {i : Nat} {s : Subject} (hs : SubjectRep nodes h i s) :
    SubjectRep nodes h' i s :=
  heapExtends_subject hp hs

theorem reqMono {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hp : HeapExtends h h') {r : eval.heap.Req} {q : Requirement} (hr : ReqRep nodes h r q) :
    ReqRep nodes h' r q :=
  heapExtends_req hp hr

theorem sourceMono {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hp : HeapExtends h h') {i : Nat} {s : Source} (hs : SourceRep nodes h i s) :
    SourceRep nodes h' i s :=
  heapExtends_source hp hs

theorem sourcesMono {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hp : HeapExtends h h') {l : List Nat} {a : List Source}
    (hs : List.Forall₂ (SourceRep nodes h) l a) : List.Forall₂ (SourceRep nodes h') l a :=
  hs.imp fun _ _ hx => sourceMono hp hx

theorem outcomeMono {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hp : HeapExtends h h') {o : eval.outcome.Outcome} {x : Outcome}
    (ho : OutcomeRep nodes h o x) : OutcomeRep nodes h' o x :=
  heapExtends_outcome hp ho

theorem placeMono {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hp : HeapExtends h h') {p : eval.outcome.Place} {x : Place} (hx : PlaceRep nodes h p x) :
    PlaceRep nodes h' p x :=
  heapExtends_place hp hx

theorem placesMono {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hp : HeapExtends h h') {l : List eval.outcome.Place} {a : List Place}
    (hl : List.Forall₂ (PlaceRep nodes h) l a) : List.Forall₂ (PlaceRep nodes h') l a :=
  hl.imp fun _ _ hx => placeMono hp hx

/-- What reading the memo needs (`get_spec`): it stands for the entries `es` of an answer of `c`,
which have no two of a place. -/
def MemoReads (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (memo : eval.outcome.Memo) (es : List Entry) : Prop :=
  MemoEntriesRep nodes heap memo es ∧ (es.map (·.place)).Nodup

/-- The memo of the Rust for an answer stands for its entries. -/
theorem _root_.Lemma.Link.memoEntriesRep_of_memoRep {c : Ctx} {nodes : List ir.program.Node}
    {h : eval.heap.Heap} {memo : eval.outcome.Memo} {es : List Entry}
    (hm : MemoRep c nodes h memo es) : MemoEntriesRep nodes h memo es :=
  ⟨hm.1, hm.2.2⟩

/-- The entries of an answer are each an outcome of their rule (`MemoOk`). -/
theorem _root_.Lemma.Link.memoOk_of_answer {c : Ctx} {es : List Entry} (hA : IsAnswer c es) :
    MemoOk c es := by
  refine ⟨hA.1, fun e he => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hs := hA.2 i e hi
  exact ⟨fun _ _ _ _ => ⟨_, _, hs⟩, fun _ _ _ _ _ => ⟨_, _, hs⟩⟩

theorem memoReadsMono {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hp : HeapExtends h h') {memo : eval.outcome.Memo} {es : List Entry}
    (hm : MemoReads nodes h memo es) : MemoReads nodes h' memo es :=
  ⟨HeapSpec.heapExtends_memoEntries hp hm.1, hm.2⟩

theorem _root_.Lemma.Link.StepEnvCore.memoReads {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} {L : Limits} {memo : eval.outcome.Memo} {es : List Entry}
    (h : StepEnvCore ctx heap c L memo es) :
    MemoReads ctx.program.exprs.nodes.val heap memo es :=
  ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

theorem _root_.Lemma.Link.StepEnv.memoReads {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} {L : Limits} {memo : eval.outcome.Memo} {es : List Entry}
    (h : StepEnv ctx heap c L memo es) :
    MemoReads ctx.program.exprs.nodes.val heap memo es :=
  ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1.1⟩

end Lemma.Link.Lists
