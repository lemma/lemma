module
public import Proofs.Machine.BytesScalar
public import Proofs.Machine.BytesDimension

/-! Recover each positive size at the heap where the units call reads
it. The post-heap certifies the original cell through the extension. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.eval.units

namespace Lemma.Machine.GlobalBytes

def SizeRead (h : eval.heap.Heap) (i : Usize) (q : math.rationals.Rational) :=
  eval.cells.num_of h i = ok (some q) ∧ ProbeNumber h i q

theorem sizeRead {h hv nodes i q} (ext : HeapExtends h hv) (post : WfHeap nodes hv)
    (call : eval.cells.num_of h i = ok (some q)) : SizeRead h i q := by
  refine ⟨call,?_⟩
  unfold eval.cells.num_of at call
  obtain ⟨c,idx,call⟩ := (bind_eq_ok ..).mp call
  have pos := QueryCanon.vec_index_eq_ok idx
  have valid := post.inv.valid _ _ (QueryCanon.vec_index_eq_ok (Replay.rx_cell ext idx))
  cases c <;> try cases Result.ok_injective call
  all_goals
    obtain ⟨r,read,done⟩ := (bind_eq_ok ..).mp call
    cases Option.some.inj (Result.ok_injective done)
    refine ⟨readValid valid (Replay.rx_rational ext read),_,_,pos,?_,numberReadExt ext valid read⟩
    first | exact .inl rfl | exact .inr ⟨_,rfl⟩

abbrev SizesCursor := alloc.vec.Vec math.rationals.Rational × Bool × Usize
abbrev sizesBody (h : eval.heap.Heap) (vs : Slice Usize) (z : SizesCursor) :=
  sizes_of_loop.body h vs z.1 z.2.1 z.2.2

def SizeInputs (xs : List math.rationals.Rational) :=
  ∀ q ∈ xs, Rational.Valid q ∧ Rational.toQ q ≠ 0

def SizesPath (h : eval.heap.Heap) (vs : Slice Usize) (count : Usize)
    (sizes : alloc.vec.Vec math.rationals.Rational) :=
  sizes_of h vs count = ok (some sizes) ∧
  History (sizesBody h vs) (fun z r => z.1.val.length ≤ z.2.2.val ∧ z.2.2.val ≤ vs.val.length ∧
    GraphRoom z.1.val.length rationalBytes ∧
    match r with
    | .done _ => True
    | .cont _ => ∃ v, vs.index_usize z.2.2 = ok v ∧
        ∀ q, eval.cells.num_of h v = ok (some q) → SizeRead h v q)
    (alloc.vec.Vec.new _,decide (vs.len = count),0#usize) (sizes,true) ∧
  SizeInputs sizes.val ∧ sizes.val.length ≤ vs.val.length ∧ GraphRoom sizes.val.length rationalBytes

theorem sizesPath {h hv nodes vs count sizes} (ext : HeapExtends h hv) (post : WfHeap nodes hv)
    (le : (vs : Slice Usize).val.length ≤ 2^30)
    (call : sizes_of h vs count = ok (some sizes)) : SizesPath h vs count sizes := by
  refine ⟨call,?_⟩
  unfold sizes_of at call
  obtain ⟨⟨w,good⟩,run,call⟩ := (bind_eq_ok ..).mp call
  cases good <;> cases Result.ok_injective call
  have room : ∀ l ≤ vs.val.length, GraphRoom l rationalBytes :=
    fun l limit => graphRoomWide (by unfold VecFits rationalBytes isizeMax; omega) (by decide)
  refine historyOfCall (fun z : SizesCursor => z.1.val.length ≤ z.2.2.val ∧
    z.2.2.val ≤ vs.val.length ∧ SizeInputs z.1.val)
    (fun z => SizeInputs z.1.val ∧ z.1.val.length ≤ vs.val.length ∧ GraphRoom z.1.val.length rationalBytes)
    run (by simp [SizeInputs]) ?_
  rintro ⟨a,b,i⟩ ⟨len,cap,inputs⟩ r body
  dsimp only at len cap inputs
  have fit := room _ (len.trans cap)
  dsimp only [sizesBody,sizes_of_loop.body] at body
  split_ifs at body
  · have lt : i.val < vs.val.length := by scalar_tac
    obtain ⟨v,read,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨opt,num,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨t,f⟩,make,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have next : j.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
    refine ⟨⟨len,cap,fit,v,read,fun _ => sizeRead ext post⟩,?_⟩
    dsimp only
    obtain _ | q := opt
    · cases Result.ok_injective make; exact ⟨by omega,by omega,inputs⟩
    have valid := (sizeRead ext post num).2.1
    obtain ⟨zero,test,make⟩ := (bind_eq_ok ..).mp make
    split at make
    · cases Result.ok_injective make; exact ⟨by omega,by omega,inputs⟩
    rename_i nonzero
    obtain ⟨neg,-,make⟩ := (bind_eq_ok ..).mp make
    split at make
    · cases Result.ok_injective make; exact ⟨by omega,by omega,inputs⟩
    obtain ⟨u,push,make⟩ := (bind_eq_ok ..).mp make
    cases Result.ok_injective make
    simp only [Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
    refine ⟨by omega,by omega,?_⟩
    intro x mem
    rcases List.mem_append.mp mem with old | new
    · exact inputs x old
    have nz : Rational.toQ q ≠ 0 := by
      obtain ⟨z,get,iff⟩ := rationals_is_zero_ok valid.wf
      cases Result.ok_injective (get.symm.trans test)
      exact fun eq => nonzero (iff.mpr eq)
    exact List.mem_singleton.mp new ▸ (show Rational.Valid q ∧ Rational.toQ q ≠ 0 from ⟨valid,nz⟩)
  all_goals
    cases Result.ok_injective body
    exact ⟨⟨len,cap,fit,True.intro⟩,inputs,len.trans cap,fit⟩

end Lemma.Machine.GlobalBytes
