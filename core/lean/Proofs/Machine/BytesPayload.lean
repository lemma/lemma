module
public import Proofs.Machine.BytesRaise
public import Proofs.F1.PrimOut
public import Proofs.Steps.GivenReadsRatio

/-! Copied primitive payloads. The two limb vectors are separate allocations,
even when the two operands name the same cell. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.eval.outcomes Lemma.eval.given

namespace Lemma.Machine.GlobalBytes

def RationalRoom : math.rationals.Rational → Prop
  | .Small _ => True
  | .Large p =>
    p.numerator.limbs.val.length ≤ 1024 ∧ p.denominator.limbs.val.length ≤ 1024 ∧
    GraphRoom p.numerator.limbs.val.length wordBytes ∧ GraphRoom p.denominator.limbs.val.length wordBytes

theorem rationalRoom {r} (valid : Rational.Valid r) : RationalRoom r := by
  cases r with
  | Small => trivial
  | Large p =>
    have wf := valid.wf
    have fit := wf.fits_iff.mp (Operand.fits valid)
    have parts : Parts.Wf p := wf.1
    have num := (Natural.lt_limit parts.numerator).mpr fit.1
    have den := (Natural.lt_limit parts.denominator).mpr fit.2
    exact ⟨num,den,rawRoom (by omega) (by decide),rawRoom (by omega) (by decide)⟩

def NumberCall (h : eval.heap.Heap) (q : math.rationals.Rational) (v : Usize) (hv : eval.heap.Heap) :=
  eval.cells.value_num h q = ok (v,hv) ∧ RationalRoom q ∧
  ∃ d, eval.heap.number_draft q = ok d ∧ DraftCall h (.Num d) v hv

theorem numberCall {h q v hv} (valid : Rational.Valid q)
    (call : eval.cells.value_num h q = ok (v,hv)) : NumberCall h q v hv := by
  refine ⟨call,rationalRoom valid,?_⟩
  unfold eval.cells.value_num at call
  obtain ⟨d,draft,put⟩ := (bind_eq_ok ..).mp call
  exact ⟨d,draft,draftCall put⟩

abbrev LimbCursor := alloc.vec.Vec U32 × alloc.vec.Vec U32 × Usize
abbrev limbBody (n : Usize) (w : Slice U32) (z : LimbCursor) :=
  eval.heap.Heap.rational_loop.body n w z.1 z.2.1 z.2.2

def NumberRead (h : eval.heap.Heap) (x : eval.heap.Number) (r : math.rationals.Rational) :=
  h.rational x = ok r ∧ RationalRoom r ∧
  ∀ neg s n, x = .Large neg s n → ∃ w num den, eval.heap.range_of h.words.deref s = ok w ∧
    w.val.length ≤ 2048 ∧
    History (limbBody n w) (fun z _ => z.1.val.length + z.2.1.val.length = z.2.2.val ∧
      GraphRoom z.1.val.length wordBytes ∧ GraphRoom z.2.1.val.length wordBytes)
      (alloc.vec.Vec.new _,alloc.vec.Vec.new _,0#usize) (num,den) ∧
    r = .Large ⟨neg,⟨num⟩,⟨den⟩⟩

theorem numberRead {h : eval.heap.Heap} {x r}
    (valid : ∃ q, NumberRep h x q ∧ Rational.Valid q) (call : h.rational x = ok r) :
    NumberRead h x r := by
  obtain ⟨q,rep,good⟩ := valid
  have eq := spec_at (rational_spec h rep) call
  subst q
  refine ⟨call,rationalRoom good,?_⟩
  rintro neg s n rfl
  have bound := large_len_le rep good
  dsimp only [eval.heap.Heap.rational] at call
  obtain ⟨w,read,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨num,den⟩,run,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  obtain ⟨inside,eq⟩ := (range_of_eq_ok_iff ..).mp read
  have len : w.val.length ≤ 2048 := by rwa [eq,spanOf_length inside]
  refine ⟨w,num,den,read,len,?_,rfl⟩
  refine (historyOfCall (fun z : LimbCursor => z.2.2.val ≤ w.val.length ∧
    z.1.val.length + z.2.1.val.length = z.2.2.val) (fun _ => True) (work := fun z _ =>
      z.1.val.length + z.2.1.val.length = z.2.2.val ∧ GraphRoom z.1.val.length wordBytes ∧
      GraphRoom z.2.1.val.length wordBytes) run (by simp) ?_).1
  rintro ⟨a,b,i⟩ ⟨le,sum⟩ r body
  dsimp only at le sum
  refine ⟨⟨sum,rawRoom (by dsimp only; omega) (by decide),
    rawRoom (by dsimp only; omega) (by decide)⟩,?_⟩
  dsimp only [limbBody,eval.heap.Heap.rational_loop.body] at body
  split at body
  · have lt : i.val < w.val.length := by scalar_tac
    obtain ⟨⟨a',b'⟩,write,body⟩ := (bind_eq_ok ..).mp body
    simp only [Std.uncurry_apply_pair] at body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have next : j.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
    split at write <;> obtain ⟨x,-,write⟩ := (bind_eq_ok ..).mp write <;>
      obtain ⟨v,push,write⟩ := (bind_eq_ok ..).mp write <;> cases Result.ok_injective write <;>
      simp only [Replay.vec_push_ok_val push,List.length_append,List.length_singleton] <;> omega
  · cases Result.ok_injective body
    trivial

abbrev copyBody {α : Type} (xs : Slice α) (z : RawCursor α) :
    Result (ControlFlow (RawCursor α) (alloc.vec.Vec α)) := do
  if z.2 < xs.len then
    let x ← Slice.index_usize xs z.2
    let v ← z.1.push x
    let j ← z.2 + 1#usize
    ok (.cont (v,j))
  else ok (.done z.1)

theorem copyPath {α : Type} {xs : Slice α} {out width} (limit : xs.val.length ≤ 2^32)
    (item : width ≤ 40) (call : loop (copyBody xs) (alloc.vec.Vec.new _,0#usize) = ok out) :
    CountedPushPath (copyBody xs) xs.val.length width (alloc.vec.Vec.new _) out := by
  refine pushPathWide (by simpa using limit) item call ?_
  intro u i r body
  dsimp only [copyBody] at body
  split at body
  · obtain ⟨x,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨v,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
  · cases Result.ok_injective body
    exact ⟨by scalar_tac,rfl⟩
end Lemma.Machine.GlobalBytes
