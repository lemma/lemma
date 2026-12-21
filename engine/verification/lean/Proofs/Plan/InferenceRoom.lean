module
public import Proofs.Plan.BinderRoom
public import Specification.Link.InferenceStorage

@[expose] public section

open Aeneas.Std Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.InferenceLayout

variable {P : Program} {d : Nat} {s : InferenceLayout}

theorem buffer {n stride : Nat} (count : n ≤ 2 * nodeLimit + 2) (width : stride ≤ 128) :
    n * stride < 2 ^ (64 - 1 : Nat) := by
  have cap : nodeLimit ≤ nameLimit := min_le_left _ _
  exact lt_of_le_of_lt (Nat.mul_le_mul (show n ≤ 2 * nameLimit + 2 by omega) width) (by decide)

theorem Fits.start (fits : s.Fits) : Addressable 64 (typeStart s.word.val) :=
  BinderLayout.fresh (by decide) (fits.wordSize.trans (by decide))

theorem Fits.scope (fits : s.Fits) {used : Nat} (bound : used ≤ 2 * nodeLimit)
    (found : Bool) : Addressable 64 (scopeWrite s.scopes s.scope.val used found) := by
  cases found
  · exact Growth.push_layout _ (buffer (by omega) fits.scopeSize)
  · simp [scopeWrite,Addressable]

theorem copy (s : InferenceLayout) (small : P.Counted) {r t} (rep : TyRep r t)
    (valid : t.WF P d) : Addressable 64 (s.copies.sizes.typeCopy r) := by
  rw [BinderStorage.type_eq _ rep]
  exact s.copies.typeCopy small valid

theorem Fits.bind (fits : s.Fits) (small : P.Counted) {r t} (rep : TyRep r t)
    (valid : t.WF P d) {used : Nat} (bound : used ≤ 2 * nodeLimit) (found : Bool) :
    Addressable 64 (s.bind r used found) :=
  Addressable.append (s.copy small rep valid) (fits.scope bound found)

theorem listBase_room (s : InferenceLayout) (small : P.Counted) {r t} (rep : TyRep r t)
    (valid : t.WF P d) : Addressable 64 (s.listBase r) := by
  have h := s.copy small rep valid
  cases r with
  | Elem => simp [listBase,Addressable]
  | List => exact h
  | Keyed ids keys =>
    simp only [BinderStorage.typeCopy,List.append_assoc] at h
    exact ⟨fun n hn => h.1 n (List.mem_append_left _ hn),
      fun n hn => h.2 n (List.mem_append_left _ hn)⟩

theorem Fits.body (fits : s.Fits) (small : P.Counted) {r t} (rep : TyRep r t)
    (valid : t.WF P d) {used : Nat} (bound : used ≤ 2 * nodeLimit) (found : Option Bool) :
    Addressable 64 (s.body r used found) := by
  refine Addressable.append (s.listBase_room small rep valid) ?_
  cases found with
  | none => simp [Addressable]
  | some hit => exact fits.scope bound hit

theorem Fits.frame (fits : s.Fits) {length top : Nat}
    (active : top ≤ nodeLimit) :
    Addressable 64 (frameWrite s.stack s.frame.val length top) := by
  by_cases len : length ≤ top
  · exact Growth.writes_layout _ (buffer (by omega) fits.frameSize)
  · simp [frameWrite,Nat.sub_eq_zero_of_le (show top + 1 ≤ length by omega),Growth.writes,Addressable]

theorem Fits.operand (fits : s.Fits) {used : Nat} (bound : used ≤ nodeLimit)
    (g : Growth) (typed : Bool) : Addressable 64 (operandWrite g s.operand.val used typed) := by
  cases typed
  · simp [operandWrite,Addressable]
  · exact Growth.push_layout _ (buffer (by omega) fits.operandSize)

theorem cached (s : InferenceLayout) {value : Option ir.syntax.Ty}
    (ok : ∀ t, value = some t → ∃ P : Program, P.Counted ∧ ∃ d T, TyRep t T ∧ T.WF P d) :
    Addressable 64 (s.copies.sizes.cached value) := by
  cases value with
  | none => simp [BinderStorage.cached,Addressable]
  | some t =>
    obtain ⟨P,small,d,T,rep,wf⟩ := ok t rfl
    simpa [BinderStorage.cached] using s.copy small rep wf

end Lemma.Link.InferenceLayout

namespace Lemma.Link.PlanRoom

def CachedRoom (v : Option ir.syntax.Ty) : Prop :=
  ∀ s : InferenceLayout, Addressable 64 (s.copies.sizes.cached v)

end Lemma.Link.PlanRoom
