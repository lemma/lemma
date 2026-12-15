module
public import Proofs.Machine.History
public import Proofs.Machine.BytesCapacity
public import Proofs.Machine.BytesKeyed
public import Proofs.Query.RustCanonBuild
public import Proofs.Steps.Replay

/-! Concrete step vectors are built from scratch on each search visit. A
returned Need loses the local variables, so keep the body equations and
the invariant at the terminal state as well as at continuing states. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs

namespace Lemma.Machine.GlobalBytes

/-- The successful call supplies termination. Keep the work on each edge,
including extra allocations in the body that returns early. -/
theorem historyOfCall {S T : Type} {body : S → Result (ControlFlow S T)}
    (inv : S → Prop) (post : T → Prop) {work : S → ControlFlow S T → Prop}
    {s t} (run : loop body s = ok t) (start : inv s)
    (step : ∀ z, inv z → ∀ r, body z = ok r → work z r ∧
      match r with | .cont u => inv u | .done y => post y) :
    History body work s t ∧ post t := by
  refine QueryCanon.loop_ok_inv (fun z => inv z ∧ ∀ y, History body work z y → History body work s y)
    (fun y => History body work s y ∧ post y) ?_ ⟨start,fun _ h => h⟩ run
  rintro z ⟨valid,pre⟩ r eq
  obtain ⟨paid,next⟩ := step z valid r eq
  cases r with
  | cont u => exact ⟨next,fun y rest => pre y (.more eq paid rest)⟩
  | done y => exact ⟨pre y (.stop eq paid),next⟩

abbrev RawCursor (α : Type) := alloc.vec.Vec α × Usize

/-- One push per input, including repetitions. The initial vector is
either fresh or supplied by the preceding producer in the same visit. -/
def CountedPushPath {α : Type} (body : RawCursor α → Result (ControlFlow (RawCursor α) (alloc.vec.Vec α)))
    (n width : Nat) (v w : alloc.vec.Vec α) : Prop :=
  History body (fun z _ => z.2.val ≤ n ∧ z.1.val.length = v.val.length + z.2.val ∧
    GraphRoom z.1.val.length width) (v,0#usize) w ∧ w.val.length = v.val.length + n ∧
    GraphRoom w.val.length width

theorem rawRoom {n width} (size : n ≤ 2^30) (item : width ≤ 16) : GraphRoom n width :=
  graphRoom (keyed_vec_fits (by omega) (by unfold cellBytes; omega)) (by omega)

theorem requestRoom {n width} (size : n ≤ 2^32) (item : width ≤ 40) : GraphRoom n width := by
  apply graphRoom _ (by omega)
  unfold VecFits isizeMax
  exact (Nat.mul_le_mul (show 2*n+4 ≤ 2*2^32+4 by omega) item).trans (by decide)

theorem pushPathBound {α : Type} {body : RawCursor α → Result (ControlFlow (RawCursor α) (alloc.vec.Vec α))}
    {n width : Nat} {v w : alloc.vec.Vec α} (size : VecFits (v.val.length + n) width) (item : width ≤ 248)
    (run : loop body (v,0#usize) = ok w)
    (step : ∀ u i r, body (u,i) = ok r →
      match r with
      | .cont (y,j) => i.val < n ∧ j.val = i.val + 1 ∧ ∃ x, u.push x = ok y
      | .done y => n ≤ i.val ∧ y = u) :
    CountedPushPath body n width v w := by
  refine historyOfCall (fun z => z.2.val ≤ n ∧ z.1.val.length = v.val.length + z.2.val)
    (fun y => y.val.length = v.val.length + n ∧ GraphRoom y.val.length width) run (by simp) ?_
  rintro ⟨u,i⟩ ⟨le,len⟩ r eq
  dsimp only at le len
  have room := graphRoomWide (VecFits.mono size (show u.val.length ≤ v.val.length + n by omega) le_rfl) item
  refine ⟨⟨le,len,room⟩,?_⟩
  have edge := step u i r eq
  match r with
  | .cont (y,j) =>
    obtain ⟨lt,inc,x,push⟩ := edge
    change j.val ≤ n ∧ y.val.length = v.val.length + j.val
    rw [Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
    omega
  | .done y =>
    obtain ⟨ge,rfl⟩ := edge
    exact ⟨by omega,room⟩

theorem pushPathWide {α : Type} {body : RawCursor α → Result (ControlFlow (RawCursor α) (alloc.vec.Vec α))}
    {n width : Nat} {v w : alloc.vec.Vec α} (size : v.val.length + n ≤ 2^32) (item : width ≤ 40)
    (run : loop body (v,0#usize) = ok w)
    (step : ∀ u i r, body (u,i) = ok r →
      match r with
      | .cont (y,j) => i.val < n ∧ j.val = i.val + 1 ∧ ∃ x, u.push x = ok y
      | .done y => n ≤ i.val ∧ y = u) :
    CountedPushPath body n width v w :=
  pushPathBound (requestRoom size item).1 (by omega) run step

theorem pushPathOf {α : Type} {body : RawCursor α → Result (ControlFlow (RawCursor α) (alloc.vec.Vec α))}
    {n width : Nat} {v w : alloc.vec.Vec α} (size : v.val.length + n ≤ 2^30) (item : width ≤ 16)
    (run : loop body (v,0#usize) = ok w)
    (step : ∀ u i r, body (u,i) = ok r →
      match r with
      | .cont (y,j) => i.val < n ∧ j.val = i.val + 1 ∧ ∃ x, u.push x = ok y
      | .done y => n ≤ i.val ∧ y = u) :
    CountedPushPath body n width v w :=
  pushPathWide (by omega) (by omega) run step

abbrev placesBody (frame : Usize) (es : Slice Usize) (z : RawCursor eval.outcome.Place) :=
  eval.reads.places_of_loop.body frame es z.1 z.2

theorem rawPlaces {frame es ps} (size : (es : Slice Usize).val.length ≤ 2^30)
    (call : eval.reads.places_of frame es = ok ps) :
    CountedPushPath (placesBody frame es) es.val.length placeBytes (alloc.vec.Vec.new _) ps := by
  refine pushPathOf (by simpa using size) (by decide) call ?_
  intro u i r body
  dsimp only [placesBody,eval.reads.places_of_loop.body] at body
  split at body
  · obtain ⟨e,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨y,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
  · cases Result.ok_injective body
    exact ⟨by scalar_tac,rfl⟩

abbrev gatherBody (m : eval.outcome.Memo) (ps : Slice eval.outcome.Place)
    (z : RawCursor eval.outcome.Outcome) := eval.reads.gather_loop.body m ps z.1 z.2

def RawGatherPath (m : eval.outcome.Memo) (ps : Slice eval.outcome.Place) (g : eval.reads.Gathered) :=
  History (gatherBody m ps) (fun z _ => z.1.val.length = z.2.val ∧ z.2.val ≤ ps.val.length ∧
    GraphRoom z.1.val.length outcomeBytes) (alloc.vec.Vec.new _,0#usize) g ∧
  match g with
  | .Need q => ∃ i, i < ps.val.length ∧ ps.val[i]? = some q ∧ eval.reads.get m q = ok none
  | .Got os => os.val.length = ps.val.length ∧ GraphRoom os.val.length outcomeBytes

theorem rawGatherPath {m ps g} (size : (ps : Slice eval.outcome.Place).val.length ≤ 2^30)
    (call : eval.reads.gather m ps = ok g) : RawGatherPath m ps g := by
  refine historyOfCall (fun z : RawCursor eval.outcome.Outcome =>
    z.1.val.length = z.2.val ∧ z.2.val ≤ ps.val.length)
    (fun result => match result with
      | .Need q => ∃ i, i < ps.val.length ∧ ps.val[i]? = some q ∧ eval.reads.get m q = ok none
      | .Got os => os.val.length = ps.val.length ∧ GraphRoom os.val.length outcomeBytes)
    call (by simp) ?_
  rintro ⟨os,i⟩ ⟨len,le⟩ r body
  dsimp only at len le
  have room := rawRoom (show os.val.length ≤ 2^30 by omega) (show outcomeBytes ≤ 16 by decide)
  refine ⟨⟨len,le,room⟩,?_⟩
  change eval.reads.gather_loop.body m ps os i = ok r at body
  dsimp only [eval.reads.gather_loop.body] at body
  split at body
  · have lt : i.val < ps.val.length := by scalar_tac
    obtain ⟨q,slot,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨opt,get,body⟩ := (bind_eq_ok ..).mp body
    cases opt with
    | none =>
      cases Result.ok_injective body
      exact ⟨i.val,lt,QueryCanon.slice_index_eq_ok slot,get⟩
    | some o =>
      obtain ⟨y,push,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      have step : j.val = i.val + 1 := by simpa using (usize_add_eq_ok.mp inc).2
      change y.val.length = j.val ∧ j.val ≤ ps.val.length
      rw [Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
      omega
  · cases Result.ok_injective body
    exact ⟨by scalar_tac,room⟩

end Lemma.Machine.GlobalBytes
