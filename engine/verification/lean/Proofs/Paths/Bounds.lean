module
public import Proofs.Paths.IntakeHistory

/-! A distinct path needs one dense entry. Until the first path, the
index is empty. Spare capacity can differ for every vector and every
ascent. A failed operation retains the caller's full prefix. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir.Execution

namespace Lemma.Link.PathsSpec

open eval.paths eval.storage eval.table PlanRoom

variable {M : Type} {host : Storage M} {m : Machine} {live : M → List Event → Prop}
    {initial state next : M} {prior start events : List Event} {limit : Nat}
    {b : IntakeHost host m live}

structure PathSizes (b : IntakeHost host m live) : Prop where
  word : b.word.val ≤ 8
  entry : b.entry.val ≤ 32
  step : b.step.val ≤ 96
  fact : b.fact.val ≤ 96

theorem cached_length {ix : PathIndex} {ps : List Usize} {t : KeyTable}
    (table : cachedTable ix t) (index : IxRep ix ps) : t.entries.val.length = ps.length := by
  unfold cachedTable at table
  unfold IxRep at index
  cases eq : ix.table with
  | none =>
    simp only [eq] at index table
    obtain ⟨_,fresh,empty,_⟩ := spec_imp_exists TableSpec.new_spec
    rw [table] at fresh
    cases ok_injective fresh
    simp [index,empty]
  | some dst =>
    simp only [eq] at index table
    subst dst
    simpa using congrArg List.length index.2.1

theorem PathAction.writes {decision} (sizes : PathSizes b)
    (action : PathAction limit b state prior next events decision) :
    PathWrites limit events := by
  cases action with
  | climb few => exact .push sizes.step few
  | @store ps p f result next out available t few equal space table insert events call =>
    obtain ⟨keys,index,len⟩ := equal
    have small : t.entries.val.length < limit := by rw [cached_length table index,← len]; exact few
    refine .append (.push sizes.fact few) (.append ?_ ?_)
    · split
      · exact .start sizes.word
      · exact .empty
    · rcases events with ⟨rfl,_⟩ | ⟨g,u,observed,rfl⟩
      · exact .empty
      · exact .insert sizes.entry sizes.word small (Lemma.Bytes.grownSlots_le _)

theorem PathHistory.writes (sizes : PathSizes b)
    (hist : PathHistory limit b initial start state prior) :
    ∃ writes, PathWrites limit writes ∧ prior = start ++ writes := by
  induction hist with
  | startAt => exact ⟨[],.empty,by simp⟩
  | write _ act _ _ ih =>
    obtain ⟨xs,before,rfl⟩ := ih
    exact ⟨_,before.append (act.writes sizes),List.append_assoc ..⟩

theorem PathStop.writes {reason} (sizes : PathSizes b)
    (failure : PathStop limit b initial start next reason) :
    ∃ writes, PathWrites limit writes ∧ GrowthStop m (start ++ writes) reason := by
  obtain ⟨s,prior,events,hist,action,stop⟩ := failure
  obtain ⟨xs,before,rfl⟩ := hist.writes sizes
  rw [List.append_assoc] at stop
  exact ⟨_,before.append (action.writes sizes),stop⟩

end Lemma.Link.PathsSpec

namespace Lemma.Ir.Execution

theorem PathWrites.layout {bits limit events work}
    (record : PathWrites limit events) (le : limit ≤ work)
    (cells : (work + 3) * 96 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  induction record with
  | empty => simp [Addressable]
  | @push capacity stride k small few =>
    have fits := lt_of_le_of_lt (Nat.mul_le_mul (show k + 1 ≤ work + 3 by omega) small) cells
    unfold appendEvents
    split <;> simp [Addressable,fits]
  | start small =>
    have fits := Nat.mul_le_mul_left 16 small
    simp [freshEvents,Addressable]
    omega
  | @insert g entry word used slots replacement present es ws few double =>
    unfold indexedEvents
    split
    · simp [Addressable]
    apply Addressable.append (Growth.push_layout _
      (lt_of_le_of_lt (Nat.mul_le_mul (by omega) (es.trans (by decide))) cells))
    split
    · have := Nat.mul_le_mul_left replacement ws
      have fits : replacement * word < 2 ^ (bits - 1) := by omega
      unfold freshEvents
      split <;> simp [Addressable,fits]
    · simp [Addressable]
  | append _ _ left right => exact Addressable.append left right

end Lemma.Ir.Execution
