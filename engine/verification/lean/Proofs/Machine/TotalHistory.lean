module
public import Proofs.Machine.TotalVisit
public import Proofs.Machine.SweepHistory
public import Proofs.Machine.BodyChecks
public import Proofs.Machine.QueueModel

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir.Execution
open Lemma.eval Lemma.Link.PlanRoom Lemma.Ir

namespace Lemma.Machine

variable {M : Type} {host : storage.Storage M} {m : Execution.Machine}
    {live : M → List Event → Prop} {word entry place : Usize}

structure TotalStorage (host : storage.Storage M) (m : Execution.Machine)
    (live : M → List Event → Prop) (word entry place : Usize) extends
    PlaceHost host m live word entry place where
  strict : StrictHost host m live
  visit : ∀ {state prior}, live state prior → Passed m prior →
    ResumableVisit host (m.after prior) state (fun next events => live next (prior ++ events))

/-- An evaluator that already supports every stack history satisfies the
    narrower requirement for the actual visited prefixes. -/
def TotalStorage.ofVisit (placeHost : PlaceHost host m live word entry place)
    (strict : StrictHost host m live)
    (visit : ∀ {state prior}, live state prior → Passed m prior → VisitHost host (m.after prior) state)
    (resume : ∀ {state prior next stack events tracing}, live state prior →
      StackHistory host (m.after prior) state tracing next stack events → live next (prior ++ events)) :
    TotalStorage host m live word entry place :=
  ⟨placeHost,strict,fun here paid => (visit here paid).resumable (resume here)⟩

/-- An allocation segment between scheduled visits. Rule and element
scans retain their own bounds even if their result is discarded. -/
inductive TotalWrites (entries work : Nat) : List Event → Prop where
  | processed {xs} : MergeWrites (entries+1) xs → TotalWrites entries work xs
  | pending {n xs} : n ≤ work → PlaceWrites n xs → TotalWrites entries work xs
  | rules {n xs} : n ≤ 2 * work → PlaceWrites n xs → TotalWrites entries work xs
  | bodies {cells n xs} : cells ≤ work → n ≤ 2 * work → SweepCost cells n xs →
      TotalWrites entries work xs
  | scan {xs} : SweepCost (sweepCells work) (sweepPlaces work) xs → TotalWrites entries work xs

theorem TotalWrites.layout {entries work bits events} (writes : TotalWrites entries work events)
    (count : entries ≤ work)
    (room : (3 * work + 2) * 96 < 2 ^ (bits - 1))
    (items : 65536 * 8 < 2 ^ (bits - 1)) : Addressable bits events := by
  have small : 16 * 8 < 2 ^ (bits - 1) := lt_of_le_of_lt (by decide : 16*8 ≤ 65536*8) items
  have fits : ∀ n, n ≤ 3 * work + 2 → n * 96 < 2 ^ (bits - 1) :=
    fun _ le => lt_of_le_of_lt (Nat.mul_le_mul_right _ le) room
  cases writes with
  | processed bill => exact MergeWrites.layout bill (fits _ (by omega)) small
  | pending bound bill => exact PlaceWrites.layout bill (fits _ (by omega)) small
  | rules bound bill => exact PlaceWrites.layout bill (fits _ (by omega)) small
  | bodies cells places bill => exact SweepCost.layout bill (fits _ (by omega)) (fits _ (by omega)) items
  | scan bill =>
    exact SweepCost.layout bill (fits _ (by unfold sweepCells; omega))
      (fits _ (Nat.add_le_add_right (min_le_right _ _) _)) items

/-- Prefixes start at the actual host that owns the prepared roots and memo. -/
inductive TotalHistory (host : storage.Storage M) (m : Execution.Machine)
    (initial : M) (prior : List Event) (entries work : Nat) : M → List Event → Prop where
  | start : TotalHistory host m initial prior entries work initial prior
  | write {s next before xs} : TotalHistory host m initial prior entries work s before →
      TotalWrites entries work xs → TotalHistory host m initial prior entries work next (before ++ xs)
  | visit {s next before xs stack} : TotalHistory host m initial prior entries work s before →
      StackHistory host (m.after before) s true next stack xs →
      TotalHistory host m initial prior entries work next (before ++ xs)

variable {initial : M} {prior : List Event} {E : List Entry} {W : Nat}

theorem TotalHistory.extends_prefix {next suffix}
    (trace : TotalHistory host m initial prior E.length W next suffix) :
    ∃ tail, suffix = prior ++ tail := by
  induction trace with
  | start => exact ⟨[],by simp⟩
  | write _ _ ih | visit _ _ ih =>
    obtain ⟨tail,rfl⟩ := ih
    exact ⟨_,List.append_assoc ..⟩

def TotalLive (host : storage.Storage M) (m : Execution.Machine) (live : M → List Event → Prop)
    (initial : M) (prior : List Event) (E : List Entry) (W : Nat) (next : M) : Prop :=
  ∃ before, TotalHistory host m initial prior E.length W next before ∧
    live next before ∧ Passed m before

inductive TotalStop (host : storage.Storage M) (m : Execution.Machine) (initial : M)
    (prior : List Event) (E : List Entry) (W : Nat) : storage.Stop → Prop where
  | limit {reason} : Stopped W reason → TotalStop host m initial prior E W reason
  | write {s before xs reason} : TotalHistory host m initial prior E.length W s before →
      Passed m before → TotalWrites E.length W xs → SC.WriteStop m (before ++ xs) reason →
      TotalStop host m initial prior E W reason
  | visit {s before reason} : TotalHistory host m initial prior E.length W s before →
      Passed m before → VisitStop host (m.after before) s E W reason →
      TotalStop host m initial prior E W reason

theorem TotalStop.from_prefix {reason} (stop : TotalStop host m initial prior E W reason) :
    Stopped W reason ∨ ExplainFailure m prior reason := by
  cases stop with
  | limit h => exact .inl h
  | write trace _ _ denied =>
    obtain ⟨tail,rfl⟩ := trace.extends_prefix
    rw [List.append_assoc] at denied
    obtain ⟨bytes,⟨rfl,fail⟩ | ⟨rfl,fail⟩⟩ := denied
    · exact .inr ⟨_,_,fail,trivial⟩
    · exact .inr ⟨_,_,fail,trivial⟩
  | visit trace pass failed =>
    obtain ⟨tail,rfl⟩ := trace.extends_prefix
    rcases failed.from_prefix pass with limit | ⟨more,cause,fail,kind⟩
    · exact .inl limit
    · exact .inr ⟨tail ++ more,cause,by rwa [← List.append_assoc],kind⟩

end Lemma.Machine
