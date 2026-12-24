module
public import Proofs.Query.ConditionLog

@[expose] public section

open Aeneas.Std

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval

variable {c : Ctx} {d : Region c} {es : List Entry} {log : List Nat} {n : Nat}
  {pick : Option Usize} {v : query.conditions.Occurrences}

/-- Every occurrence has a separate choice row in the scanned prefix.
An alias forwarded through several rows still contributes just one
occurrence for each choice using it. -/
def Authentic (d : Region c) (es : List Entry) (n : Nat) (log : List Nat) : Prop :=
  ∀ k, ∃ rows : List Nat, rows.Nodup ∧ rows.length = log.count k ∧
    ∀ i ∈ rows, i < n ∧ UseAt d es i k

theorem Authentic.empty : Authentic d es 0 [] := by
  intro k
  exact ⟨[],by simp⟩

theorem Authentic.advance (before : Authentic d es n log) (step : NextGuard d es n pick) :
    Authentic d es (n + 1) (extendLog log pick) := by
  intro k
  obtain ⟨rows,nd,size,valid⟩ := before k
  have previous : ∀ i ∈ rows, i < n + 1 ∧ UseAt d es i k :=
    fun i hi => (valid i hi).imp_left Nat.lt_succ_of_lt
  cases pick with
  | none => exact ⟨rows,nd,size,previous⟩
  | some id =>
    by_cases same : id.val = k
    · subst k
      have fresh : n ∉ rows := fun h => (Nat.lt_irrefl n) (valid n h).1
      refine ⟨n :: rows,List.nodup_cons.mpr ⟨fresh,nd⟩,by simp [extendLog,size],?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | mem
      · exact ⟨Nat.lt_succ_self _,(step _).mpr rfl⟩
      · exact previous i mem
    · exact ⟨rows,nd,by simp [extendLog,size,same],previous⟩

theorem Occurs.repeated_iff (tracks : Occurs v log) (k : Nat) :
    k ∈ v.repeated.items.val.map (·.val) ↔ 2 ≤ log.count k := by
  obtain ⟨_,_,_,rep,_,_,_,twice⟩ := tracks.tracked
  rw [rep.1]
  exact twice k

theorem Recorded.row (scan : Recorded d es n log) (tracks : Occurs v log) :
    ∃ guards, Row (es.map Entry.place) v.repeated.items.val guards := by
  have valid : ∀ id ∈ v.repeated.items.val, id.val < (es.map Entry.place).length := by
    intro id mem
    have count := (tracks.repeated_iff id.val).mp (List.mem_map.mpr ⟨id,mem,rfl⟩)
    rw [List.length_map]
    exact scan.valid _ (List.count_pos_iff.mp (by omega))
  generalize v.repeated.items.val = ids at valid ⊢
  induction ids with
  | nil => exact ⟨[],.nil⟩
  | cons id ids ih =>
    obtain ⟨guards,mapped⟩ := ih (fun i hi => valid i (List.mem_cons_of_mem _ hi))
    exact ⟨_,.cons (List.getElem?_eq_getElem (valid id List.mem_cons_self)) mapped⟩

end Lemma.Ir.Execution.Conditions
