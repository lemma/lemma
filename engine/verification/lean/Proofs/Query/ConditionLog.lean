module
public import Proofs.Query.ConditionOccurrences
public import Proofs.Veto.ScalarScheduleAnchors

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions ScalarSchedule QueryTable

variable {c : Ctx} {d : Region c} {es : List Entry} {log : List Nat} {n i j k : Nat}
  {x g : Place} {pick : Option Usize}

def UseAt (d : Region c) (es : List Entry) (i k : Nat) : Prop :=
  ∃ x g, (es.map Entry.place)[i]? = some x ∧ d.active x ∧
    (es.map Entry.place)[k]? = some g ∧ Terminal c.prog g ∧ Uses c.prog g x

def NextGuard (d : Region c) (es : List Entry) (n : Nat) (pick : Option Usize) :=
  (∀ k, UseAt d es n k ↔ pick.map UScalar.val = some k)

def extendLog (log : List Nat) (pick : Option Usize) :=
  match pick with
  | none => log
  | some id => id.val :: log

structure Recorded (d : Region c) (es : List Entry) (n : Nat) (log : List Nat) : Prop where
  length : log.length ≤ n
  valid : ∀ k ∈ log, k < es.length
  first : ∀ i k, i < n → UseAt d es i k → k ∈ log
  twice : ∀ i j k, i < j → j < n → UseAt d es i k → UseAt d es j k → 2 ≤ log.count k

theorem Recorded.advance (before : Recorded d es n log) (step : NextGuard d es n pick) :
    Recorded d es (n + 1) (extendLog log pick) := by
  have keep : ∀ k ∈ log, k ∈ extendLog log pick := by
    intro k mem
    cases pick <;> simp [extendLog,mem]
  have present : ∀ k, UseAt d es n k → extendLog log pick = k :: log := by
    intro k hit
    have eq := (step k).mp hit
    cases pick <;> simp_all only [Option.map_none,Option.map_some,Option.some.injEq,extendLog,
      reduceCtorEq]
  constructor
  · have := before.length
    cases pick <;> simp [extendLog] <;> omega
  · intro k mem
    cases pick with
    | none => exact before.valid k mem
    | some id =>
      rcases List.mem_cons.mp mem with rfl | old
      · obtain ⟨_,_,_,_,atGuard,_,_⟩ := (step _).mpr rfl
        simpa using (List.getElem?_eq_some_iff.mp atGuard).1
      · exact before.valid _ old
  · intro i k lt use
    by_cases earlier : i < n
    · exact keep _ (before.first i k earlier use)
    · have eq : i = n := by omega
      subst i
      rw [present k use]
      simp
  · intro i j k earlier lt one two
    by_cases old : j < n
    · have h := before.twice i j k earlier old one two
      cases pick <;> simp only [extendLog,List.count_cons] <;> omega
    · have eq : j = n := by omega
      subst j
      rw [present k two]
      have h := before.first i k earlier one
      simp [h]

theorem Recorded.cover (law : TotalLaw c es) (scan : Recorded d es es.length log)
    {v : query.conditions.Occurrences} (tracks : Occurs v log) (g : Place)
    (many : Repeated d es g) (terminal : Terminal c.prog g) :
    ∃ k ∈ v.repeated.items.val, (es.map Entry.place)[k.val]? = some g := by
  obtain ⟨a,b,diff,first,⟨e,em,rfl⟩,useA,second,⟨f,fm,rfl⟩,useB⟩ := many
  obtain ⟨i,getI⟩ := List.mem_iff_getElem?.mp em
  obtain ⟨j,getJ⟩ := List.mem_iff_getElem?.mp fm
  have atI : (es.map Entry.place)[i]? = some e.place := by simp [getI]
  have atJ : (es.map Entry.place)[j]? = some f.place := by simp [getJ]
  obtain ⟨xs,ys,_,rep,_,_,_,twice⟩ := tracks.tracked
  obtain ⟨entry,mem,place⟩ := Uses.entry law ⟨_,em,rfl⟩ useA
  obtain ⟨k,getK⟩ := List.mem_iff_getElem?.mp mem
  have atGuard : (es.map Entry.place)[k]? = some g := by simp [getK,place]
  have one : UseAt d es i k := ⟨_,_,atI,first,atGuard,terminal,useA⟩
  have two : UseAt d es j k := ⟨_,_,atJ,second,atGuard,terminal,useB⟩
  have count : 2 ≤ log.count k := by
    rcases lt_trichotomy i j with ij | rfl | ji
    · exact scan.twice _ _ _ ij (List.getElem?_eq_some_iff.mp getJ).1 one two
    · exact (diff (Option.some.inj (atI.symm.trans atJ))).elim
    · exact scan.twice _ _ _ ji (List.getElem?_eq_some_iff.mp getI).1 two one
  have inside := (twice k).mpr count
  rw [← rep.1] at inside
  obtain ⟨id,mem,rfl⟩ := List.mem_map.mp inside
  exact ⟨id,mem,atGuard⟩

end Lemma.Ir.Execution.Conditions
