module
public import Proofs.Query.StableRowAnswer
public import Proofs.Query.StableWideQueryCost
public import Proofs.QueryEmpty

@[expose] public section
namespace Lemma.Ir.RowFork

open Lemma.Link Lemma.Proofs Lemma.Machine Lemma.Link.QueryContract Lemma.Size

variable {n : Nat} {e : Entry} {es : List Entry}

theorem request_work (n : Nat) : (context n).requestWork = 1 :=
  requestWork_empty (context n)

theorem request_paths (n : Nat) : (context n).requestPaths ≤ 1 := by
  have work := request_work n
  unfold Ctx.requestWork at work
  omega

theorem request_cost (n : Nat) : (context n).requestCost = 0 := by
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le (show (context n).RequestCostWithin 0 from
    ⟨[],by simp [context],by simp⟩))

theorem value_sizes (n : Nat) : (context n).valueCost = 0 ∧ (context n).valuePath = 0 ∧
    (context n).valueUnits = 0 := by
  simp [Ctx.valueCost,Ctx.valuePath,Ctx.valueUnits,Ctx.mostOfValues,context]

theorem root_count (n : Nat) : rootMembers (context n) = 3 := by
  change (((program n).definitions[n+1]?).map (fun D => D.members.length)).getD 0 = 3
  rw [root_at]
  rfl

theorem entry_cost (h : TotalLaw (context n) es) (he : e ∈ es) :
    suppliedCost (context n) e.place = 0 ∧ shapeCost e.place = 0 ∧
    e.outcome.listLen = 0 ∧ e.reads.length ≤ 1 := by
  have mem := answer_subset h he
  have slot : e.place ∈ slots n := by rw [← places_eq]; exact List.mem_map_of_mem mem
  obtain ⟨-, -, -, supplied, shape⟩ := slot_plain slot
  obtain ⟨vals, reads, -⟩ := entry_bounds mem
  refine ⟨supplied,shape,?_,reads⟩
  rcases vals with h | h | h | h <;> rw [h] <;> rfl

theorem answer_length (h : TotalLaw (context n) es) : es.length ≤ 9 :=
  List.Nodup.length_le_of_subset (List.Nodup.of_map _ h.1.1) (answer_subset h)

theorem maximum {α : Type} {L : List α} {f : α → Nat} {b : Nat} (h : ∀ i ∈ L, f i ≤ b) :
    maxOf (L.map f) ≤ b := foldr_max_le.mpr (by simpa using h)

theorem answer_cost (h : TotalLaw (context n) es) : answerWork (context n) es ≤ 1129 := by
  have len := answer_length h
  have pushes : pushRate (context n) es ≤ 18 := by
    refine (Nat.add_le_add (Nat.le_refl 18) (maximum (b := 0) ?_)).trans le_rfl
    intro e he
    obtain ⟨s,t,-⟩ := entry_cost h he
    simp [s,t]
  have rate : entryRate (context n) es ≤ 40 := by
    have r : maxOf (es.map fun e => max e.reads.length e.outcome.listLen) ≤ 1 := by
      refine maximum ?_
      intro e he
      obtain ⟨-,-,l,r⟩ := entry_cost h he
      simp [l,r]
    have s : maxOf (es.map fun e => shapeCost e.place) ≤ 0 :=
      maximum fun _ he => (entry_cost h he).2.1.le
    unfold entryRate
    omega
  have sup : supSum (context n) es ≤ 0 :=
    (sum_cap (b := 0) fun _ he => (entry_cost h he).1.le).trans (by simp)
  have keys : maxOf (es.map fun e => e.outcome.listLen * ((context n).prog.maxKey + 1)) ≤ 0 :=
    maximum fun _ he => by simp [(entry_cost h he).2.2.1]
  have reads : maxOf (es.map fun e => e.reads.length + suppliedCost (context n) e.place) ≤ 1 := by
    refine maximum ?_
    intro e he
    obtain ⟨s,-,-,r⟩ := entry_cost h he
    simpa [s] using r
  have := request_paths n
  have first := Nat.mul_le_mul (Nat.add_le_add rate pushes) len
  have second := Nat.mul_le_mul rate len
  have square := Nat.mul_le_mul len len
  rw [Lemma.Machine.answerWork,request_work,request_cost,root_count]
  omega

theorem total_cost (n : Nat) : totalWork (context n) ≤ 1129 := by
  have ex : ∃ es, TotalLaw (context n) es := (setup n).structural.total
  rw [totalWork,dite_eq_left ex]
  exact answer_cost ex.choose_spec

end Lemma.Ir.RowFork
