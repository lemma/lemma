module
public import Proofs.Veto.ScalarScheduleLog
public import Proofs.Veto.ScalarScheduleSize
public import Proofs.DistinctIds

@[expose] public section

open Aeneas.Std

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval ScalarSchedule

variable {c : Ctx} {d : Region c} {es : List Entry} {log : List Nat} {n k : Nat}
  {guards : List Place} {g : Place} {v : query.conditions.Occurrences}

theorem Authentic.counted (law : TotalLaw c es) (auth : Authentic d es n log)
    (many : 2 ≤ log.count k) (atGuard : (es.map Entry.place)[k]? = some g) :
    Repeated d es g ∧ Terminal c.prog g := by
  obtain ⟨rows,nd,size,valid⟩ := auth k
  match rows with
  | [] | [_] => simp at size; omega
  | i :: j :: rest =>
    obtain ⟨_,p,a,atI,first,pos,terminal,one⟩ := valid i List.mem_cons_self
    obtain ⟨_,q,b,atJ,second,other,_,two⟩ := valid j (List.mem_cons_of_mem _ List.mem_cons_self)
    cases Option.some.inj (pos.symm.trans atGuard)
    cases Option.some.inj (other.symm.trans pos)
    have diff : p ≠ q := by
      intro eq
      subst q
      have same := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp atI).1
        law.1.1).mp (atI.trans atJ.symm)
      exact (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl same))
    obtain ⟨e,he,loc⟩ := List.mem_map.mp (List.mem_of_getElem? atI)
    obtain ⟨f,hf,whereF⟩ := List.mem_map.mp (List.mem_of_getElem? atJ)
    exact ⟨⟨p,q,diff,first,⟨e,he,loc⟩,one,second,⟨f,hf,whereF⟩,two⟩,terminal⟩

/-- The scan reports distinct terminal identities. Repetition of the
same choice row cannot justify another guard or an additional pass. -/
theorem Authentic.schedule (law : TotalLaw c es) (scan : Recorded d es es.length log)
    (auth : Authentic d es es.length log) (tracks : Occurs v log)
    (mapped : Row (es.map Entry.place) v.repeated.items.val guards) :
    guards.Nodup ∧ (∀ g ∈ guards, Repeated d es g ∧ Terminal c.prog g) ∧
    (∀ g, Repeated d es g → Terminal c.prog g → g ∈ guards) ∧
    ∀ π, 2 * guards.length ≤ es.length ∧
      (DecisionSchedule.passes π guards).length ≤ es.length + 2 := by
  have indexed : List.Forall₂ (fun i p => (es.map Entry.place)[i]? = some p)
      (v.repeated.items.val.map (·.val)) guards := List.forall₂_map_left_iff.mpr mapped
  have distinct : guards.Nodup := by
    obtain ⟨_,_,_,rep,_⟩ := tracks.tracked
    apply Lemma.Size.nodup_forall₂_inj _ indexed
    · rw [rep.1]
      exact rep.2.1
    · intro i j p left right
      exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp left).1 law.1.1).mp
        (left.trans right.symm)
  have hits : ∀ g ∈ guards, Repeated d es g ∧ Terminal c.prog g := by
    intro g mem
    obtain ⟨i,inside,atGuard⟩ := Lemma.Size.forall₂_mem_right_dup indexed mem
    exact auth.counted law ((tracks.repeated_iff i).mp inside) atGuard
  refine ⟨distinct,hits,?_,fun π => pass_bound π distinct hits⟩
  intro g repeated terminal
  obtain ⟨i,mem,get⟩ := scan.cover law tracks g repeated terminal
  obtain ⟨p,found,pos⟩ := Lemma.Link.QuerySearch.forall₂_mem_left mapped mem
  cases Option.some.inj (pos.symm.trans get)
  exact found

end Lemma.Ir.Execution.Conditions
