module
public import Proofs.VetoRecovery
public import Proofs.ProvenanceTheorem
public import Specification.Ir.Family

/-! Inspecting a value follows just the reads that produced it. Selection
can add the reads of the recovery expression only on a settled failure.
Other roots of the same evaluation can have their own reasons to read it. -/

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {es : List Entry} {π ρ : Place} {e : Entry} {Φ : Frame}
    {x y : Expr} {i : Nat}

/-- Every read in a complete answer has an earlier entry. -/
theorem Reached.hasEntry (path : Reached es π ρ) (answer : IsAnswer c es)
    (start : HasEntry es π) : HasEntry es ρ := by
  cases path with
  | here => exact start
  | read _ seen use =>
    obtain ⟨entry,mem,eq⟩ := List.mem_map.mp seen
    simp only [Prod.mk.injEq] at eq
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨o,found⟩ := (answer.2 j entry hit).defd _ (eq.2.2.symm ▸ use)
    obtain ⟨_,a,_,get,pos,_⟩ := Memo.ofEntries_take found
    exact ⟨a,List.mem_of_getElem? get,pos⟩

/-- Decompose a path by its first read. This works even when several
paths meet at the same entry. -/
theorem IsAnswer.first_read (answer : IsAnswer c es) (mem : e ∈ es) :
    Reached es e.place ρ ↔ ρ = e.place ∨ ∃ p ∈ e.reads, Reached es p ρ := by
  constructor
  · intro path
    induction path with
    | here => exact .inl rfl
    | read _ seen use ih =>
      rcases ih with rfl | ⟨p,hp,rest⟩
      · obtain ⟨entry,hit,eq⟩ := List.mem_map.mp seen
        simp only [Prod.mk.injEq] at eq
        have reads := (explainAgrees c answer answer entry hit e mem eq.1).2
        exact .inr ⟨_,by rw [← reads,eq.2.2]; exact use,.here⟩
      · exact .inr ⟨p,hp,.read rest seen use⟩
  · rintro (rfl | ⟨p,hp,path⟩)
    · exact .here
    · have first : Reached es e.place p := .read .here (List.mem_map.mpr ⟨e,mem,rfl⟩) hp
      exact first.trans path

private theorem requested_path {root : Place → Prop} {i : Nat} {e : Entry}
    (requested : ∀ i e, es[i]? = some e → root e.place ∨ ReadLater es i)
    (entry : es[i]? = some e) : ∃ start, root start ∧ Reached es start e.place := by
  rcases requested i e entry with given | ⟨j,a,b,lt,ha,hb,read⟩
  · exact ⟨_,given,.here⟩
  · have := Option.some.inj (entry.symm.trans ha)
    subst a
    obtain ⟨start,chosen,path⟩ := requested_path requested hb
    exact ⟨start,chosen,.read path (List.mem_map.mpr ⟨b,List.mem_of_getElem? hb,rfl⟩) read⟩
termination_by es.length - i
decreasing_by have := (List.getElem?_eq_some_iff.mp hb).1; omega

theorem EvalLaw.reached (law : EvalLaw c es) :
    HasEntry es ρ ↔ ∃ start, c.RootPlace start ∧ Reached es start ρ := by
  constructor
  · rintro ⟨a,mem,rfl⟩
    obtain ⟨_,atIndex⟩ := List.mem_iff_getElem?.mp mem
    exact requested_path law.2.2 atIndex
  · rintro ⟨start,root,path⟩
    exact path.hasEntry law.1 (law.2.1 start root)

theorem FamilyLaw.reached {base j D} (law : FamilyLaw c base j D es) :
    HasEntry es ρ ↔ ∃ start, (c.RootPlace start ∨ FamilyPlace j D start) ∧ Reached es start ρ := by
  constructor
  · rintro ⟨a,mem,rfl⟩
    obtain ⟨_,atIndex⟩ := List.mem_iff_getElem?.mp mem
    exact requested_path (root := fun p => c.RootPlace p ∨ FamilyPlace j D p) law.requested atIndex
  · rintro ⟨start,root,path⟩
    apply path.hasEntry law.valid
    rcases root with original | member
    · obtain ⟨a,mem,eq⟩ := law.roots.2.1 start original
      exact ⟨a,law.kept.subset mem,eq⟩
    · exact law.members start member

theorem ExplainLaw.reached (law : ExplainLaw c π es) : HasEntry es ρ ↔ Reached es π ρ := by
  constructor
  · rintro ⟨a,mem,rfl⟩
    exact law.2.2 a mem
  · exact fun path => path.hasEntry law.1 law.2.1

theorem IsAnswer.inspection_reads (answer : IsAnswer c es) (entry : es[i]? = some e)
    (pos : e.place = ⟨Φ,.isVeto x⟩) :
    Reached es e.place ρ ↔ ρ = e.place ∨ Reached es ⟨Φ,x⟩ ρ := by
  obtain ⟨_,_,_,_,op,reads,_⟩ := answer.inspection entry pos
  rw [answer.first_read (List.mem_of_getElem? entry),reads,op]
  simp

theorem IsAnswer.negated_inspection_reads (answer : IsAnswer c es) (entry : es[i]? = some e)
    (pos : e.place = ⟨Φ,.prim .not [.isVeto x]⟩) :
    Reached es e.place ρ ↔
      ρ = e.place ∨ ρ = ⟨Φ,.isVeto x⟩ ∨ Reached es ⟨Φ,x⟩ ρ := by
  have step := answer.2 i e entry
  rw [pos] at step
  have reads : e.reads = [⟨Φ,.isVeto x⟩] := by
    generalize e.reads = rs at step ⊢
    generalize e.outcome = o at step
    cases step
    rfl
  obtain ⟨o,found⟩ := step.defd ⟨Φ,.isVeto x⟩ (by simp [reads])
  obtain ⟨j,a,_,hit,probe,_⟩ := Memo.ofEntries_take found
  rw [answer.first_read (List.mem_of_getElem? entry),reads]
  simp [← probe,answer.inspection_reads hit probe]

/-- A list literal does not force any of its pending elements. An
application does not force its arguments or its members. -/
theorem IsAnswer.lazy_reads (answer : IsAnswer c es) (entry : es[i]? = some e)
    (lazyValue : (∃ xs ty, e.place = ⟨Φ,.list xs ty⟩) ∨
      ∃ f n args, e.place = ⟨Φ,.apply f n args⟩) :
    Reached es e.place ρ ↔ ρ = e.place := by
  have step := answer.2 i e entry
  have empty : e.reads = [] := by
    generalize e.reads = rs at step ⊢
    generalize e.outcome = o at step
    rcases lazyValue with ⟨_,_,pos⟩ | ⟨_,_,_,pos⟩ <;> rw [pos] at step <;> cases step <;> rfl
  simp [answer.first_read (List.mem_of_getElem? entry),empty]

/-- A recovery adds the alternative's path exactly when the primary
outcome has settled as a veto. The primary remains visible in all cases. -/
theorem IsAnswer.recovery_reads (answer : IsAnswer c es) {ty : Ty}
    (entry : es[i]? = some e)
    (position : e.place = ⟨Φ, .choose x [(.isVeto x, y)] ty⟩) :
    ∃ a ∈ es, a.place = ⟨Φ,x⟩ ∧ ∀ target,
      Reached es e.place target ↔ target = e.place ∨ target = ⟨Φ,.isVeto x⟩ ∨
        Reached es ⟨Φ,x⟩ target ∨
        (a.outcome.vetoStatus = some true ∧ Reached es ⟨Φ,y⟩ target) := by
  obtain ⟨_,guard,_,a,_,_,found,hit,op,probe,_,_,decision⟩ :=
    answer.recovery entry position
  refine ⟨a,List.mem_of_getElem? found,op,?_⟩
  intro target
  rw [answer.first_read (List.mem_of_getElem? entry)]
  have check := answer.inspection_reads (ρ := target) hit probe
  rw [probe] at check
  cases h : a.outcome.vetoStatus with
  | none =>
    rw [h] at decision
    simp [decision.1,check,probe]
  | some b =>
    rw [h] at decision
    cases b <;> simp [decision.1,check,probe]
    tauto

theorem EvalLaw.absent (law : EvalLaw c es)
    (unused : ∀ start, c.RootPlace start → ¬ Reached es start ρ) :
    ¬ HasEntry es ρ := by
  rw [law.reached]
  exact fun ⟨start,root,path⟩ => unused start root path

theorem ExplainLaw.absent (law : ExplainLaw c π es)
    (unused : ¬ Reached es π ρ) : ¬ HasEntry es ρ := by
  exact mt law.reached.mp unused

end Lemma.Ir
