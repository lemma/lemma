module
public import Proofs.VetoTrace

/-! A recovered value does not carry the failure as an active source.
Its explanation still contains each inspected entry, including failures
raised by a replacement before the final choice succeeds. -/

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {es xs : List Entry} {π : Place} {Φ : Frame}
  {x y z : Expr} {ty : Ty} {e a : Entry}

/-- Replay preserves the whole entry, including its frame, ordered sources,
and outgoing reads. The other answer need only contain the requested place. -/
theorem ExplainLaw.replay_entries (law : ExplainLaw c π es)
    (answer : IsAnswer c xs) (root : HasEntry xs π) : es ⊆ xs := by
  have move : ∀ ρ, Reached es π ρ → Reached xs π ρ := by
    intro ρ reached
    induction reached with
    | here => exact .here
    | read path seen used ih =>
      obtain ⟨entry,mem,eq⟩ := List.mem_map.mp seen
      simp only [Prod.mk.injEq] at eq
      obtain ⟨other,found,place⟩ := ih.hasEntry answer root
      have agree := explainAgrees c law.1 answer entry mem other found (eq.1.trans place.symm)
      exact .read ih (List.mem_map.mpr ⟨other,found,by
        simp only [Prod.mk.injEq]
        exact ⟨place,agree.1.symm.trans eq.2.1,agree.2.symm.trans eq.2.2⟩⟩) used
  intro entry mem
  obtain ⟨other,found,place⟩ := (move _ (law.2.2 entry mem)).hasEntry answer root
  have agree := explainAgrees c answer law.1 other found entry mem place
  have same : other = entry := by
    cases other
    cases entry
    rw [Entry.mk.injEq]
    exact ⟨place,agree⟩
  exact same ▸ found

/-- An unsettled recovery retains every source and reads just the guard. -/
theorem IsAnswer.recovery_pending (answer : IsAnswer c es) (entry : e ∈ es)
    (position : e.place = ⟨Φ,.choose x [(.isVeto x,y)] ty⟩)
    (primary : a ∈ es) (loc : a.place = ⟨Φ,x⟩) (pending : a.outcome.HasPresent) :
    e.reads = [⟨Φ,.isVeto x⟩] ∧ e.outcome = a.outcome := by
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp entry
  obtain ⟨_,_,_,b,_,_,found,_,pos,guard,_,_,result⟩ := answer.recovery get position
  have eq := (explainAgrees c answer answer b (List.mem_of_getElem? found) a primary
    (pos.trans loc.symm)).1
  rw [eq, Outcome.vetoStatus_none.mpr pending, guard] at result
  exact result

/-- Once a failure is settled, the chosen entry has the exact outcome of
the recovery. The guard keeps its original operand as its sole read. -/
theorem IsAnswer.recovery_chosen (answer : IsAnswer c es) (entry : e ∈ es)
    (position : e.place = ⟨Φ,.choose x [(.isVeto x,y)] ty⟩)
    (primary : a ∈ es) (loc : a.place = ⟨Φ,x⟩) (failure : a.outcome.vetoStatus = some true) :
    (⟨⟨Φ,.isVeto x⟩,.val (.bool true),[a.place]⟩ : Entry) ∈ es ∧
    e.reads = [⟨Φ,.isVeto x⟩,⟨Φ,y⟩] ∧
    ∃ b ∈ es, b.place = ⟨Φ,y⟩ ∧ b.outcome = e.outcome := by
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp entry
  obtain ⟨_,probe,_,b,_,_,found,hit,pos,guard,one,inspected,result⟩ :=
    answer.recovery get position
  have eq := (explainAgrees c answer answer b (List.mem_of_getElem? found) a primary
    (pos.trans loc.symm)).1
  rw [eq,failure,guard] at result
  obtain ⟨_,chosen,_,read,here,out⟩ := Memo.ofEntries_take result.2
  refine ⟨?_,result.1,chosen,List.mem_of_getElem? read,here,out⟩
  have check := List.mem_of_getElem? hit
  rw [eq,Outcome.inspectVeto_bool.mpr failure] at inspected
  rw [pos,← loc] at one
  rw [← guard,← inspected,← one]
  exact check

/-- If the first replacement raises its own stated violation, the outer
recovery sees that new message. Replay keeps both failures and their
subjects, even when the last provider succeeds with no active sources. -/
theorem ExplainLaw.nested_replacement {goal : Nat}
    (law : ExplainLaw c e.place es) (entry : e ∈ es)
    (position : e.place =
      let inner := Expr.choose x [(.isVeto x,.violate goal [] ty)] ty
      ⟨Φ,.choose inner [(.isVeto inner,z)] ty⟩)
    (primary : a ∈ es) (loc : a.place = ⟨Φ,x⟩) (failure : a.outcome.vetoStatus = some true)
    (answer : IsAnswer c xs) (root : HasEntry xs e.place) :
    let inner := Expr.choose x [(.isVeto x,.violate goal [] ty)] ty
    let replacement : Entry := ⟨⟨Φ,.violate goal [] ty⟩,c.raise Φ (.stated goal []),[]⟩
    a ∈ xs ∧ replacement ∈ es ∧ replacement ∈ xs ∧
    (⟨⟨Φ,.isVeto x⟩,.val (.bool true),[a.place]⟩ : Entry) ∈ es ∧
    (⟨⟨Φ,.isVeto inner⟩,.val (.bool true),[⟨Φ,inner⟩]⟩ : Entry) ∈ es ∧
    (∃ b ∈ es, b.place = ⟨Φ,inner⟩ ∧ b.outcome = replacement.outcome) ∧
    (∃ last ∈ es, last.place = ⟨Φ,z⟩ ∧ last.outcome = e.outcome) ∧
    (∀ v, e.outcome = .val v → e.outcome.sources = []) := by
  intro inner replacement
  have replay := law.replay_entries answer root
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp entry
  obtain ⟨_,_,_,b,_,_,found,_,pos,_⟩ := law.1.recovery get position
  have mem := List.mem_of_getElem? found
  obtain ⟨first,_,r,hit,place,value⟩ := law.1.recovery_chosen mem pos primary loc failure
  obtain ⟨j,atRule⟩ := List.mem_iff_getElem?.mp hit
  have rule := law.1.2 j r atRule
  rw [place] at rule
  have expected : Step c (Memo.ofEntries (es.take j)) ⟨Φ,.violate goal [] ty⟩ []
      (c.raise Φ (.stated goal [])) := .violate .nil rfl
  have eq := rule.det (fun _ _ _ a b => Option.some.inj (a.symm.trans b)) expected
  have same : r = replacement := by
    cases r
    unfold replacement
    rw [Entry.mk.injEq]
    exact ⟨place,eq.2,eq.1⟩
  have replaced : replacement ∈ es := same ▸ hit
  have outcome : b.outcome = c.raise Φ (.stated goal []) := value.symm.trans eq.2
  have settled : b.outcome.vetoStatus = some true := by rw [outcome]; rfl
  obtain ⟨second,_,last⟩ := law.1.recovery_chosen entry position mem pos settled
  rw [pos] at second
  exact ⟨replay primary,replaced,replay replaced,first,second,⟨b,mem,pos,outcome⟩,last,
    fun v h => by rw [h]; rfl⟩

end Lemma.Ir
