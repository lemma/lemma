module
public import Proofs.VetoDemand

/-! Inspect a Boolean junction or use an inspection as a recovery guard.
The memo retains the primary failure, even when the answer comes entirely
from the selected alternative. -/

@[expose] public section

namespace Lemma.Ir

/-- The four Boolean junctions use the same read relation. An absorbing
read settles the answer even after reading missing inputs. Otherwise the
comparison settles precisely when all the operands read have settled. -/
theorem GetJunction.inspection {M : Memo} {b : Bool} {ps rs : List Place}
    {os : List Outcome} {o : Outcome} (reads : GetJunction M b ps rs os)
    (step : junction b os = some o) :
    (∃ v, o.inspectVeto = .val v) ↔
      (∃ r ∈ rs, M r = some (.val (.bool b))) ∨
      ∀ r ∈ rs, ∀ x, M r = some x → x.AllFinal := by
  rw [← reads.any_iff]
  have final : (∀ r ∈ rs, ∀ x, M r = some x → x.AllFinal) ↔ ∀ x ∈ os, x.AllFinal := by
    constructor
    · intro settled x hx
      obtain ⟨r, hr, found⟩ := reads.mem.2 x hx
      exact settled r hr x found
    · intro settled r hr x found
      obtain ⟨y, hy, hit⟩ := reads.mem.1 r hr
      exact Option.some.inj (hit.symm.trans found) ▸ settled y hy
  rw [final]
  rcases junction_cases step with ⟨rfl, hit⟩ | ⟨rfl, _, all⟩ | ⟨joined, absent, _⟩
  · exact iff_of_true ⟨_,rfl⟩ (.inl hit)
  · exact iff_of_true ⟨_,rfl⟩ (.inr (allFinal_of_all_isVal all))
  · rw [or_iff_right absent]
    exact Outcome.inspectVeto_combined joined

/-- If a missing input can still be decisive, the comparison retains the
complete list in first-read order. This includes any final veto it read. -/
theorem junction_inspection_pending {b : Bool} {os : List Outcome} {o : Outcome}
    (step : junction b os = some o) (absent : ¬ os.any (Outcome.IsBool b) = true)
    (pending : ∃ x ∈ os, x.HasPresent) :
    o.inspectVeto = o ∧ o.sources = Sources.dedup (os.flatMap Outcome.sources) := by
  obtain ⟨x, hx, hp⟩ := pending
  have openInput := x.hasPresent_iff_not_allFinal.mp hp
  rcases junction_cases step with ⟨_, hit⟩ | ⟨_, _, all⟩ | ⟨joined, _, _⟩
  · exact (absent hit).elim
  · exact (openInput (allFinal_of_all_isVal all x hx)).elim
  · exact ⟨Outcome.inspectVeto_unresolved (fun settled =>
      openInput (combined_allFinal joined settled x hx)), Outcome.combined_sources joined⟩

variable {c t : Ctx} {A : Annotations} {Φ : Frame} {primary test secondary : Expr}
  {ty : Ty} {es : List Entry} {i : Nat} {probe reads : List Place} {decision : Outcome}

/-- The operand and the probe are entries in the same answer, in that order.
This applies to both an evaluation and the replayed explanation. -/
theorem IsAnswer.inspection (answer : IsAnswer c es) {e : Entry} (entry : es[i]? = some e)
    (position : e.place = ⟨Φ, .isVeto primary⟩) :
    ∃ j a, j < i ∧ es[j]? = some a ∧ a.place = ⟨Φ,primary⟩ ∧
      e.reads = [a.place] ∧ e.outcome = a.outcome.inspectVeto := by
  have step := answer.2 i e entry
  rw [position] at step
  obtain ⟨one,o,found,decision⟩ := step.inspection
  obtain ⟨j,a,lt,hit,place,value⟩ := Memo.ofEntries_take found
  exact ⟨j,a,lt,hit,place,by rw [place,one],by rw [value,decision]⟩

/-- A recovery branch records the full primary outcome below its guard.
An unresolved guard reads no alternative. On a decision, the selected
outcome is returned intact, including a replacement violation. -/
theorem IsAnswer.recovery (answer : IsAnswer c es) {e : Entry} (entry : es[i]? = some e)
    (position : e.place = ⟨Φ, .choose primary [(.isVeto primary, secondary)] ty⟩) :
    ∃ j probe k a, k < j ∧ j < i ∧ es[k]? = some a ∧ es[j]? = some probe ∧
      a.place = ⟨Φ,primary⟩ ∧ probe.place = ⟨Φ,.isVeto primary⟩ ∧
      probe.reads = [a.place] ∧ probe.outcome = a.outcome.inspectVeto ∧
      match a.outcome.vetoStatus with
      | none => e.reads = [probe.place] ∧ e.outcome = a.outcome
      | some b =>
        let chosen := if b then secondary else primary
        e.reads = [probe.place, ⟨Φ,chosen⟩] ∧
          Memo.ofEntries (es.take i) ⟨Φ,chosen⟩ = some e.outcome := by
  have step := answer.2 i e entry
  rw [position] at step
  have first : ⟨Φ,.isVeto primary⟩ ∈ e.reads := by
    generalize e.reads = rs at step ⊢
    generalize e.outcome = o at step
    cases step with
    | choose h =>
      rw [List.reverse_singleton] at h
      cases h <;> exact List.mem_cons_self
  obtain ⟨o,found⟩ := step.defd _ first
  obtain ⟨j,probe,lt,hit,place,decision⟩ := Memo.ofEntries_take found
  obtain ⟨k,a,earlier,read,original,one,inspected⟩ := answer.inspection hit place
  refine ⟨j,probe,k,a,earlier,lt,read,hit,original,place,one,inspected,?_⟩
  rw [place]
  rw [← decision,inspected] at found
  exact (Step.choose_inspection found).mp step

/-- A successful recovery from a primary with no possible value has to
use the alternative. The comparison can never turn an unsettled failure
into a success. The primary's complete reason remains in the same memo. -/
theorem inspection_recovery {v : Value}
    (setup : Setup t A) (law : TotalLaw t es)
    (blocked : NoCompletion t A ⟨Φ, primary⟩)
    (check : InspectsVeto (Memo.ofEntries (es.take i)) ⟨Φ,primary⟩ probe decision)
    (guarded : Memo.ofEntries (es.take i) ⟨Φ,test⟩ = some decision)
    (step : Step t (Memo.ofEntries (es.take i)) ⟨Φ,.choose primary [(test,secondary)] ty⟩
      reads (.val v)) :
    probe = [⟨Φ,primary⟩] ∧ decision = .val (.bool true) ∧
    (∃ o, Memo.ofEntries (es.take i) ⟨Φ,primary⟩ = some o ∧ o.NoValue ∧ o.AllFinal) ∧
    reads = [⟨Φ,test⟩, ⟨Φ,secondary⟩] ∧
    Memo.ofEntries (es.take i) ⟨Φ,secondary⟩ = some (.val v) := by
  obtain ⟨one,o,found,rfl⟩ := check
  have no := blocked.read (QueryTheorems.extends_refl t) setup law found
  have selection := (Step.choose_inspection guarded).mp step
  cases h : o.vetoStatus with
  | none =>
    rw [h] at selection
    exact (no v selection.2.symm).elim
  | some b =>
    cases b with
    | false =>
      obtain ⟨value,eq⟩ := Outcome.vetoStatus_false.mp h
      exact (no value eq).elim
    | true =>
      rw [h] at selection
      exact ⟨one, Outcome.inspectVeto_bool.mpr h,
        ⟨o,found,no,(Outcome.vetoStatus_true.mp h).2⟩, selection⟩

/-- Every input required by the alternative is supplied in a successful
recovery. There is no assumption that the primary is already settled. -/
theorem inspection_recovery_required {v : Value} {k : Key}
    (setup : Setup t A) (law : TotalLaw t es)
    (prog : t.prog = c.prog) (prec : t.δ = c.δ) (ann : t.ann = c.ann)
    (blocked : NoCompletion t A ⟨Φ, primary⟩)
    (check : InspectsVeto (Memo.ofEntries (es.take i)) ⟨Φ,primary⟩ probe decision)
    (guarded : Memo.ofEntries (es.take i) ⟨Φ,test⟩ = some decision)
    (step : Step t (Memo.ofEntries (es.take i)) ⟨Φ,.choose primary [(test,secondary)] ty⟩
      reads (.val v))
    (required : SemanticRequired c A ⟨Φ,secondary⟩ k) : t.req k ≠ none := by
  obtain ⟨_,_,_,_,hit⟩ := inspection_recovery setup law blocked check guarded step
  obtain ⟨j,e,_,get,pos,out⟩ := Memo.ofEntries_take hit
  exact required t ⟨setup,prog,prec,ann,es,law,e,List.mem_iff_getElem?.mpr ⟨j,get⟩,pos,v,out⟩

end Lemma.Ir
