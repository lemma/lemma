module
public import Proofs.Query.InspectionEntry

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {A : Annotations} {Φ : Frame} {primary secondary : Expr} {ty : Ty}
  {k : Key}

/-- If the primary cannot give a value, success requires both a settled
inspection and a successful alternative in this very request. -/
theorem recovery_success (blocked : ¬ CanValue (c.accepting A).ctx A ⟨Φ,primary⟩)
    (success : SuccessfulInput c A ⟨Φ,.choose primary [(.isVeto primary,secondary)] ty⟩ t) :
    SuccessfulAfter Outcome.inspectVeto c A ⟨Φ,primary⟩ t ∧
    SuccessfulInput c A ⟨Φ,secondary⟩ t := by
  obtain ⟨setup,prog,prec,ann,es,law,e,mem,pos,v,value⟩ := success
  change e.outcome = .val v at value
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,_,_,a,_,_,found,_,loc,_,_,_,picked⟩ := law.1.recovery get pos
  have ha := List.mem_of_getElem? found
  have no : a.outcome.NoValue := by
    intro w eq
    have required : RequiredByForm (c.accepting A).ctx A ⟨Φ,primary⟩ [] := .never blocked
    exact required.required t ⟨setup,prog,prec,ann,es,law,a,ha,loc,w,eq⟩ setup.empty_path
  cases h : a.outcome.vetoStatus with
  | none =>
    rw [h] at picked
    exact (no v (picked.2.symm.trans value)).elim
  | some b =>
    cases b with
    | false =>
      obtain ⟨w,eq⟩ := Outcome.vetoStatus_false.mp h
      exact (no w eq).elim
    | true =>
      rw [h] at picked
      obtain ⟨_,f,_,hit,place,out⟩ := Memo.ofEntries_take picked.2
      exact ⟨⟨setup,prog,prec,ann,es,law,a,ha,loc,.bool true,Outcome.inspectVeto_bool.mpr h⟩,
        ⟨setup,prog,prec,ann,es,law,f,List.mem_of_getElem? hit,place,v,out.trans value⟩⟩

theorem recovery_required (blocked : ¬ CanValue (c.accepting A).ctx A ⟨Φ,primary⟩)
    (required : RequiredInput (SuccessfulAfter Outcome.inspectVeto c A ⟨Φ,primary⟩) k ∨
      SemanticRequired c A ⟨Φ,secondary⟩ k) :
    SemanticRequired c A ⟨Φ,.choose primary [(.isVeto primary,secondary)] ty⟩ k := by
  intro t success
  have both := recovery_success blocked success
  exact required.elim (fun h => h t both.1) (fun h => h t both.2)

theorem secondary_price_required {D : Definition} {price replacement : MemberDecl}
    {p l goal out : Nat} {args : List Expr}
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (named : D.member p = some price) (stop : price.expr = .violate goal args ty)
    (member : D.member l = some replacement) (input : replacement.expr = .given l none) :
    SemanticRequired c A ⟨c.rootInstance.frame out,
      .choose (.name p) [(.isVeto (.name p),.name l)] ty⟩ [.label l] := by
  apply recovery_required
  · exact stated_not_viable definition named stop
  right
  apply RequiredByForm.required
  apply RequiredByFormFor.name definition member
  rw [input]
  exact RequiredByFormFor.given rfl (by change Segment.position 0 ∉ ([] : Key); simp)

end Lemma.Ir
