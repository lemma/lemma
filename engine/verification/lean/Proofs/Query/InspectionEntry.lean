module
public import Proofs.VetoRecovery
public import Proofs.Query.ViableInspection
public import Proofs.TypeSound.Main4

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {A : Annotations} {Φ : Frame} {x : Expr} {k : Key} {es : List Entry}

/-- A root comparison is present in every total answer for the program.
Its operand is reached even if the comparison itself has no value. -/
theorem TotalLaw.inspection_iff (law : TotalLaw t es)
    (root : c.RootPlace ⟨Φ,.isVeto x⟩) (program : t.prog = c.prog)
    (accept : Outcome → Prop) :
    (∃ e ∈ es, e.place = ⟨Φ,.isVeto x⟩ ∧ accept e.outcome) ↔
      ∃ e ∈ es, e.place = ⟨Φ,x⟩ ∧ accept e.outcome.inspectVeto := by
  constructor
  · rintro ⟨probe,mem,place,ok⟩
    obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨_,operand,_,hit,pos,_,decision⟩ := law.1.inspection get place
    exact ⟨operand,List.mem_of_getElem? hit,pos,decision ▸ ok⟩
  · rintro ⟨e,mem,pos,ok⟩
    have here : t.RootPlace ⟨Φ,.isVeto x⟩ := by
      simpa only [Ctx.RootPlace,Ctx.rootInstance,program] using root
    obtain ⟨probe,found,place⟩ := law.2.1 _ (.root here)
    obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp found
    obtain ⟨_,operand,_,hit,atOperand,_,decision⟩ := law.1.inspection get place
    have first := Memo.ofEntries_of_mem law.1.1 mem
    have second := Memo.ofEntries_of_mem law.1.1 (List.mem_of_getElem? hit)
    rw [atOperand,← pos,first] at second
    exact ⟨probe,found,place,by rw [decision,← Option.some.inj second]; exact ok⟩

theorem inspection_root_input (root : c.RootPlace ⟨Φ,.isVeto x⟩) (accept : Outcome → Prop) :
    InputFor accept c A ⟨Φ,.isVeto x⟩ t ↔
      InputFor (fun o => accept o.inspectVeto) c A ⟨Φ,x⟩ t := by
  constructor
  · rintro ⟨setup,prog,prec,ann,entries,law,ok⟩
    exact ⟨setup,prog,prec,ann,entries,law,(law.inspection_iff root prog accept).mp ok⟩
  · rintro ⟨setup,prog,prec,ann,entries,law,ok⟩
    exact ⟨setup,prog,prec,ann,entries,law,(law.inspection_iff root prog accept).mpr ok⟩

theorem inspection_root_required (root : c.RootPlace ⟨Φ,.isVeto x⟩) :
    SemanticRequired c A ⟨Φ,.isVeto x⟩ k ↔
      RequiredInput (SuccessfulAfter Outcome.inspectVeto c A ⟨Φ,x⟩) k := by
  unfold SemanticRequired RequiredInput SuccessfulInput SuccessfulAfter
  exact forall_congr' fun _ => imp_congr_left (inspection_root_input root (fun o => ∃ v, o = .val v))

theorem inspection_root_open (root : c.RootPlace ⟨Φ,.isVeto x⟩) :
    SemanticOpen c A ⟨Φ,.isVeto x⟩ k ↔
      OpenAfter Outcome.inspectVeto c A ⟨Φ,x⟩ k := by
  unfold SemanticOpen OpenAfter
  refine exists_congr fun r => exists_congr fun entries => and_congr_right fun ext =>
    and_congr_right fun _ => and_congr_right fun law => and_congr_right fun _ => ?_
  have other : r.RootPlace ⟨Φ,.isVeto x⟩ := by
    simpa only [Ctx.RootPlace,Ctx.rootInstance,ext.1] using root
  refine and_congr (law.inspection_iff root ext.1 (fun o =>
    ∃ s ∈ o.sources, s.requirement = .present ∧ s.keyOf = some k)) ?_
  unfold EnablesFor
  simp only [id_eq,inspection_root_input other]

/-- Inspecting a discontinued product still requires its quantity. The
ordinary product cannot give a value on any extension. -/
theorem discontinued_inspection {D : Definition} {m price : MemberDecl}
    {l out p goal : Nat} {ty : Ty} (setup : Setup c.empty A)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (number : m.ty = .elem .number)
    (named : D.member p = some price) (stop : price.expr = .violate goal [] ty)
    (root : c.RootPlace ⟨c.rootInstance.frame out,.isVeto (.prim .mul [.name l,.name p])⟩) :
    let Φ := c.rootInstance.frame out
    let x := Expr.prim .mul [.name l,.name p]
    (∀ k, ¬ SemanticOpen c.empty A ⟨Φ,x⟩ k) ∧
    SemanticOpen c.empty A ⟨Φ,.isVeto x⟩ [.label l] ∧
    (∀ k, SemanticRequired c.empty A ⟨Φ,.isVeto x⟩ k ↔ k = [.label l]) := by
  intro Φ x
  have access : ∀ (t : Ctx) ts, t.prog = c.prog → TotalLaw t ts → HasEntry ts ⟨Φ,x⟩ := by
    intro t ts prog law
    obtain ⟨e,mem,pos⟩ := law.2.1 ⟨Φ,.isVeto x⟩ (.root (by
      simpa only [Φ,x,Ctx.RootPlace,Ctx.rootInstance,prog] using root))
    obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨_,operand,_,hit,atOperand,_⟩ := law.1.inspection get pos
    exact ⟨operand,List.mem_of_getElem? hit,atOperand⟩
  obtain ⟨empty,_,_,need,required,_⟩ :=
    discontinued_product_at_entry setup definition member input number named stop access
  have here : c.empty.RootPlace ⟨Φ,.isVeto x⟩ := root
  exact ⟨fun k h => empty k (h.viable setup),(inspection_root_open here).mpr need,
    fun k => (inspection_root_required here).trans (required k)⟩

end Lemma.Ir
