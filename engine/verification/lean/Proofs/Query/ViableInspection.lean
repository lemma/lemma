module
public import Proofs.Query.ViableWitness
public import Proofs.VetoDemand

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {A : Annotations} {D : Definition} {m price : MemberDecl}
  {l out p goal : Nat} {ty : Ty} {es : List Entry} {e : Entry}

/-- Exact operand order for the missing quantity and the discontinued
price, and the remaining cause after supplying one unit. -/
theorem discontinued_product_sources
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (number : m.ty = .elem .number)
    (named : D.member p = some price) (stop : price.expr = .violate goal [] ty)
    (answer : IsAnswer c es) (entry : e ∈ es)
    (place : e.place = ⟨c.rootInstance.frame out,.prim .mul [.name l,.name p]⟩) :
    let missing : Source := ⟨c.subject (c.rootInstance.frame l),.present⟩
    let final : Source := ⟨c.subject (c.rootInstance.frame p),.stated goal []⟩
    (c.req [.label l] = none → e.outcome.sources = [missing,final]) ∧
    (c.req [.label l] = some (.num 1) → e.outcome.sources = [final]) := by
  intro missing final
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp entry
  have step := step_full answer hi
  rw [place] at step
  generalize e.reads = rs at step
  cases step with
  | prim gets applied =>
    cases gets with
    | cons left rest =>
      cases rest with
      | cons right tail =>
        cases tail
        have rule : Step c (Memo.ofEntries es) ⟨c.rootInstance.frame p,price.expr⟩ []
            (c.raise (c.rootInstance.frame p) (.stated goal [])) := by
          rw [stop]
          exact .violate .nil rfl
        rw [read_root_rule answer definition named rule right] at applied
        simp [strict,Ctx.raise,Outcome.IsVal] at applied
        rw [Outcome.combined_sources applied]
        constructor
        · intro absent
          have read : Step c (Memo.ofEntries es) ⟨c.rootInstance.frame l,m.expr⟩ []
              (c.raise (c.rootInstance.frame l) .present) := by
            rw [input]
            exact .givenPresent rfl absent
          rw [read_root_rule answer definition member read left]
          simp [Outcome.sources,Ctx.raise,Sources.dedup,missing,final]
        · intro supplied
          have read : Step c (Memo.ofEntries es) ⟨c.rootInstance.frame l,m.expr⟩ []
              (.val (.num 1)) := by
            rw [input]
            exact .givenSupplied rfl definition member supplied
              (by rw [number]; exact .num Hnf.fits_one)
          rw [read_root_rule answer definition member read left]
          simp [Outcome.sources,Sources.dedup,final]

/-- The product's ordinary query is empty. It is unsound to reuse it
for inspection, even with agreement on every known input. The original
source graph covers the missing quantity. Once supplied, that quantity
is known evidence and the inspection has no remaining source demand. -/
theorem discontinued_product_at_entry (setup : Setup c.empty A)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (number : m.ty = .elem .number)
    (named : D.member p = some price) (stop : price.expr = .violate goal [] ty)
    (access : ∀ (t : Ctx) ts, t.prog = c.prog → TotalLaw t ts →
      HasEntry ts ⟨c.rootInstance.frame out,.prim .mul [.name l,.name p]⟩) :
    let π : Place := ⟨c.rootInstance.frame out,.prim .mul [.name l,.name p]⟩
    (∀ k, ¬ ViableDemand c.empty A π k) ∧
    (∀ k, SemanticRequired c.empty A π k) ∧
    SourceDemand c.empty A π [.label l] ∧
    OpenAfter Outcome.inspectVeto c.empty A π [.label l] ∧
    (∀ k, RequiredInput (SuccessfulAfter Outcome.inspectVeto c.empty A π) k ↔
      k = [.label l]) ∧
    ∃ t, Setup t A ∧ Extends c.empty t ∧
      (∀ k, ViableDemand c.empty A π k ∨ Known c.empty A π k → t.req k = none) ∧
      Known t A π [.label l] ∧ (∀ k, ¬ SourceDemand t A π k) ∧
      ∃ es ts e f, TotalLaw c.empty es ∧ TotalLaw t ts ∧ e ∈ es ∧ f ∈ ts ∧
        e.place = π ∧ f.place = π ∧ e.outcome.inspectVeto = e.outcome ∧
        e.outcome.HasPresent ∧ f.outcome.inspectVeto = .val (.bool true) := by
  intro π
  obtain ⟨t,valid,ext,supplied,unique⟩ := single_root_request setup definition member input
    (by rw [number]; trivial) (.num 1)
  have impossible : ¬ CanValue c.empty A π := fun can =>
    stated_not_viable (Φ := c.rootInstance.frame out) (c := c.empty)
      definition named stop (can.prim_arg (p := .name p) (by simp))
  have empty : ∀ k, ¬ ViableDemand c.empty A π k := fun _ h => impossible h.2.1
  obtain ⟨es,law⟩ := setup.structural.total
  obtain ⟨e,he,loc⟩ := access c.empty _ rfl law
  change e.place = π at loc
  obtain ⟨ts,total⟩ := valid.structural.total
  have prog : t.prog = c.prog := ext.1
  obtain ⟨f,hf,pos⟩ := access _ _ prog total
  change f.place = π at pos
  have before := (discontinued_product_sources (c := c.empty) (out := out)
    definition member input number named stop law.1 he loc).1 rfl
  have after := (discontinued_product_sources (c := t) (out := out)
    (by rw [prog]; exact definition) member input number named stop total.1 hf
    (by rw [pos]; simp [π,Ctx.rootInstance,prog])).2 supplied
  have pending : e.outcome.HasPresent := ⟨_,by rw [before]; exact List.mem_cons_self,rfl⟩
  have unresolved := Outcome.inspectVeto_unresolved
    (e.outcome.hasPresent_iff_not_allFinal.mp pending)
  have no : f.outcome.NoValue := fun v value =>
    noCompletion_of_impossible (c := c.empty) (A := A) (π := π) impossible t ext
      ⟨valid,ext.1,ext.2.1,ext.2.2.1,ts,total,f,hf,pos,v,value⟩
  have decided : f.outcome.inspectVeto = .val (.bool true) :=
    Outcome.inspectVeto_bool.mpr (Outcome.vetoStatus_true.mpr ⟨no,by
      simp [Outcome.AllFinal,after,Source.IsFinal]⟩)
  have success : SuccessfulAfter Outcome.inspectVeto c.empty A π t :=
    ⟨valid,ext.1,ext.2.1,ext.2.2.1,ts,total,f,hf,pos,.bool true,decided⟩
  have needed : OpenAfter Outcome.inspectVeto c.empty A π [.label l] := by
    have result := inspection_strict_distinction (c := c.empty) (A := A) (Φ := c.rootInstance.frame out)
      (args := [.name l,.name p]) (op := .mul) (p := .name p)
      definition member input rfl (by simp) setup law he loc rfl (by simp)
      (.reference definition named (by rw [stop]; exact NoCompletion.stated)) ext
      (by rw [loc]; exact success)
    rw [loc] at result
    exact result.2
  have complete : ∀ k, ¬ SourceDemand t A π k := by
    rw [← pos]
    exact (inspection_decided valid total hf).mpr ⟨true,decided⟩
  refine ⟨empty,fun k => RequiredByForm.required (.never impossible),inspection_covered setup needed,
    needed,?_,t,valid,ext,?_,?_,complete,es,ts,e,f,law,total,he,hf,loc,pos,
    unresolved,pending,decided⟩
  · intro k
    refine ⟨fun h => unique k (h t success),?_⟩
    rintro rfl
    exact inspection_strict_required (Φ := c.rootInstance.frame out) (l := l)
      definition member input rfl (by simp)
  · intro k h
    exact (h.resolve_left (empty k)).fixed ext
  · by_contra absent
    have equal := inspection_irrelevance valid setup total law ext.1.symm ext.2.1.symm
      ext.2.2.1.symm hf he (pos.trans loc.symm) (by
        rw [pos]
        intro k h
        have known := h.resolve_left (complete k)
        change none = t.req k
        by_contra ne
        exact absent ((unique k (Ne.symm ne)) ▸ known))
    rw [decided,unresolved] at equal
    rw [equal] at pending
    simp [Outcome.HasPresent,Outcome.sources] at pending

theorem discontinued_product_query (setup : Setup c.empty A)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (number : m.ty = .elem .number)
    (named : D.member p = some price) (stop : price.expr = .violate goal [] ty)
    (root : c.RootPlace ⟨c.rootInstance.frame out,.prim .mul [.name l,.name p]⟩) :
    let π : Place := ⟨c.rootInstance.frame out,.prim .mul [.name l,.name p]⟩
    (∀ k, ¬ ViableDemand c.empty A π k) ∧
    (∀ k, SemanticRequired c.empty A π k) ∧
    SourceDemand c.empty A π [.label l] ∧
    OpenAfter Outcome.inspectVeto c.empty A π [.label l] ∧
    (∀ k, RequiredInput (SuccessfulAfter Outcome.inspectVeto c.empty A π) k ↔
      k = [.label l]) ∧
    ∃ t, Setup t A ∧ Extends c.empty t ∧
      (∀ k, ViableDemand c.empty A π k ∨ Known c.empty A π k → t.req k = none) ∧
      Known t A π [.label l] ∧ (∀ k, ¬ SourceDemand t A π k) ∧
      ∃ es ts e f, TotalLaw c.empty es ∧ TotalLaw t ts ∧ e ∈ es ∧ f ∈ ts ∧
        e.place = π ∧ f.place = π ∧ e.outcome.inspectVeto = e.outcome ∧
        e.outcome.HasPresent ∧ f.outcome.inspectVeto = .val (.bool true) := by
  apply discontinued_product_at_entry setup definition member input number named stop
  intro t ts prog total
  apply total.2.1 _ (.root ?_)
  simpa only [Ctx.RootPlace,Ctx.rootInstance,prog] using root

end Lemma.Ir
