module
public import Proofs.Plan.Pl2Base
public import Proofs.InputMember
public import Proofs.Encode.IntakeSealed
public import Proofs.Query.SiteWalk
public import Proofs.TypeSound.F_Read

/-! List availability at a finite set of definition and member indices. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link.RoomUnit

open Lemma.Link.Encode Lemma.Link.RoomSpan Lemma.Link.QueryGraphKnown Lemma.Link.QueryGraph Lemma.Link.HeapSpec

theorem unbound_application {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (hprog : ProgramRep ctx.program P)
    (wf : WfExprs ctx.program.exprs.nodes.val) (parent nm label : Usize)
    {o d args} (app : P.application A parent.val nm.val = some (o,.apply d nm.val args)) :
    ∃ bound, ctx.application_binds parent nm label = ok bound ∧
      (bound = false ↔ UnboundEdge P A parent.val label.val (.Application nm)) := by
  obtain ⟨entry,run,absent,found⟩ := spec_imp_exists
    (application_agree_any (A := A) ctx parent nm hprog hT (partsBelow_of_wf wf))
  obtain _ | ⟨owner,e⟩ := entry
  · exact (absent rfl _ _ app).elim
  obtain ⟨l,x,rep,eq,_⟩ := found owner e rfl
  change P.application A _ _ = _ at eq
  rw [app] at eq
  cases eq
  obtain ⟨f,n,actual,node,labels⟩ := exprRep_apply_args rep
  obtain ⟨bound,scan,hb⟩ := spec_imp_exists (sealed_loop_spec label actual)
  rw [argsRep_labels labels] at hb
  refine ⟨bound,?_,?_⟩
  · have check : ctx.application_binds parent nm label ⦃ r => r = bound ⦄ := by
      unfold eval.context.Ctx.application_binds
      simp only [run,bind_ok]
      have lt := (List.getElem?_eq_some_iff.mp node).1
      step as ⟨nd,hnd⟩
      rw [List.getElem?_eq_getElem lt] at node
      rw [hnd,Option.some.inj node]
      simp only [scan,spec_ok]
    obtain ⟨_,result,rfl⟩ := spec_imp_exists check
    exact result
  constructor
  · intro no
    refine ⟨?_, fun _ h => by cases h⟩
    intro k hk owner target bound' h
    cases hk
    rw [app] at h
    cases h
    exact fun mem => Bool.false_ne_true (no.symm.trans (hb.mpr mem))
  · intro free
    exact Bool.eq_false_iff.mpr (fun yes => free.1 nm rfl o d args app (hb.mp yes))

theorem input_lists_spec (ctx : eval.context.Ctx) (P : Program) (A : Annotations)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (hprog : ProgramRep ctx.program P)
    (wf : WfExprs ctx.program.exprs.nodes.val)
    (hroom : ctx.tables.application_of.entries.val.length +
      memBefore P P.definitions.length + 1 < Usize.max) :
    ∃ edges sites, eval.query.graph.site_edges ctx = ok edges ∧
      eval.query.graph.site_definitions ctx (alloc.vec.Vec.deref edges) = ok sites ∧
      (ListsNeverMissing P A ↔ ∀ (d l : Usize) D m e,
        P.definitions[d.val]? = some D → D.member l.val = some m →
        m.expr.IsGiven → m.ty = .list e → m.ty.Suppliable →
        InputAt P A edges sites d.val l.val → eval.query.graph.has_fallback ctx d l = ok true) := by
  obtain ⟨edges,sites,he,hs,-,-,atSite,-,-⟩ := inputAt_spec ctx P A hT hprog
    (appAgree_of ctx hprog wf hT) hroom
  refine ⟨edges,sites,he,hs,?_⟩
  rw [listsNeverMissing_iff]
  constructor
  · intro lists d l D m e hd hm hg ht sup atKey
    obtain ⟨x,hx⟩ := lists _ D hd _ m hm ((atSite _ _).mp atKey) hg sup e ht
    obtain ⟨b,run,hb⟩ := spec_imp_exists (has_fallback_spec hprog hT d l)
    exact run.trans (congrArg ok (hb.mpr ⟨D,m,x,hd,hm,hx⟩))
  · intro checked d D hd l m hm accessible hg sup e ht
    obtain ⟨rd,hrd,rep⟩ := forall₂_getElem?' hprog.1 hd
    have lt := (List.getElem?_eq_some_iff.mp hrd).choose
    let i : Usize := UScalar.ofNatCore d (by scalar_tac)
    obtain ⟨mem,lab⟩ := member_mem_label hm
    obtain ⟨k,hk⟩ := List.getElem?_of_mem mem
    obtain ⟨rm,_,member⟩ := forall₂_getElem?' rep.1 hk
    have label := member.1.1.trans lab
    subst l
    have call := checked i rm.label D m e hd (by rw [member.1.1]; exact hm) hg ht sup
      ((atSite _ _).mpr (by rw [member.1.1]; exact accessible))
    obtain ⟨b,run,hb⟩ := spec_imp_exists (has_fallback_spec hprog hT i rm.label)
    rw [call] at run
    obtain ⟨D',m',x,hd',hm',hx⟩ := hb.mp (by simpa using run.symm)
    change P.definitions[d]? = _ at hd'
    rw [hd] at hd'
    cases hd'
    rw [member.1.1,hm] at hm'
    cases hm'
    exact ⟨x,by rw [member.1.1] at hx; exact hx⟩

end Lemma.Link.RoomUnit
