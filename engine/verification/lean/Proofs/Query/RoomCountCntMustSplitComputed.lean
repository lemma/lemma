module
public import Proofs.Query.RoomCountCntMustSplitMc

/-! Computed member bounds at the original argument and at the must receiver. -/

@[expose] public section

namespace Lemma.Link.RoomCount.MustSplit

open Classical Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Link.QueryWorld
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.FrameHold Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo Lemma.Link.QueryTop Lemma.Link.RoomQ CntS

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}

/-- Both the accepting aggregate and each recorded pending force fit at the caller's
own lexical occurrence. The aggregate needs no entry for the source list. -/
theorem ArgumentOccurrence.budget (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {π : Place} (s : ArgumentOccurrence c.prog A L.rows π)
    (gf : GoodF (c.accepting A L) A π.frame) (frame : ForceFrame c A L es π.frame) :
    ReadBudget (c.accepting A L) es π s.cost := by
  let M := finF c.prog A L.rows s.ceiling
  have lower : LowerMembers c A L es M s.ceiling := by
    intro j l D m gi jt hs hm hd field small
    simpa [M,finF,small] using mixed_mc hS hT gi jt hs hm hd field (Nat.sub_le (L.rows+1) _)
  exact mixed_struct hS hT _ (Nat.lt_succ_self _)
    ⟨⟨s.Γ,s.ns,s.occ,s.ty⟩,gf,frame.selected⟩ frame.made (notAbove_refl _)
    (argument_path_budget hS hT lower s.path gf frame s.a s.lower) (Or.inr s.inner)

theorem SelectedEntry.argument_bound (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {Φ Θ : Frame} {op src b y : Expr} {pos : Nat}
    (sel : SelectedEntry es Φ op (.pending y Θ) pos) (body : op.bodyOp? = some (src,b))
    (s : ArgumentOccurrence c.prog A L.rows ⟨Φ,src⟩) :
    AtMost (InstS (c.accepting A L) ⟨Θ,y⟩) s.cost.ei := by
  obtain ⟨src',b',hb,e,mem,loc,v,ts,k,hv,hl,ht,_⟩ := sel
  rw [body] at hb
  cases hb
  obtain ⟨idx,he⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨good,frame⟩ := entry_budget_frame hS hT ⟨e,mem,loc⟩
  exact ((s.budget hS hT good.inv.2 frame).pending idx ⟨Θ,y⟩ ⟨e,v,ts,k,he,loc,hv,hl,ht⟩).all

/-- Only the operand cardinality is needed at a projection over the full member
tables. Every accepting member, including those absent from total, has its allocation. -/
theorem ForceFrame.project_values (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {Ψ : Frame} (frame : ForceFrame c A L es Ψ) {p : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    (good : GoodP (c.accepting A L) A ⟨Ψ,.project p l ds ty⟩)
    {Γ : Scope} {ns : List Nat} {os : List (Nat × Nat)} {a : Ann}
    (occ : OccR c.prog A Ψ.instance.definition Γ ns os Ψ.operators Ψ.owner (.project p l ds ty) a)
    (typed : FrameTyW c.prog A Ψ Γ ns) {E : Room.Env} (tables : MemberTablesAt c.prog A L.rows E a.rank)
    (mode : Bool) (operand : AtMost (InstS (c.accepting A L) ⟨Ψ,p⟩)
      (cntB c.prog A L.rows mode E p (a.parts.getD 0 default)).v) :
    AtMost (InstS (c.accepting A L) ⟨Ψ,.project p l ds ty⟩)
      (cntB c.prog A L.rows mode E (.project p l ds ty) a).v := by
  by_contra fail
  rcases frame.project_member hS good occ typed tables mode fail with smaller |
    ⟨j,D,m,hj,hd,hm,sel,made,_,_,_,excess⟩
  · exact smaller.1 operand
  · let F := famW_accepting hS
    have gi := RKR.goodI_of (mayOutR F.hyp hj (F.ranked.project good).1 _ rfl)
    have jt := (project_member_rank F.hyp occ typed hj).1
    exact excess (mixed_mc hS hT gi jt sel made hd hm (Nat.sub_le (L.rows+1) _)).accepting.v

/-- An original positive map body obtains its receiver by applying a definition
and projecting a field. The member declaration and its arguments are unrestricted. -/
inductive AppliedMapReceiver (w : World) : Place → Prop where
  | binder {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat}
      {k j lab l f n : Nat} {args : List (Nat × Expr)} {op src outer item : Expr} {Ψ : Frame}
      {ds receivers : Finset Nat} {ty result : Ty}
      (slot : bs[k]? = some ((.pending item Ψ,j),op))
      (body : op.bodyOp? = some (.map src (.project (.apply f n args) l ds ty),outer))
      (foreign : ¬ LegitBind w (outside i bs ow k) op (.pending item Ψ) j) :
      AppliedMapReceiver w ⟨.mk i bs ow,.project (.binder k) lab receivers result⟩

/-- Discharge both positional allowances at this actual must run and zipped node. -/
theorem applied_map_receiver {e : Entry} {Tf : List Key} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) (hR : MRun c A L e Tf)
    (family : Bool) {d : Nat} {D : Definition} (hd : c.prog.definitions[d]? = some D)
    {ro : Option Nat × Expr × Ann} (hro : ro ∈ D.rootsOf A d)
    {π : Place} (applied : AppliedMapReceiver (c.accepting A L) π) :
    let w := c.accepting A L
    let u := c.widening A L
    let s := MDcT hS hT he Tf
    ∀ x ∈ (rootNodes (MfM c A L) (instSMb w u A family s d) (c.prog.framesOf A L.rows d) ro).zip
      (rootOccs c.prog A L.rows d ro), x.2.e = π.expr →
      π ∈ atNode w (s.filter fun π => decide (Fam0 w u A π.frame.instance) = family)
        x.1.2.2.2.2 x.1.1 →
      QueryMust.nd w π ≤ (x.2.kidC c.prog A L.rows 0).v ∧
      QueryMust.nd w π ≤ (x.2.kidW c.prog A L.rows 0).v := by
  intro w u s x hx whereAt atNode
  cases applied with
  | @binder i bs ow k j lab l f n args op src outer item Ψ ds receivers ty result slot body foreign =>
    obtain ⟨t,pos,C,W,al,ab,os,ct,wt,rfl,_,sel,_,_,_,site,_,_,cover,cc,wc⟩ :=
      mdc_map_force hS hT he hR family hd hro slot body foreign x hx whereAt atNode
    obtain ⟨scope,ns,occ,typed⟩ := site.occ
    obtain ⟨good,frame⟩ := sel.force_frame hS hT
    have fit (mode : Bool) (E : Room.Env) (tab : MemberTables c.prog A L.rows E) :=
      frame.project_values hS hT good occ typed (tab.atRank ab.rank) mode
        (cntOK_apply (famW_accepting hS).hyp ((famW_accepting hS).ranked.project good).1).v
    constructor
    · exact nd_of_operand rfl ((fit true _ ct).mono cover ((Nat.le_add_left _ 1).trans cc))
    · exact nd_of_operand rfl ((fit false _ wt).mono cover ((Nat.le_add_left _ 1).trans wc))

end Lemma.Link.RoomCount.MustSplit
