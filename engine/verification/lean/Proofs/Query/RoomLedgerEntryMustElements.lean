module
public import Proofs.Query.RoomLedgerEntryPairOutputs

/-! Trace captured and selected elements back to the original operand and marked producer. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir.OutcomeChain Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.FrameHold
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
  Lemma.Ir.BoundProof Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS Lemma.Link.RoomCount.MustSplit
  Lemma.Link.QueryWorld

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
  {ch : Key → Key} {rec : Place → ARec → Prop}

open Lemma.Link.RoomCount.ThunkProv

/-- At a noncanonical element, the accepting binder provenance and the original
positional pins hold throughout its captured frame. -/
theorem entry_element_lp {w u : World} {Φ : Frame} (hm : HoldF (CWM w u A) Φ)
    (hl : HoldF (LegitA w A) Φ) : HoldF (LP w A) Φ := by
  induction hm using HoldF.rec
    (motive_1 := fun v _ => HoldV (LegitA w A) v → HoldV (LP w A) v)
    (motive_2 := fun t _ => HoldT (LegitA w A) t → HoldT (LP w A) t)
    (motive_3 := fun i _ => HoldI (LegitA w A) i → HoldI (LP w A) i) with
  | bool | num | amt | radical | text => constructor
  | range _ _ ih₁ ih₂ => rename_i h; cases h with | range a b => exact .range (ih₁ a) (ih₂ b)
  | list _ ih => rename_i h; cases h with | list ht => exact .list (fun t h => ih t h (ht t h))
  | inst _ ih => rename_i h; cases h with | inst hi => exact .inst (ih hi)
  | keyed _ _ ihr ihv =>
    rename_i h
    cases h with
    | keyed hr hv =>
      exact .keyed (fun r h => ihr r h (hr r h)) (fun r h v hv' => ihv r h v hv' (hv r h v hv'))
  | ready _ ih => rename_i h; cases h with | ready hv => exact .ready (ih hv)
  | pending _ ih => rename_i h; cases h with | pending hf => exact .pending (ih hf)
  | mk hi _ ih =>
    rename_i h
    cases h with
    | mk _ ht => exact .mk hi.2 (fun a h => ih a h (ht a h))
  | _ =>
    rename_i checks ihi iht
    intro hl
    cases hl with
    | mk hi ht hb =>
      exact .mk (ihi hi) (fun b h => iht b h (ht b h)) (fun k b h => ⟨(checks k b h).1,hb k b h,(checks k b h).2.2.1⟩)


theorem must_marked_outputs [policy : ReadPolicy c.prog] [ReadCoverage (c.accepting A L) policy]
    {τ : Place} (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (choice : ClassChoice (c.accepting A L) ch)
    (rep : ∀ τ a, rec τ a → ARec.Rep (c.accepting A L) τ a)
    (id : Ids .must (c.accepting A L) ch e.place rec τ) (nc : ¬ Canon (c.accepting A L) ch 0 τ τ)
    (elem : ElemSite (c.accepting A L) A τ.expr τ.frame) :
    FinLe (sourceOutputs (c.accepting A L) τ) (1 + rrfaE c.prog A L.rows) := by
  obtain ⟨good,made⟩ := ids_cwm_accepting hS hT he choice rep id
  have legit := noncanonical_must_site made nc
  have zero := SrcM.zeroCh hS ⟨lpm_of_cwm made,good.inv.2⟩
  have E := env_accepting hS
  have F := famW_accepting hS
  have req := accepting_request_rows c A L
  obtain ⟨p,hp,mark,same,os,site,env⟩ := marked_element_site E (chWorld_accepting hS) F le_rfl req
    good (entry_element_lp made legit) zero legit elem
  cases τ with | mk Φ x =>
    change p.e = x at same
    subst x
    exact sourceOutputs_marked (w := c.accepting A L) (policy := policy) F E rfl req hp mark site env

/-- If a positive slot is foreign, its actual indexed pending thunk has an entry
of total. Its path contains no zero, so it needs no noncanonical source slot. -/
theorem foreign_pending_canonical {Φ : Frame} {op : Expr} {τ : Place} {j : Nat}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (sel : SelectedEntry es Φ op (.pending τ.expr τ.frame) j) :
    Canon (c.accepting A L) ch 0 τ τ := by
  obtain ⟨a,ha,eq⟩ := sel.pending_entry hT
  have path := entry_path hS hT.1 hT.placedIn ha
  rw [eq] at path
  exact canon_of_noZero path

/-- Both kinds of binder on a noncanonical thunk select an accepting element
from their original outside operand. A zero slot cannot be selected by total. -/
theorem must_binder_operand {Φ : Frame} {k : Nat} {τ : Place} {o : Occ} {S : Finset Frame}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (pos : ReceiverSite c A L es false S o) (frame : liftFM (c.accepting A L) Φ ∈ S)
    (good : GoodF (c.accepting A L) A Φ) (held : ForceFrame c A L es Φ)
    (form : o.e = .binder k) (nc : ¬ Canon (c.accepting A L) ch 0 τ τ)
    {t j op} (slot : Φ.bound[k]? = some ((t,j),op))
    (selected : (j ≠ 0 ∧ t = .pending τ.expr τ.frame) ∨ ∃ l Ψ, j = 0 ∧ t = .pending l Ψ ∧
      ElemFrom (c.accepting A L) ⟨Ψ,l⟩ (.pending τ.expr τ.frame)) :
    ∃ l b, op.bodyOp? = some (l,b) ∧ τ ∈ ElemPl (c.accepting A L) ⟨outF Φ k,l⟩ ∧
      AtMost (ElemPl (c.accepting A L) ⟨outF Φ k,l⟩) (o.W.ops.getD k Cnt.zero).el ∧
      ElemSite (c.accepting A L) A τ.expr τ.frame := by
  let w := c.accepting A L
  obtain ⟨Γ,ns,os,site,occ,ty,env,-⟩ := entry_mixed_kids hS hT pos frame good held (fun h => by cases h)
  have leg : LegitBind w (outF Φ k) op t j := by
    rcases held.selected.binds k _ slot with own | foreign
    · exact own
    · rcases selected with ⟨-,rfl⟩ | ⟨l,Ψ,rfl,-⟩
      · exact (nc (foreign_pending_canonical hS hT foreign)).elim
      · obtain ⟨l,b,-,a,-,-,v,ts,n,-,-,-,bad⟩ := foreign
        cases bad
  obtain ⟨l,b,body,choice⟩ := leg
  have rank := occ.ranked hS.planned.haccepted.hranked
  rw [form] at rank
  have budget := (env o.a).ops k t j op l b slot body (fun r hr => by
    have := Ranked.binder_inv rank hr
    unfold NotAboveP
    omega)
  have item : ElemFrom w ⟨outF Φ k,l⟩ (.pending τ.expr τ.frame) := by
    rcases choice with ⟨rfl,rfl,-⟩ | ⟨n,rfl,-,v,ts,value,list,index⟩
    · obtain ⟨bad,-⟩ | ⟨a,Ψ,-,eq,item⟩ := selected
      · exact (bad rfl).elim
      · cases eq
        exact item
    · obtain ⟨-,eq⟩ | ⟨a,Ψ,bad,-⟩ := selected
      · rw [← eq]; exact .list value list (List.mem_of_getElem? index)
      · cases bad
  have parentGood : GoodP w A ⟨outF Φ k,l⟩ := by
    rcases (held.made.binds k _ slot).2.2.1 with zero | ⟨l',b',hb,g⟩
    · change j = 0 at zero
      subst j
      obtain ⟨-,eq,_⟩ | ⟨n,bad,-⟩ := choice
      · cases eq; exact ((env_accepting hS).ranked.element (form ▸ site.good (by simp [form,Expr.IsSizeOf])) slot).1
      · omega
    · cases body.symm.trans hb
      exact g
  exact ⟨l,b,body,item,budget.accepting.el,elem_site (env_accepting hS).ranked parentGood item⟩

end Lemma.Link.QueryTop
