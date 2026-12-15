module
public import Proofs.Query.RoomCountCntElem
public import Proofs.Query.RoomCountInst
public import Proofs.QueryElemReads
public import Proofs.QueryRecordElems

/-! A ready element below a zero row can only be an instance. A supplied
scalar would need a request whose path contains that same zero row. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.OutcomeChain
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS

variable {w : World} {A : Annotations} {L : Limits} {B : Key} {dd : Nat}

theorem regional_ready (E : Demand.Env w A L) (F : FamWorld w A L)
    (hz : ∀ k, w.ctx.req k ≠ none → Segment.position 0 ∉ k) (root : IsRoot w B dd)
    {π : Place} (good : GoodP w A π) (own : oP (Below B B) π)
    {x : Value} (h : ElemFrom w π (.ready x)) : ∃ i, x = .inst i ∧ GoodI w A i := by
  have law := E.wlaws (show OneClass w B B dd from ⟨root,root,rfl,Iff.rfl⟩)
  induction π using (InvImage.wf (μ w A) wellFounded_lt).induction with
  | h π ih =>
    rcases elem_origins F good h with step | ⟨v,ts,out,rows,hv,ht⟩ | keyed |
      ⟨_,l,v,supply⟩ | lm | ⟨_,_,_,_,_,_,_,eq⟩
    · have descend {ρ : Place} (hr : MayRead' w π ρ) (o : oP (Below B B) ρ)
          (t : ElemFrom w ρ (.ready x)) : ∃ i, x = .inst i ∧ GoodI w A i :=
        ih ρ (E.ranked.read good hr).2 (E.ranked.read good hr).1 o t
      cases step with
      | pass hr flow t =>
        rcases mayRead_ren law hr own with ⟨o,_⟩ | ⟨op,_⟩
        · exact descend hr o t
        · exact (Record.openGiven_noFlow (Record.openRead_openGiven op) flow).elim
      | member hj hd hm hr t =>
        rcases mayRead_ren law hr own with ⟨o,_⟩ | ⟨⟨_,_,_,_,_,_,_,_,eq,_⟩,_⟩
        · exact descend hr o t
        · cases eq
      | fallback hb nr out t => exact descend (ElemReads.fallback_read hb nr out) own t
    · have ready := Rank.RKR.goodT_asList (E.ranked.out good out _ rfl) hv ht
      have inst : ∃ i, x = .inst i := by
        cases rows with
        | supplied =>
          simp only [Value.asList?,Option.some.injEq] at hv
          subst ts
          exact ⟨_,Thunk.ready.inj (List.mem_singleton.mp ht)⟩
        | rowsInst =>
          simp only [Value.asList?,Option.some.injEq] at hv
          subst ts
          obtain ⟨k,_,eq⟩ := List.mem_map.mp ht
          exact ⟨_,(Thunk.ready.inj eq).symm⟩
      obtain ⟨i,rfl⟩ := inst
      cases ready with | ready g => exact ⟨i,rfl,Rank.RKR.goodI_of g⟩
    · obtain ⟨Φ,l,t,i,rfl,eq,read,elem,force⟩ := keyed
      obtain rfl := Thunk.ready.inj eq
      obtain ⟨gl,lt⟩ := E.ranked.read good read
      cases force with
      | ready => exact ih _ lt gl own elem
      | pending out =>
        exact ⟨i,rfl,Rank.RKR.goodI_of (E.ranked.out (E.ranked.elem gl elem).1 out _ rfl)⟩
    · have pre : B <+: Place.path π := (oI_path _ (oF_instance _ own)).elim id id
      obtain ⟨q,a,eq⟩ := root.shape
      have zero := pre.subset (a := Segment.position 0) (by rw [eq]; simp)
      exact (hz (π.frame.keyOf l) (by rw [supply]; simp) (List.mem_append_left _ zero)).elim
    · cases lm
    · cases eq

end Lemma.Link.QueryTop
