module
public import Proofs.Steps.Replay
public import Proofs.Reasons.RankingKidInv
public import Proofs.Reasons.RankingLeast
public import Proofs.CommonRust
public import Proofs.Reasons.TypingEnqueue
public import Proofs.Reasons.TypingDecisions

/-! `children` of `engine/src/core/plan/ranking_reasons.rs`: the nodes of the walk below a node are the
children of its position (`rkKids`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Ir.Typing Lemma.Proofs

/-- The facts of a node of the walk that stands for a position. -/
theorem WRep.fits {P rp ra w p} (hw : WRep P rp ra w p) : Ann.Fits p.t p.e := hw.1.2.2.2.2.2.1

theorem WRep.scopeWF {P rp ra w p} (hw : WRep P rp ra w p) : Scope.WF P p.Γ := hw.1.2.2.2.2.1

/-- A node of the walk for a child of the position, from the pieces that `children` makes. -/
theorem rr_kid_rep {P : Program} {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {w : plan.ranking_reasons.Walked} {p q : RPos} {i : Nat} (hw : WRep P rp ra w p)
    (hk : rkKid P p i = some q) (S : Nat) (hS : p.Within S) (hSN : S < nodeLimit)
    (x : Usize) (ann : plan.AnnRef) (s' : plan.typing.Scope) (v5 : alloc.vec.Vec (Usize × Usize))
    (path1 : alloc.vec.Vec Usize) (b : Bool) (hE : ExprRep rp.exprs.nodes.val x.val q.e)
    (hA : AnnRefRep ra ann q.a) (hs' : ScopeRep s' q.Γ)
    (hv5 : v5.val.map (fun r => (r.1.val, r.2.val)) = q.ops)
    (hp : path1.val.map (·.val) = q.path) (hb : b = q.named) :
    WRep P rp ra (plan.ranking_reasons.Walked.mk (plan.ranking.Item.mk x ann s' v5) path1 b) q := by
  obtain ⟨hpath, hfit, hwf, hsz, hwithin⟩ := rkKid_inv hw.scopeWF hw.fits hk
  have hpS := hS.2.2
  have hps : p.t.size ≤ S := by have := hS.1; omega
  refine ⟨⟨hE, hs', hv5, hA, hwf, hfit, (show q.t.size < nodeLimit by omega)⟩, hp, hb⟩


theorem rkKids_succ (P : Program) (p : RPos) (i : Nat) :
    rkKids P p (i + 1) = rkKids P p i ++ ((rkKid P p i).map (i, ·)).toList := by
  unfold rkKids
  rw [List.range_succ, List.filterMap_append]
  cases h : (rkKid P p i).map (i, ·) <;> simp [h]


theorem rkKids_stop {P : Program} {p : RPos} {m n : Nat} (h : ∀ j, m ≤ j → rkKid P p j = none)
    (hmn : m ≤ n) : rkKids P p n = rkKids P p m := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [rkKids_succ, ih, h n hn]; simp

def ChildRep (P : Program) (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (w : plan.ranking_reasons.Walked) (i : Usize) :
    Option plan.ranking_reasons.Child → Option RPos → Prop
  | none, none => True
  | some kid, some q => ∃ sc : plan.typing.Scope, ∃ ops,
      sc.definition = w.item.scope.definition ∧
      sc.binders.val = kid.binder.toList ++ w.item.scope.binders.val ∧
      sc.binders.val.length = q.Γ.binders.length ∧
      plan.ranking.copy_ops (alloc.vec.Vec.new _) w.item.ops.deref kid.operand = ok ops ∧
      ops.val.length = q.ops.length ∧
      ops.val = kid.operand.toList ++ w.item.ops.val ∧
      ∀ path, w.path.push i = ok path →
        WRep P rp ra ⟨⟨kid.expr,kid.ann,sc,ops⟩,path,w.named⟩ q
  | _, _ => False

namespace SC.DiscoveryWriter

open Lemma.Ir.Execution DiscoveryWrite plan.ranking_reasons plan.reports

variable {M α : Type} {w : DiscoveryWriter M}

/-- Inference may precede a queue operation even when no child is produced. -/
def Selects (w : DiscoveryWriter M) (value : α)
    (action : M → Result (core.result.Result α eval.storage.Stop × M)) : Prop :=
  ∃ trace, Interleaves trace [] ∧
  ∀ xs, w.ObservedFor Walked plan.ranking_reasons.Found (xs ++ trace) →
    ∀ state, w.live state (w.history xs) → Passed w.machine (w.history xs) →
      let seen := w.history (xs ++ trace)
      ∃ next, (action state = ok (.Ok value,next) ∧ w.live next seen ∧ Passed w.machine seen) ∨
        ∃ reason, action state = ok (.Err reason,next) ∧ WriteStop w.machine seen reason

theorem Selects.pure (w : DiscoveryWriter M) (value : α) :
    w.Selects value (fun s => ok (.Ok value,s)) := by
  refine ⟨[],Interleaves.empty,?_⟩
  intro xs obs state here passed
  simp only [List.append_nil]
  exact ⟨state,.inl ⟨rfl,here,passed⟩⟩

theorem Selects.inference {rp : ir.program.Program} {members : eval.table.KeyTable}
    {env : plan.typing.Scope} {expr : Usize} {head : Option ir.syntax.Ty} {o : Option ir.syntax.Ty} {value : α}
    {action : M → Result (core.result.Result α eval.storage.Stop × M)}
    (walk : PlanRoom.InputWrites (some members) rp env head expr o)
    (success : ∀ s next, ReportBuffer.Blanket.infer w.host s members rp env head expr = ok (.Ok o,next) →
      action s = ok (.Ok value,next))
    (stop : ∀ s reason next, ReportBuffer.Blanket.infer w.host s members rp env head expr = ok (.Err reason,next) →
      action s = ok (.Err reason,next)) :
    w.Selects value action := by
  obtain ⟨req,room,run⟩ := ScheduledRead.requests
    (run := fun inst s => inst.infer s members rp env head expr) (x := o)
    walk.scheduled (fun p => fun h okStart => walk.observed p h okStart) w.host w.machine w.live
  refine ⟨[.infer req],⟨rfl,?_⟩,?_⟩
  · intro f h
    obtain rfl : f = req := by simpa using h
    exact room
  intro xs obs state here passed
  have physical : ReadStorage w.host w.machine w.live w.inference.val :=
    obs xs (.infer req) ⟨[],by simp⟩
  rw [show w.history (xs ++ [.infer req]) = w.history xs ++ req w.inference.val (w.history xs) by
    simp [history,events_append,events,DiscoveryStorage.after,storage]]
  obtain ⟨next,⟨call,alive,pass⟩ | ⟨reason,call,failed⟩⟩ := run _ _ physical state here passed
  · exact ⟨next,.inl ⟨success _ _ call,alive,pass⟩⟩
  · exact ⟨next,.inr ⟨reason,stop _ _ _ call,failed⟩⟩


end SC.DiscoveryWriter

theorem rr_child_item {rp : ir.program.Program}
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) {w : plan.ranking_reasons.Walked} {p : RPos}
    (hw : WRep P rp ra w p) (S : Nat) (hS : p.Within S) (hSN : S < nodeLimit)
    (node : ir.program.Node) (parts : alloc.vec.Vec Usize)
    (view : ids parts = nodeParts node) (body : Option (Usize × Usize))
    (hparts : List.Forall₂ (fun (u : Usize) (e : Expr) => ExprRep rp.exprs.nodes.val u.val e)
      parts.val p.e.parts)
    (hbody : match body, p.e.bodyOp? with
      | none, none => True
      | some (x, y), some (l, b) => parts.val = [x, y] ∧ ExprRep rp.exprs.nodes.val x.val l ∧
          ExprRep rp.exprs.nodes.val y.val b
      | _, _ => False)
    (i2 : Usize) (hlt : i2.val < p.e.parts.length) (hlta : i2.val < p.a.parts.length) :
    plan.ranking_reasons.child_item SC.directReports () members rp ra w.item (node,body) i2 ⦃ r =>
      ∃ child, r = (.Ok child,()) ∧
        (∀ {M : Type} (writer : SC.DiscoveryWriter M), writer.Selects child (fun s =>
          plan.ranking_reasons.child_item (plan.reports.ReportBuffer.Blanket writer.host)
            s members rp ra w.item (node,body) i2)) ∧
        ChildRep P rp ra w i2 child (rkKid P p i2.val) ⦄ := by
  have hbig := nodeLimit_room.1
  have hps : p.t.size ≤ S := by have := hS.1; omega
  have opLength : w.item.ops.val.length = p.ops.length := by
    simpa using congrArg List.length hw.1.2.2.1
  unfold plan.ranking_reasons.child_item
  obtain ⟨e', hpe⟩ : ∃ e', p.e.parts[i2.val]? = some e' := ⟨_, List.getElem?_eq_getElem hlt⟩
  obtain ⟨a', hpa⟩ : ∃ a', p.a.parts[i2.val]? = some a' := ⟨_, List.getElem?_eq_getElem hlta⟩
  obtain ⟨ann, hann, hannrep⟩ := AnnRefRep.part hin.2.2.2.1 hw.1.2.2.2.1 i2 hlta
  have hga : p.a.parts[i2.val] = a' := by
    have := List.getElem?_eq_getElem hlta
    rw [hpa] at this
    exact (Option.some.inj this).symm
  rw [hga] at hannrep
  simp only [uncurry_apply_pair,hann,bind_ok]
  cases hbo : body with
  | none =>
    rw [hbo] at hbody
    have hbe : p.e.bodyOp? = none := by
      cases h : p.e.bodyOp? with
      | none => rfl
      | some q => rw [h] at hbody; exact hbody.elim
    obtain ⟨xi, hxi, hExi⟩ := forall₂_getElem?' hparts hpe
    simp only [operand_read view i2 hxi,bind_ok]
    have hc := rk_copy_ops (alloc.vec.Vec.deref w.item.ops)
    obtain ⟨v5, copy, hv5⟩ := spec_imp_exists hc
    have hv5' : v5 = w.item.ops := alloc.vec.Vec.ext _ _ (by simpa [Lemma.Proofs.deref_val] using hv5)
    subst hv5'
    have hkid : rkKid P p i2.val = some ⟨p.Γ, p.ops, e', a', p.t.parts.getD i2.val default, p.path ++ [i2.val], p.named⟩ := by
      simp [rkKid, hpe, hpa, hbe]
    simp only [spec_ok]
    refine ⟨_,rfl,fun writer => SC.DiscoveryWriter.Selects.pure writer _,?_⟩
    simp only [hkid,ChildRep]
    refine ⟨w.item.scope,_,rfl,rfl,hw.1.2.1.2.length_eq,copy,opLength,rfl,?_⟩
    intro path1 extended
    have hpath1 := Replay.vec_push_ok_val extended
    exact rr_kid_rep hw hkid S hS hSN xi ann w.item.scope w.item.ops
      path1 w.named hExi hannrep hw.1.2.1 hw.1.2.2.1
      (by rw [hpath1, List.map_append, hw.2.1]; simp) hw.2.2
  | some pair =>
    obtain ⟨x,y⟩ := pair
    rw [hbo] at hbody
    obtain ⟨l, bb, hbe, hxy, hxl, hyb⟩ : ∃ l bb, p.e.bodyOp? = some (l, bb) ∧
        parts.val = [x, y] ∧ ExprRep rp.exprs.nodes.val x.val l ∧
        ExprRep rp.exprs.nodes.val y.val bb := by
      cases h : p.e.bodyOp? with
      | none => rw [h] at hbody; exact hbody.elim
      | some q =>
        obtain ⟨l, bb⟩ := q
        rw [h] at hbody
        exact ⟨l, bb, rfl, hbody⟩
    by_cases hi : i2 = 1#usize
    · subst hi
      simp only [uncurry_apply_pair, eq_self, ↓reduceIte]
      have hel : p.e.parts = [l, bb] := Lemma.Ir.Expr.parts_of_bodyOp hbe
      have hlen0 : (0#usize).val < p.a.parts.length := by simp at hlta ⊢; omega
      obtain ⟨a0, hpa0⟩ : ∃ a0, p.a.parts[0]? = some a0 :=
        ⟨_, List.getElem?_eq_getElem hlen0⟩
      have hpe0 : p.e.parts[0]? = some l := by rw [hel]; rfl
      obtain ⟨al, hal, halrep⟩ := AnnRefRep.part hin.2.2.2.1 hw.1.2.2.2.1 0#usize hlen0
      have hga0 : p.a.parts[(0#usize).val] = a0 := by
        have h0 : (0#usize).val = 0 := rfl
        simp only [h0] at hlen0 ⊢
        have := List.getElem?_eq_getElem hlen0
        rw [hpa0] at this
        exact (Option.some.inj this).symm
      rw [hga0] at halrep
      obtain ⟨t0, hpt0, hft0⟩ := fits_idx hw.fits hpe0
      rw [hal]
      simp only [bind_ok]
      have hfl : ∃ t : Ann, Ann.Fits t l ∧ t.size < nodeLimit :=
        ⟨t0, hft0, by
          have := rk_child_size_le (List.mem_of_getElem? hpt0)
          omega⟩
      have hbl : p.Γ.binders.length < nodeLimit := by
        have := hS.1
        have := Lemma.Ir.Typing.Ann.size_pos p.t
        omega
      obtain ⟨o, ho, writes, hmatch⟩ := tm_least_type_checked tyDec_tmNeeds hin
        (index := some members) (by intro t ht; cases ht; exact hMembers)
        w.item.scope x hw.scopeWF hw.1.2.1 hxl hfl hbl
      change plan.typing.least_in (some members) rp w.item.scope none x = ok o at ho
      simp only [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.infer,
        ho,bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch]
      have hpe1 : p.e.parts[1]? = some e' := by simpa using hpe
      have hpa1 : p.a.parts[1]? = some a' := by simpa using hpa
      have hle := rk_list_element_least hw.scopeWF o hmatch
      obtain ⟨o1,read,ho1⟩ := spec_imp_exists hle
      rw [read]
      simp only [bind_ok]
      cases o1 with
      | none =>
        have hke : leastElemOf P p.Γ l = none := leastElemOf_none fun ⟨E, hE⟩ => ho1 E hE
        have hkid : rkKid P p 1 = none := by simp [rkKid, hpe1, hpa1, hbe, hke]
        simp only [spec_ok]
        refine ⟨_,rfl,?_,?_⟩
        · intro M writer
          apply SC.DiscoveryWriter.Selects.inference writes
          · intro s next okCall
            simp [okCall,uncurry,read]
          · intro s reason next refused
            simp [refused,uncurry,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
        simp [hkid,ChildRep]
      | some e1 =>
            obtain ⟨E0, hEe, hLE⟩ := ho1
            have hke : leastElemOf P p.Γ l = some E0 := leastElemOf_some hLE
            have hyid : parts.val[(1#usize).val]? = some y := by rw [hxy]; rfl
            rw [operand_read view 1#usize hyid]
            simp only [bind_ok]
            have hbl' : w.item.scope.binders.val.length + 1 ≤ Usize.max := by
              have h1 : w.item.scope.binders.val.length = p.Γ.binders.length :=
                hw.1.2.1.2.length_eq
              omega
            obtain ⟨s1, -, hs1d, hs1b⟩ := rkB_push_scope w.item.scope
              (ir.syntax.Ty.Elem e1) hbl'
            have hcapO : (alloc.vec.Vec.deref w.item.ops).val.length + 1 ≤ Usize.max := by
              rw [Lemma.Proofs.deref_val, opLength]
              have := hS.2.1
              omega
            obtain ⟨rank, hr, hrank⟩ := halrep.rank
            obtain ⟨layer, hl, hlayer⟩ := halrep.layer
            rw [hr,hl]
            obtain ⟨v, copy, hv⟩ := spec_imp_exists
              (rk_cons_op (rank,layer) (alloc.vec.Vec.deref w.item.ops) hcapO)
            have hkid : rkKid P p 1 = some ⟨p.Γ.push (.elem E0), (a0.rank, a0.layer) :: p.ops,
                e', a', p.t.parts.getD 1 default, p.path ++ [1], p.named⟩ := by
              simp [rkKid, hpe1, hpa1, hbe, hke, hpa0]
            have hs1 : ScopeRep s1 (p.Γ.push (.elem E0)) :=
              ⟨by rw [hs1d]; exact hw.1.2.1.1, by rw [hs1b]; exact .cons hEe hw.1.2.1.2⟩
            simp only [bind_ok,spec_ok]
            refine ⟨_,rfl,?_,?_⟩
            · intro M writer
              apply SC.DiscoveryWriter.Selects.inference writes
              · intro s next okCall
                simp [okCall,uncurry,read]
              · intro s reason next refused
                simp [refused,uncurry,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from]
            simp only [show (1#usize).val = 1 by rfl,hkid,ChildRep]
            refine ⟨s1,_,hs1d,hs1b,hs1.2.length_eq,copy,by simp [hv, Lemma.Proofs.deref_val, opLength],
              by simp [hv,Lemma.Proofs.deref_val],?_⟩
            intro path1 extended
            have hpath1 := Replay.vec_push_ok_val extended
            exact rr_kid_rep hw hkid S hS hSN y ann s1 v path1 _ (by
                have h : bb = e' := by
                  have h0 := hpe1
                  rw [hel] at h0
                  simpa using h0
                rw [← h]; exact hyb)
              hannrep hs1 (by simp [hv, Lemma.Proofs.deref_val, hw.1.2.2.1, hrank, hlayer])
              (by simp [hpath1, hw.2.1]) (by simp [← hw.2.2])
    · simp only [hi, uncurry_apply_pair, ↓reduceIte]
      have hi' : i2.val ≠ 1 := fun h => hi (UScalar.eq_of_val_eq (by simpa using h))
      obtain ⟨xi, hxi, hExi⟩ := forall₂_getElem?' hparts hpe
      simp only [operand_read view i2 hxi,bind_ok]
      have hc := rk_copy_ops (alloc.vec.Vec.deref w.item.ops)
      obtain ⟨v5, copy, hv5⟩ := spec_imp_exists hc
      have hv5' : v5 = w.item.ops := alloc.vec.Vec.ext _ _ (by simpa [Lemma.Proofs.deref_val] using hv5)
      subst hv5'
      have hkid : rkKid P p i2.val = some ⟨p.Γ, p.ops, e', a', p.t.parts.getD i2.val default, p.path ++ [i2.val], p.named⟩ := by
        simp [rkKid, hpe, hpa, hbe, hi']
      simp only [spec_ok]
      refine ⟨_,rfl,fun writer => SC.DiscoveryWriter.Selects.pure writer _,?_⟩
      simp only [hkid,ChildRep]
      refine ⟨w.item.scope,_,rfl,rfl,hw.1.2.1.2.length_eq,copy,opLength,rfl,?_⟩
      intro path1 extended
      have hpath1 := Replay.vec_push_ok_val extended
      exact rr_kid_rep hw hkid S hS hSN xi ann w.item.scope w.item.ops
        path1 w.named hExi hannrep hw.1.2.1 hw.1.2.2.1
        (by rw [hpath1, List.map_append, hw.2.1]; simp) hw.2.2

end Lemma.Link
