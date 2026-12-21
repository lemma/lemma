module
public import Proofs.Reasons.RankingTransfer
public import Proofs.Reasons.ScopeAdd
public import Proofs.Reasons.TypingSizeBools

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.DiscoveryWriter

open DiscoveryWrite plan.ranking_reasons plan.reports Lemma.Proofs

def released (w : Walked) : Walked :=
  { w with item := { w.item with scope := { w.item.scope with binders := alloc.vec.Vec.new _ },
                                    ops := alloc.vec.Vec.new _ }, path := alloc.vec.Vec.new _ }

open Lemma.Ir.Typing

variable {P : Program} {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {p : RPos} {node : ir.program.Node} {parts : alloc.vec.Vec Usize}
    {source : Walked} {A : Annotations} {S : Nat}

/-- The current slot in the child scan need not be the current slot in
the queue. A list body with no least element type consumes no queue slot. -/
noncomputable def prefixKids (P : Program) (p : RPos) (i : Nat) :=
  (rkKids P p i).map Prod.snd

theorem prefix_succ (P : Program) (p : RPos) (i : Nat) :
    prefixKids P p (i + 1) = prefixKids P p i ++ (rkKid P p i).toList := by
  unfold prefixKids
  rw [rkKids_succ,List.map_append]
  cases rkKid P p i <;> rfl

theorem suffix_empty {i : Nat} {rest : List RPos} (hi : i ≤ p.e.parts.length)
    (tail : prefixKids P p i ++ rest = rkKidList P p)
    (last : ¬ (i < p.e.parts.length ∧ i < p.a.parts.length)) :
    rest = [] := by
  have none : ∀ j, i ≤ j → rkKid P p j = none := by
    intro j hj
    unfold rkKid
    by_cases inside : j < p.e.parts.length
    · rw [List.getElem?_eq_none (by omega : p.a.parts.length ≤ j)]
      cases p.e.parts[j]? <;> rfl
    · rw [List.getElem?_eq_none (by omega : p.e.parts.length ≤ j)]
  unfold prefixKids rkKidList at tail
  rw [rkKids_stop none hi] at tail
  exact List.append_cancel_left (tail.trans (List.append_nil _).symm)

theorem prefix_extends (P : Program) (p : RPos) {i j : Nat} (h : i ≤ j) :
    (prefixKids P p i).IsPrefix (prefixKids P p j) := by
  induction j,h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n le ih =>
    rw [prefix_succ]
    exact ih.trans ⟨_,rfl⟩

variable {M : Type} {q : RankQueue} {length count i j : Usize} {body : Option (Usize × Usize)}

abbrev scan (members : eval.table.KeyTable) (inst : ReportBuffer M) (state : M) (queue : RankQueue)
    (rp : ir.program.Program) (ra : ir.annotations.Annotations) (w : Walked) :=
  children_loop inst state members queue rp.exprs.nodes rp.exprs.slots rp.definitions rp.measures
    rp.root ra w.item.expr w.item.ann w.item.scope w.item.ops w.path w.named

variable {members : eval.table.KeyTable}

private theorem before_child {writer : DiscoveryWriter M} {result : RankQueue}
    {depth : Nat} {n : List (Nat × BinderRequest)} {child : Option Child}
    {action : M → Result (core.result.Result (Option Child) eval.storage.Stop × M)}
    {run later : M → Result (core.result.Result Unit eval.storage.Stop × M × RankQueue)}
    (selected : writer.Selects child action)
    (success : ∀ s next, action s = ok (.Ok child,next) → run s = later next)
    (stop : ∀ s reason next, action s = ok (.Err reason,next) → run s = ok (.Err reason,next,q))
    (tail : writer.Moves q result depth n later) :
    writer.Moves q result depth n run := by
  obtain ⟨requests,checked,select⟩ := selected
  obtain ⟨trace,related,go⟩ := tail
  refine ⟨requests ++ trace,checked.append related,?_⟩
  intro xs count obs state here passed
  rw [← List.append_assoc] at obs ⊢
  obtain ⟨mid,⟨call,live,pass⟩ | ⟨reason,refused,failed⟩⟩ :=
    select xs (obs.prefix ⟨_,rfl⟩) state here passed
  · rw [success _ _ call]
    exact go _ (by rw [pending_append,checked.pending]; exact count) obs mid live pass
  · obtain ⟨suffix,history⟩ := writer.history_prefix (xs := xs ++ requests)
      (ys := (xs ++ requests) ++ trace) ⟨_,rfl⟩
    exact ⟨mid,.inr ⟨reason,q,stop _ _ _ refused,history ▸ failed.append suffix⟩⟩

private theorem skipped (inst : ReportBuffer M) (state : M) (queue : RankQueue)
    (w : Walked) {reason : eval.storage.Stop} {next : M} (lt : i < length) (more : i < count)
    (call : child_item inst state members rp ra w.item (node,body) i = ok (.Err reason,next)) :
    scan members inst state queue rp ra w node length count body i = ok (.Err reason,next,queue) := by
  unfold scan children_loop
  rw [loop.eq_def]
  simp [children_loop.body,lt,more,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

private theorem children_step (inst : ReportBuffer M) (state : M) (queue : RankQueue)
    (w : Walked) {child : Option Child} {mid : M} (lt : i < length) (more : i < count)
    (call : child_item inst state members rp ra w.item (node,body) i = ok (.Ok child,mid)) (inc : i + 1#usize = ok j) :
    scan members inst state queue rp ra w node length count body i = (do
      let (status,next,v) ← enqueue_child inst mid queue w i child
      match status with
      | .Err reason => ok (.Err reason,next,v)
      | .Ok () => scan members inst next v rp ra w node length count body j) := by
  unfold scan children_loop
  rw [loop.eq_def]
  simp only [children_loop.body,lt,more,ite_true,call,bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,Std.bind_assoc]
  apply congrArg (Std.bind _)
  funext x
  rcases x with ⟨r,s,v⟩
  cases r <;> simp [uncurry,inc,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

private theorem children_last (inst : ReportBuffer M) (state : M) (done : ¬ (i < length ∧ i < count)) :
    scan members inst state q rp ra source node length count body i = ok (.Ok (),state,q) := by
  unfold scan children_loop
  rw [loop.eq_def]
  by_cases lt : i < length
  · have h : ¬ i < count := fun p => done ⟨lt,p⟩
    simp [children_loop.body,lt,h]
  · simp [children_loop.body,lt]

private theorem enqueue_direct {path : alloc.vec.Vec Usize} {kid : Child} {ops : RankPairs}
    {sc : plan.typing.Scope} (defn : sc.definition = source.item.scope.definition)
    (binders : sc.binders.val = kid.binder.toList ++ source.item.scope.binders.val)
    (copied : plan.ranking.copy_ops (alloc.vec.Vec.new _) source.item.ops.deref kid.operand = ok ops)
    {mid : RankQueue} (extended : source.path.push i = ok path)
    (push : q.push ⟨⟨kid.expr,kid.ann,sc,ops⟩,path,source.named⟩ = ok mid) :
    enqueue_child directReports () q source i (some kid) = ok (.Ok (),(),mid) := by
  obtain ⟨v,copy,contents⟩ := spec_imp_exists (to_vec_usize_spec source.path.deref)
  have same : v = source.path := by
    apply alloc.vec.Vec.ext
    rw [contents,Lemma.Proofs.deref_val]
  subst v
  have scopeCall := direct_scope_eq source.item.scope kid.binder sc.binders binders
  rw [← defn] at scopeCall
  simp [enqueue_child,scopeCall,plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.child_scope,
    copied,plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.rank_ops,
    plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.child_path,
    plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.rank_position,copy,
    uncurry,extended,push,core.result.Result.Insts.CoreOpsTry.branch]

theorem rr_children_loop {rp : ir.program.Program}
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) {w : plan.ranking_reasons.Walked} {p : RPos}
    (hw : WRep P rp ra w p) (S : Nat) (hS : p.Within S) (hSN : S < nodeLimit)
    (node : ir.program.Node) (parts : alloc.vec.Vec Usize)
    (view : ids parts = nodeParts node) (count : Usize) (body : Option (Usize × Usize))
    (hparts : List.Forall₂ (fun (u : Usize) (e : Expr) => ExprRep rp.exprs.nodes.val u.val e)
      parts.val p.e.parts)
    (hcount : count.val = p.a.parts.length)
    (hbody : match body, p.e.bodyOp? with
      | none, none => True
      | some (x, y), some (l, b) => parts.val = [x, y] ∧ ExprRep rp.exprs.nodes.val x.val l ∧
          ExprRep rp.exprs.nodes.val y.val b
      | _, _ => False)
    (q : RankQueue) (i : Usize) (hi : i.val ≤ p.e.parts.length)
    (rest : List RPos) (tail : prefixKids P p i.val ++ rest = rkKidList P p)
    (room : q.val.length + rest.length < Usize.max) :
    ∃ result kids,
      scan members directReports () q rp ra w node parts.len count body i = ok (.Ok (),(),result) ∧
      result.val = q.val ++ kids ∧ List.Forall₂ (WRep P rp ra) kids rest ∧
      ∀ {M : Type} (writer : DiscoveryWriter M),
        FreshHost Usize writer.host writer.machine writer.live writer.word →
        writer.machine.bits = Usize.numBits →
        writer.Moves q result (w.path.val.length + 1) (rest.map fun child => (child.ops.length, BinderRequest.mk p.Γ.binders child.Γ.binders.length))
          (fun s => scan members (ReportBuffer.Blanket writer.host) s q rp ra w node parts.len count body i) := by
  have bound := parts.property
  have len := hparts.length_eq
  by_cases more : i.val < p.e.parts.length ∧ i.val < p.a.parts.length
  · have lt := (vec_len_lt parts i).mpr (show i.val < parts.val.length by omega)
    have lt' : i < count := by scalar_tac
    obtain ⟨j,inc,jval⟩ := usize_succ i parts.val.length (by omega) bound
    obtain ⟨_,call,child,rfl,selected,rep⟩ := spec_imp_exists (rr_child_item hMembers hin hw S hS hSN node parts view body
      hparts hbody i more.1 more.2)
    cases kid : rkKid P p i.val with
    | none =>
      rw [kid] at rep
      cases child with
      | some item => exact False.elim rep
      | none =>
        have same : prefixKids P p j.val = prefixKids P p i.val := by
          simp [jval,prefix_succ,kid]
        obtain ⟨result,kids,run,eq,valid,safe⟩ := rr_children_loop hMembers hin hw S hS hSN node parts view
          count body hparts hcount hbody q j (by omega) rest (by rwa [same]) room
        refine ⟨result,kids,?_,eq,valid,?_⟩
        · rw [children_step _ _ _ w lt lt' call inc]
          simpa [enqueue_child,uncurry] using run
        intro M writer physical width
        refine before_child (selected writer) ?_ ?_ (safe writer physical width)
        · intro state next read
          rw [children_step _ _ _ w lt lt' read inc]
          simp [enqueue_child,uncurry]
        · exact fun _ _ _ refused => skipped _ _ _ w lt lt' refused
    | some x =>
      rw [kid] at rep
      cases child with
      | none => exact False.elim rep
      | some item =>
        obtain ⟨others,after⟩ := prefix_extends P p (show j.val ≤ p.e.parts.length by omega)
        have eq : rest = x :: others := by
          suffices h : prefixKids P p i.val ++ rest = prefixKids P p i.val ++ x :: others from List.append_cancel_left h
          change prefixKids P p j.val ++ others = rkKidList P p at after
          rw [tail,← after,jval,prefix_succ,kid]
          simp
        subst rest
        obtain ⟨sc,ops,defn,binders,binderLength,copied,opLength,contentsOps,rep⟩ := rep
        let childItem : plan.ranking.Item := ⟨item.expr,item.ann,sc,ops⟩
        have short : w.path.val.length < Usize.max := by
          have size := hS.2.2
          have lenPath := congrArg List.length hw.2.1
          simp only [List.length_map] at lenPath
          have := nodeLimit_room.1
          omega
        obtain ⟨path,extended,contents⟩ := spec_imp_exists (alloc.vec.Vec.push_spec w.path i short)
        obtain ⟨mid,push,queued⟩ := spec_imp_exists
          (alloc.vec.Vec.push_spec q ⟨childItem,path,w.named⟩ (by omega))
        obtain ⟨result,kids,run,eq,valid,safe⟩ := rr_children_loop hMembers hin hw S hS hSN node parts view
          count body hparts hcount hbody mid j (by omega) others after
          (by rw [queued,List.length_append,List.length_singleton]; simp only [List.length_cons] at room; omega)
        refine ⟨result,⟨childItem,path,w.named⟩ :: kids,?_,by rw [eq,queued,List.append_assoc]; rfl,
          .cons (rep path extended) valid,?_⟩
        · rw [children_step _ _ _ w lt lt' call inc]
          rw [enqueue_direct (kid := item) defn binders copied extended push]
          simpa [uncurry] using run
        intro M writer physical width
        have next := Moves.cons (kid := item) (later := fun s stack =>
          scan members (ReportBuffer.Blanket writer.host) s stack rp ra w node parts.len count body j)
          physical width hw.1.2.1.2 defn binders copied contentsOps extended push (safe writer physical width)
        rw [opLength,binderLength] at next
        refine before_child (selected writer) ?_ ?_ next
        · exact fun _ _ read => children_step _ _ _ w lt lt' read inc
        · exact fun _ _ _ refused => skipped _ _ _ w lt lt' refused
  · have last := suffix_empty hi tail more
    subst rest
    have done : ¬ (i < parts.len ∧ i < count) :=
      fun h => more ⟨by have := (vec_len_lt parts i).mp h.1; omega, by have := h.2; scalar_tac⟩
    refine ⟨q,[],children_last _ _ done,by simp,.nil,?_⟩
    intro M writer physical width
    convert Moves.empty _ writer q using 1
    · rfl
    funext state
    exact children_last _ _ done
termination_by p.e.parts.length - i.val
decreasing_by all_goals omega

/-- `children` gives the nodes of the children of the position. -/
theorem rr_children {rp : ir.program.Program}
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) {w : plan.ranking_reasons.Walked} {p : RPos}
    (hw : WRep P rp ra w p) (S : Nat) (hS : p.Within S) (hSN : S < nodeLimit)
    (q : RankQueue) (room : q.val.length + (rkKidList P p).length < Usize.max) :
    ∃ result kids, children directReports () members q rp ra w = ok (.Ok (),(),result) ∧
      result.val = q.val ++ kids ∧ List.Forall₂ (WRep P rp ra) kids (rkKidList P p) ∧
      ∀ {M : Type} (writer : DiscoveryWriter M),
        FreshHost Usize writer.host writer.machine writer.live writer.word →
        writer.machine.bits = Usize.numBits →
        writer.Moves q result (w.path.val.length + 1) ((rkKidList P p).map fun child => (child.ops.length, BinderRequest.mk p.Γ.binders child.Γ.binders.length))
          (fun s => children (ReportBuffer.Blanket writer.host) s members q rp ra w) := by
  have hbig := nodeLimit_room.1
  unfold plan.ranking_reasons.children
  obtain ⟨node, hn⟩ := Lemma.Link.ExprRep.node hw.1.1
  simp only [alloc.vec.Vec.index_slice_index, vec_idx w.item.expr hn, bind_ok]
  have hPR := ExprRep.parts_rep hw.1.1 hn
  have hpl : (nodeParts node).length < nodeLimit := by
    rw [hPR.length_eq]
    have h3 := rk_length_le_sum p.t.parts (fun u _ => Lemma.Ir.Typing.Ann.size_pos u)
    have h4 := rk_parts_size_le p.t
    have h5 := (Lemma.Ir.fits_parts hw.fits).1
    have h6 := hS.1
    show p.e.parts.length < nodeLimit
    omega
  obtain ⟨v, hv, hids⟩ := operand_view node (by omega)
  simp only [hv,bind_ok]
  obtain ⟨cnt, hcnt, hcntv⟩ := hw.1.2.2.2.1.parts_len
  simp only [hcnt,bind_ok]
  obtain ⟨o, ho, hm⟩ := ExprRep.body_op_rep hw.1.1 hn
  simp only [ho,bind_ok]
  have hparts : List.Forall₂ (fun (u : Usize) (e : Expr) => ExprRep rp.exprs.nodes.val u.val e)
      v.val p.e.parts := by
    have hPR' := hPR
    rw [← hids] at hPR'
    simpa [ids, List.forall₂_map_left_iff] using hPR'
  refine rr_children_loop hMembers hin hw S hS hSN node v hids cnt o hparts hcntv ?_ q 0#usize (by simp) (rkKidList P p) (by simp [prefixKids,rkKids]) room
  cases o with
  | none =>
    cases h : p.e.bodyOp? with
    | none => trivial
    | some q => rw [h] at hm; exact hm.elim
  | some q =>
    obtain ⟨a, b⟩ := q
    cases h : p.e.bodyOp? with
    | none => rw [h] at hm; exact hm.elim
    | some q' =>
      obtain ⟨x, y⟩ := q'
      rw [h] at hm
      obtain ⟨h1, h2, h3⟩ := hm
      have h4 : v.val = [a, b] := by
        apply rr_ids_inj
        rw [show v.val.map (·.val) = nodeParts node from hids, h1]
        rfl
      exact ⟨h4, h2, h3⟩

end Lemma.Link.SC.DiscoveryWriter
