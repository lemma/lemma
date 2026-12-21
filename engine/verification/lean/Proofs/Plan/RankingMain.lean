module
public import Proofs.Plan.RankingDispatch

/-! `ranked` of `engine/src/core/plan/ranking.rs`: the queue of items. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs SC.DiscoveryWriter

theorem rk_items_size_len {P : Program} {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {l : List plan.ranking.Item} {L : List RkI} (h : List.Forall₂ (RkItemRep P rp ra) l L) :
    L.length ≤ (L.map (·.t.size)).sum := by
  induction h with
  | nil => simp
  | @cons a b l' L' hc _ ih => have := Lemma.Ir.Typing.Ann.size_pos b.t; simp; omega

theorem rk_ranked_loop (hTy : Decide.typedAs) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A)
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    {roots : eval.table.KeyTable} (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    (Γ0 : Scope) (ops0 : List (Nat × Nat)) (e0 : Expr) (x0 : Ann)
    (N : Nat) (hN : N < nodeLimit) (stack : alloc.vec.Vec plan.ranking.Item) (next : Usize)
    (L : List RkI) (hnext : next.val ≤ stack.val.length)
    (hL : List.Forall₂ (RkItemRep P rp ra) (stack.val.drop next.val) L)
    (hres : Ranked P A Γ0 ops0 e0 x0 ↔ ∀ p ∈ L, Ranked P A p.Γ p.ops p.e p.a)
    (hcnt : next.val + (L.map (·.t.size)).sum ≤ N)
    (hb : ∀ p ∈ L, p.Γ.binders.length + p.t.size ≤ N ∧ p.ops.length + p.t.size ≤ N) :
    Classifies (fun inst state => plan.ranking.ranked_from_loop inst state members roots rp ra true stack next)
      (Ranked P A Γ0 ops0 e0 x0) := by
    have h2 := nodeLimit_room.1
    by_cases hlt : next.val < stack.val.length
    · have hlt' : next < alloc.vec.Vec.len stack := (vec_len_lt stack next).mpr hlt
      rw [List.drop_eq_getElem_cons hlt] at hL
      have hLlen := hL.length_eq
      cases hL with
      | cons hhead htail =>
        rename_i p L'
        have hx : stack.val[next.val]? = some stack.val[next.val] := List.getElem?_eq_getElem hlt
        let released : plan.ranking.Item :=
          ⟨stack.val[next.val].expr,stack.val[next.val].ann,
            ⟨stack.val[next.val].scope.definition,alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _⟩
        let consumed := stack.set next released
        have length : consumed.val.length = stack.val.length := by
          simp only [consumed,alloc.vec.Vec.set_val_eq,List.length_set]
        have rest : consumed.val.drop (next.val + 1) = stack.val.drop (next.val + 1) := by
          simp only [consumed,alloc.vec.Vec.set_val_eq,List.drop_set_of_lt (by omega : next.val < next.val + 1)]
        have hnx : next.val + 1 ≤ Usize.max := by have := stack.property; omega
        obtain ⟨next1,inc,eq⟩ := spec_imp_exists (Usize.add_spec (x := next) (y := 1#usize)
          (by scalar_tac))
        have hnext1 : next1.val = next.val + 1 := by rw [eq]; simp
        have hhb := hb p List.mem_cons_self
        have hsum : (((p :: L').map (·.t.size)).sum) = p.t.size + (L'.map (·.t.size)).sum := by simp
        have hLl : L'.length ≤ (L'.map (·.t.size)).sum := rk_items_size_len htail
        simp only [List.length_cons, List.length_drop] at hLlen
        have hS : stack.val.length + p.t.size ≤ nodeLimit := by
          simp only [List.map_cons, List.sum_cons] at hcnt
          omega
        have hck := rk_check hTy hin hAll hMembers hRoots hhead consumed (by omega) (by omega) (by omega)
        obtain ⟨⟨b,stack1⟩,checked,hf,ht⟩ := hck
        have tail : Classifies (fun inst state =>
            plan.ranking.ranked_from_loop inst state members roots rp ra b stack1 next1)
            (Ranked P A Γ0 ops0 e0 x0) := by
          cases b with
          | false =>
            refine ⟨false,Checks.constant _ ?_,fun h => absurd h (by simp),fun hr => ?_⟩
            · intro M inst state
              unfold plan.ranking.ranked_from_loop
              rw [loop.eq_def]
              simp [plan.ranking.ranked_from_loop.body]
            exact (hf rfl ((hres.mp hr) p List.mem_cons_self)).elim
          | true =>
            obtain ⟨pushed, newL, hs2, hrel, hsum2, hbnd, hw, hiff⟩ := ht rfl
            change stack1.val = consumed.val ++ pushed at hs2
            refine rk_ranked_loop hTy hin hAll hMembers hRoots Γ0 ops0 e0 x0 N hN stack1 next1
              (L' ++ newL) ?_ ?_ ?_ ?_ ?_
            · rw [hs2]; simp only [List.length_append]; omega
            · rw [hs2, hnext1, List.drop_append_of_le_length (by omega),rest]
              exact List.rel_append htail hrel
            · rw [hres, List.forall_mem_cons, List.forall_mem_append]
              constructor
              · rintro ⟨h1, h2'⟩
                exact ⟨h2', hiff.mp h1⟩
              · rintro ⟨h2', h3⟩
                exact ⟨hiff.mpr h3, h2'⟩
            · rw [hnext1]
              simp only [List.map_cons, List.sum_cons] at hcnt
              simp only [List.map_append, List.sum_append]
              omega
            · intro q hq
              rcases List.mem_append.mp hq with hq | hq
              · exact hb q (List.mem_cons_of_mem _ hq)
              · have := hbnd q hq
                omega
        obtain ⟨answer,run,result⟩ := tail
        refine ⟨answer,checked.thenCall run ?_ ?_,result⟩
        · intro M inst state mid h
          unfold plan.ranking.ranked_from_loop
          rw [loop.eq_def]
          simp only [plan.ranking.ranked_from_loop.body,ite_true,hlt',alloc.vec.Vec.index_mut_slice_index,
            vec_idx_mut next hx,plan.ranking.take_item,core.mem.swap,uncurry,bind_ok,inc,
            consumed,released,core.result.Result.Insts.CoreOpsTry.branch] at h ⊢
          erw [h]
          simp only [bind_ok,uncurry]
        · intro M inst state reason mid h
          unfold plan.ranking.ranked_from_loop
          rw [loop.eq_def]
          simp only [consumed,released] at h
          simp [plan.ranking.ranked_from_loop.body,hlt',alloc.vec.Vec.index_mut_slice_index,
            vec_idx_mut next hx,plan.ranking.take_item,core.mem.swap,uncurry,inc,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
          erw [h]
          simp
    · have hlt' : ¬ next < alloc.vec.Vec.len stack := fun h => hlt ((vec_len_lt stack next).mp h)
      have hd : stack.val.drop next.val = [] := List.drop_of_length_le (by omega)
      rw [hd] at hL
      cases hL
      refine ⟨true,Checks.constant _ ?_,by simpa using hres.symm⟩
      intro M inst state
      unfold plan.ranking.ranked_from_loop
      rw [loop.eq_def]
      simp [plan.ranking.ranked_from_loop.body,hlt']
termination_by N - next.val

/-- The first item is borrowed. Its children are the initial queue for both
admission and the diagnostic traversal. -/
theorem rk_ranked_from (hTy : Decide.typedAs)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A)
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    {roots : eval.table.KeyTable} (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    {item : plan.ranking.Item} {L : RkI}
    (hit : RkItemRep P rp ra item L)
    (hb : L.Γ.binders.length + L.t.size < nodeLimit) (ho : L.ops.length + L.t.size < nodeLimit) :
    Classifies (fun inst state => plan.ranking.ranked_from inst state members roots rp ra item)
      (Ranked P A L.Γ L.ops L.e L.a) := by
  have empty : (alloc.vec.Vec.new plan.ranking.Item).val.length + L.t.size ≤ nodeLimit := by
    simp [alloc.vec.Vec.new]; omega
  obtain ⟨⟨b,stack⟩,checked,post⟩ := rk_check hTy hin hAll hMembers hRoots hit (alloc.vec.Vec.new _) empty hb ho
  have tail : Classifies (fun inst state =>
      plan.ranking.ranked_from_loop inst state members roots rp ra b stack 0#usize) (Ranked P A L.Γ L.ops L.e L.a) := by
    cases b with
    | false =>
      refine ⟨false,Checks.constant _ ?_,by simp [post.1 rfl]⟩
      intro M inst state
      unfold plan.ranking.ranked_from_loop
      rw [loop.eq_def]
      simp [plan.ranking.ranked_from_loop.body]
    | true =>
      obtain ⟨items,children,slots,rep,size,bounds,_,iff⟩ := post.2 rfl
      refine rk_ranked_loop hTy hin hAll hMembers hRoots L.Γ L.ops L.e L.a
        (max (L.Γ.binders.length + L.t.size) (L.ops.length + L.t.size)) (by omega)
        stack 0#usize children (by simp) ?_ iff ?_ ?_
      · simpa [slots,alloc.vec.Vec.new] using rep
      · simp; omega
      · intro p mem
        have := bounds p mem
        omega

  obtain ⟨answer,run,result⟩ := tail
  refine ⟨answer,checked.thenCall run ?_ ?_,result⟩
  · intro M inst state mid h
    simp [plan.ranking.ranked_from,h,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  · intro M inst state reason mid h
    simp [plan.ranking.ranked_from,h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem rk_ranked (hTy : Decide.typedAs)
    (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program) (A : Annotations)
    (members roots : eval.table.KeyTable) (d expr : Usize) (a : plan.AnnRef) (dl : Nat) (e : Expr) (x : Ann)
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A)
    (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    (hd : NatRep d dl) (hE : ExprRep rp.exprs.nodes.val expr.val e)
    (hX : AnnRefRep ra a x) (fit : ∃ t : Ann, Ann.Fits t e ∧ t.size < nodeLimit) :
    Classifies (fun inst state => plan.ranking.ranked inst state members roots rp ra (d,expr,a))
      (Ranked P A ⟨dl, []⟩ [] e x) := by
    obtain ⟨t,hf,hsz⟩ := fit
    unfold plan.ranking.ranked
    apply rk_ranked_from hTy hin hAll hMembers hRoots (L := ⟨e, ⟨dl, []⟩, [], x, t⟩)
    · exact ⟨hE,⟨hd,.nil⟩,by simp [alloc.vec.Vec.new],hX,(fun T h => nomatch h),hf,hsz⟩
    · simpa using hsz
    · simpa using hsz
theorem Decide.ranked_proof_of (hTy : Decide.typedAs) : Decide.ranked := by
  intro rp ra P A members roots d expr a dl e x hin hAll hMembers hRoots hd hE hX fit
  obtain ⟨b,hb,hiff⟩ := rk_ranked hTy rp ra P A members roots d expr a dl e x hin hAll hMembers hRoots hd hE hX fit
  exact ⟨b,hb.1,hiff⟩

end Lemma.Link
