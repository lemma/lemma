module
public import Proofs.Plan.ScopeFit
public import Proofs.Plan.RankingKeyed

/-! `resolves` of `engine/src/core/plan/scope.rs`: the queue of expressions with their scopes. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- The typed expressions have well formed types in a scope of well formed binders. -/
def scopeA_TypedWF : Prop :=
  ∀ (P : Program) (Γ : Scope) (e : Expr) (T : Ty), Γ.WF P → Typed P Γ e T → T.WF P Γ.definition

/-- The item of the queue stands for an expression, its scope and the number of nodes of its tree;
the binders and the tree are fewer than `N`. -/
def scopeA_RItem (P : Program) (nodes : List ir.program.Node) (N : Nat)
    (r : Usize × plan.typing.Scope) (p : Expr × Scope × Nat) : Prop :=
  ExprRep nodes r.1.val p.1 ∧ ScopeRep r.2 p.2.1 ∧ p.2.1.WF P ∧ scopeA_Cnt p.1 p.2.2 ∧
    p.2.1.binders.length + p.2.2 ≤ N

/-- The weight of the items of the queue that are left. -/
def scopeA_rmsr (st : List (Usize × plan.typing.Scope)) (next : Nat) : Nat :=
  ((st.drop next).map (fun r => wt r.1.val)).sum

theorem scopeA_ritems_len {P : Program} {nodes : List ir.program.Node} {N : Nat}
    {l : List (Usize × plan.typing.Scope)} {L : List (Expr × Scope × Nat)}
    (h : List.Forall₂ (scopeA_RItem P nodes N) l L) : L.length ≤ (L.map (·.2.2)).sum := by
  induction h with
  | nil => simp
  | cons hc _ ih => have := hc.2.2.2.1.pos; simp; omega

theorem scopeA_zip_forall {α β : Type} (Q : α → Prop) :
    ∀ {es : List α} {ns : List β}, es.length = ns.length →
      ((∀ q ∈ es.zip ns, Q q.1) ↔ ∀ x ∈ es, Q x)
  | [], [], _ => by simp
  | e :: es, n :: ns, h => by
    have := scopeA_zip_forall Q (es := es) (ns := ns) (by simpa using h)
    simp only [List.zip_cons_cons, List.forall_mem_cons, this]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem scopeA_zip_snd {α : Type} (Γ : Scope) :
    ∀ {es : List α} {ns : List Nat}, es.length = ns.length →
      (((es.zip ns).map (fun q => (q.1, Γ, q.2))).map (·.2.2)) = ns
  | [], [], _ => by simp
  | e :: es, n :: ns, h => by
    have := scopeA_zip_snd Γ (es := es) (ns := ns) (by simpa using h)
    simp [this]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- The parts of an expression with the scope of the expression. -/
theorem scopeA_ritems_plain {P : Program} {nodes : List ir.program.Node} {N : Nat}
    {sc : plan.typing.Scope} {Γ : Scope} {c : Nat} (hS : ScopeRep sc Γ) (hWF : Γ.WF P)
    (hB : Γ.binders.length + c ≤ N) :
    ∀ {vs : List Usize} {es : List Expr} {ns : List Nat},
      List.Forall₂ (fun (w : Usize) (e : Expr) => ExprRep nodes w.val e) vs es →
      List.Forall₂ scopeA_Cnt es ns → (∀ n ∈ ns, n ≤ c) →
      List.Forall₂ (scopeA_RItem P nodes N) (vs.map (fun p => (p, sc)))
        ((es.zip ns).map (fun q => (q.1, Γ, q.2)))
  | _, _, _, .nil, _, _ => by simp
  | _, _, _, .cons hv hvs, hc, hn => by
    cases hc with
    | cons hc hcs =>
      refine .cons ⟨hv, hS, hWF, hc, ?_⟩ (scopeA_ritems_plain hS hWF hB hvs hcs
        (fun n hn' => hn n (List.mem_cons_of_mem _ hn')))
      have := hn _ List.mem_cons_self
      simp only
      omega

theorem scopeA_parts_of_bodyOp {e l b : Expr} (h : e.bodyOp? = some (l, b)) : e.parts = [l, b] := by
  cases e <;> simp_all [Expr.bodyOp?, Expr.parts]

/-- The tail of an iteration of `resolves` that continues: the items that were pushed. -/
theorem scopeA_resolves_cont {P : Program} {nodes : List ir.program.Node} {N : Nat}
    {Γ0 : Scope} {e0 E : Expr} {Γ : Scope} {c : Nat}
    (stack : alloc.vec.Vec (Usize × plan.typing.Scope)) (next : Usize)
    (hlt : next.val < stack.val.length) (L' : List (Expr × Scope × Nat))
    (stack2 : alloc.vec.Vec (Usize × plan.typing.Scope)) (next1 : Usize)
    (hnext1 : next1.val = next.val + 1) (pushed : List (Usize × plan.typing.Scope))
    (newL : List (Expr × Scope × Nat)) (hs2 : stack2.val = stack.val ++ pushed)
    (hrel : List.Forall₂ (scopeA_RItem P nodes N) pushed newL)
    (hsum : (newL.map (·.2.2)).sum + 1 ≤ c)
    (hw : (pushed.map (fun r => wt r.1.val)).sum < wt (stack.val[next.val]'hlt).1.val)
    (htail : List.Forall₂ (scopeA_RItem P nodes N) (List.drop (next.val + 1) stack.val) L')
    (hres : P.Resolves Γ0 e0 ↔ ∀ p ∈ (E, Γ, c) :: L', P.Resolves p.2.1 p.1)
    (hstep : P.Resolves Γ E ↔ P.NameOk Γ E ∧ ∀ p ∈ newL, P.Resolves p.2.1 p.1)
    (hnok : P.NameOk Γ E)
    (hcnt : next.val + (((E, Γ, c) :: L').map (·.2.2)).sum ≤ N) :
    (∃ L : List (Expr × Scope × Nat), next1.val ≤ stack2.val.length ∧
      List.Forall₂ (scopeA_RItem P nodes N) (stack2.val.drop next1.val) L ∧
      (P.Resolves Γ0 e0 ↔ ∀ p ∈ L, P.Resolves p.2.1 p.1) ∧
      next1.val + (L.map (·.2.2)).sum ≤ N) ∧
    scopeA_rmsr stack2.val next1.val < scopeA_rmsr stack.val next.val := by
  have hrl := hrel.length_eq
  refine ⟨⟨L' ++ newL, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hs2]; simp only [List.length_append]; omega
  · rw [hs2, hnext1, List.drop_append_of_le_length (by omega)]
    exact List.rel_append htail hrel
  · rw [hres, List.forall_mem_cons, List.forall_mem_append]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, (hstep.mp h1).2⟩
    · rintro ⟨h2, h3⟩
      exact ⟨hstep.mpr ⟨hnok, h3⟩, h2⟩
  · rw [hnext1]
    simp only [List.map_cons, List.sum_cons] at hcnt
    simp only [List.map_append, List.sum_append]
    omega
  · unfold scopeA_rmsr
    rw [hs2, hnext1, List.drop_append_of_le_length (by omega), List.drop_eq_getElem_cons hlt]
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega

theorem scopeA_resolves_loop (hL : Decide.leastType) (hW : scopeA_TypedWF)
    (hCT : TypesCloneTy) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A) (Γ0 : Scope) (e0 : Expr)
    (N : Nat) (hN : N < Usize.max) (hNn : N < nameLimit)
    (stack0 : alloc.vec.Vec (Usize × plan.typing.Scope))
    (next0 : Usize) (L0 : List (Expr × Scope × Nat)) (hnext0 : next0.val ≤ stack0.val.length)
    (hL0 : List.Forall₂ (scopeA_RItem P rp.exprs.nodes.val N) (stack0.val.drop next0.val) L0)
    (hres0 : P.Resolves Γ0 e0 ↔ ∀ p ∈ L0, P.Resolves p.2.1 p.1)
    (hcnt0 : next0.val + (L0.map (·.2.2)).sum ≤ N) :
    plan.scope.resolves_loop0 rp stack0 next0 ⦃ r => r = true ↔ P.Resolves Γ0 e0 ⦄ := by
  have hwf := hin.2.1.1
  unfold plan.scope.resolves_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × plan.typing.Scope) × Usize) =>
      scopeA_rmsr q.1.val q.2.val)
    (inv := fun q => ∃ L : List (Expr × Scope × Nat), q.2.val ≤ q.1.val.length ∧
      List.Forall₂ (scopeA_RItem P rp.exprs.nodes.val N) (q.1.val.drop q.2.val) L ∧
      (P.Resolves Γ0 e0 ↔ ∀ p ∈ L, P.Resolves p.2.1 p.1) ∧
      q.2.val + (L.map (·.2.2)).sum ≤ N)
  · rintro ⟨stack, next⟩ ⟨L, hnext, hL, hres, hcnt⟩
    simp only at hnext hL hres hcnt ⊢
    unfold plan.scope.resolves_loop0.body
    simp only []
    by_cases hlt : next.val < stack.val.length
    · have hlt' : next < alloc.vec.Vec.len stack := by simpa [UScalar.lt_equiv] using hlt
      simp only [hlt', ite_true]
      rw [List.drop_eq_getElem_cons hlt] at hL
      have hLlen := hL.length_eq
      cases hL with
      | cons hhead htail =>
        rename_i p L'
        obtain ⟨E, Γ, c⟩ := p
        obtain ⟨hE, hS, hWF, hC, hB⟩ := hhead
        have hB' : Γ.binders.length + c ≤ N := hB
        have hnx : next.val + 1 ≤ Usize.max := by have := stack.property; omega
        step as ⟨it, sc, hit_eq⟩
        obtain ⟨hit1, hit2⟩ := Prod.mk.inj hit_eq
        have hE' : ExprRep rp.exprs.nodes.val it.val E := by rw [hit1]; exact hE
        have hS' : ScopeRep sc Γ := by rw [hit2]; exact hS
        rw [scopeA_copy_scope hCT sc]
        simp only [bind_ok]
        have hC' : scopeA_Cnt E c := hC
        obtain ⟨ns, hcns, hns⟩ := hC'.inv
        have hlenE : E.parts.length = ns.length := hns.length_eq
        have hsum := scopeA_len_le_sum hns
        have hLl : L'.length ≤ (L'.map (·.2.2)).sum := scopeA_ritems_len htail
        simp only [List.length_cons, List.length_drop] at hLlen
        simp only [List.map_cons, List.sum_cons] at hcnt
        obtain ⟨n0, hn0⟩ := scopeA_exprrep_node hE'
        have hlt0 : it.val < rp.exprs.nodes.val.length := (List.getElem?_eq_some_iff.mp hn0).1
        step as ⟨next1, hnext1⟩
        step as ⟨node, hnode⟩
        have hn' : rp.exprs.nodes.val[it.val]? = some node := by
          rw [hnode]; exact List.getElem?_eq_getElem hlt0
        have hPR := ExprRep.parts_rep hE' hn'
        have hnp : (nodeParts node).length = E.parts.length := hPR.length_eq
        have hbl : Γ.binders.length < nameLimit := by omega
        have hmemns : ∀ n ∈ ns, n < nameLimit := fun n hn => by
          have := List.le_sum_of_mem hn
          omega
        have henv : scopeA_Env rp ra P A sc Γ := ⟨hin, hWF, hS', hbl⟩
        have hno := scopeA_name_ok hL henv hE' hn' (scopeA_fitParts hns hmemns)
        step with hno as ⟨b, hb⟩
        have ewt : wt (stack.val[next.val]'hlt).1.val = wt it.val := by
          have := congrArg (fun p : Usize × plan.typing.Scope => wt p.1.val) hit_eq.symm
          simpa using this
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ite_false, spec_ok]
          refine ⟨fun h => h.elim, fun hr => ?_⟩
          have h1 := (hres.mp hr) (E, Γ, c) (by simp)
          exact absurd (hb.mpr ((scopeA_resolves_iff P Γ E).mp h1).1) (by simp)
        | true =>
          simp only [ite_true]
          have hnok : P.NameOk Γ E := hb.mp rfl
          obtain ⟨o, ho, hmatch⟩ := ExprRep.body_op_rep hE' hn'
          rw [ho]
          simp only [bind_ok]
          cases o with
          | none =>
            have hbo : E.bodyOp? = none := by
              cases h : E.bodyOp? <;> simp_all
            have hbig : E.parts.length < Usize.max := by omega
            obtain ⟨v, hv, hids⟩ := node_parts_ids node (by omega)
            rw [hv]
            simp only [bind_ok]
            have hvl : v.val.length = E.parts.length := by
              have := congrArg List.length hids
              simp [ids] at this; omega
            have hcap : stack.val.length + (v.val.length - (0#usize).val) ≤ Usize.max := by
              have h0 : (0#usize).val = 0 := by simp
              omega
            have hpush := scopeA_resolves_push hCT sc v stack 0#usize (by simp) hcap
            step with hpush as ⟨stack1, hs1⟩
            have hrel : List.Forall₂ (fun (w : Usize) (e' : Expr) =>
                ExprRep rp.exprs.nodes.val w.val e') v.val E.parts := by
              have hPR' := hPR
              rw [← hids] at hPR'
              simpa [ids, List.forall₂_map_left_iff] using hPR'
            have hmem : ∀ n ∈ ns, n ≤ c := fun n hn => by
              have := List.le_sum_of_mem hn
              omega
            have hnew := scopeA_ritems_plain (P := P) (N := N) hS' hWF (by simp at hB; omega) hrel hns hmem
            have hwlt := wt_sum_lt it.val (ids v) (fun k hk => by
              rw [hids] at hk
              exact hwf.1 it.val node hn' k hk) (by rw [hids]; omega)
            have hlt3 : (v.val.map (fun w => wt w.val)).sum < wt it.val := by
              simpa [ids, List.map_map, Function.comp_def] using hwlt
            refine scopeA_resolves_cont stack next hlt L' stack1 next1 hnext1 _ _ hs1 hnew ?_ ?_
              htail hres ?_ hnok (by simpa using hcnt)
            · rw [scopeA_zip_snd Γ (by omega)]; omega
            · rw [ewt]
              simpa [List.map_map, Function.comp_def] using hlt3
            · rw [scopeA_res_plain P Γ E hbo]
              refine and_congr_right (fun _ => ?_)
              rw [List.forall_mem_map]
              exact (scopeA_zip_forall (fun q => P.Resolves Γ q) (by omega)).symm
          | some pr =>
            obtain ⟨l, b1⟩ := pr
            obtain ⟨Le, Be, hbo, hnp2, hEl, hEb⟩ : ∃ Le Be, E.bodyOp? = some (Le, Be) ∧
                nodeParts node = [l.val, b1.val] ∧ ExprRep rp.exprs.nodes.val l.val Le ∧
                ExprRep rp.exprs.nodes.val b1.val Be := by
              cases h : E.bodyOp? with
              | none => simp [h] at hmatch
              | some q =>
                obtain ⟨x, y⟩ := q
                simp [h] at hmatch
                exact ⟨x, y, rfl, hmatch.1, hmatch.2.1, hmatch.2.2⟩
            have hparts := scopeA_parts_of_bodyOp hbo
            rw [hparts] at hns
            obtain ⟨n0, n1, hns2, hn0c, hn1c⟩ : ∃ n0 n1, ns = [n0, n1] ∧ scopeA_Cnt Le n0 ∧
                scopeA_Cnt Be n1 := by
              cases hns with
              | cons h0 t0 =>
                cases t0 with
                | cons h1 t1 =>
                  cases t1
                  exact ⟨_, _, rfl, h0, h1⟩
            subst hns2
            have hwlt := wt_sum_lt it.val [l.val, b1.val] (fun k hk => by
              rw [← hnp2] at hk
              exact hwf.1 it.val node hn' k hk) (by simp; scalar_tac)
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hwlt
            simp only [List.sum_cons, List.sum_nil] at hcns hsum
            obtain ⟨o1, ho1, hmatch1⟩ := hL rp ra P A sc l Γ Le hin hWF hS' hEl
              (scopeA_fitE_of_cnt hn0c (by omega)) hbl
            have hls : plan.typing.least_type rp sc l ⦃ r => r = o1 ⦄ := by
              rw [ho1]; simp only [spec_ok]
            step with hls as ⟨o1', ho1'⟩
            subst ho1'
            have hle := rk_list_element_least hWF o1' hmatch1
            step with hle as ⟨o2, ho2⟩
            cases o2 with
            | none =>
              dsimp only
              simp only [bind_ok]
              have hcap : stack.val.length < Usize.max := by omega
              step as ⟨stack2, hs2⟩
              refine scopeA_resolves_cont stack next hlt L' stack2 next1 hnext1 [(l, sc)]
                [(Le, Γ, n0)] (by rw [hs2]) ?_ ?_ ?_ htail hres ?_ hnok (by simpa using hcnt)
              · exact .cons ⟨hEl, hS', hWF, hn0c, by show Γ.binders.length + n0 ≤ N; omega⟩ .nil
              · simp; omega
              · rw [ewt]; simp; omega
              · rw [scopeA_res_nobody P Γ E Le Be hbo ho2]; simp
            | some elem =>
                obtain ⟨E0, hE0, hLE⟩ := ho2
                have hwfE0 : Elem.WF P Γ.definition E0 := hW P Γ Le (.list E0) hWF hLE.1
                dsimp only
                have hbl := hS'.2.length_eq
                have hbc : sc.binders.val.length + 1 ≤ Usize.max := by omega
                obtain ⟨s1, hs1, hs1d, hs1b⟩ := scopeA_push_scope hCT sc (ir.syntax.Ty.Elem elem) hbc
                rw [hs1]
                simp only [bind_ok]
                have hn0p := hn0c.pos
                have hn1p := hn1c.pos
                have hcap1 : stack.val.length + 1 < Usize.max := by omega
                step as ⟨stack1, hstack1⟩
                have hcap2 : stack1.val.length < Usize.max := by rw [hstack1]; simp; omega
                step as ⟨stack2, hstack2⟩
                have hS1 : ScopeRep s1 (Γ.push (.elem E0)) := by
                  refine ⟨by rw [hs1d]; exact hS'.1, ?_⟩
                  rw [hs1b]
                  exact .cons hE0 hS'.2
                have hWF1 : (Γ.push (.elem E0)).WF P := by
                  intro T0 hT0
                  simp only [Scope.push, List.mem_cons] at hT0
                  rcases hT0 with rfl | hT0
                  · exact hwfE0
                  · exact hWF T0 hT0
                refine scopeA_resolves_cont stack next hlt L' stack2 next1 hnext1
                  [(b1, s1), (l, sc)] [(Be, Γ.push (.elem E0), n1), (Le, Γ, n0)]
                  (by rw [hstack2, hstack1]; simp) ?_ ?_ ?_ htail hres ?_ hnok (by simpa using hcnt)
                · refine .cons ⟨hEb, hS1, hWF1, hn1c, ?_⟩ (.cons ⟨hEl, hS', hWF, hn0c, ?_⟩ .nil)
                  · show Γ.binders.length + 1 + n1 ≤ N
                    omega
                  · show Γ.binders.length + n0 ≤ N
                    omega
                · simp; omega
                · rw [ewt]; simp; omega
                · rw [scopeA_res_list P Γ E Le Be E0 hbo hLE]
                  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
                    forall_eq]
                  tauto
    · have hlt' : ¬ next < alloc.vec.Vec.len stack := by simpa [UScalar.lt_equiv] using hlt
      simp only [hlt', ite_false, spec_ok]
      have hd : stack.val.drop next.val = [] := List.drop_of_length_le (by omega)
      rw [hd] at hL
      cases hL
      simpa using hres.symm
  · exact ⟨L0, hnext0, hL0, hres0, hcnt0⟩

/-- `resolves` is `Program.Resolves`, for an expression whose tree has fewer nodes than a `Vec` of
the Rust holds. -/
theorem scopeA_resolves (hL : Decide.leastType) (hW : scopeA_TypedWF) (hCT : TypesCloneTy)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (d expr : Usize) (dl : Nat) (e : Expr) (hd : NatRep d dl)
    (hE : ExprRep rp.exprs.nodes.val expr.val e) (N : Nat) (hC : scopeA_Cnt e N)
    (hN : N < Usize.max) (hNn : N < nameLimit) :
    Decides (plan.scope.resolves rp d expr) (P.Resolves ⟨dl, []⟩ e) := by
  have h : plan.scope.resolves rp d expr ⦃ r => r = true ↔ P.Resolves ⟨dl, []⟩ e ⦄ := by
    unfold plan.scope.resolves
    have hcap : (alloc.vec.Vec.new (Usize × plan.typing.Scope)).val.length < Usize.max := by
      simp; scalar_tac
    step as ⟨stack, hs⟩
    refine scopeA_resolves_loop hL hW hCT hin ⟨dl, []⟩ e N hN hNn stack 0#usize
      [(e, ⟨dl, []⟩, N)] (by simp [hs]) ?_ ?_ ?_
    · have e1 : stack.val.drop (0#usize).val =
          [(expr, plan.typing.Scope.mk d (alloc.vec.Vec.new ir.syntax.Ty))] := by simp [hs]
      rw [e1]
      refine List.Forall₂.cons ⟨hE, ⟨hd, ?_⟩, ?_, hC, ?_⟩ List.Forall₂.nil
      · simp
      · intro T hT; simp at hT
      · simp
    · simp
    · simp
  obtain ⟨b, hb, hiff⟩ := scopeA_spec_ex h
  exact ⟨b, hb, hiff⟩

end Lemma.Link
