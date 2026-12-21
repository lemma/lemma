module
public import Proofs.Plan.ScopeFit
public import Proofs.Plan.RankingKeyed
public import Proofs.Common
public import Proofs.Plan.Pl2Base
public import Proofs.Plan.ScopeNames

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


open SC.DiscoveryWriter plan.scope

def consumed (stack : NameQueue) (next it : Usize) (sc : plan.typing.Scope) : NameQueue :=
  stack.set next (it, {sc with binders := alloc.vec.Vec.new ir.syntax.Ty})

/-- The suffix after the current entry is unchanged. The new entries
describe precisely the scopes required by the current operator. -/
def ResolutionStep (P : Program) (nodes : List ir.program.Node) (N : Nat)
    (Γ : Scope) (E : Expr) (c : Nat) (queue : NameQueue) (okName : Bool) (out : NameQueue) : Prop :=
  if okName then
    ∃ pushed children, out.val = queue.val ++ pushed ∧
      List.Forall₂ (scopeA_RItem P nodes N) pushed children ∧
      (children.map (·.2.2)).sum + 1 ≤ c ∧
      (P.Resolves Γ E ↔ ∀ p ∈ children, P.Resolves p.2.1 p.1)
  else ¬ P.Resolves Γ E

theorem scopeA_advance (hW : scopeA_TypedWF)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A)
    {members : eval.table.KeyTable} (hidx : KeyTableRep members (onTwo (memberAt rp)))
    {stack : NameQueue} {next it : Usize} {sc : plan.typing.Scope}
    {N c : Nat} {Γ : Scope} {E : Expr}
    (hit : stack.val[next.val]? = some (it,sc))
    (current : scopeA_RItem P rp.exprs.nodes.val N (it,sc) (E,Γ,c))
    (room : stack.val.length + c ≤ N + 1) (hN : N < Usize.max) (hNn : N < nodeLimit) :
    ∃ b out, Checks (fun inst state => resolve_at inst state members rp stack next) (b,out) ∧
      ResolutionStep P rp.exprs.nodes.val N Γ E c (consumed stack next it sc) b out := by
  obtain ⟨hE',hS',hWF,hC',hB⟩ := current
  dsimp only at hE' hS' hWF hC' hB
  have small := hin.2.2.2.2.1.2.2.1
  let queue := consumed stack next it sc
  have size : queue.val.length = stack.val.length := by simp [queue,consumed,alloc.vec.Vec.set_val_eq]
  obtain ⟨ns,hcns,hns⟩ := hC'.inv
  have hlenE : E.parts.length = ns.length := hns.length_eq
  have hsum := scopeA_len_le_sum hns
  obtain ⟨node,hn'⟩ := ExprRep.node hE'
  have hPR := ExprRep.parts_rep hE' hn'
  have hnp : (nodeParts node).length = E.parts.length := hPR.length_eq
  have hbl : Γ.binders.length < nodeLimit := by omega
  have hmemns : ∀ n ∈ ns, n < nodeLimit := fun n hn => by
    have := List.le_sum_of_mem hn
    omega
  have henv : scopeA_Env rp ra P A sc Γ := ⟨hin,hWF,hS',hbl⟩
  obtain ⟨b,check,hb⟩ := scopeA_name_checked hidx henv hE' hn' (scopeA_fitParts hns hmemns)
  cases b with
  | false =>
    refine ⟨false,queue,check.thenCall (Checks.pure _) ?_ ?_,?_⟩
    · intro M inst state mid h
      simp [resolve_at,alloc.vec.Vec.index_slice_index,vec_idx next hit,
        alloc.vec.Vec.index_mut_slice_index,vec_idx_mut next hit,core.mem.swap,uncurry,
        vec_idx it hn',h,core.result.Result.Insts.CoreOpsTry.branch,queue,consumed]
    · intro M inst state reason mid h
      simp [resolve_at,alloc.vec.Vec.index_slice_index,vec_idx next hit,
        alloc.vec.Vec.index_mut_slice_index,vec_idx_mut next hit,core.mem.swap,uncurry,
        vec_idx it hn',h,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · intro resolved
      exact Bool.false_ne_true (hb.mpr ((scopeA_resolves_iff P Γ E).mp resolved).1)
  | true =>
    have hnok := hb.mp rfl
    obtain ⟨o,ho,hmatch⟩ := ExprRep.body_op_rep hE' hn'
    cases o with
    | none =>
      have hbo : E.bodyOp? = none := by cases h : E.bodyOp? <;> simp_all
      obtain ⟨v,hv,hids⟩ := operand_view node (by omega)
      have hvl : v.val.length = E.parts.length := by
        have := congrArg List.length hids
        simp [ids] at this
        omega
      obtain ⟨out,parts,hs⟩ := scopeA_resolves_push small hWF hS' hbl node v hids queue 0#usize
        (by simp) (by omega) (by omega)
      refine ⟨true,out,?_,?_⟩
      · apply check.thenCall
        case success =>
          intro M inst state mid h
          simp only [resolve_at,alloc.vec.Vec.index_slice_index,vec_idx next hit,
            alloc.vec.Vec.index_mut_slice_index,vec_idx_mut next hit,core.mem.swap,uncurry,
            vec_idx it hn',bind_ok,h,core.result.Result.Insts.CoreOpsTry.branch,ite_true,ho,
            resolve_parts,hv]
          rfl
        case failure =>
          intro M inst state reason mid h
          simp [resolve_at,alloc.vec.Vec.index_slice_index,vec_idx next hit,
            alloc.vec.Vec.index_mut_slice_index,vec_idx_mut next hit,core.mem.swap,uncurry,
            vec_idx it hn',h,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
        apply parts.thenCall (Checks.pure _)
        · intro M inst state mid h
          rewrite (config := {transparency := .default}) [h]
          simp [uncurry]
        · intro M inst state reason mid h
          rewrite (config := {transparency := .default}) [h]
          simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      simp only [ResolutionStep,ite_true]
      simp only [show (0#usize).val = 0 by rfl,List.drop_zero] at hs
      have hrel : List.Forall₂ (fun (w : Usize) (e' : Expr) =>
          ExprRep rp.exprs.nodes.val w.val e') v.val E.parts := by
        have hPR' := hPR
        rw [← hids] at hPR'
        simpa [ids, List.forall₂_map_left_iff] using hPR'
      have hmem : ∀ n ∈ ns, n ≤ c := fun n hn => by
        have := List.le_sum_of_mem hn
        omega
      have hnew := scopeA_ritems_plain (P := P) (N := N) hS' hWF hB hrel hns hmem
      refine ⟨_,_,hs,hnew,?_,?_⟩
      · rw [scopeA_zip_snd Γ (by omega)]; omega
      rw [scopeA_res_plain P Γ E hbo,and_iff_right hnok,List.forall_mem_map]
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
      have hparts := Lemma.Ir.Expr.parts_of_bodyOp hbo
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
      simp only [List.sum_cons,List.sum_nil] at hcns hsum
      obtain ⟨o1,call,writes,typed⟩ := tm_least_type_checked tyDec_tmNeeds hin
        (index := some members) (by intro t ht; cases ht; exact hidx)
        sc l hWF hS' hEl (scopeA_fitE_of_cnt hn0c (by omega)) hbl
      change plan.typing.least_in (some members) rp sc none l = ok o1 at call
      have infer := Checks.infer call writes
      obtain ⟨o2,base,ho2⟩ := spec_imp_exists
        (rk_list_element_least hWF o1 (by cases o1 <;> exact typed))
      have hn0p := hn0c.pos
      have hn1p := hn1c.pos
      cases o2 with
      | none =>
        obtain ⟨out,push,hs⟩ := Checks.resolution queue (l,sc) (by omega) (by omega)
        refine ⟨true,out,?_,?_⟩
        · apply check.thenCall
          case success =>
            intro M inst state mid h
            simp only [resolve_at,alloc.vec.Vec.index_slice_index,vec_idx next hit,
              alloc.vec.Vec.index_mut_slice_index,vec_idx_mut next hit,core.mem.swap,uncurry,
              vec_idx it hn',bind_ok,h,core.result.Result.Insts.CoreOpsTry.branch,ite_true,ho]
            rfl
          case failure =>
            intro M inst state reason mid h
            simp [resolve_at,alloc.vec.Vec.index_slice_index,vec_idx next hit,
              alloc.vec.Vec.index_mut_slice_index,vec_idx_mut next hit,core.mem.swap,uncurry,
              vec_idx it hn',h,core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
          apply infer.thenCall
          case success =>
            intro M inst state mid h
            rewrite (config := {transparency := .default}) [h]
            simp only [bind_ok,uncurry,base]
            rfl
          case failure =>
            intro M inst state reason mid h
            rewrite (config := {transparency := .default}) [h]
            simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
          apply push.thenCall (Checks.pure _)
          · intro M inst state mid h
            rewrite (config := {transparency := .default}) [h]
            simp [uncurry]
          · intro M inst state reason mid h
            rewrite (config := {transparency := .default}) [h]
            simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
        simp only [ResolutionStep,ite_true]
        refine ⟨_,[(Le,Γ,n0)],hs,.cons ⟨hEl,hS',hWF,hn0c,by simp; omega⟩ .nil,?_,?_⟩
        · simp; omega
        rw [scopeA_res_nobody P Γ E Le Be hbo ho2,and_iff_right hnok]
        simp
      | some elem =>
        obtain ⟨E0,hE0,hLE⟩ := ho2
        have hwfE0 : Elem.WF P Γ.definition E0 := hW P Γ Le (.list E0) hWF hLE.1
        have hbc : sc.binders.val.length + 1 ≤ Usize.max := by rw [hS'.2.length_eq]; omega
        obtain ⟨s1,_,hs1d,hs1b⟩ := rkB_push_scope sc (ir.syntax.Ty.Elem elem) hbc
        have child : Checks (fun inst state => inst.child_scope state sc (some (.Elem elem))) s1 := by
          have eq : s1 = ⟨sc.definition,s1.binders⟩ := by cases s1; simp_all only
          rw [eq]
          exact Checks.childScope small hWF hS' hbl _ s1.binders hs1b
        obtain ⟨first,body,hs1⟩ := Checks.resolution queue (b1,s1) (by omega) (by omega)
        have size1 : first.val.length = queue.val.length + 1 := by simp [hs1]
        obtain ⟨out,push,hs⟩ := Checks.resolution first (l,sc) (by omega) (by omega)
        refine ⟨true,out,?_,?_⟩
        · apply check.thenCall
          case success =>
            intro M inst state mid h
            simp only [resolve_at,alloc.vec.Vec.index_slice_index,vec_idx next hit,
              alloc.vec.Vec.index_mut_slice_index,vec_idx_mut next hit,core.mem.swap,uncurry,
              vec_idx it hn',bind_ok,h,core.result.Result.Insts.CoreOpsTry.branch,ite_true,ho]
            rfl
          case failure =>
            intro M inst state reason mid h
            simp [resolve_at,alloc.vec.Vec.index_slice_index,vec_idx next hit,
              alloc.vec.Vec.index_mut_slice_index,vec_idx_mut next hit,core.mem.swap,uncurry,
              vec_idx it hn',h,core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
          apply infer.thenCall
          case success =>
            intro M inst state mid h
            rewrite (config := {transparency := .default}) [h]
            simp only [bind_ok,uncurry,base]
            rfl
          case failure =>
            intro M inst state reason mid h
            rewrite (config := {transparency := .default}) [h]
            simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
          apply child.thenCall
          case success =>
            intro M inst state mid h
            rewrite (config := {transparency := .default}) [h]
            simp only [bind_ok,uncurry]
            rfl
          case failure =>
            intro M inst state reason mid h
            rewrite (config := {transparency := .default}) [h]
            simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
          apply body.thenCall
          case success =>
            intro M inst state mid h
            rewrite (config := {transparency := .default}) [h]
            simp only [bind_ok,uncurry]
            rfl
          case failure =>
            intro M inst state reason mid h
            rewrite (config := {transparency := .default}) [h]
            simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
          apply push.thenCall (Checks.pure _)
          · intro M inst state mid h
            rewrite (config := {transparency := .default}) [h]
            simp [uncurry]
          · intro M inst state reason mid h
            rewrite (config := {transparency := .default}) [h]
            simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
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
        simp only [ResolutionStep,ite_true]
        refine ⟨[(b1,s1),(l,sc)],[(Be,Γ.push (.elem E0),n1),(Le,Γ,n0)],
          by rw [hs,hs1]; simp [queue],?_,?_,?_⟩
        · refine .cons ⟨hEb,hS1,hWF1,hn1c,?_⟩ (.cons ⟨hEl,hS',hWF,hn0c,?_⟩ .nil)
          · show Γ.binders.length + 1 + n1 ≤ N; omega
          · show Γ.binders.length + n0 ≤ N; omega
        · simp; omega
        rw [scopeA_res_list P Γ E Le Be E0 hbo hLE,and_iff_right hnok]
        simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
        tauto

end Lemma.Link
