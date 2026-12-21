module
public import Proofs.Reasons.ScopeLeaf
public import Proofs.Reasons.BodyBinder

/-! `step_scope` and `scope_at` of `engine/src/core/plan/scope_reasons.rs`: the scope that the walk of the
names (`Program.NameStep`) has at the end of a path. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.SC

open Classical

theorem follow_prefix :
    ∀ (ns : List Nat) (j : Nat) (n x : Nd), follow kidsB ns n = some x →
      ∃ z, follow kidsB (ns.take j) n = some z
  | [], j, n, x, h => ⟨n, by simp [follow]⟩
  | i :: ns, 0, n, x, h => ⟨n, by simp [follow]⟩
  | i :: ns, j + 1, n, x, h => by
    simp only [follow] at h
    cases hk : (kidsB n)[i]? with
    | none => rw [hk] at h; simp at h
    | some k =>
      rw [hk] at h
      obtain ⟨z, hz⟩ := follow_prefix ns j k x h
      exact ⟨z, by simp only [List.take_succ_cons, follow, hk, Option.bind_some, hz]⟩

theorem follow_snoc (ns : List Nat) (k : Nat) (n y : Nd) :
    follow kidsB (ns ++ [k]) n = some y ↔
      ∃ z, follow kidsB ns n = some z ∧ (kidsB z)[k]? = some y := by
  rw [follow_append]
  cases h : follow kidsB ns n with
  | none => simp
  | some z => simp [follow]

theorem follow_size :
    ∀ (ns : List Nat) (n x : Nd), follow kidsB ns n = some x → Ann.size x.2.1 ≤ Ann.size n.2.1
  | [], n, x, h => by cases h; exact le_refl _
  | i :: ns, n, x, h => by
    simp only [follow] at h
    cases hk : (kidsB n)[i]? with
    | none => rw [hk] at h; simp at h
    | some k =>
      rw [hk] at h
      have h1 := follow_size ns k x h
      obtain ⟨e, a, b⟩ := n
      obtain ⟨p, pa, c⟩ := k
      obtain ⟨-, h2, -⟩ := (kidsB_getElem? e a b i p pa c).mp hk
      have hm : Ann.size pa ≤ (a.parts.map Ann.size).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? h2))
      have := Lemma.Ir.Typing.Ann.size_eq a
      simp only at h1 ⊢
      omega

/-- The step of the walk of the names from a scope and an expression. -/
noncomputable def nameStepF (P : Program) (k : Nat) : Scope × Expr → Option (Scope × Expr)
  | (Γ, e) =>
    match e.parts[k]?, stepN P Γ e k with
    | some p, some Γ' => some (Γ', p)
    | _, _ => none

theorem nameFollow_snoc (P : Program) :
    ∀ (ns : List Nat) (k : Nat) (Γ : Scope) (e : Expr),
      nameFollow P (ns ++ [k]) Γ e = (nameFollow P ns Γ e).bind (nameStepF P k)
  | [], k, Γ, e => by
    simp only [List.nil_append, nameFollow, Option.bind_some, nameStepF]
    cases e.parts[k]? with
    | none => simp
    | some p =>
      cases stepN P Γ e k with
      | none => simp
      | some Γ' => simp
  | i :: ns, k, Γ, e => by
    simp only [List.cons_append, nameFollow]
    cases e.parts[i]? with
    | none => simp
    | some p =>
      cases stepN P Γ e i with
      | none => simp
      | some Γ' => exact nameFollow_snoc P ns k Γ' p


/-- What `step_scope` gives: no scope where the walk of the names has none, and otherwise the scope
of the part, well formed. -/
def StepPost (P : Program) (Γ : Scope) (e : Expr) (k : Nat) : Option plan.typing.Scope → Prop
  | none => stepN P Γ e k = none
  | some s' => ∃ Γ', stepN P Γ e k = some Γ' ∧ ScopeRep s' Γ' ∧ Γ'.WF P ∧
      Γ'.binders.length ≤ Γ.binders.length + 1 ∧ Γ'.definition = Γ.definition

theorem step_scope_spec (hL : Decide.leastType) {rp : ir.program.Program}
    {members : eval.table.KeyTable} (hidx : KeyTableRep members (onTwo (memberAt rp)))
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations} {s : plan.typing.Scope}
    {Γ : Scope} (env : scopeA_Env rp ra P A s Γ) {i : Nat} {e : Expr} {n : ir.program.Node}
    (hE : ExprRep rp.exprs.nodes.val i e) (hn : rp.exprs.nodes.val[i]? = some n)
    (hfit : ∀ e' ∈ e.parts, scopeA_FitE e') (k : Usize) :
    plan.scope_reasons.step_scope directReports () members rp s n k ⦃ r => ∃ v, r = (.Ok v,()) ∧ StepPost P Γ e k.val v ⦄ := by
  unfold plan.scope_reasons.step_scope
  have hmax := nodeLimit_room
  obtain ⟨o, ho, hmatch⟩ := ExprRep.body_op_rep hE hn
  rw [ho]
  simp only [bind_ok]
  have hplain : ∀ (hs : stepN P Γ e k.val = some Γ),
      (ok ((core.result.Result.Ok (some s) : core.result.Result (Option plan.typing.Scope) eval.storage.Stop),())) ⦃ r =>
        ∃ v, r = (.Ok v,()) ∧ StepPost P Γ e k.val v ⦄ := by
    intro hs
    simp only [spec_ok]
    refine ⟨some s,rfl,?_⟩
    simp only [StepPost]
    exact ⟨Γ, hs, env.rep, env.scopeWF, by omega, rfl⟩
  cases o with
  | none =>
    have hb : e.bodyOp? = none := by
      cases h : e.bodyOp? <;> simp_all
    have hs : stepN P Γ e k.val = some Γ := by simp [stepN, hb]
    exact hplain hs
  | some pr =>
    obtain ⟨l, b1⟩ := pr
    obtain ⟨Le, Be, hbo, hnp2, hEl, hEb⟩ : ∃ Le Be, e.bodyOp? = some (Le, Be) ∧
        nodeParts n = [l.val, b1.val] ∧ ExprRep rp.exprs.nodes.val l.val Le ∧
        ExprRep rp.exprs.nodes.val b1.val Be := by
      cases h : e.bodyOp? with
      | none => simp [h] at hmatch
      | some q =>
        obtain ⟨x, y⟩ := q
        simp [h] at hmatch
        exact ⟨x, y, rfl, hmatch.1, hmatch.2.1, hmatch.2.2⟩
    have hparts := Expr.parts_of_bodyOp hbo
    have hFitL : scopeA_FitE Le := hfit Le (by rw [hparts]; simp)
    by_cases hk : k = 1#usize
    · subst hk
      simp only [↓reduceIte]
      obtain ⟨o1, ho1, hmatch1⟩ := hL rp ra P A (some members) (by intro t ht; cases ht; exact hidx)
        s l Γ Le env.inp env.scopeWF env.rep hEl hFitL env.bl
      change plan.typing.least_in (some members) rp s none l = ok o1 at ho1
      simp only [directReports,plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.infer,
        ho1,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      have hk1 : (1#usize).val = 1 := rfl
      have hsn : stepN P Γ e (1#usize).val = (if h : ∃ E, Typed.LeastElem P Γ Le E then
          some (Γ.push (.elem h.choose)) else none) := by
        simp [stepN, hbo, hk1]
      have hle := rk_list_element_least env.scopeWF o1 hmatch1
      step with hle as ⟨o2, ho2⟩
      cases o2 with
      | none =>
        simp only [spec_ok]
        refine ⟨none,rfl,?_⟩
        simp only [StepPost]
        rw [hsn]
        have : ¬ ∃ E, Typed.LeastElem P Γ Le E := fun ⟨E, hE⟩ => ho2 E hE
        simp [this]
      | some elem =>
          obtain ⟨E0, hE0, hLE⟩ := ho2
          have hwfE0 : Elem.WF P Γ.definition E0 := scopeA_typedWF P Γ Le (.list E0) env.scopeWF hLE.1
          have hbl := env.rep.2.length_eq
          have hbc : s.binders.val.length + 1 ≤ Usize.max := by
            have := env.bl; have hnr := nodeLimit_room; have hnl := nodeLimit_large; omega
          obtain ⟨s1,hs1,hs1d,hs1b⟩ := enter_body_spec s (ir.syntax.Ty.Elem elem) hbc
          simp only [hs1,bind_ok,uncurry,spec_ok]
          refine ⟨some s1,rfl,?_⟩
          simp only [StepPost]
          have hex : ∃ E, Typed.LeastElem P Γ Le E := ⟨E0, hLE⟩
          have hch : hex.choose = E0 :=
            Lemma.Ir.Typing.elemSub_antisymm (hex.choose_spec.2 _ hLE.1) (hLE.2 _ hex.choose_spec.1)
          refine ⟨Γ.push (.elem E0), ?_, ?_, ?_, ?_, ?_⟩
          · rw [hsn]; simp only [hex, ↓reduceDIte, hch]
          · refine ⟨by rw [hs1d]; exact env.rep.1, ?_⟩
            rw [hs1b]
            exact .cons hE0 env.rep.2
          · intro T0 hT0
            simp only [Scope.push, List.mem_cons] at hT0
            rcases hT0 with rfl | hT0
            · exact hwfE0
            · exact env.scopeWF T0 hT0
          · simp [Scope.push]
          · simp [Scope.push]
    · simp only [hk, ↓reduceIte]
      have hk1 : k.val ≠ 1 := fun h => hk (UScalar.eq_of_val_eq h)
      have hs : stepN P Γ e k.val = some Γ := by simp [stepN, hbo, hk1]
      exact hplain hs


theorem fitE_of_follow {a0 : Ann} {e0 : Expr} (hf : Ann.Fits a0 e0) (hsz : Ann.size a0 < nodeLimit)
    {ns : List Nat} {x : Expr} {xa : Ann} {b : Bool}
    (h : follow kidsB ns (e0, a0, false) = some (x, xa, b)) :
    ∀ e' ∈ x.parts, scopeA_FitE e' := by
  intro e' he'
  have hfx := fits_follow hf ns false x xa b h
  have hsx := follow_size ns _ _ h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he'
  obtain ⟨a', ha', hfa⟩ := fits_part hfx hj
  refine ⟨a', hfa, ?_⟩
  have hm : Ann.size a' ≤ (xa.parts.map Ann.size).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? ha'))
  have := Lemma.Ir.Typing.Ann.size_eq xa
  simp only at hsx
  omega

/-- The loop of `scope_at`. -/
theorem scope_at_loop_spec (hL : Decide.leastType) {rp : ir.program.Program}
    {members : eval.table.KeyTable} (hidx : KeyTableRep members (onTwo (memberAt rp)))
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (e0 : Expr) (hHE : P.HasExpr e0) (a0 : Ann) (dl : Nat)
    (ns : List Nat) (path : Slice Usize) (hpath : List.Forall₂ NatRep path.val ns)
    (hfit0 : Ann.Fits a0 e0) (hsz : Ann.size a0 < nodeLimit) (hnl : ns.length < nodeLimit)
    (xe : Nd) (hfull : follow kidsB ns (e0, a0, false) = some xe)
    (sc : Option plan.typing.Scope) (cur i : Usize) (hi : i.val ≤ ns.length)
    (hinv : ∃ x xa b, follow kidsB (ns.take i.val) (e0, a0, false) = some (x, xa, b) ∧
      ExprRep rp.exprs.nodes.val cur.val x ∧
      match sc with
      | none => nameFollow P (ns.take i.val) ⟨dl, []⟩ e0 = none
      | some s => ∃ Γ, nameFollow P (ns.take i.val) ⟨dl, []⟩ e0 = some (Γ, x) ∧ ScopeRep s Γ ∧
          Γ.WF P ∧ Γ.binders.length ≤ i.val) :
    plan.scope_reasons.scope_at_loop directReports () members rp path sc cur i ⦃ r =>
      ∃ v, r = (.Ok v,()) ∧ match v with
      | none => nameFollow P ns ⟨dl, []⟩ e0 = none
      | some s => ∃ Γ x, nameFollow P ns ⟨dl, []⟩ e0 = some (Γ, x) ∧ ScopeRep s Γ ∧ Γ.WF P ∧
          Γ.binders.length ≤ ns.length ⦄ := by
  unfold plan.scope_reasons.scope_at_loop plan.scope_reasons.scope_at_loop.body
  have hplen := hpath.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : Unit × Option plan.typing.Scope × Usize × Usize) => ns.length - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ ns.length ∧ ∃ x xa b,
      follow kidsB (ns.take q.2.2.2.val) (e0, a0, false) = some (x, xa, b) ∧
      ExprRep rp.exprs.nodes.val q.2.2.1.val x ∧
      match q.2.1 with
      | none => nameFollow P (ns.take q.2.2.2.val) ⟨dl, []⟩ e0 = none
      | some s => ∃ Γ, nameFollow P (ns.take q.2.2.2.val) ⟨dl, []⟩ e0 = some (Γ, x) ∧
          ScopeRep s Γ ∧ Γ.WF P ∧ Γ.binders.length ≤ q.2.2.2.val)
  · rintro ⟨⟨⟩, sc1, cur1, i1⟩ ⟨hi1, x, xa, b, hfx, hEx, hsc⟩
    simp only at hi1 hfx hEx hsc ⊢
    by_cases hlt : i1.val < ns.length
    · have hlt' : i1 < Slice.len path := (slice_len_lt path i1).mpr (by omega)
      simp only [hlt', ↓reduceIte]
      obtain ⟨n, hn⟩ := Lemma.Link.ExprRep.node hEx
      simp only [alloc.vec.Vec.index_slice_index]
      rw [vec_idx cur1 hn]
      simp only [bind_ok]
      obtain ⟨k, hk⟩ : ∃ k, ns[i1.val]? = some k := ⟨ns[i1.val], List.getElem?_eq_getElem hlt⟩
      obtain ⟨pi, hpi, hpirep⟩ := forall₂_getElem?' hpath hk
      have hkv : pi.val = k := hpirep.1
      -- the node that the step goes to
      obtain ⟨z, hz⟩ := follow_prefix ns (i1.val + 1) _ _ hfull
      have htake : ns.take (i1.val + 1) = ns.take i1.val ++ [k] := by
        rw [List.take_add_one, hk]; rfl
      rw [htake, follow_snoc] at hz
      obtain ⟨z0, hz0, hkid⟩ := hz
      rw [hfx] at hz0
      cases hz0
      obtain ⟨x', xa', b'⟩ := z
      obtain ⟨hx1, hx2, hx3⟩ := (kidsB_getElem? x xa b k x' xa' b').mp hkid
      have hsubx : x.Sub e0 := follow_sub _ _ _ hfx
      have hHEx : P.HasExpr x := hasExpr_of_sub hHE hsubx
      have hpl : x.parts.length ≤ Usize.max := hasExpr_parts_le hin.2.2.2.2.1 hHEx
      have hPR := ExprRep.parts_rep hEx hn
      have hnlen : (nodeParts n).length ≤ Usize.max := by rw [hPR.length_eq]; exact hpl
      obtain ⟨vp, _, hids⟩ := node_parts_ids n hnlen
      have hrel := forall₂_ids_parts hids hPR
      obtain ⟨w, hw, hwrep⟩ := forall₂_getElem?' hrel hx1
      have hsfit : ∀ e' ∈ x.parts, scopeA_FitE e' := fitE_of_follow hfit0 hsz hfx
      -- the scope of the part
      have hnf : nameFollow P (ns.take i1.val ++ [k]) ⟨dl, []⟩ e0 =
          (nameFollow P (ns.take i1.val) ⟨dl, []⟩ e0).bind (nameStepF P k) :=
        nameFollow_snoc P _ k _ _
      have hkvi : (↑pi : Nat) = k := hkv
      have hslice : Slice.index_usize path i1 = ok pi := slice_at i1 hpi
      have hw' : vp.val[pi.val]? = some w := by rw [hkv]; exact hw
      have hi3 : i1.val + 1 ≤ ns.length := by omega
      have hfol : follow kidsB (ns.take (i1.val + 1)) (e0, a0, false) = some (x', xa', b') := by
        rw [htake]; exact (follow_snoc _ _ _ _).mpr ⟨_, hfx, hkid⟩
      cases sc1 with
      | none =>
        dsimp only
        rw [hslice]
        simp only [bind_ok]
        rw [operand_read hids pi hw']
        simp only [bind_ok]
        step as ⟨i3, hi3'⟩
        rw [hi3']
        refine ⟨by omega, ⟨x', xa', b', hfol, hwrep, ?_⟩, by omega⟩
        rw [htake, hnf, hsc]; rfl
      | some s1 =>
        dsimp only
        rw [hslice]
        obtain ⟨Γ, hΓ, hrep, hwf, hbl⟩ := hsc
        have env : scopeA_Env rp ra P A s1 Γ := ⟨hin, hwf, hrep, by have hnr := nodeLimit_room; have hnl := nodeLimit_large; omega⟩
        step with step_scope_spec hL hidx env hEx hn hsfit pi as ⟨res, r1, returned, hr1⟩
        simp only [returned,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
        rw [operand_read hids pi hw']
        simp only [bind_ok]
        step as ⟨i3, hi3'⟩
        rw [hi3']
        have hnfk : nameFollow P (ns.take i1.val ++ [k]) ⟨dl, []⟩ e0 = nameStepF P k (Γ, x) := by
          rw [hnf, hΓ]; rfl
        cases r1 with
        | none =>
          simp only [StepPost, hkv] at hr1
          refine ⟨by omega, ⟨x', xa', b', hfol, hwrep, ?_⟩, by omega⟩
          rw [htake, hnfk]
          simp [nameStepF, hx1, hr1]
        | some s' =>
          simp only [StepPost, hkv] at hr1
          obtain ⟨Γ', hst, hrep', hwf', hbl', -⟩ := hr1
          refine ⟨by omega, ⟨x', xa', b', hfol, hwrep, Γ', ?_, hrep', hwf', by omega⟩, by omega⟩
          rw [htake, hnfk]
          simp [nameStepF, hx1, hst]
    · have hlt' : ¬ i1 < Slice.len path := fun h => hlt (by
        have := (slice_len_lt path i1).mp h; omega)
      simp only [hlt', ↓reduceIte, spec_ok]
      have hie : i1.val = ns.length := by omega
      refine ⟨sc1,rfl,?_⟩
      rw [hie, List.take_length] at hsc
      cases sc1 with
      | none => exact hsc
      | some s =>
        obtain ⟨Γ, h1, h2, h3, h4⟩ := hsc
        exact ⟨Γ, x, h1, h2, h3, by omega⟩
  · exact ⟨hi, hinv⟩


/-- `scope_at`: the scope of the walk of the names at the end of a path of the walk of the evidence. -/
theorem scope_at_spec (hL : Decide.leastType) {rp : ir.program.Program}
    {members : eval.table.KeyTable} (hidx : KeyTableRep members (onTwo (memberAt rp)))
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (e0 : Expr) (hHE : P.HasExpr e0) (a0 : Ann) (d : Usize)
    (dl : Nat) (hd : NatRep d dl) (expr : Usize) (hE : ExprRep rp.exprs.nodes.val expr.val e0)
    (ns : List Nat) (path : Slice Usize) (hpath : List.Forall₂ NatRep path.val ns)
    (hfit0 : Ann.Fits a0 e0) (hsz : Ann.size a0 < nodeLimit) (hnl : ns.length < nodeLimit)
    (xe : Nd) (hfull : follow kidsB ns (e0, a0, false) = some xe) :
    plan.scope_reasons.scope_at directReports () members rp d expr path ⦃ r =>
      ∃ v, r = (.Ok v,()) ∧ match v with
      | none => nameFollow P ns ⟨dl, []⟩ e0 = none
      | some s => ∃ Γ x, nameFollow P ns ⟨dl, []⟩ e0 = some (Γ, x) ∧ ScopeRep s Γ ∧ Γ.WF P ∧
          Γ.binders.length ≤ ns.length ⦄ := by
  unfold plan.scope_reasons.scope_at
  refine scope_at_loop_spec hL hidx hin e0 hHE a0 dl ns path hpath hfit0 hsz hnl xe hfull _ expr 0#usize
    (by simp) ⟨e0, a0, false, by simp [follow], hE, ?_⟩
  refine ⟨⟨dl, []⟩, by simp [nameFollow], ⟨hd, ?_⟩, fun T hT => absurd hT (by simp), by simp⟩
  simp [alloc.vec.Vec.new]

end Lemma.Link.SC
