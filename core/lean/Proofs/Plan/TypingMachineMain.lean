module
public import Proofs.Plan.TypingMachineLoop

/-! `Typer::least`, `Typer::new`, `Typer::scope_of`, `least_type` and `typed_as`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs Lemma.Ir.Typing

namespace Lemma.Link

theorem tm_usize_max_64 (hp : Lemma.Ir.Platform64) : Usize.max = 2 ^ 64 - 1 := by
  have h : System.Platform.numBits = 64 := hp
  have h2 : UScalarTy.Usize.numBits = 64 := h
  simp [Usize.max, Usize.numBits, h2]

/-- The loop of `Typer::least`. -/
theorem tm_loop (Nd : TMNeeds) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A) {D : Nat} {e0 : Expr}
    {bs0 : List Ty} {a : Ann} (hctx : TMCtx e0 bs0 a) (self : plan.typing.Typer)
    (stack : alloc.vec.Vec plan.typing.Frame)
    (top : Usize) (answer : Option ir.syntax.Ty)
    (hinv : TMInv rp P D e0 bs0 (self, stack, top, answer)) :
    Spec' (plan.typing.Typer.least_loop self rp stack top answer)
      (fun y => TyperOk rp P D y.2 ∧ TMRes P ⟨D, bs0⟩ e0 y.1) := by
  unfold plan.typing.Typer.least_loop
  apply loop_spec' (measure := TMMeasure) (inv := TMInv rp P D e0 bs0)
    (post := fun y : Option ir.syntax.Ty × plan.typing.Typer =>
      TyperOk rp P D y.2 ∧ TMRes P ⟨D, bs0⟩ e0 y.1)
  · rintro ⟨self1, stack1, top1, answer1⟩ hinv1
    refine Spec'.mono (tm_body Nd hI hctx self1 stack1 top1 answer1 hinv1) ?_
    intro r hr
    cases r with
    | done y => exact hr
    | cont x' => exact hr
  · exact hinv

/-- `Typer::least`: the least type of an expression in a scope, or none. -/
theorem tm_least (Nd : TMNeeds) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A) {D : Nat} {a : Ann}
    (self : plan.typing.Typer) (scope expr : Usize) {e : Expr} {bs : List Ty}
    (hctx : TMCtx e bs a) (hT : TyperOk rp P D self) (hcnt : TMScCnt P D e bs self.scopes.val)
    (hd : TMMemoDist self) (he : ExprRep rp.exprs.nodes.val expr.val e)
    (hs : ScopeIdRep self.scopes.val scope.val bs) :
    Spec' (plan.typing.Typer.least self rp scope expr)
      (fun r => TyperOk rp P D r.2 ∧ TMRes P ⟨D, bs⟩ e r.1) := by
  unfold plan.typing.Typer.least
  obtain ⟨o, ho, hmo, hmiss⟩ := tm_recall Nd.types.cloneTy self expr scope hT he.lt
  rw [ho]
  simp only [Std.bind_ok]
  cases o with
  | none =>
    refine Spec'.bind (tm_frame (P := P) (D := D) (scopes := self.scopes.val) self expr scope he hs
      (room_parts (P := P) (D := D) (e' := e) (bs' := bs) hctx ⟨[], by simp [walk]⟩)) ?_
    rintro f ⟨hfe, hfs, hfk, hff, hf⟩
    have hnew : (alloc.vec.Vec.new plan.typing.Frame).val = [] := by simp
    refine Spec'.bind (Spec'.push (alloc.vec.Vec.new plan.typing.Frame) f
      (by rw [hnew]; have := hctx.big; simp; omega)) ?_
    intro stack hstack
    rw [hnew] at hstack
    simp only [List.nil_append] at hstack
    refine tm_loop Nd hI hctx self stack 1#usize none ?_
    refine ⟨hT, hcnt, hd, Or.inr ⟨[f], e, bs, [], .one hf, ⟨List.pairwise_singleton _ _, ?_⟩,
      by simp [hstack], by simp⟩⟩
    intro g hg row hrow en hen
    simp only [List.mem_singleton] at hg
    subst hg
    rw [hfe] at hrow
    rw [hfs]
    exact hmiss rfl row hrow en hen
  | some r =>
    refine Spec'.of_ok ⟨hT, hmo r rfl e bs he hs⟩

/-- `Typer::new`: an empty typer. -/
theorem tm_new (rp : ir.program.Program) (definition : Usize) :
    ∃ typer : plan.typing.Typer, plan.typing.Typer.new rp definition = ok typer ∧
      typer.definition = definition ∧ typer.scopes.val = [] ∧
      typer.memo.val.length = rp.exprs.nodes.val.length ∧
      ∀ row ∈ typer.memo.val, row.val = [] := by
  apply spec_ex
  unfold plan.typing.Typer.new plan.typing.Typer.new_loop alloc.vec.Vec.with_capacity
  dsimp only
  have hloop : (loop (fun (q : alloc.vec.Vec (alloc.vec.Vec (Usize × Option ir.syntax.Ty)) ×
          Usize) => plan.typing.Typer.new_loop.body rp.exprs.nodes q.1 q.2)
        (alloc.vec.Vec.new (alloc.vec.Vec (Usize × Option ir.syntax.Ty)), 0#usize)) ⦃
      memo => memo.val.length = rp.exprs.nodes.val.length ∧ ∀ row ∈ memo.val, row.val = [] ⦄ := by
    apply loop.spec_decr_nat
      (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (Usize × Option ir.syntax.Ty)) × Usize) =>
        rp.exprs.nodes.val.length - q.2.val)
      (inv := fun q => q.2.val ≤ rp.exprs.nodes.val.length ∧ q.1.val.length = q.2.val ∧
        ∀ row ∈ q.1.val, row.val = [])
    · rintro ⟨memo, i⟩ ⟨hi, hl, hrows⟩
      simp only at hi hl hrows ⊢
      unfold plan.typing.Typer.new_loop.body
      by_cases hc : i < alloc.vec.Vec.len rp.exprs.nodes
      · simp only [hc, ↓reduceIte]
        have hc' : i.val < rp.exprs.nodes.val.length := by
          have h1 : i.val < (alloc.vec.Vec.len rp.exprs.nodes).val := hc
          rwa [Aeneas.Std.alloc.vec.Vec.len_val] at h1
        have hroom : memo.val.length < Usize.max := by
          have h2 : rp.exprs.nodes.val.length ≤ Usize.max := rp.exprs.nodes.property
          exact lt_of_lt_of_le (by omega) h2
        step as ⟨memo1, hmemo1⟩
        step as ⟨i2, hi2⟩
        refine ⟨by omega, by rw [hmemo1]; simp; omega, ?_, by omega⟩
        intro row hrow
        rw [hmemo1] at hrow
        simp only [List.mem_append, List.mem_singleton] at hrow
        rcases hrow with h | rfl
        · exact hrows row h
        · simp
      · simp only [hc, ↓reduceIte, spec_ok]
        have hc' : rp.exprs.nodes.val.length ≤ i.val := by
          have h1 : ¬ i.val < (alloc.vec.Vec.len rp.exprs.nodes).val := hc
          rw [Aeneas.Std.alloc.vec.Vec.len_val] at h1
          have h2 : ¬ i.val < rp.exprs.nodes.val.length := h1
          omega
        exact ⟨by omega, hrows⟩
    · exact ⟨by simp, by simp, by simp⟩
  obtain ⟨memo, hm, hq⟩ := spec_ex hloop
  rw [hm]
  simp only [Std.bind_ok, spec_ok]
  exact ⟨trivial, by simp, hq.1, hq.2⟩

/-- `Typer::scope_of`: the id of the scope of some binders. -/
theorem tm_scope_of (N : TypesNeeds) {rp : ir.program.Program} {P : Program} {D : Nat}
    {e0 : Expr} (self : plan.typing.Typer) (binders : Slice ir.syntax.Ty) {bsL : List Ty}
    (hT : TyperOk rp P D self) (hcnt : TMScCnt P D e0 bsL self.scopes.val)
    (hr : List.Forall₂ TyRep binders.val bsL) (hwf : ∀ T ∈ bsL, Ty.WF P D T)
    (hroom : self.scopes.val.length + bsL.length + 2 < Usize.max) :
    Spec' (plan.typing.Typer.scope_of self binders) (fun r =>
      TyperOk rp P D r.2 ∧ TMScCnt P D e0 bsL r.2.scopes.val ∧ r.2.memo = self.memo ∧
      ScopeIdRep r.2.scopes.val r.1.val bsL) := by
  have hlen : binders.val.length = bsL.length := hr.length_eq
  unfold plan.typing.Typer.scope_of plan.typing.Typer.scope_of_loop
  apply loop_spec'
    (measure := fun (q : plan.typing.Typer × Usize × Usize) => q.2.2.val)
    (inv := fun q => TyperOk rp P D q.1 ∧ TMScCnt P D e0 bsL q.1.scopes.val ∧
      q.1.memo = self.memo ∧ ScopeIdRep q.1.scopes.val q.2.1.val (bsL.drop q.2.2.val) ∧
      q.2.2.val ≤ binders.val.length ∧
      q.1.scopes.val.length + q.2.2.val ≤ self.scopes.val.length + bsL.length)
    (post := fun y : Usize × plan.typing.Typer => TyperOk rp P D y.2 ∧
      TMScCnt P D e0 bsL y.2.scopes.val ∧ y.2.memo = self.memo ∧
      ScopeIdRep y.2.scopes.val y.1.val bsL)
  · rintro ⟨self1, id, i⟩ ⟨hT1, hc1, hm1, hid, hi, hl1⟩
    simp only at hT1 hc1 hm1 hid hi hl1 ⊢
    unfold plan.typing.Typer.scope_of_loop.body
    by_cases hc : i > 0#usize
    · simp only [hc, ↓reduceIte]
      have hpos : 0 < i.val := by scalar_tac
      sstep i1 hi1
      have hi1' : i1.val < binders.val.length := by omega
      sstep t ht
      have hrel := forall₂_getElem hr hi1' (by omega)
      have hrep : TyRep t bsL[i1.val] := by rw [ht]; exact hrel
      obtain ⟨t1, ht1, hrep1⟩ := N.cloneTy t _ hrep
      rw [ht1]
      simp only [Std.bind_ok]
      have hdrop : bsL.drop i1.val = bsL[i1.val] :: bsL.drop i.val := by
        rw [List.drop_eq_getElem_cons (by omega)]
        congr 2
        omega
      have hfun : ∀ T', TyRep t1 T' → T' = bsL[i1.val] := fun T' hT' => TMFun.tyRep_fun hT' hrep1
      refine Spec'.bind (tm_push N.sameTy self1 id t1 hT1 hid hrep1
        (hwf _ (List.getElem_mem (by omega))) hfun (by omega) hc1
        (.inl ⟨i1.val, by omega, hdrop.symm⟩)) ?_
      rintro ⟨id1, self2⟩ ⟨hg, hm, hd, hidn, hT', hc', hl'⟩
      have hl'' : self2.scopes.val.length ≤ self1.scopes.val.length + 1 := hl'
      refine Spec'.of_ok ⟨⟨hT', hc', by rw [hm, hm1], ?_, ?_, ?_⟩, ?_⟩
      · show ScopeIdRep _ id1.val (bsL.drop i1.val)
        rw [hdrop]
        exact hidn
      · show i1.val ≤ _
        omega
      · show self2.scopes.val.length + i1.val ≤ _
        omega
      · show i1.val < i.val
        omega
    · simp only [hc, ↓reduceIte]
      refine Spec'.of_ok ⟨hT1, hc1, hm1, ?_⟩
      have h0 : i.val = 0 := by
        have : ¬ (0 < i.val) := fun h => hc (by scalar_tac)
        omega
      rw [h0, List.drop_zero] at hid
      exact hid
  · refine ⟨hT, hcnt, rfl, ?_, by simp, ?_⟩
    · have h1 : (Slice.len binders).val = bsL.length := by simp [Slice.len, hlen]
      rw [h1, List.drop_length]
      exact ScopeIdRep.nil
    · have h1 : (Slice.len binders).val = bsL.length := by simp [Slice.len, hlen]
      show self.scopes.val.length + (Slice.len binders).val ≤ _
      omega

/-- The typer of a scope: a new typer and the id of the binders. -/
theorem tm_start (N : TypesNeeds) {rp : ir.program.Program} {P : Program} {e0 : Expr}
    (s : plan.typing.Scope) {Γ : Scope} (hΓ : Scope.WF P Γ) (hs : ScopeRep s Γ)
    (hblen : Γ.binders.length < nameLimit) (hbig : 2 ^ 34 ≤ Usize.max) :
    ∃ typer, plan.typing.Typer.new rp s.definition = ok typer ∧
      Spec' (plan.typing.Typer.scope_of typer (alloc.vec.Vec.deref s.binders)) (fun r =>
        TyperOk rp P Γ.definition r.2 ∧ TMScCnt P Γ.definition e0 Γ.binders r.2.scopes.val ∧
        TMMemoDist r.2 ∧ ScopeIdRep r.2.scopes.val r.1.val Γ.binders) := by
  obtain ⟨typer, hnew, hdef, hsc, hml, hrows⟩ := tm_new rp s.definition
  refine ⟨typer, hnew, ?_⟩
  have hT : TyperOk rp P Γ.definition typer := by
    refine ⟨by rw [hdef]; exact hs.1, ?_, ⟨hml, ?_⟩⟩
    · intro i n hn
      rw [hsc] at hn
      simp at hn
    · intro x row hrow s' r hr
      have := hrows row (List.mem_of_getElem? hrow)
      rw [this] at hr
      simp at hr
  have hcnt : TMScCnt P Γ.definition e0 Γ.binders typer.scopes.val :=
    ⟨fun i j n m hn => by rw [hsc] at hn; simp at hn,
     fun i n hn => by rw [hsc] at hn; simp at hn⟩
  have hroom : typer.scopes.val.length + Γ.binders.length + 2 < Usize.max := by
    rw [hsc]
    unfold nameLimit at hblen
    simp
    omega
  refine Spec'.mono (tm_scope_of N typer (alloc.vec.Vec.deref s.binders) hT hcnt
    (by rw [deref_val]; exact hs.2) hΓ hroom) ?_
  rintro ⟨root, typer1⟩ ⟨hT1, hc1, hm1, hid⟩
  refine ⟨hT1, hc1, ?_, hid⟩
  intro x row hrow
  have hrow' : typer.memo.val[x]? = some row := by rw [← hm1]; exact hrow
  have := hrows row (List.mem_of_getElem? hrow')
  rw [this]
  simp

/-- `least_type`. -/
theorem tm_least_type (Nd : TMNeeds) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A) (s : plan.typing.Scope)
    (expr : Usize) {Γ : Scope} {e : Expr} (hΓ : Scope.WF P Γ) (hs : ScopeRep s Γ)
    (he : ExprRep rp.exprs.nodes.val expr.val e) (hsize : ∃ a : Ann, Ann.Fits a e ∧ a.size < nameLimit)
    (hblen : Γ.binders.length < nameLimit) :
    Spec' (plan.typing.least_type rp s expr) (fun o =>
      match o with
      | some t => ∃ T, TyRep t T ∧ Typed.Least P Γ e T
      | none => ∀ T, ¬ Typed P Γ e T) := by
  obtain ⟨a, hfit, hasz⟩ := hsize
  have hp64 : Lemma.Ir.Platform64 := hI.2.2.2.2.1.1
  have hbig : 2 ^ 34 ≤ Usize.max := by rw [tm_usize_max_64 hp64]; omega
  have hctx : TMCtx e Γ.binders a := ⟨hfit, hasz, hblen, hbig⟩
  obtain ⟨typer, hnew, hso⟩ := tm_start Nd.types (rp := rp) (e0 := e) s hΓ hs hblen hbig
  unfold plan.typing.least_type
  rw [hnew]
  simp only [Std.bind_ok]
  refine Spec'.bind hso ?_
  rintro ⟨root, typer1⟩ ⟨hT1, hc1, hd1, hid⟩
  refine Spec'.bind (tm_least Nd hI typer1 root expr hctx hT1 hc1 hd1 he hid) ?_
  rintro ⟨o, typer2⟩ ⟨hT2, hres⟩
  refine Spec'.of_ok ?_
  cases o with
  | none => exact hres
  | some t => exact hres

/-- `typed_as`. -/
theorem tm_typed_as (Nd : TMNeeds) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A) (s : plan.typing.Scope)
    (expr : Usize) (ty : ir.syntax.Ty) {Γ : Scope} {e : Expr} {T : Ty} (hΓ : Scope.WF P Γ)
    (hs : ScopeRep s Γ) (he : ExprRep rp.exprs.nodes.val expr.val e) (hty : TyRep ty T)
    (hsize : ∃ a : Ann, Ann.Fits a e ∧ a.size < nameLimit) (hblen : Γ.binders.length < nameLimit) :
    Spec' (plan.typing.typed_as rp s expr ty) (fun b => b = true ↔ Typed P Γ e T) := by
  obtain ⟨a, hfit, hasz⟩ := hsize
  have hp64 : Lemma.Ir.Platform64 := hI.2.2.2.2.1.1
  have hbig : 2 ^ 34 ≤ Usize.max := by rw [tm_usize_max_64 hp64]; omega
  have hctx : TMCtx e Γ.binders a := ⟨hfit, hasz, hblen, hbig⟩
  obtain ⟨typer, hnew, hso⟩ := tm_start Nd.types (rp := rp) (e0 := e) s hΓ hs hblen hbig
  unfold plan.typing.typed_as
  rw [hnew]
  simp only [Std.bind_ok]
  refine Spec'.bind hso ?_
  rintro ⟨root, typer1⟩ ⟨hT1, hc1, hd1, hid⟩
  have hinner : Spec' (plan.typing.Typer.typed_as typer1 rp root expr ty)
      (fun r => r.1 = true ↔ Typed P Γ e T) := by
    unfold plan.typing.Typer.typed_as
    refine Spec'.bind (tm_least Nd hI typer1 root expr hctx hT1 hc1 hd1 he hid) ?_
    rintro ⟨o, typer2⟩ ⟨hT2, hres⟩
    cases o with
    | none =>
      refine Spec'.of_ok ?_
      show false = true ↔ _
      constructor
      · intro h; cases h
      · intro hT; exact absurd hT (hres T)
    | some l =>
      obtain ⟨L, hL, hLeast⟩ := hres
      obtain ⟨b, hb, hbi⟩ := Nd.check rp ra P A typer2 l ty L T Γ.definition hI hT2.1 hL hty
      show Spec' (Std.bind (plan.typing.Typer.check typer2 rp l ty) (fun b => ok (b, typer2))) _
      rw [hb]
      simp only [Std.bind_ok]
      refine Spec'.of_ok ?_
      show b = true ↔ _
      rw [hbi, Typing.typedOfLeast_proof P Γ e L T hΓ hLeast]
  show Spec' (Std.bind (plan.typing.Typer.typed_as typer1 rp root expr ty) (fun r => ok r.1)) _
  refine Spec'.bind hinner ?_
  intro r hr
  exact Spec'.of_ok hr

/-! ## The statements of `Specification/Link/Plan.lean` -/

theorem leastType_proof (Nd : TMNeeds) : Decide.leastType := by
  intro rp ra P A s expr Γ e hI hΓ hs he hsize hblen
  exact tm_least_type Nd hI s expr hΓ hs he hsize hblen

theorem typedAs_proof (Nd : TMNeeds) : Decide.typedAs := by
  intro rp ra P A s expr ty Γ e T hI hΓ hs he hty hsize hblen
  exact tm_typed_as Nd hI s expr ty hΓ hs he hty hsize hblen

end Lemma.Link
