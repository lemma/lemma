import LemmaCore.Termination

/-!
# The hypotheses of type soundness are satisfiable

A concrete program, primitive implementation and request context meet every
hypothesis of `type_soundness`, so the theorem is not vacuous. The program has one
definition with a number parameter `x` and a boolean result `r = x + 1 > 0`; the
primitives are integer addition and comparison.

The rules of ordered keys and of folds over measures, each with an example: a `sort`
key and the elements of `min` have an ordered type, a pick over measures keeps its
owner or drops it in a literal unit, and the body of a fold over measures is ranked at
its own type.
-/

namespace LemmaCore.Examples

open LemmaCore

def exampleProgram : Program Int Unit where
  defs := [{
    name := "d"
    params := [{ name := "x", kind := .scalar, ty := .scalar (), default := none, preds := [] }]
    results := [{
      name := "r"
      ty := .bool
      body := .op .gt [.op .add [.param 0 0, .lit (.scalar 1)], .lit (.scalar 0)] }]
    providers := [] }]
  implicits := []
  binders := []

def examplePrim : Prim Int Unit where
  apply
    | .add, [.scalar a, .scalar b] => .ok (.scalar (a + b))
    | .gt, [.scalar a, .scalar b] => .ok (.bool (decide (a > b)))
    | _, _ => .computation
  compare
    | .scalar a, .scalar b => some (Ord.compare a b)
    | _, _ => none
  equal
    | .scalar a, .scalar b => some (decide (a = b))
    | _, _ => none
  place s _ := s
  ofNat n := Int.ofNat n
  toNat s := if 0 ≤ s then some s.toNat else none
  fits _ _ := true
  addS a b := some (a + b)
  mulS a b := some (a * b)
  divS a b := if b = 0 then none else some (a / b)
  pos s := decide (0 < s)
  number _ := true

def exampleTyping : PrimTyping Unit where
  opTy o args result :=
    (o = .add ∧ args = [.scalar (), .scalar ()] ∧ result = .scalar ()) ∨
      (o = .gt ∧ args = [.scalar (), .scalar ()] ∧ result = .bool)
  number := ()
  date := ()
  ordered _ := true

def exampleCtx : Ctx Int where
  root := 0
  zone := 0
  now := 0
  effective := 0

theorem example_primSound : PrimSound examplePrim exampleTyping where
  base := by
    intro o tys ty h
    rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> simp [Ty.isBase]
  apply_ne_bug := by
    intro o tys ty vs _ _ _ h
    simp only [examplePrim] at h
    split at h <;> cases h
  apply_ok := by
    intro o tys ty vs v hT hlen _ h
    rcases hT with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [examplePrim] at h
      split at h <;> cases h <;> simp_all [fitsTy, examplePrim]
    · simp only [examplePrim] at h
      split at h <;> cases h <;> simp_all [fitsTy, examplePrim]
  place := fun _ _ _ h => h
  ofNat := fun _ => rfl
  addS := fun _ _ _ _ _ _ => rfl
  mulS := fun _ _ _ _ _ _ => rfl
  divS := fun _ _ _ _ _ _ => rfl
  number := fun _ h => h

theorem example_rootOK : RootOK examplePrim exampleTyping exampleCtx := ⟨rfl, rfl⟩

theorem example_body_typed :
    Typed exampleProgram examplePrim exampleTyping ⟨0, []⟩
      (.op .gt [.op .add [.param 0 0, .lit (.scalar 1)], .lit (.scalar 0)]) .bool := by
  have hx : Typed exampleProgram examplePrim exampleTyping ⟨0, []⟩ (.param 0 0) (.scalar ()) :=
    Typed.param (Γ := ⟨0, []⟩) (d := 0) (i := 0) (dd := exampleProgram.defs[0])
      (pd := exampleProgram.defs[0].params[0]) rfl rfl rfl
  have hone : Typed exampleProgram examplePrim exampleTyping ⟨0, []⟩ (.lit (.scalar 1)) (.scalar ()) :=
    Typed.litScalar rfl
  have hzero : Typed exampleProgram examplePrim exampleTyping ⟨0, []⟩ (.lit (.scalar 0)) (.scalar ()) :=
    Typed.litScalar rfl
  have hadd : Typed exampleProgram examplePrim exampleTyping ⟨0, []⟩
      (.op .add [.param 0 0, .lit (.scalar 1)]) (.scalar ()) := by
    refine Typed.op (tys := [.scalar (), .scalar ()]) rfl ?_ (Or.inl ⟨rfl, rfl, rfl⟩)
    intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl
    · exact hx
    · exact hone
  refine Typed.op (tys := [.scalar (), .scalar ()]) rfl ?_ (Or.inr ⟨rfl, rfl, rfl⟩)
  intro p hp
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with rfl | rfl
  · exact hadd
  · exact hzero

theorem example_wtProgram : WTProgram exampleProgram examplePrim exampleTyping 0 where
  params := by
    intro d dd pd hd hp
    rcases d with _ | d <;> simp [exampleProgram] at hd
    subst hd
    simp at hp
    subst hp
    exact ⟨(fun _ h => by cases h), (fun h => by cases h),
      (fun _ _ h => by rcases h with h | h <;> cases h)⟩
  families := by intro F fam h; simp [exampleProgram] at h
  defaults := by
    intro d dd pd t hd hp ht
    rcases d with _ | d <;> simp [exampleProgram] at hd
    subst hd
    simp at hp
    subst hp
    cases ht
  bounds := by
    intro d dd pd t hd hp ht
    rcases d with _ | d <;> simp [exampleProgram] at hd
    subst hd
    simp at hp
    subst hp
    simp at ht
  results := by
    intro d dd r hd hr
    rcases d with _ | d <;> simp [exampleProgram] at hd
    subst hd
    simp at hr
    subst hr
    exact example_body_typed
  providers := by
    intro d dd g t ty hd hp _
    rcases d with _ | d <;> simp [exampleProgram] at hd
    subst hd
    simp at hp
  now := by intro ty h; simp [exampleProgram] at h
  effective := by intro ty h; simp [exampleProgram] at h
  global := by intro t ty h; simp [exampleProgram] at h
  root := rfl

/-- `type_soundness` applied to the example: the result `r` never vetoes with `bug`
and its value is a boolean, for every request and every fuel. -/
theorem example_sound (σ : Request Int) (n : Nat) :
    OutTy exampleProgram examplePrim exampleTyping 0
      (eval exampleProgram examplePrim exampleCtx σ n
        (instFrame (rootInst exampleProgram examplePrim exampleCtx) exampleProgram.defs[0])
        (.op .gt [.op .add [.param 0 0, .lit (.scalar 1)], .lit (.scalar 0)])).outcome .bool :=
  evaluate_sound exampleProgram examplePrim exampleTyping exampleCtx example_wtProgram
    example_primSound example_rootOK σ n (d := exampleProgram.defs[0]) rfl
    (r := exampleProgram.defs[0].results[0]) (by simp [exampleProgram])

/-! ## Ordered keys and folds over measures -/

section Rules

variable {S K : Type} (P : Program S K) (pr : Prim S K) (T : PrimTyping K)

/-- A `sort` key must have an ordered type: a boolean key is rejected. -/
theorem sort_bool_key_untyped {Γ : TyCtx K} {l : Term S} {b : Nat} {desc : Bool} {ty : Ty K} :
    ¬ Typed P pr T Γ (.sort l b (.lit (.bool true)) desc) ty := by
  intro h
  cases h with
  | sort _ _ hbd hord =>
    cases hbd
    exact hord

/-- `min` and `max` compare values of an ordered type: a `min` of booleans is rejected. -/
theorem min_bool_untyped {Γ : TyCtx K} {l : Term S} {b : Nat} {zero : Option S} {ty : Ty K} :
    ¬ Typed P pr T Γ (.fold .min l b (.lit (.bool true)) zero) ty := by
  intro h
  cases h with
  | fold _ _ hbd hk =>
    cases hbd
    exact hk

/-- A `sort` key of a scalar kind has an ordered kind. -/
theorem sort_scalar_key_ordered {Γ : TyCtx K} {l : Term S} {b : Nat} {desc : Bool} {s : S}
    {ty : Ty K} (h : Typed P pr T Γ (.sort l b (.lit (.scalar s)) desc) ty) :
    ∃ k, pr.fits s k = true ∧ T.ordered k = true := by
  cases h with
  | sort _ _ hbd hord =>
    cases hbd with
    | litScalar hf => exact ⟨_, hf, hord⟩

/-- A `min` or `max` over measures picks with a kept owner or a literal unit, never a
plain or fresh result. -/
theorem pick_plain_untyped {Γ : TyCtx K} {l : Term S} {b : Nat} {body : Term S}
    {zero : Option (Term S)} {ty : Ty K} : ¬ Typed P pr T Γ (.mfold .min l b body .plain zero) ty := by
  intro h
  cases h

/-- A loose `min` over values of origin `several` has no owner and the literal unit `u`;
the kept pick keeps the element's unit and owner. -/
theorem pick_loose_drops_owner (q : S) (F u u0 : Nat) (i : Inst S) :
    mfoldOutcome pr .min (.loose u) [.meas q F u0 (some i)] = .val (.meas q F u none) ∧
      mfoldOutcome pr .min (.keep 0) [.meas q F u0 (some i)] = .val (.meas q F u0 (some i)) := by
  simp [mfoldOutcome, mpick]

/-- The body of a fold over measures is ranked at its own type: a loose `sum` of type
`measure F false` over a binder of sized type `measure F true` is ranked. -/
theorem loose_sum_ranked (Q : Cfg) (F u : Nat) :
    Bnd P Q 0 none [] 2 (.mfold .sum .emptyList 0 (.bound 0) (.loose u) (some (.veto none)))
      (.measure F false : Ty K) :=
  Bnd.mfold (ρl := 1) (te := .measure F true) (tb := .measure F true) (by decide) Bnd.emptyList
    (Bnd.bound (ρb := 1) (row := false) (by simp [RCtx.push, rowList, lookup]) (by decide)) (fun z h => by cases h; exact Bnd.veto)

end Rules

end LemmaCore.Examples
