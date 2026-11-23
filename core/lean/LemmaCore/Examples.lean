import LemmaCore.Termination
import LemmaCore.Origin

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

A program with a range of measures in a dynamic family (`shopRangeProgram`), well typed and
evaluated on concrete requests, and the rules of ranges of measures, each with an example:
ranges are not ordered keys, a range and a membership test are of one family, `lower` and
`upper` read only ranges, no primitive takes a range, request values of the wrong shape are
bad requests, and spans are typed as conversions.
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

/-! ## Ranges of measures in a dynamic family

`shop` prices in a family of two units: unit `0` with the literal scale 1, and the shop's
own unit `1`, scaled by its parameter `rate`, so the family is dynamic and `shop` owns it.
Its parameter `allowance` is a range of that family. Its results: `band`, the range from
20 to 10 of unit 1 (written high end first, so construction swaps the ends); `inside`,
whether 15 of unit 1 lies in `band`; `allowanceLow`, the lower end of `allowance`; `total`,
the loose sum of 20 of unit 1 and 5 of unit 0, in the literal unit 0 without an owner.
`order` applies `shop` with `rate = 3` and the range literal from 4 to 1 of unit 1 for
`allowance`, sized by the instance it binds (`CORE.md` 6.3), and reads `allowanceLow`. -/

section Ranges

def shopRangeProgram : Program Int Unit where
  defs := [{
    name := "shop"
    params := [
      { name := "rate", kind := .scalar, ty := .scalar (), default := none, preds := [] },
      { name := "allowance", kind := .scalar, ty := .mrange 0 true, default := none, preds := [] }]
    results := [
      { name := "band", ty := .mrange 0 true,
        body := .mop .rangeOf [.measLit 20 0 1 .self none, .measLit 10 0 1 .self none] .range none },
      { name := "inside", ty := .bool,
        body := .mop .inRange [.measLit 15 0 1 .self none, .result 0 0] .member none },
      { name := "allowanceLow", ty := .measure 0 true,
        body := .mop .lower [.param 0 1] (.bound false) none },
      { name := "total", ty := .measure 0 false,
        body := .mop .add [.measLit 20 0 1 .self none, .measLit 5 0 0 .static none] (.loose 0) none }]
    providers := [] }, {
    name := "order"
    params := []
    results := [
      { name := "s", ty := .inst [0],
        body := .apply 0 "s" [(0, .lit (.scalar 3)),
          (1, .mop .rangeOf [.measLit 4 0 1 .callee none, .measLit 1 0 1 .callee none] .range none)] [] },
      { name := "low", ty := .measure 0 true, body := .project (.result 1 0) "allowanceLow" }]
    providers := [] }]
  implicits := []
  binders := []
  families := [{ owner := 0, units := [.lit 1, .term (.param 0 0)] }]

/-- `shop` as the root, under a request with `rate = 2` and `allowance` from 30 of unit 0
to 5 of unit 1. -/
def shopCtx : Ctx Int := { exampleCtx with root := 0 }

def shopRequest : Request Int := fun k =>
  if k = ["rate"] then some (.value (.scalar 2))
  else if k = ["allowance"] then some (.mrange 30 0 5 1)
  else none

def shopFrame : Frame Int :=
  instFrame (rootInst shopRangeProgram examplePrim shopCtx) shopRangeProgram.defs[0]

/-- `band`: 20 and 10 of unit 1 are 40 and 20 at `rate = 2`, stored in order, both owned
by the shop. -/
theorem shop_band :
    (eval shopRangeProgram examplePrim shopCtx shopRequest 10 shopFrame (.result 0 0)).outcome =
      .val (.mrange (.meas 20 0 1 (some shopFrame.inst)) (.meas 40 0 1 (some shopFrame.inst))) := by
  rfl

/-- `inside`: 15 of unit 1 is 30, at or above 20 and below 40. -/
theorem shop_inside :
    (eval shopRangeProgram examplePrim shopCtx shopRequest 10 shopFrame (.result 0 1)).outcome =
      .val (.bool true) := by
  rfl

/-- `allowanceLow`: the request range from 30 of unit 0 to 5 of unit 1 (10 at `rate = 2`) is
read in order, so its lower end is 5 of unit 1 (`ranges-design` D5). -/
theorem shop_allowanceLow :
    (eval shopRangeProgram examplePrim shopCtx shopRequest 10 shopFrame (.result 0 2)).outcome =
      .val (.meas 10 0 1 (some shopFrame.inst)) := by
  rfl

/-- A request value for `allowance` that is not a range of its family is a bad request: a
single measure, a scalar, or a range with a unit outside the family. -/
theorem shop_allowance_bad (v : ReqVal Int)
    (hv : v = .measure 5 1 ∨ v = .value (.scalar 3) ∨ v = .mrange 30 0 5 2) :
    (eval shopRangeProgram examplePrim shopCtx
      (fun k => if k = ["rate"] then some (.value (.scalar 2))
        else if k = ["allowance"] then some v else none) 10 shopFrame (.result 0 2)).outcome =
      .veto (.badRequest ["allowance"]) := by
  rcases hv with rfl | rfl | rfl <;> rfl

/-- `order` as the root. -/
def orderCtx : Ctx Int := { exampleCtx with root := 1 }

def orderFrame : Frame Int :=
  instFrame (rootInst shopRangeProgram examplePrim orderCtx) shopRangeProgram.defs[1]

/-- `low`: the range literal from 4 to 1 of unit 1 is sized by the instance it binds, whose
`rate` is 3: its lower end is 3, owned by that instance (`ranges-design` D4). -/
theorem order_low : ∃ i, (eval shopRangeProgram examplePrim orderCtx (fun _ => none) 10
    orderFrame (.result 1 1)).outcome = .val (.meas 3 0 1 (some i)) ∧ i.def_ = 0 :=
  ⟨_, rfl, rfl⟩

theorem shopRange_params (d : Nat) (dd : Def Int Unit) (pd : ParamDecl Int Unit)
    (hd : shopRangeProgram.defs[d]? = some dd) (hp : pd ∈ dd.params) :
    ParamOK shopRangeProgram examplePrim exampleTyping d pd := by
  rcases d with _ | _ | d <;> simp [shopRangeProgram] at hd <;> subst hd <;> simp at hp
  rcases hp with rfl | rfl
  · exact ⟨(fun _ h => by cases h), (fun h => by cases h),
      (fun _ _ h => by rcases h with h | h <;> cases h)⟩
  · refine ⟨(fun _ h => by cases h), (fun h => by cases h), ?_⟩
    intro F s h
    rcases h with h | h
    · cases h
    · cases h
      exact ⟨_, rfl, (fun t h => by cases h), (fun _ => Or.inr rfl)⟩

/-- `total`: the loose sum of 20 of unit 1, sized by the shop, and 5 of the literal unit 0
without an owner, in unit 0, which has a literal scale (`Typed.mopLoose`). -/
theorem shop_total_typed :
    Typed shopRangeProgram examplePrim exampleTyping ⟨0, []⟩
      (.mop .add [.measLit 20 0 1 .self none, .measLit 5 0 0 .static none] (.loose 0) none)
      (.measure 0 false) := by
  refine Typed.mopLoose (tys := [.measure 0 true, .measure 0 false]) (fam := shopRangeProgram.families[0])
    rfl ?_ rfl rfl (by decide) ?_ ?_ (Or.inl ⟨rfl, rfl, rfl⟩)
  · intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Typed.measLitSelf rfl rfl (by decide) rfl
    · exact Typed.measLitLoose rfl (fun t h => by simp at h) (by decide) rfl
  · intro t h
    simp [shopRangeProgram] at h
  · intro _ a b F₁ F₂ ha hb h₁ h₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> cases h₁ <;> cases h₂ <;> rfl

theorem shopRange_results (d : Nat) (dd : Def Int Unit) (r : ResultDecl Int Unit)
    (hd : shopRangeProgram.defs[d]? = some dd) (hr : r ∈ dd.results) :
    Typed shopRangeProgram examplePrim exampleTyping ⟨d, []⟩ r.body r.ty := by
  have hlit : ∀ n u, u < 2 → Typed shopRangeProgram examplePrim exampleTyping ⟨0, []⟩
      (.measLit n 0 u .self none) (.measure 0 true) :=
    fun n u hu => Typed.measLitSelf rfl rfl hu rfl
  have hband : Typed shopRangeProgram examplePrim exampleTyping ⟨0, []⟩
      (.mop .rangeOf [.measLit 20 0 1 .self none, .measLit 10 0 1 .self none] .range none)
      (.mrange 0 true) :=
    Typed.mopRange (hlit 20 1 (by decide)) (hlit 10 1 (by decide))
  rcases d with _ | _ | d <;> simp [shopRangeProgram] at hd <;> subst hd <;> simp at hr
  · rcases hr with rfl | rfl | rfl | rfl
    · exact hband
    · exact Typed.mopMember (hlit 15 1 (by decide))
        (Typed.result (dd := shopRangeProgram.defs[0]) (r := shopRangeProgram.defs[0].results[0])
          rfl rfl rfl)
    · exact Typed.mopBound (Or.inl ⟨rfl, rfl⟩)
        (Typed.param (dd := shopRangeProgram.defs[0]) (pd := shopRangeProgram.defs[0].params[1])
          rfl rfl rfl)
    · exact shop_total_typed
  · rcases hr with rfl | rfl
    · refine Typed.apply (dd := shopRangeProgram.defs[0]) rfl (List.mem_singleton_self 0) ?_ ?_
        (by simp)
      · intro p hp pd hpd hnc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [shopRangeProgram] at hpd
          cases hpd
          exact Typed.litScalar rfl
        · exact (hnc (IsCallee.range _ _ _ _ _ _ _ _)).elim
      · intro p hp pd hpd hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · cases hc
        · simp only [shopRangeProgram] at hpd
          cases hpd
          exact Or.inr ⟨_, _, _, _, _, _, _, _, true, rfl, rfl, rfl, by decide, by decide, rfl, rfl, rfl⟩
    · refine Typed.project (ds := [0])
        (Typed.result (dd := shopRangeProgram.defs[1]) (r := shopRangeProgram.defs[1].results[0])
          rfl rfl rfl) (by simp) ?_ ?_
      · intro d hd dd hdd
        simp only [List.mem_singleton] at hd
        subst hd
        simp only [shopRangeProgram] at hdd
        cases hdd
        rfl
      · intro d hd dd ft hdd hft
        simp only [List.mem_singleton] at hd
        subst hd
        simp only [shopRangeProgram] at hdd
        cases hdd
        simp only [fieldTerm] at hft
        cases hft
        exact Typed.result (dd := shopRangeProgram.defs[0]) (r := shopRangeProgram.defs[0].results[2])
          rfl rfl rfl

/-- The program is well typed with either definition as the root, so `type_soundness`
applies: its range results are ranges of family 0 and never veto with `bug`. -/
theorem shopRange_wt (root : Nat) (hroot : root < 2) :
    WTProgram shopRangeProgram examplePrim exampleTyping root where
  params := shopRange_params
  families := by
    intro F fam h
    rcases F with _ | F <;> simp [shopRangeProgram] at h
    subst h
    refine ⟨rfl, ?_, ?_⟩
    · intro u sc hu
      rcases u with _ | _ | u <;> simp at hu
      subst hu
      rfl
    · intro u t hu
      rcases u with _ | _ | u <;> simp at hu
      subst hu
      exact Typed.param (dd := shopRangeProgram.defs[0]) (pd := shopRangeProgram.defs[0].params[0])
        rfl rfl rfl
  defaults := by
    intro d dd pd t hd hp ht
    rcases d with _ | _ | d <;> simp [shopRangeProgram] at hd <;> subst hd <;> simp at hp
    rcases hp with rfl | rfl <;> cases ht
  bounds := by
    intro d dd pd t hd hp ht
    rcases d with _ | _ | d <;> simp [shopRangeProgram] at hd <;> subst hd <;> simp at hp
    rcases hp with rfl | rfl <;> simp at ht
  results := fun d dd r hd hr => shopRange_results d dd r hd hr
  providers := by
    intro d dd g t ty hd hp _
    rcases d with _ | _ | d <;> simp [shopRangeProgram] at hd <;> subst hd <;> simp at hp
  now := by intro ty h; simp [shopRangeProgram] at h
  effective := by intro ty h; simp [shopRangeProgram] at h
  global := by intro t ty h; simp [shopRangeProgram] at h
  root := by rcases root with _ | _ | root <;> first | rfl | omega

/-- `type_soundness` for `band`: under every request and fuel, a range of family 0 with
both ends sized, or a veto other than `bug`. -/
theorem shop_band_sound (σ : Request Int) (n : Nat) :
    OutTy shopRangeProgram examplePrim exampleTyping 0
      (eval shopRangeProgram examplePrim shopCtx σ n shopFrame (.result 0 0)).outcome
      (.mrange 0 true) :=
  eval_ok shopRangeProgram examplePrim exampleTyping shopCtx (shopRange_wt 0 (by decide))
    example_primSound example_rootOK σ n _ _ _ _
    (rootFrame_ok shopRangeProgram examplePrim exampleTyping shopCtx (shopRange_wt 0 (by decide))
      example_primSound example_rootOK rfl)
    (Typed.result (dd := shopRangeProgram.defs[0]) (r := shopRangeProgram.defs[0].results[0])
      rfl rfl rfl)

/-- `total`: 20 of unit 1 is 40 at `rate = 2`, plus 5, is 45 in the literal unit 0, without
an owner. -/
theorem shop_total :
    (eval shopRangeProgram examplePrim shopCtx shopRequest 10 shopFrame
      (.mop .add [.measLit 20 0 1 .self none, .measLit 5 0 0 .static none] (.loose 0) none)).outcome =
      .val (.meas 45 0 0 none) := by
  rfl

/-- The hypotheses of `loose_literal_unit` hold for `total`, so its conclusion does: the
value is in unit 0 of family 0, whose scale is literal, and has no owner. -/
theorem shop_total_literal :
    0 = 0 ∧ (none : Option (Inst Int)) = none ∧ ∃ fam, shopRangeProgram.families[0]? = some fam ∧
      0 < fam.units.length ∧ ∀ t, fam.units[0]? = some (.term t) → False :=
  loose_literal_unit (shopRange_wt 0 (by decide)) example_primSound example_rootOK 10
    (rootFrame_ok shopRangeProgram examplePrim exampleTyping shopCtx (shopRange_wt 0 (by decide))
      example_primSound example_rootOK rfl)
    shop_total_typed shop_total

/-- `examplePrim` with partial comparison and numbers: negative magnitudes are not
comparable and not numbers, so the veto of incomparable range ends and the bad request
of a magnitude that is not a number can be exercised. -/
def partialPrim : Prim Int Unit :=
  { examplePrim with
    compare := fun a b =>
      match a, b with
      | .scalar x, .scalar y => if x < 0 ∨ y < 0 then none else some (Ord.compare x y)
      | _, _ => none
    number := fun n => decide (0 ≤ n) }

def partialFrame : Frame Int :=
  instFrame (rootInst shopRangeProgram partialPrim shopCtx) shopRangeProgram.defs[0]

/-- `band` at `rate = -2`: its ends -40 and -20 cannot be compared, so the range is a
computation veto. -/
theorem shop_band_incomparable :
    (eval shopRangeProgram partialPrim shopCtx
      (fun k => if k = ["rate"] then some (.value (.scalar (-2))) else none) 10
      partialFrame (.result 0 0)).outcome = .veto .computation := by
  rfl

/-- `allowance` with a lower magnitude that is not a number (-30), and with an upper one
that is not (-5): each is a bad request. -/
theorem shop_allowance_not_number (v : ReqVal Int)
    (hv : v = .mrange (-30) 0 5 1 ∨ v = .mrange 30 0 (-5) 1) :
    (eval shopRangeProgram partialPrim shopCtx
      (fun k => if k = ["rate"] then some (.value (.scalar 2))
        else if k = ["allowance"] then some v else none) 10
      partialFrame (.result 0 2)).outcome =
      .veto (.badRequest ["allowance"]) := by
  rcases hv with rfl | rfl <;> rfl

end Ranges

/-! ## Rules of ranges of measures -/

section RangeRules

variable {S K : Type} (P : Program S K) (pr : Prim S K) (T : PrimTyping K)

/-- Ranges are not ordered: a `sort` key that is a range is rejected. -/
theorem sort_range_key_untyped {Γ : TyCtx K} {l : Term S} {b : Nat} {desc : Bool} {x y : Term S}
    {ty : Ty K} : ¬ Typed P pr T Γ (.sort l b (.mop .rangeOf [x, y] .range none) desc) ty := by
  intro h
  cases h with
  | sort _ _ hbd hord =>
    cases hbd
    exact hord

/-- A `min` or `max` of ranges is rejected, as a fold over scalars and as a fold over
measures. -/
theorem min_range_untyped {Γ : TyCtx K} {l : Term S} {b : Nat} {x y : Term S} {k : FoldKind}
    (hk : k = .min ∨ k = .max) {zero : Option S} {res : MRes} {zero' : Option (Term S)}
    {ty : Ty K} : ¬ Typed P pr T Γ (.fold k l b (.mop .rangeOf [x, y] .range none) zero) ty ∧
      ¬ Typed P pr T Γ (.mfold k l b (.mop .rangeOf [x, y] .range none) res zero') ty := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases hk with rfl | rfl <;> cases h with
    | fold _ _ hbd hk =>
      cases hbd
      exact hk
  · rcases hk with rfl | rfl <;> cases h <;> rename_i hbd <;> cases hbd

/-- A range of measures of two families is rejected. -/
theorem range_two_families_untyped {Γ : TyCtx K} {n m : S} {F G u u' : Nat} (hFG : F ≠ G)
    {ty : Ty K} :
    ¬ Typed P pr T Γ (.mop .rangeOf [.measLit n F u .static none, .measLit m G u' .static none]
      .range none) ty := by
  intro h
  cases h with
  | mopRange ha hb =>
    cases ha <;> cases hb <;> exact hFG rfl

/-- Membership of a measure in a range of another family is rejected. -/
theorem member_two_families_untyped {Γ : TyCtx K} {n m : S} {F G u u' : Nat} {y : Term S}
    (hFG : F ≠ G) {ty : Ty K} :
    ¬ Typed P pr T Γ (.mop .inRange [.measLit n F u .static none,
      .mop .rangeOf [.measLit m G u' .static none, y] .range none] .member none) ty := by
  intro h
  cases h with
  | mopMember hx hr =>
    cases hr with
    | mopRange ha _ =>
      cases hx <;> cases ha <;> exact hFG rfl

/-- `lower` and `upper` read only ranges: the lower end of a measure is rejected. -/
theorem bound_of_measure_untyped {Γ : TyCtx K} {n : S} {F u : Nat} {o : Op} {up : Bool}
    {ty : Ty K} : ¬ Typed P pr T Γ (.mop o [.measLit n F u .static none] (.bound up) none) ty := by
  intro h
  cases h with
  | mopBound _ hr => cases hr

/-- A primitive operator on a range is rejected: primitives take booleans and scalars. -/
theorem op_on_range_untyped (hps : PrimSound pr T) {Γ : TyCtx K} {o : Op} {x y : Term S}
    {ty : Ty K} : ¬ Typed P pr T Γ (.op o [.mop .rangeOf [x, y] .range none]) ty := by
  intro h
  cases h with
  | op hl hts ho =>
    rename_i tys
    rcases tys with _ | ⟨t₁, _ | ⟨t₂, tys⟩⟩
    · simp at hl
    · have h₁ := hts _ (List.mem_singleton_self _)
      cases h₁
      have := (hps.base _ _ _ ho).1 _ (List.mem_singleton_self _)
      simp [Ty.isBase] at this
    · simp at hl
  | opVeto _ hts =>
    have := hts _ (List.mem_singleton_self _) .bool
    cases this

/-- The span `r as u` of a range of measures (`ranges-design` D2) is the conversion of the
difference of its ends, which keeps the upper end's family, unit and owner: it has the
range's family and sizedness. -/
theorem span_typed {Γ : TyCtx K} {r : Term S} {F u : Nat} {s toNum : Bool} {fam : Family S}
    (hsub : T.opTy .sub [.scalar T.number, .scalar T.number] (.scalar T.number))
    (hr : Typed P pr T Γ r (.mrange F s)) (hfam : P.families[F]? = some fam)
    (hu : u < fam.units.length) (hdyn : ∀ t, fam.units[u]? = some (.term t) → s = true) :
    Typed P pr T Γ (.conv (.mop .sub [.mop .upper [r] (.bound true) none,
      .mop .lower [r] (.bound false) none] (.keep 0) none) F u toNum)
      (if toNum then .scalar T.number else .measure F s) := by
  refine Typed.conv (Typed.mopKeep (tys := [.measure F s, .measure F s]) rfl ?_ rfl
    (oneFam_of (F := F) ?_) hsub) hfam hu hdyn
  · intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl
    · exact Typed.mopBound (Or.inr ⟨rfl, rfl⟩) hr
    · exact Typed.mopBound (Or.inl ⟨rfl, rfl⟩) hr
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> rfl

/-- The span of a date range in a duration or calendar family `G` (`ranges-design` D3): a
fresh value of `G` sized by the scope's owner of `G`, converted to `u`. -/
theorem date_span_typed {Γ : TyCtx K} {r : Term S} {k : K} {G u : Nat} {toNum : Bool}
    {fam : Family S} (hspan : T.opTy .spanDuration [.scalar k] (.scalar T.number))
    (hr : Typed P pr T Γ r (.scalar k)) (hfam : P.families[G]? = some fam)
    (hu : u < fam.units.length) (hown : fam.owner = Γ.def_) :
    Typed P pr T Γ (.conv (.mop .spanDuration [r] (.fresh G u .self) none) G u toNum)
      (if toNum then .scalar T.number else .measure G true) := by
  refine Typed.conv (Typed.mopFresh (tys := [.scalar k]) rfl ?_ hfam hu
    (fun h => by cases h) hspan (Or.inr ⟨rfl, hown⟩)) hfam hu (fun _ _ => rfl)
  intro p hp
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  subst hp
  exact hr

/-- A request range for a measure parameter, and a request measure for a range parameter,
are bad requests. -/
theorem request_shape_bad {ev : Frame S → Term S → Analysis S} {fr : Frame S}
    {pd : ParamDecl S K} {F : Nat} {s : Bool} {n m : S} {u u' : Nat} {key : Key} :
    (pd.ty = .measure F s → reqMRangeA P pr ev fr pd n u m u' key = badRequestA key) ∧
      (pd.ty = .mrange F s → reqMeasA P pr ev fr pd n u key = badRequestA key) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold reqMRangeA
    rw [h]
  · unfold reqMeasA
    rw [h]

/-- A range of two measures whose base magnitudes cannot be compared is a computation
veto. -/
theorem range_incomparable_veto {qa qb : S} {Fa Fb ua ub : Nat} {wa wb w : Option (Inst S)}
    (h : pr.compare (.scalar qa) (.scalar qb) = none) :
    mopOutcome pr .rangeOf .range w [.meas qa Fa ua wa, .meas qb Fb ub wb] = .veto .computation := by
  simp only [mopOutcome, h]

/-- Membership in a range is a computation veto when the value cannot be compared with
the lower end, or with the upper end. -/
theorem member_incomparable_veto {x lo hi : Value S} {w : Option (Inst S)}
    (h : pr.compare (base lo) (base x) = none ∨ pr.compare (base x) (base hi) = none) :
    mopOutcome pr .inRange .member w [x, .mrange lo hi] = .veto .computation := by
  rcases h with h | h <;> simp only [mopOutcome, h] <;> split <;> simp_all

/-- A request range with a lower or upper magnitude that is not a number is a bad
request. -/
theorem request_range_not_number {ev : Frame S → Term S → Analysis S} {fr : Frame S}
    {pd : ParamDecl S K} {F : Nat} {s : Bool} {nlo nhi : S} {ulo uhi : Nat} {key : Key}
    {fam : Family S} (hty : pd.ty = .mrange F s) (hfam : P.families[F]? = some fam) (hn : pr.number nlo = false ∨ pr.number nhi = false) :
    reqMRangeA P pr ev fr pd nlo ulo nhi uhi key = badRequestA key := by
  unfold reqMRangeA
  rw [hty]
  rcases hn with hn | hn <;> simp [hfam, hn]

end RangeRules

/-! ## The zero of an empty sum (`CORE.md` 7.10)

A static family whose units have the scales 2 and 1 has fallback unit 1, the unit of scale
1; one with no unit of scale 1 falls back to its first unit with a literal scale. `box` sums
an empty list of measures loosely in unit 1, with the zero literal in the fallback unit: the
sum is typed (`Typed.mfoldSumLoose`, whose `ZeroLit` premise holds) and evaluates to 0 in
unit 1 (`empty_sum_fallback`). -/

section ZeroUnit

def twoUnits : Family Int := { owner := 0, units := [.lit 2, .lit 1] }

theorem twoUnits_fallback : twoUnits.fallback examplePrim = 1 := by decide

theorem first_literal_fallback :
    Family.fallback examplePrim { owner := 0, units := [.term (.param 0 0), .lit 2] } = 1 := by decide

def emptySum : Term Int :=
  .mfold .sum .emptyList 0 (.bound 0) (.loose 1) (some (.measLit 0 0 1 .static none))

def boxProgram : Program Int Unit where
  defs := [{
    name := "box"
    params := []
    results := [{ name := "none", ty := .measure 0 false, body := emptySum }]
    providers := [] }]
  implicits := []
  binders := ["y"]
  families := [twoUnits]

theorem box_zeroLit :
    ZeroLit boxProgram examplePrim 0 (.measLit 0 0 1 .static none : Term Int) :=
  ⟨0, .static, none, twoUnits, by rw [twoUnits_fallback], rfl⟩

theorem box_typed : Typed boxProgram examplePrim exampleTyping ⟨0, []⟩ emptySum (.measure 0 false) := by
  refine Typed.mfoldSumLoose (te := .measure 0 true) (s := true) (s' := false) (fam := twoUnits)
    Typed.emptyList rfl (Typed.bound rfl) ?_ box_zeroLit rfl (by decide) ?_
  · exact Typed.measLitLoose rfl (fun t h => by simp [twoUnits] at h) (by decide) rfl
  · intro t h
    simp [twoUnits] at h

theorem box_empty :
    (eval boxProgram examplePrim exampleCtx (fun _ => none) 2
      (instFrame (rootInst boxProgram examplePrim exampleCtx) boxProgram.defs[0]) emptySum).outcome =
      .val (.meas 0 0 1 none) := by
  rfl

theorem box_fallback : ∃ fam, boxProgram.families[0]? = some fam ∧ 1 = fam.fallback examplePrim :=
  empty_sum_fallback box_typed (n := 1) rfl box_empty

end ZeroUnit

end LemmaCore.Examples
