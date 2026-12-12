module
public import Proofs.Query.MustEntry
public import Proofs.Query.RustLists2KeyedTyped
public import Proofs.Machine.TypedFacts

/-! Part C11 of goal 5, run SL 1: **the search facts `KeyFit` and `MustLen` of `QSearch`**.

- `KeyFit w A K` (RustWorldRulesKey.lean): the instances that an element of the list of a good
  `unique` or `index` may force to have at most `K` key places. It holds with `K = 2^20` in a world
  of the type soundness of the world (`keyFit_holds`, from `TS.Hyp`: `elemFrom_ok`, `forceOut_ok`,
  `inst_fact`, `keyPlaces_len_largest`). Without the place good it is false in every world
  (`keyFit_ungood_false`: a binder of a frame that is not good may be bound to a list of an instance
  of no definition), so `KeyFit` asks it good, which `compute` has (`reached_good`).
- `MustLen c A L e K` (MustEntry.lean): the forms of the places that `must` finishes have at most
  `K` list operands and strict parts. It holds with `K = 2^28` (`mustLen_holds`): such a place has
  the expression of a place on the stack of `must` (`loop_expr`), which is good (`asked_must`), so an
  expression of the program or a `sizeOf` (`occ_hasExpr`), whose parts are at most `2^28`
  (`Program.Counted`). -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryTop

open Lemma.Link Lemma.Ir Lemma.Ir.Demand Lemma.Link.QueryWorld Lemma.Link.QueryLists
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.TS Lemma.Ir.QueryDepthW.Family Lemma.Ir.Record

/-! ## `KeyFit` -/

/-- **The keys of forced instances at a frame that is not good are not bounded**: for every world
and every `K`, at the frame whose binder `0` is bound (at the position `1`) to the list of one
instance of no definition, the element of the list of `unique` of the binder forces to that
instance, which has no key places. So `KeyFit` without `GoodP` of the place is false. -/
theorem keyFit_ungood_false (w : World) (K : Nat) :
    ¬ ∀ (Φ : Frame) (x l : Expr) (t : Thunk) (J : Instance), keyList? x = some l →
      ElemFrom w ⟨Φ, l⟩ t → ForceOut w t (.val (.inst J)) →
      ∃ kps, keyPlaces w.ctx.prog J = some kps ∧ kps.length ≤ K := by
  intro h
  let J : Instance := .mk w.ctx.prog.definitions.length [] []
  let v : Value := .list [.ready (.inst J)]
  let Φ : Frame := .mk (.mk 0 [] []) [((.ready v, 1), .boolean true)] none
  have hstep : Step w.ctx (fun _ => none) ⟨Φ, .binder 0⟩ [] (.val v) :=
    .binder (t := .ready v) rfl .ready
  have hel : ¬ Place.IsElement ⟨Φ, .binder 0⟩ := by
    rintro ⟨k, hk, hp⟩
    cases hk
    obtain ⟨a, y, hy⟩ := by simpa [Φ, Frame.positions] using hp
    change (some ((Thunk.ready v, 1), Expr.boolean true) : Option _) = some ((a, 0), y) at hy
    simp at hy
  have hd : (Outcome.val v).DepthLE w.depthLimit :=
    Value.DepthLE.list fun t ht => by
      simp only [List.mem_singleton] at ht
      subst ht
      exact .ready (.inst (.mk fun a ha => by simp at ha))
  have hmo : MayOut w ⟨Φ, .binder 0⟩ (.val v) :=
    .step (.step hstep hel (fun _ _ hb => by simp [Expr.bodyOp?] at hb) hd)
      (fun _ hr => by simp at hr)
  have hef : ElemFrom w ⟨Φ, .binder 0⟩ (.ready (.inst J)) :=
    .list hmo rfl (by simp)
  obtain ⟨kps, hk, -⟩ := h Φ (.unique (.binder 0)) (.binder 0) _ J rfl hef .ready
  unfold keyPlaces at hk
  rw [show J.definition = w.ctx.prog.definitions.length from rfl,
    List.getElem?_eq_none (le_refl _)] at hk
  simp at hk

/-- **`KeyFit` holds with `K = 2^20`** in a world of the type soundness of the world: an element of
the list of a good `unique` or `index` is of its element type (`elemFrom_ok`), an instance it forces
to is of a definition of that type (`forceOut_ok`, `inst_fact`), which has key parts, so key places
(`keyPlaces_some`), at most `largest` (`keyPlaces_len_largest`). -/
theorem keyFit_holds {w : World} {A : Annotations} {L : Limits} (H : Hyp w A L) :
    KeyFit w A (2 ^ 20) := by
  intro Φ x l t J hkl hg hef hfo
  have hx : x = .unique l ∨ x = .index l := by
    cases x <;> simp [keyList?] at hkl <;> subst hkl <;> simp
  obtain ⟨d, Γ, ns, pa, E, s, ps, hPl, hlT, hs, hk⟩ := keyed_listTy H hx hg
  have hel : ThunkTyW w.ctx.prog A Φ t (.elem E) 0 :=
    elemFrom_ok H hef d Γ ns pa hPl _ hlT
  have hrig : ¬ (Value.inst J).Rigid := fun h0 => Value.Rigid.ne_inst h0 J rfl
  obtain ⟨-, hds⟩ := inst_fact (forceOut_ok H hfo _ rfl hrig Φ _ 0 hel)
  obtain ⟨D, hD, -, hkpD⟩ := hk.2 _ (hds s hs)
  obtain ⟨kps, hkps⟩ := keyPlaces_some hD hkpD
  exact ⟨kps, hkps, keyPlaces_len_largest H.setup hkps⟩

/-- `KeyFit` of the world of `query`. -/
theorem keyFit_widening {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) :
    KeyFit (c.widening A L) A (2 ^ 20) :=
  keyFit_holds (hyp_widening hS _)

/-- `KeyFit` of the world of `must`. -/
theorem keyFit_accepting {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) :
    KeyFit (c.accepting A L) A (2 ^ 20) :=
  keyFit_holds (hyp_accepting hS _)

/-! ## `MustLen` -/

/-- The loop of `canonicalize` renames the frame only: the expression stays. -/
theorem loop_expr {w : World} {T : List Key} {s s' : Nat} {π π' : Place}
    (h : Loop w T s π s' π') : π'.expr = π.expr := by
  induction h with
  | refl => rfl
  | step _ _ _ _ _ ih =>
    rw [ih]
    unfold next
    split <;> rfl

/-- The list operands of a form are at most its parts. -/
theorem formLen_le_parts (x : Expr) : QueryMust.formLen x ≤ x.parts.length := by
  cases x with
  | choose d bs t => simp [QueryMust.formLen, Expr.parts]; omega
  | _ => simp [QueryMust.formLen, Expr.parts]

/-- The strict parts of an expression are at most its parts. -/
theorem strictParts_le_parts (x : Expr) : x.strictParts.length ≤ x.parts.length := by
  cases x <;> simp [Expr.strictParts, Expr.parts, Expr.bodyOp?]

/-- The parts of an expression of a representable program are at most `2^28`. -/
theorem parts_le_28 {P : Program} (hrep : P.Representable) {x : Expr} (h : P.HasExpr x) :
    x.parts.length ≤ 2 ^ 28 :=
  hrep.2.2.1.2.2.2.2.2.2.2.1 x h

/-- **`MustLen` holds with `K = 2^28`**: a place that `must` finishes has the expression of a place
on its stack (`loop_expr`), which is good (`asked_must`), so an expression of the program or a
`sizeOf` (`occ_hasExpr`, `good_placeTyW`); a `sizeOf` has no parts, an expression of the program at
most `2^28` (`Program.Counted`), and the list operands and the strict parts are parts. -/
theorem mustLen_holds {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hrep : c.Representable) : MustLen c A L e (2 ^ 28) := by
  intro T σ π' hR hσ hd
  have hG := (run_must hS hT he hR).1
  have hgσ := ((asked_must hS hT he).1 T hG σ ⟨σ, hσ, .entry⟩).1
  obtain ⟨s, hl, -⟩ := hd
  have hx : π'.expr = σ.expr := loop_expr hl
  obtain ⟨d, Γ, ns, a, hP⟩ := good_placeTyW hgσ
  have hle : π'.expr.parts.length ≤ 2 ^ 28 := by
    rw [hx]
    rcases Lemma.Machine.occ_hasExpr hP.1 with h | ⟨m, u, h⟩
    · exact parts_le_28 hrep.1 h
    · rw [h]; simp [Expr.parts]
  exact ⟨(formLen_le_parts _).trans hle, (strictParts_le_parts _).trans hle⟩

end Lemma.Link.QueryTop
