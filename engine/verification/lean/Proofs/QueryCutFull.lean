module

public import Proofs.QueryCutMono

/-! **The last round misses nothing** (`MayOut.full`).

Let the table of the round `w` hold, at the places `C` that the round closed, the instances and the
elements that the round finds there (`Last`). Then each instance that the world with no table gives a
place of `C` the round finds too, and each element of a list of such a place is an element that the
round finds, or the instance that a pending element of it may be (`El`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Late

open QueryDepthW QueryDepthW.Rank QueryDepthW.Family QueryDepthW.QueryTwo ChangesMono

/-- A round whose table holds what the round finds at the closed places `C`. -/
structure Last (w : World) (A : Annotations) (Ch C : Place → Prop) : Prop where
  round : Round w A Ch
  closed : Closed w A C
  out : ∀ {ρ j}, C ρ → MayOut w ρ (.val (.inst j)) → w.out ρ (.val (.inst j))
  elem : ∀ {ρ t}, C ρ → ElemFrom w ρ t → w.elem ρ t

/-- An element of a list of the place `π`, as a round finds it: an element, or the instance that a
pending element may be. -/
def El (w : World) (C : Place → Prop) (π : Place) (t : Thunk) : Prop :=
  ElemFrom w π t ∨ ∃ j e Ψ, t = .ready (.inst j) ∧ ElemFrom w π (.pending e Ψ) ∧
    (C ⟨Ψ, e⟩ → MayOut w ⟨Ψ, e⟩ (.val (.inst j)))

/-- What a round finds of an outcome of the place `π` in the world with no table. -/
structure Val (w : World) (C : Place → Prop) (π : Place) (o : Outcome) : Prop where
  inst : ∀ j, o = .val (.inst j) → MayOut w π (.val (.inst j))
  list : ∀ v ts, o = .val v → v.asList? = some ts → ∀ t ∈ ts, El w C π t

/-- What a round finds of what forcing a thunk gives. -/
def FV (w : World) (C : Place → Prop) (t : Thunk) (o : Outcome) : Prop :=
  (∃ v, t = .ready v ∧ o = .val v) ∨ ∃ e Ψ, t = .pending e Ψ ∧ (C ⟨Ψ, e⟩ → Val w C ⟨Ψ, e⟩ o)

variable {w : World} {A : Annotations} {Ch : Place → Prop} {C : Place → Prop}

theorem El.map {π ρ : Place} (h : ∀ u, ElemFrom w ρ u → ElemFrom w π u) {t : Thunk} :
    El w C ρ t → El w C π t
  | .inl he => .inl (h _ he)
  | .inr ⟨j, e, Ψ, ht, he, hj⟩ => .inr ⟨j, e, Ψ, ht, h _ he, hj⟩

theorem Val.rigid {π : Place} {o : Outcome} (hv : ∀ v, o = .val v → v.Rigid) : Val w C π o where
  inst j h := absurd rfl (Lemma.Ir.Value.Rigid.ne_inst (hv _ h) j)
  list v ts h hl := by rw [(hv v h).asList_none] at hl; cases hl

theorem Val.still {π : Place} {o : Outcome} (h : MayOut w π o) (hc : ¬ w.Changes π) : Val w C π o where
  inst _ hj := hj ▸ h
  list _ _ hv hl _ ht := .inl (.list (hv ▸ h) hl ht fun _ => hc)

/-- What is so of a read is so of a place that gives its outcome. -/
theorem Val.via {π ρ : Place} {o : Outcome} (V : Val w C ρ o)
    (hi : ∀ j, MayOut w ρ (.val (.inst j)) → MayOut w π (.val (.inst j)))
    (he : ∀ u, ElemFrom w ρ u → ElemFrom w π u) : Val w C π o where
  inst j h := hi j (V.inst j h)
  list v ts h hl t ht := (V.list v ts h hl t ht).map he

/-! ## The world with no table -/

theorem Round.hypT (R : Round w A Ch) : TS.Hyp (w.truth Ch) A := ⟨R.hyp.setup⟩

/-- A value of a place whose types are those of an element that holds no instance is rigid. -/
theorem rigidT (R : Round w A Ch) {π : Place} (hg : GoodP w A π) {v : Value}
    (h : Ir.MayOut (w.truth Ch) π (.val v)) (hs : ¬ π.expr.IsSizeOf)
    (ht : ∀ Γ T, TypedP w.ctx.prog Γ π.expr T → ∃ E : Elem, T = .elem E ∧ E.instDefs = none) : v.Rigid :=
  rigid_of_types R.hypT (good_placeTyW hg) (TS.mayOut_ok R.hypT h) hs ht

/-- A place of an expression whose types are those of an element has a type of an element. -/
theorem elem_typed (R : Round w A Ch) {π : Place} (hg : GoodP w A π) (hE : ElemExpr π.expr) :
    ∃ d Γ a E, PlaceTyW w.ctx.prog A π d Γ a ∧ Typed w.ctx.prog Γ π.expr (.elem E) := by
  obtain ⟨d, Γ, a, hP⟩ := good_placeTyW hg
  obtain ⟨T, hT⟩ := infra.occTyped w.ctx A d Γ π.expr a R.hyp.setup hP.1 (elemExpr_not_sizeOf hE)
  obtain ⟨T', hs, hTP⟩ := Typed.principal hT
  obtain ⟨E, rfl⟩ := elemExpr_typed hE (occ_scope_elem hP.1) hTP
  obtain ⟨E', rfl⟩ := sub_elem hs
  exact ⟨d, Γ, a, E', hP, hT⟩

theorem noListT (R : Round w A Ch) {π : Place} (hg : GoodP w A π) (hE : ElemExpr π.expr) {v : Value}
    (h : Ir.MayOut (w.truth Ch) π (.val v)) : v.asList? = none := by
  by_cases hr : v.Rigid
  · exact hr.asList_none
  obtain ⟨d, Γ, a, E, hP, hT⟩ := elem_typed R hg hE
  exact valTyW_elem_asList (TS.mayOut_ok R.hypT h v rfl hr d Γ a hP _ hT)

theorem noElemT (R : Round w A Ch) {π : Place} (hg : GoodP w A π) (hE : ElemExpr π.expr) {t : Thunk}
    (h : Ir.ElemFrom (w.truth Ch) π t) : False := by
  obtain ⟨d, Γ, a, E, hP, hT⟩ := elem_typed R hg hE
  exact TS.elemFrom_ok R.hypT h d Γ a hP _ hT

/-- What is so of an outcome of a place whose types are those of an element. -/
theorem Val.elem (R : Round w A Ch) {π : Place} (hg : GoodP w A π) (hE : ElemExpr π.expr) {o : Outcome}
    (h : Ir.MayOut (w.truth Ch) π o) (hi : ∀ j, o = .val (.inst j) → MayOut w π (.val (.inst j))) :
    Val w C π o where
  inst := hi
  list v ts hv hl := by
    subst hv
    rw [noListT R hg hE h] at hl
    cases hl

/-- A place with an outcome in the world with no table has one in the round. -/
theorem Round.some (R : Round w A Ch) {r : Place} (hg : GoodP w A r) {x : Outcome}
    (h : Ir.MayOut (w.truth Ch) r x) : ∃ y, MayOut w r y :=
  ((R.at r hg).cov h).elim (fun h => ⟨x, h⟩) fun ⟨p, hp, _⟩ => ⟨p, hp⟩

theorem Round.rigidOut (R : Round w A Ch) {r : Place} (hg : GoodP w A r) {x : Outcome}
    (h : Ir.MayOut (w.truth Ch) r x) (hv : ∀ v, x = .val v → v.Rigid) : MayOut w r x :=
  ((R.at r hg).cov h).elim id fun hp => rigid_out hp hv

theorem Round.still (R : Round w A Ch) {r : Place} (hg : GoodP w A r) (hc : ¬ w.Changes r) {x : Outcome}
    (h : Ir.MayOut (w.truth Ch) r x) : MayOut w r x :=
  ((R.at r hg).cov h).resolve_right fun hp => hc (R.change hg hp)

/-! ## The reads of a rule -/

/-- **A read of a rule of the world with no table is one of the round**, when the outcomes read before
it are of the round. -/
theorem read_at (R : Round w A Ch) {π : Place} (hg : GoodP w A π) {M : Memo} {rs : List Place}
    {o : Outcome} (hs : Step w.ctx M π rs o) (he : ¬ π.IsElement)
    (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
    (hcut : ∀ x, π.expr.through? = some x → ¬ w.CutAt π.frame x)
    (hr : ∀ r ∈ rs, ∀ x, M r = some x → Ir.MayOut (w.truth Ch) r x) {k : Nat} {r : Place}
    (hk : rs[k]? = some r)
    (hpre : ∀ i < k, ∀ q, rs[i]? = some q → GoodP w A q → ∀ x, M q = some x → MayOut w q x) :
    MayRead' w π r := by
  let M₂ : Memo := fun r => if (∃ x, M r = some x ∧ ¬ MayOut w r x) ∧ MayBePresent w r then
    some (pw w.toWorld r) else M r
  have hM₂ : ∀ r ∈ rs, GoodP w A r → ∀ x, M₂ r = some x → MayOut w r x := by
    intro r hm hgr x hx
    simp only [M₂] at hx
    split at hx
    · rename_i h
      cases hx
      exact rigid_out h.2 pw_noVal
    · rename_i h
      by_contra hn
      exact h ⟨⟨x, hx, hn⟩, ((R.at r hgr).cov (hr r hm x hx)).resolve_left hn⟩
  have hL : LMemo M M₂ rs := by
    intro r hr x hx
    simp only [M₂]
    split
    · rename_i h
      obtain ⟨⟨y, hy, hny⟩, hp⟩ := h
      rw [hx] at hy
      cases hy
      refine ⟨_, rfl, Or.inr ⟨?_, pw_present _ _⟩⟩
      by_contra hn
      exact hny (rigid_out hp fun v hv => by
        by_contra hr
        exact hn ⟨v, hv, hr⟩)
    · exact ⟨x, hx, Or.inl rfl⟩
  obtain ⟨rs₂, o₂, hs₂, hsub, -⟩ := step_lose R.req hs hL
  have hgd := step_reads R hg (R.below π) hs₂ (fun r hr hgr _ => hM₂ r (hsub r hr) hgr) hc
    fun x hx h => absurd ⟨R.cut, h⟩ (hcut x hx)
  have hrd : ∀ r ∈ rs₂, MayRead' w π r := fun r hr =>
    .step (.step hs₂ he hc fun x hx h => absurd h (hcut x hx))
      (fun r hr x hx => hM₂ r (hsub r hr) (hgd r hr).1 x hx) hr
  have key : ∀ i ≤ k, ∀ q, rs[i]? = some q → q ∈ rs₂ := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hik q hq
      have hsp : rs = rs.take i ++ q :: rs.drop (i + 1) := by
        rw [← (List.getElem?_eq_some_iff.mp hq).2, List.getElem_cons_drop, List.take_append_drop]
      refine Step.read_forced (pre := rs.take i) (hsp ▸ hs) hs₂ fun p hp => ?_
      obtain ⟨n, hn, hnp⟩ := RankPrefix.mem_take_index hp
      have hv := hpre n (lt_of_lt_of_le hn hik) p hnp (hgd p (ih n hn (by omega) p hnp)).1
      simp only [M₂]
      split
      · rename_i h
        obtain ⟨⟨x, hx, hn⟩, -⟩ := h
        exact absurd (hv x hx) hn
      · rfl
  exact hrd r (key k le_rfl r hk)

/-- **A rule whose reads are of the round** at the closed places gives its outcome in the round. -/
theorem replay (R : Round w A Ch) (K : Closed w A C) {π : Place} (hC : C π) {M : Memo} {rs : List Place}
    {o : Outcome} (hs : Step w.ctx M π rs o) (he : ¬ π.IsElement)
    (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
    (hcut : ∀ x, π.expr.through? = some x → ¬ w.CutAt π.frame x)
    (hr : ∀ r ∈ rs, ∀ x, M r = some x → Ir.MayOut (w.truth Ch) r x)
    (hv : ∀ r ∈ rs, C r → ∀ x, M r = some x → MayOut w r x) : MayOut w π o := by
  have key : ∀ (k : Nat) (r : Place), rs[k]? = some r → C r := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      exact fun r hk => K.read hC (read_at R (K.good hC) hs he hc hcut hr hk fun i hi q hq _ =>
        hv q (List.mem_of_getElem? hq) (ih i hi q hq))
  refine .step (.step hs he hc fun x hx h => absurd h (hcut x hx)) fun r hm => hv r hm ?_
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
  exact key k _ (List.getElem?_eq_getElem hk)

/-- The place whose lists a place passes on, when every rule of the place reads it. -/
inductive Passes (w : World) : Place → Place → Prop where
  | name {Φ : Frame} {l : Nat} {D : Definition} {m : MemberDecl}
      (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m) :
      Passes w ⟨Φ, .name l⟩ ⟨Φ.instance.frame l, m.expr⟩
  | given {Φ : Frame} {l : Nat} {fb : Option Expr} {e : Expr} {Ψ : Frame}
      (hb : Φ.instance.argument l = some (.pending e Ψ)) : Passes w ⟨Φ, .given l fb⟩ ⟨Ψ, e⟩
  | append {Φ : Frame} {a b : Expr} {ρ : Place} (h : ρ = ⟨Φ, a⟩ ∨ ρ = ⟨Φ, b⟩) :
      Passes w ⟨Φ, .append a b⟩ ρ
  | filter {Φ : Frame} {l b : Expr} : Passes w ⟨Φ, .filter l b⟩ ⟨Φ, l⟩
  | sort {Φ : Frame} {l b : Expr} {d : Direction} : Passes w ⟨Φ, .sort l b d⟩ ⟨Φ, l⟩
  | top {Φ : Frame} {l n : Expr} : Passes w ⟨Φ, .top l n⟩ ⟨Φ, l⟩
  | index {Φ : Frame} {l : Expr} : Passes w ⟨Φ, .index l⟩ ⟨Φ, l⟩

theorem Passes.flows {π ρ : Place} (h : Passes w π ρ) : Place.Flows π ρ := by
  cases h with
  | «name» => trivial
  | given hb => exact ⟨_, _, hb, rfl⟩
  | append h => exact h
  | filter => rfl
  | sort => rfl
  | top => rfl
  | index => rfl

/-- A place with an outcome reads what it passes on. -/
theorem Passes.read {π ρ : Place} (h : Passes w π ρ) : ∀ {o}, MayOut w π o → MayRead' w π ρ
  | _, .step hA hr => by
    refine .step hA hr ?_
    cases h with
    | «name» hD hm =>
      cases hA with
      | step hs =>
        cases hs with
        | «name» hD' hm' =>
          rw [hD] at hD'; cases hD'
          rw [hm] at hm'; cases hm'
          exact List.mem_cons_self
      | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    | given hb =>
      cases hA with
      | step hs =>
        cases hs with
        | givenBound hb' hF =>
          rw [hb] at hb'; cases hb'
          cases hF
          exact List.mem_cons_self
        | givenSupplied hb' => rw [hb] at hb'; cases hb'
        | givenFallback hb' => rw [hb] at hb'; cases hb'
        | givenPresent hb' => rw [hb] at hb'; cases hb'
      | supplied hb' => rw [hb] at hb'; cases hb'
      | openReads hb' => rw [hb] at hb'; cases hb'
      | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    | append h =>
      cases hA with
      | step hs => cases hs; simpa using h
      | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    | filter =>
      cases hA with
      | step hs => cases hs <;> exact List.mem_cons_self
      | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    | sort =>
      cases hA with
      | step hs => cases hs <;> exact List.mem_cons_self
      | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    | top =>
      cases hA with
      | step hs => cases hs; exact List.mem_cons_self
      | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    | index =>
      cases hA with
      | step hs => cases hs <;> exact List.mem_cons_self
      | keys hx =>
        rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
        exact List.mem_cons_self
  | _, .free h₁ _ _ => h.read h₁
  | _, .split h₁ _ _ _ => h.read h₁
  | _, .opened hb _ _ _ _ => by cases h with | given hb' => rw [hb] at hb'; cases hb'
  | _, .unknown he _ => by
    obtain ⟨k, hk, -⟩ := he
    cases h <;> cases hk
  | _, .element _ _ _ => by cases h
  | _, .pick hx _ _ _ _ => by cases h <;> cases hx
  | _, .pickFree hx _ _ _ => by cases h <;> cases hx
  | _, .product _ _ _ => by cases h
  | _, .changing hb hc _ => by
    cases h <;> cases hb <;> exact .listOf rfl hc
  | _, .lateMember _ _ _ _ _ _ => by cases h

/-! ## The members of an instance -/

/-- A projection of an instance that the world with no table gives reads its operand. -/
theorem project_operand (R : Round w A Ch) {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    (hg : GoodP w A ⟨Φ, .project e l ds ty⟩) {j : Instance} {D : Definition} {m : MemberDecl}
    (hj : Ir.MayOut (w.truth Ch) ⟨Φ, e⟩ (.val (.inst j)))
    (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m) {o : Outcome}
    (ho : Ir.MayOut (w.truth Ch) ⟨j.frame l, m.expr⟩ o) :
    MayRead' w ⟨Φ, .project e l ds ty⟩ ⟨Φ, e⟩ := by
  have hge := good_project R.hyp hg
  by_cases hp : MayBePresent w ⟨Φ, e⟩
  · exact read_operand hp
  have hc : ¬ w.Changes ⟨Φ, e⟩ := fun h => hp (R.top (R.at _ hge.1) h)
  have hj' := R.still hge.1 hc hj
  obtain ⟨y, hy⟩ := R.some (member_below R hg (R.below _) hj' hD hm fun h => absurd h hc).1 ho
  exact .step (.member hj' hD hm (single_eq _ y) fun h => absurd h.2 hc)
    (fun r _ x hx => single_valid hy r x hx) List.mem_cons_self

/-- **The member of an instance that the operand of a projection may be** is closed, and its instances
and elements are those of the projection. -/
theorem Last.member (L : Last w A Ch C) {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    (hC : C ⟨Φ, .project e l ds ty⟩) {j : Instance} {D : Definition} {m : MemberDecl}
    (hj : MayOut w ⟨Φ, e⟩ (.val (.inst j)))
    (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m) {o : Outcome}
    (ho : Ir.MayOut (w.truth Ch) ⟨j.frame l, m.expr⟩ o) :
    C ⟨j.frame l, m.expr⟩ ∧
      (∀ i, MayOut w ⟨j.frame l, m.expr⟩ (.val (.inst i)) →
        MayOut w ⟨Φ, .project e l ds ty⟩ (.val (.inst i))) ∧
      ∀ u, ElemFrom w ⟨j.frame l, m.expr⟩ u → ElemFrom w ⟨Φ, .project e l ds ty⟩ u := by
  have R := L.round
  have hg := L.closed.good hC
  have hge := (good_project R.hyp hg).1
  by_cases hl : w.CutAt Φ e ∧ j.path = rowPath
  · have hCm := L.closed.member hC (R.top (R.at _ hge) hl.1.2) hj hl.2 hD hm
    exact ⟨hCm, fun i hi => .lateMember hl.1 hj hl.2 hD hm (L.out hCm hi),
      fun u hu => .lateMember hl.1 hj hl.2 hD hm (L.elem hCm hu)⟩
  · have hn : w.CutAt Φ e → j.path ≠ rowPath := fun h hp => hl ⟨h, hp⟩
    obtain ⟨y, hy⟩ := R.some (member_below R hg (R.below _) hj hD hm fun h => hn ⟨R.cut, h⟩).1 ho
    have hrd : MayRead' w ⟨Φ, .project e l ds ty⟩ ⟨j.frame l, m.expr⟩ :=
      .step (.member hj hD hm (single_eq _ y) hn) (fun r _ x hx => single_valid hy r x hx) (by simp)
    exact ⟨L.closed.read hC hrd, fun i hi => .step (.member hj hD hm (single_eq _ _) hn)
      fun r _ x hx => single_valid hi r x hx, fun u hu => .member hj hD hm hrd hu⟩

theorem Last.project (L : Last w A Ch C) {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    (hC : C ⟨Φ, .project e l ds ty⟩) {j : Instance} {D : Definition} {m : MemberDecl}
    (hj : Ir.MayOut (w.truth Ch) ⟨Φ, e⟩ (.val (.inst j)))
    (ihj : C ⟨Φ, e⟩ → Val w C ⟨Φ, e⟩ (.val (.inst j)))
    (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m) {o : Outcome}
    (ho : Ir.MayOut (w.truth Ch) ⟨j.frame l, m.expr⟩ o)
    (ih : C ⟨j.frame l, m.expr⟩ → Val w C ⟨j.frame l, m.expr⟩ o) :
    Val w C ⟨Φ, .project e l ds ty⟩ o := by
  have hCe := L.closed.read hC (project_operand L.round (L.closed.good hC) hj hD hm ho)
  obtain ⟨hCm, hi, hu⟩ := L.member hC ((ihj hCe).inst j rfl) hD hm ho
  exact (ih hCm).via hi hu

/-! ## An element of a list -/

theorem FV.of_forces {M : Memo} {t : Thunk} {rt rs : List Place} {o : Outcome} (h : Forces M t rt o)
    (hs : ∀ r ∈ rt, r ∈ rs) (ih : ∀ r ∈ rs, ∀ x, M r = some x → C r → Val w C r x) : FV w C t o := by
  cases h with
  | ready => exact .inl ⟨_, rfl, rfl⟩
  | pending h => exact .inr ⟨_, _, rfl, ih _ (hs _ List.mem_cons_self) _ h⟩

theorem force_of {M : Memo} {t : Thunk} {rt rs : List Place} {o : Outcome} (h : Forces M t rt o)
    (hs : ∀ r ∈ rt, r ∈ rs) (hr : ∀ r ∈ rs, ∀ x, M r = some x → Ir.MayOut (w.truth Ch) r x) :
    Ir.ForceOut (w.truth Ch) t o := by
  cases h with
  | ready => exact .ready
  | pending h => exact .pending (hr _ (hs _ List.mem_cons_self) _ h)

/-- An instance that an element of a list may be is one that an element that the round finds may be. -/
theorem Last.element (L : Last w A Ch C) {σ : Place} {t : Thunk} {j : Instance} (he : El w C σ t)
    (hf : FV w C t (.val (.inst j))) (hc : ∀ e Ψ, ElemFrom w σ (.pending e Ψ) → C ⟨Ψ, e⟩) :
    ∃ u, ElemFrom w σ u ∧ PickOut w u (.val (.inst j)) := by
  rcases he with he | ⟨i, e, Ψ, rfl, he, hi⟩
  · rcases hf with ⟨v, rfl, hv⟩ | ⟨e, Ψ, rfl, hV⟩
    · cases hv
      exact ⟨_, he, .ready⟩
    · have hCe := hc e Ψ he
      exact ⟨_, he, .late L.round.cut (L.out hCe ((hV hCe).inst j rfl))⟩
  · rcases hf with ⟨v, hv, hv'⟩ | ⟨_, _, h, -⟩
    · cases hv
      cases hv'
      have hCe := hc e Ψ he
      exact ⟨_, he, .late L.round.cut (L.out hCe (hi hCe))⟩
    · cases h

/-- A pick of an element of a list that may have a `present` source. -/
theorem Last.pick (L : Last w A Ch C) {Φ : Frame} {x l : Expr} (hC : C ⟨Φ, x⟩)
    (hx : x.picksFrom? = some l) (hp : MayBePresent w ⟨Φ, l⟩) {t : Thunk} {j : Instance}
    (he : El w C ⟨Φ, l⟩ t) (hf : FV w C t (.val (.inst j))) : MayOut w ⟨Φ, x⟩ (.val (.inst j)) := by
  obtain ⟨u, hu, ho⟩ := L.element he hf fun e Ψ h => L.closed.pick hC hx hp h
  obtain ⟨p, hp, hpp⟩ := hp
  exact .pick hx hp hpp hu ho

/-- A rule that forces an element of a list that does not change. -/
theorem Last.forced (L : Last w A Ch C) {π : Place} (hC : C π) {t : Thunk} {pre : List Place}
    (hA : ∀ {M rt o}, Forces M t rt o → AStep w M π (pre ++ rt) o)
    (hg : ∀ r ∈ t.reads, GoodP w A r) {j : Instance} (hf : FV w C t (.val (.inst j)))
    (hT : Ir.ForceOut (w.truth Ch) t (.val (.inst j))) : MayOut w π (.val (.inst j)) := by
  rcases hf with ⟨v, rfl, hv⟩ | ⟨e, Ψ, rfl, hV⟩
  · cases hv
    exact .step (hA (M := fun _ => none) .ready) fun _ _ _ h => by cases h
  · cases hT with
    | pending hT =>
      obtain ⟨y, hy⟩ := L.round.some (hg _ List.mem_cons_self) hT
      have hCe := L.closed.read hC (.step (hA (.pending (single_eq _ y)))
        (fun r _ x hx => single_valid hy r x hx) (List.mem_append_right _ List.mem_cons_self))
      exact .step (hA (.pending (single_eq _ _))) fun r _ x hx =>
        single_valid ((hV hCe).inst j rfl) r x hx

/-! ## The outcomes of a rule -/

/-- What `choose` reads before the branch it gives: conditions with a boolean. -/
theorem chooses_split {M : Memo} {Φ : Frame} {d : Expr} :
    ∀ {bs : List (Expr × Expr)} {rs : List Place} {v : Value}, Chooses M Φ bs d rs (.val v) →
      ∃ pre q, rs = pre ++ [q] ∧ M q = some (.val v) ∧ q.frame = Φ ∧ (q.expr = d ∨ q.expr ∈ bs.map (·.2)) ∧
        ∀ p ∈ pre, ∃ b, M p = some (.val (.bool b))
  | _, _, _, .default h => ⟨[], _, rfl, h, rfl, Or.inl rfl, by simp⟩
  | _, _, _, .isTrue hc hb => ⟨[_], _, rfl, hb, rfl, Or.inr (by simp), by simp [hc]⟩
  | _, _, _, .isFalse hc hr => by
    obtain ⟨pre, q, rfl, hM, hf, he, hp⟩ := chooses_split hr
    refine ⟨_ :: pre, q, rfl, hM, hf, he.imp_right fun h => by simpa using Or.inr h, ?_⟩
    intro p hp'
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact ⟨_, hc⟩
    · exact hp p hp'
  | _, _, v, .other _ hn => absurd rfl (hn v)

theorem chooses_before {M : Memo} {Φ : Frame} {d : Expr} :
    ∀ {bs : List (Expr × Expr)} {rs : List Place} {o : Outcome}, Chooses M Φ bs d rs o →
      ∀ i q, i + 1 < rs.length → rs[i]? = some q → ∃ b, M q = some (.val (.bool b))
  | _, _, _, .default _, i, q, hi, _ => by simp at hi
  | _, _, _, .isTrue hc _, i, q, hi, hq => by
    obtain rfl : i = 0 := by simp at hi; omega
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
    exact ⟨_, hq ▸ hc⟩
  | _, _, _, .isFalse hc hr, i, q, hi, hq => by
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
      exact ⟨_, hq ▸ hc⟩
    | succ i => exact chooses_before hr i q (by simpa using hi) (by simpa using hq)
  | _, _, _, .other _ _, i, q, hi, _ => by simp at hi

/-- What `find` reads before the element it gives: conditions with a boolean. -/
theorem finds_split {c : Ctx} {M : Memo} {op : Expr} {Φ : Frame} {cond : Expr} {v : Value} {o : Outcome}
    {k : Nat} {ts : List Thunk} {rs : List Place} (h : Finds c M op Φ cond k ts rs o) : o = .val v →
      ∀ r ∈ rs, ∀ x, M r = some x → x = .val v ∨ ∃ b, x = .val (.bool b) := by
  induction h with
  | nil => intro h; simp [Ctx.raise] at h
  | isTrue hc hf =>
    rintro rfl r hr x hx
    rcases List.mem_cons.mp hr with rfl | hr'
    · rw [hc] at hx; cases hx; exact Or.inr ⟨_, rfl⟩
    · cases hf with
      | ready => cases hr'
      | pending hM =>
        rw [List.mem_singleton.mp hr', hM] at hx
        exact Or.inl (Option.some.inj hx).symm
  | isFalse hc _ ih =>
    intro h r hr x hx
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [hc] at hx; cases hx; exact Or.inr ⟨_, rfl⟩
    · exact ih h r hr x hx
  | other _ hn => rintro rfl; exact absurd rfl (hn v)

theorem bool_rigid {b : Bool} : ∀ v, Outcome.val (.bool b) = .val v → v.Rigid := fun v h => by
  cases h; exact Decide.rigid_bool b

/-- The first element of a list. -/
theorem Last.head (L : Last w A Ch C) {Φ : Frame} {l : Expr} {v : Value} {t : Thunk} {ts : List Thunk}
    {j : Instance} (hC : C ⟨Φ, .first l⟩) (hl : Ir.MayOut (w.truth Ch) ⟨Φ, l⟩ (.val v))
    (ih : C ⟨Φ, l⟩ → Val w C ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some (t :: ts))
    (hf : FV w C t (.val (.inst j))) (hT : Ir.ForceOut (w.truth Ch) t (.val (.inst j))) :
    MayOut w ⟨Φ, .first l⟩ (.val (.inst j)) := by
  have R := L.round
  have hgl := good_operand R.hyp (L.closed.good hC) (Or.inr (Or.inl rfl))
  by_cases hc : w.Changes ⟨Φ, l⟩
  · exact L.pick hC rfl (R.top (R.at _ hgl.1) hc)
      ((ih (L.closed.pickList hC rfl)).list _ _ rfl hv _ List.mem_cons_self) hf
  · have hl' := R.still hgl.1 hc hl
    exact L.forced (pre := [⟨Φ, l⟩]) hC (fun h => .head hl' hv h fun h => hc h.2)
      (fun r hr => (elem_reads R hgl.1 hgl.2 (R.below _) hc hl' hv List.mem_cons_self r hr).1) hf hT

/-- The last element of a list. -/
theorem Last.tail (L : Last w A Ch C) {Φ : Frame} {l : Expr} {v : Value} {t : Thunk} {ts : List Thunk}
    {j : Instance} (hC : C ⟨Φ, .last l⟩) (hl : Ir.MayOut (w.truth Ch) ⟨Φ, l⟩ (.val v))
    (ih : C ⟨Φ, l⟩ → Val w C ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) (ht : ts.getLast? = some t)
    (hf : FV w C t (.val (.inst j))) (hT : Ir.ForceOut (w.truth Ch) t (.val (.inst j))) :
    MayOut w ⟨Φ, .last l⟩ (.val (.inst j)) := by
  have R := L.round
  have hgl := good_operand R.hyp (L.closed.good hC) (Or.inr (Or.inl rfl))
  by_cases hc : w.Changes ⟨Φ, l⟩
  · exact L.pick hC rfl (R.top (R.at _ hgl.1) hc)
      ((ih (L.closed.pickList hC rfl)).list _ _ rfl hv _ (List.mem_of_getLast? ht)) hf
  · have hl' := R.still hgl.1 hc hl
    exact L.forced (pre := [⟨Φ, l⟩]) hC (fun h => .tail hl' hv ht h fun h => hc h.2)
      (fun r hr => (elem_reads R hgl.1 hgl.2 (R.below _) hc hl' hv (List.mem_of_getLast? ht) r hr).1) hf hT

/-- The rows of an `index` are the instances that the elements of its list may be. -/
theorem Last.index (L : Last w A Ch C) {Φ : Frame} {l : Expr} {u v : Value} {ts : List Thunk}
    {vs : List Value} (hC : C ⟨Φ, .index l⟩) (hT : Ir.MayOut (w.truth Ch) ⟨Φ, .index l⟩ (.val v))
    (ih : C ⟨Φ, l⟩ → Val w C ⟨Φ, l⟩ (.val u)) (hv : u.asList? = some ts)
    (h : keyedOut w.ctx Φ true vs = some (.val v))
    (hrow : ∀ rows, w.ctx.prog.parseRows vs.length vs = some rows → ∀ r ∈ rows, ∃ t ∈ ts,
      FV w C t (.val (.inst r.1))) : Val w C ⟨Φ, .index l⟩ (.val v) := by
  obtain ⟨y, hy⟩ := L.round.some (L.closed.good hC) hT
  have hp : Passes w ⟨Φ, .index l⟩ ⟨Φ, l⟩ := .index
  have hrd := hp.read hy
  have hCl := L.closed.read hC hrd
  obtain ⟨rows, hrows, rfl⟩ := keyedOut_index h
  refine ⟨fun j h' => (by cases h'), fun u' ts' h' hl t ht => ?_⟩
  cases h'
  cases hl
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
  obtain ⟨t', ht', hf⟩ := hrow rows hrows r hr
  refine El.map (ρ := ⟨Φ, l⟩) (fun u hu => .pass hrd hp.flows hu) ?_
  have hel := (ih hCl).list _ _ rfl hv t' ht'
  rcases hf with ⟨x, rfl, hx⟩ | ⟨e, Ψ, rfl, hV⟩
  · cases hx
    exact hel
  · rcases hel with hel | ⟨_, _, _, h, -⟩
    · exact .inr ⟨_, e, Ψ, rfl, hel, fun h => (hV h).inst _ rfl⟩
    · cases h

theorem mapM_all {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    ∀ x ∈ l, ∃ y ∈ r, f x = some y
  | [], _, _, x, hx => by cases hx
  | a :: l, r, h, x, hx => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨y, hy, r', hr', rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨y, List.mem_cons_self, hy⟩
    · obtain ⟨z, hz, hf⟩ := mapM_all hr' x hx
      exact ⟨z, List.mem_cons_of_mem _ hz, hf⟩

/-- The keys that `lookup` reads are scalars. -/
theorem lookup_key {M : Memo} {ps : List Place} {os : List Outcome} {o : Outcome} {v u : Value}
    {vs : List Value} {ks : List Sc} (h : Gets M ps os)
    (hvs : (o :: os).mapM Outcome.value? = some (v :: vs)) (hk : vs.mapM scOf = some ks) {r : Place}
    (hr : r ∈ ps) (hu : M r = some (.val u)) : u.Rigid := by
  simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq, List.cons.injEq] at hvs
  obtain ⟨-, -, vs', hvs, -, rfl⟩ := hvs
  have hf : ∀ {ps os}, List.Forall₂ (fun p o => M p = some o) ps os → r ∈ ps → Outcome.val u ∈ os := by
    intro ps os h
    induction h with
    | nil => simp
    | cons hp _ ih =>
      intro hr
      rcases List.mem_cons.mp hr with rfl | hr
      · rw [hu] at hp; cases hp; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)
  obtain ⟨y, hy, hfy⟩ := mapM_all hvs _ (hf (Decide.gets_iff.mp h) hr)
  cases hfy
  obtain ⟨z, -, hz⟩ := mapM_all hk u hy
  exact Decide.rigid_of_scOf hz

/-- **What a rule gives a closed place that changes**, from what it read. -/
theorem Last.step (L : Last w A Ch C) {M : Memo} {π : Place} {rs : List Place} {o : Outcome} (hC : C π)
    (hch : w.Changes π) (hs : Step w.ctx M π rs o) (he : ¬ π.IsElement)
    (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
    (hT : Ir.MayOut (w.truth Ch) π o)
    (hr : ∀ r ∈ rs, ∀ x, M r = some x → Ir.MayOut (w.truth Ch) r x)
    (ih : ∀ r ∈ rs, ∀ x, M r = some x → C r → Val w C r x) : Val w C π o := by
  have R := L.round
  have K := L.closed
  have hg := K.good hC
  by_cases hrig : ∀ v, o = .val v → v.Rigid
  · exact .rigid hrig
  obtain ⟨v, rfl⟩ : ∃ v, o = .val v := by
    by_contra hn
    exact hrig fun v hv => absurd ⟨v, hv⟩ hn
  replace hrig : ¬ v.Rigid := fun h => hrig fun v' hv => by cases hv; exact h
  have hpr := R.top (R.at π hg) hch
  obtain ⟨y, hy⟩ := R.some hg hT
  have rig : ¬ π.expr.IsSizeOf → (∀ Γ T, TypedP w.ctx.prog Γ π.expr T →
      ∃ E : Elem, T = .elem E ∧ E.instDefs = none) → Val w C π (.val v) :=
    fun h1 h2 => absurd (rigidT R hg hT h1 h2) hrig
  have pass : ∀ {ρ}, Passes w π ρ → C ρ ∧ ∀ u, ElemFrom w ρ u → ElemFrom w π u := fun h =>
    ⟨K.read hC (h.read hy), fun u hu => .pass (h.read hy) h.flows hu⟩
  have one : ∀ {ρ : Place}, GoodP w A ρ → ∀ {x}, MayOut w ρ x →
      ∀ r, ∀ x', single ρ x r = some x' → MayOut w r x' := fun _ _ hx r x' h => single_valid hx r x' h
  generalize result : Outcome.val v = out at hs
  cases hs with
  | boolean => cases result; exact absurd (Decide.rigid_bool _) hrig
  | number => cases result; exact absurd (.scalar (by simp [view])) hrig
  | text => cases result; exact absurd (.scalar (by simp [view])) hrig
  | self =>
    cases result
    exact .elem R hg trivial hT fun j h => by
      cases h
      exact .step (M := fun _ => none) (.step .self he hc) (by simp)
  | «name» hD hm h =>
    cases result
    obtain ⟨hCr, hel⟩ := pass (.name hD hm)
    exact (ih _ List.mem_cons_self _ h hCr).via (fun j hj => .step (.step (.name hD hm (single_eq _ _)) he hc)
      fun r _ x hx => single_valid hj r x hx) hel
  | binder ht hf =>
    cases result
    refine .elem R hg trivial hT fun j h => ?_
    cases h
    cases hf with
    | ready => exact .step (M := fun _ => none) (.step (.binder ht .ready) he hc) (by simp)
    | pending h =>
      have hCr := K.read hC (read_at R hg (.binder ht (.pending h)) he hc (by simp [Expr.through?]) hr
        (k := 0) rfl (by simp))
      exact .step (.step (.binder ht (.pending (single_eq _ _))) he hc) fun r _ x hx =>
        single_valid ((ih _ List.mem_cons_self _ h hCr).inst _ rfl) r x hx
  | project hj hD hm h =>
    cases result
    exact L.project hC (hr _ (by simp) _ hj) (ih _ (by simp) _ hj) hD hm (hr _ (by simp) _ h)
      (ih _ (by simp) _ h)
  | projectNone _ hn => cases result; exact absurd rfl (hn v)
  | apply =>
    cases result
    exact .elem R hg trivial hT fun j h => by
      rw [← h]
      exact .step (M := fun _ => none) (.step .apply he hc) (by simp)
  | givenBound hb h =>
    cases result
    obtain ⟨e, Ψ, rfl⟩ := good_argument hg hb
    cases h with
    | pending h =>
      obtain ⟨hCr, hel⟩ := pass (.given hb)
      exact (ih _ List.mem_cons_self _ h hCr).via (fun j hj => .step (.step (.givenBound hb (.pending
        (single_eq _ _))) he hc) fun r _ x hx => single_valid hj r x hx) hel
  | givenSupplied _ _ _ hr' => cases result; rw [R.req] at hr'; cases hr'
  | givenFallback hb hq h =>
    cases result
    obtain ⟨z, hz⟩ := R.some (good_fallback R hg).1 (hr _ List.mem_cons_self _ h)
    have hCr := K.read hC (.step (.step (.givenFallback hb hq (single_eq _ z)) he hc)
      (fun r _ x hx => single_valid hz r x hx) List.mem_cons_self)
    exact (ih _ List.mem_cons_self _ h hCr).via (fun j hj => .step (.step (.givenFallback hb hq
      (single_eq _ _)) he hc) fun r _ x hx => single_valid hj r x hx) fun u hu => .fallback hb hq hz hu
  | unit => cases result; exact rig (by simp [Expr.IsSizeOf]) fun Γ T h => by cases h; exact ⟨_, rfl, rfl⟩
  | sizeOf _ _ _ _ ho =>
    cases result
    obtain ⟨q, hq, -⟩ := Lemma.Ir.sizeOut_val ho
    refine ⟨fun j h => ?_, fun u ts h hl => ?_⟩
    · cases h
      simp [numOf] at hq
    · cases h
      rw [sizeOut_noList ho] at hl
      cases hl
  | prim _ ho =>
    cases result
    obtain ⟨vs, -, h⟩ := strict_val_of ho
    exact absurd (TS.GivenP.primOut_rigid h) hrig
  | range => cases result; exact rig (by simp [Expr.IsSizeOf]) fun Γ T h => by cases h; exact ⟨_, rfl, rfl⟩
  | lower => cases result; exact rig (by simp [Expr.IsSizeOf]) fun Γ T h => by cases h; exact ⟨_, rfl, Lemma.Ir.QueryDepthW.TS.GivenP.rangeOf_instDefs _⟩
  | upper => cases result; exact rig (by simp [Expr.IsSizeOf]) fun Γ T h => by cases h; exact ⟨_, rfl, Lemma.Ir.QueryDepthW.TS.GivenP.rangeOf_instDefs _⟩
  | isVeto => rw [← result]; exact rig (by simp [Expr.IsSizeOf]) fun Γ T h => by cases h; exact ⟨_, rfl, rfl⟩
  | member => cases result; exact rig (by simp [Expr.IsSizeOf]) fun Γ T h => by cases h; exact ⟨_, rfl, rfl⟩
  | and => cases result; exact rig (by simp [Expr.IsSizeOf]) fun Γ T h => by cases h; exact ⟨_, rfl, rfl⟩
  | or => cases result; exact rig (by simp [Expr.IsSizeOf]) fun Γ T h => by cases h; exact ⟨_, rfl, rfl⟩
  | choose h =>
    cases result
    obtain ⟨pre, q, rfl, hM, hf, hx, hp⟩ := chooses_split h
    have hrd := read_at R hg (.choose h) he hc (by simp [Expr.through?]) hr (k := pre.length) (r := q) (by simp)
      fun i hi p hpi hgp x hx => by
        rw [List.getElem?_append_left hi] at hpi
        obtain ⟨b, hb⟩ := hp p (List.mem_of_getElem? hpi)
        rw [hb] at hx
        cases hx
        exact R.rigidOut hgp (hr p (List.mem_append_left _ (List.mem_of_getElem? hpi)) _ hb) bool_rigid
    have V := ih q (by simp) _ hM (K.read hC hrd)
    refine ⟨fun j h' => ?_, fun u ts h' hl t ht => (V.list u ts h' hl t ht).map fun u hu =>
      .pass hrd ⟨hf, hx.imp_right fun h => by simpa [List.map_reverse] using h⟩ hu⟩
    cases h'
    refine replay R K hC (.choose h) he hc (by simp [Expr.through?]) hr fun r hm hCr x hx => ?_
    rcases List.mem_append.mp hm with hm' | hm'
    · obtain ⟨b, hb⟩ := hp r hm'
      rw [hb] at hx
      cases hx
      exact R.rigidOut (K.good hCr) (hr r hm _ hb) bool_rigid
    · rw [List.mem_singleton.mp hm', hM] at hx
      cases hx
      rw [List.mem_singleton.mp hm']
      exact V.inst j rfl
  | violate _ ho =>
    cases result
    obtain ⟨vs, -, h⟩ := strict_val_of ho
    simp [Ctx.raise] at h
  | list => cases result; exact absurd hpr list_not_top
  | append hgt ho =>
    cases result
    obtain ⟨vs, hvs, h⟩ := strict_val_of ho
    obtain ⟨x, y', rfl, hMx, hMy⟩ := QueryDepthW.Family.gets_pair hgt
    obtain ⟨a, b, rfl, rfl, rfl⟩ := Lemma.Ir.mapM_value_two hvs
    obtain ⟨us, rfl⟩ : ∃ us, v = .list us := by
      unfold appendOut at h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      exact ⟨_, rfl⟩
    refine ⟨fun j h' => (by cases h'), fun u ts h' hl t ht => ?_⟩
    cases h'
    obtain ⟨a', b', hab, xa, yb, hxa, hyb, hmem⟩ := appendOut_mem h hl
    cases hab
    rcases hmem _ ht with hin | hin
    · obtain ⟨hCr, hel⟩ := pass (.append (Or.inl rfl))
      exact ((ih _ (by simp) _ hMx hCr).list _ _ rfl hxa _ hin).map hel
    · obtain ⟨hCr, hel⟩ := pass (.append (Or.inr rfl))
      exact ((ih _ (by simp) _ hMy hCr).list _ _ rfl hyb _ hin).map hel
  | map => cases result; exact absurd hpr (map_not_top R.fam hg (hc _ _ rfl))
  | mapNone _ hn => cases result; exact absurd rfl (hn v)
  | filter hl hvl _ ho =>
    cases result
    obtain ⟨vs, -, h⟩ := strict_val_of ho
    cases h
    refine ⟨fun j h' => (by cases h'), fun u ts h' hl' t ht => ?_⟩
    cases h'
    cases hl'
    obtain ⟨hCr, hel⟩ := pass .filter
    exact ((ih _ List.mem_cons_self _ hl hCr).list _ _ rfl hvl _ (FIter.keep_mem ht)).map hel
  | filterNone _ hn => cases result; exact absurd rfl (hn v)
  | sort hl hvl _ ho =>
    cases result
    obtain ⟨vs, -, h⟩ := strict_val_of ho
    cases h
    refine ⟨fun j h' => (by cases h'), fun u ts h' hl' t ht => ?_⟩
    cases h'
    cases hl'
    obtain ⟨hCr, hel⟩ := pass .sort
    exact ((ih _ List.mem_cons_self _ hl hCr).list _ _ rfl hvl _ (FIter.sortThunks_mem ht)).map hel
  | sortNone _ hn => cases result; exact absurd rfl (hn v)
  | find hl hv h =>
    cases result
    refine .elem R hg trivial hT fun j h' => ?_
    cases h'
    refine replay R K hC (.find hl hv h) he hc (by simp [Expr.through?]) hr fun r hm hCr x hx => ?_
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact R.still (K.good hCr) (hc _ _ rfl) (hr _ hm _ hx)
    · rcases finds_split h rfl r hm' x hx with rfl | ⟨b, rfl⟩
      · exact (ih r hm _ hx hCr).inst j rfl
      · exact R.rigidOut (K.good hCr) (hr r hm _ hx) bool_rigid
  | findNone _ hn => cases result; exact absurd rfl (hn v)
  | any => cases result; exact rig (by simp [Expr.IsSizeOf]) fun Γ T h => by cases h; exact ⟨_, rfl, rfl⟩
  | anyNone _ hn => cases result; exact absurd rfl (hn v)
  | all => cases result; exact rig (by simp [Expr.IsSizeOf]) fun Γ T h => by cases h; exact ⟨_, rfl, rfl⟩
  | allNone _ hn => cases result; exact absurd rfl (hn v)
  | sum =>
    cases result
    refine rig (by simp [Expr.IsSizeOf]) fun Γ T h => ?_
    cases h with
    | sum _ _ hT _ => rcases hT with rfl | ⟨m, rfl⟩ <;> exact ⟨_, rfl, rfl⟩
  | sumNone _ hn => cases result; exact absurd rfl (hn v)
  | product =>
    cases result
    refine rig (by simp [Expr.IsSizeOf]) fun Γ T h => ?_
    cases h with
    | product _ _ hT => rcases hT with rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  | productNone _ hn => cases result; exact absurd rfl (hn v)
  | top hgt ho =>
    cases result
    obtain ⟨vs, hvs, h⟩ := strict_val_of ho
    obtain ⟨us, rfl⟩ : ∃ us, v = .list us := by
      unfold topOut at h
      split at h
      · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
        split at h
        · cases h; exact ⟨_, rfl⟩
        · simp [Ctx.raise] at h
      · cases h
    obtain ⟨x, y', rfl, hMx, -⟩ := QueryDepthW.Family.gets_pair hgt
    obtain ⟨a, b, rfl, rfl, rfl⟩ := Lemma.Ir.mapM_value_two hvs
    refine ⟨fun j h' => (by cases h'), fun u ts h' hl t ht => ?_⟩
    cases h'
    obtain ⟨a', n, hab, ts₀, ha, hmem⟩ := topOut_mem h hl
    cases hab
    obtain ⟨hCr, hel⟩ := pass .top
    exact ((ih _ (by simp) _ hMx hCr).list _ _ rfl ha _ (hmem _ ht)).map hel
  | first hl hv h =>
    cases result
    refine .elem R hg trivial hT fun j h' => ?_
    cases h'
    exact L.head hC (hr _ List.mem_cons_self _ hl) (ih _ List.mem_cons_self _ hl) hv
      (.of_forces h (fun r => List.mem_cons_of_mem _) ih) (force_of h (fun r => List.mem_cons_of_mem _) hr)
  | firstNone _ hn => cases result; exact absurd rfl (hn v)
  | last hl hv ht h =>
    cases result
    refine .elem R hg trivial hT fun j h' => ?_
    cases h'
    exact L.tail hC (hr _ List.mem_cons_self _ hl) (ih _ List.mem_cons_self _ hl) hv ht
      (.of_forces h (fun r => List.mem_cons_of_mem _) ih) (force_of h (fun r => List.mem_cons_of_mem _) hr)
  | lastNone _ hn => cases result; exact absurd rfl (hn v)
  | unique => cases result; exact rig (by simp [Expr.IsSizeOf]) fun Γ T h => by cases h; exact ⟨_, rfl, rfl⟩
  | uniqueNone _ hn => cases result; exact absurd rfl (hn v)
  | index hl hv hK ho =>
    cases result
    obtain ⟨vs, hvs, h⟩ := strict_val_of ho
    refine L.index hC hT (ih _ List.mem_cons_self _ hl) hv h fun rows hrows r hr' => ?_
    obtain ⟨t, ht, rt, hF, hsub⟩ := QuerySimStepList.keys_rows hK hvs _ hrows r hr'
    exact ⟨t, ht, .of_forces hF (fun r hr => List.mem_cons_of_mem _ (hsub r hr)) ih⟩
  | indexNone _ hn => cases result; exact absurd rfl (hn v)
  | @lookup Φ t ks os _ hgt ho =>
    cases result
    refine .elem R hg trivial hT fun j h' => ?_
    cases h'
    obtain ⟨vs, hvs, h⟩ := strict_val_of ho
    have hgt' := hgt
    cases hgt' with
    | cons hM hks =>
      unfold lookupOut at h
      split at h
      · rename_i rows vs'
        have hMt := hM.trans (by rw [mapM_value_head hvs _ rfl])
        obtain ⟨ks', hks', h⟩ := Option.map_eq_some_iff.mp h
        by_cases hcht : w.Changes ⟨Φ, t⟩
        · split at h
          · rename_i hex
            cases h
            obtain ⟨key, hk, -⟩ := hex.choose_spec
            have hgl := (good_through R.hyp hg rfl).1
            have hCl := K.pickList hC (rfl : (Expr.lookup t ks).picksFrom? = some t)
            exact L.pick hC rfl (R.top (R.at _ hgl) hcht)
              ((ih _ List.mem_cons_self _ hMt hCl).list _ _ rfl rfl _ (List.mem_map.mpr ⟨_, hk, rfl⟩))
              (.inl ⟨_, rfl, rfl⟩)
          · simp [Ctx.raise] at h
        · refine replay R K hC (.lookup hgt ho) he hc (fun x hx h => ?_) hr fun r hm hCr x hx => ?_
          · cases hx; exact hcht h.2
          · rcases List.mem_cons.mp hm with rfl | hm'
            · exact R.still (K.good hCr) hcht (hr _ hm _ hx)
            · refine R.rigidOut (K.good hCr) (hr _ hm _ hx) fun u hu => ?_
              subst hu
              exact lookup_key hks hvs hks' hm' hx
      · cases h
  | _ => cases result

/-! ## Every outcome and every element -/

/-- A place that passes lists on reads in the round what it reads in the world with no table. -/
theorem flow_read (R : Round w A Ch) {π ρ : Place} (hg : GoodP w A π) (hE : ¬ ElemExpr π.expr)
    (hf : Place.Flows π ρ) (h : Ir.MayRead' (w.truth Ch) π ρ) : MayRead' w π ρ := by
  obtain ⟨y, hy⟩ : ∃ y, MayOut w π y := by
    obtain ⟨x, hx⟩ := read_some (w := (w.truth Ch).whole) (by exact R.req)
      (MayRead'.whole (w := (w.truth Ch).whole) (fun h => h) h)
    exact R.some hg (hx.sound (whole_sound _))
  obtain ⟨Φ, x⟩ := π
  cases x <;> simp only [ElemExpr, not_true_eq_false, not_false_eq_true] at hE <;>
    simp only [Place.Flows] at hf
  case «name» =>
    cases h with
    | step hA hr hρ =>
      cases hA with
      | step hs =>
        cases hs with
        | «name» hD hm =>
          rw [List.mem_singleton.mp hρ]
          exact (Passes.name hD hm).read hy
      | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    | listOf hb => cases hb
    | body hb => cases hb
    | pick hx => cases hx
    | keyElem hx => rcases hx with h | h <;> cases h
    | keyPlace hx => rcases hx with h | h <;> cases h
  case given =>
    obtain ⟨e, Ψ, hb, rfl⟩ := hf
    exact (Passes.given hb).read hy
  case choose d bs ty =>
    cases h with
    | step hA hr hρ =>
      cases hA with
      | step hs he hc =>
        cases hs with
        | choose h =>
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hρ
          refine read_at R hg (.choose h) he (no_body rfl) (by simp [Expr.through?]) hr
            (List.getElem?_eq_getElem hk) fun i hi q hq hgq x hx => ?_
          obtain ⟨b, hb⟩ := chooses_before h i q (by omega) hq
          rw [hb] at hx
          cases hx
          exact R.rigidOut hgq (hr q (List.mem_of_getElem? hq) _ hb) bool_rigid
      | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    | listOf hb => cases hb
    | body hb => cases hb
    | pick hx => cases hx
    | keyElem hx => rcases hx with h | h <;> cases h
    | keyPlace hx => rcases hx with h | h <;> cases h
  case append => exact (Passes.append hf).read hy
  case filter => subst hf; exact Passes.filter.read hy
  case sort => subst hf; exact Passes.sort.read hy
  case top => subst hf; exact Passes.top.read hy
  case index => subst hf; exact Passes.index.read hy

/-- The member that a projection reads has an outcome. -/
theorem member_some {c : Ir.World} {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {ρ : Place}
    (h : Ir.MayRead' c ⟨Φ, .project e l ds ty⟩ ρ) : ∃ o, Ir.MayOut c ρ o := by
  cases h with
  | step hA hr hρ =>
    cases hA with
    | step hs =>
      cases hs with
      | project hj _ _ h =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
        rcases hρ with rfl | rfl
        · exact ⟨_, hr _ (by simp) _ hj⟩
        · exact ⟨_, hr _ (by simp) _ h⟩
      | projectNone h _ =>
        rw [List.mem_singleton.mp hρ]
        exact ⟨_, hr _ (by simp) _ h⟩
    | member hj _ _ h =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl
      · exact ⟨_, hj⟩
      · exact ⟨_, hr _ (by simp) _ h⟩
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  | listOf hb => cases hb
  | body hb => cases hb
  | pick hx => cases hx
  | keyElem hx => rcases hx with h | h <;> cases h
  | keyPlace hx => rcases hx with h | h <;> cases h

mutual

theorem AStep.full (L : Last w A Ch C) {M : Memo} {π : Place} {rs : List Place} {o : Outcome} (hC : C π)
    (hch : w.Changes π) (hT : Ir.MayOut (w.truth Ch) π o)
    (hr : ∀ r ∈ rs, ∀ x, M r = some x → Ir.MayOut (w.truth Ch) r x)
    (ih : ∀ r ∈ rs, ∀ x, M r = some x → C r → Val w C r x) :
    Ir.AStep (w.truth Ch) M π rs o → Val w C π o
  | .step h he hc => L.step hC hch h he (fun l b hb h => hc l b hb (L.round.ch h)) hT hr ih
  | .supplied hb hD hm hs ho => by
    cases ho with
    | shape => exact .rigid (raise_rigid _ _ _)
    | rows hTy =>
      refine ⟨fun j h => (by cases h), fun v ts h hl t ht => ?_⟩
      cases h
      cases hl
      rw [List.mem_singleton.mp ht]
      exact .inl (.lateRows L.round.cut hb hD hm hs hTy)
  | .openReads _ _ _ _ _ _ _ => .rigid (raise_rigid _ _ _)
  | .member hj hD hm h => L.project hC hj (fun hC => MayOut.full L hC hj) hD hm (hr _ (by simp) _ h)
      (ih _ (by simp) _ h)
  | .head hl hv h => .elem L.round (L.closed.good hC) trivial hT fun j h' => by
    cases h'
    exact L.head hC hl (fun hC => MayOut.full L hC hl) hv
      (.of_forces h (fun r => List.mem_cons_of_mem _) ih) (force_of h (fun r => List.mem_cons_of_mem _) hr)
  | .tail hl hv ht h => .elem L.round (L.closed.good hC) trivial hT fun j h' => by
    cases h'
    exact L.tail hC hl (fun hC => MayOut.full L hC hl) hv ht
      (.of_forces h (fun r => List.mem_cons_of_mem _) ih) (force_of h (fun r => List.mem_cons_of_mem _) hr)
  | .found (Φ := Φ) (l := l) (cond := cond) hl hv ht hf hcd h hn => .elem L.round (L.closed.good hC) trivial hT fun j h' => by
    cases h'
    have R := L.round
    have hg := L.closed.good hC
    have hgl := good_operand R.hyp hg (Or.inl rfl)
    have hc : ¬ w.Changes ⟨Φ, l⟩ := fun h => hn (R.ch h)
    have hl' := R.still hgl.1 hc hl
    have hb : ∀ k' t', _ → ∀ b, Ir.MayOut (w.truth Ch) ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩
        (.val (.bool b)) → MayOut w ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool b)) :=
      fun k' t' (ht' : _[k']? = some t') b hb => R.rigidOut (body_good R.hyp hg rfl hc
        ((R.at _ hgl.1).fact hl') hv (List.mem_of_getElem? ht') (Nat.succ_ne_zero k')).1 hb bool_rigid
    exact L.forced hC (fun h => .found hl' hv ht (fun k' t' hk' ht' => hb k' t' ht' _ (hf k' t' hk' ht'))
      (hb _ _ ht _ hcd) h hc)
      (fun r hr => (elem_reads R hgl.1 hgl.2 (R.below _) hc hl' hv (List.mem_of_getElem? ht) r hr).1)
      (.of_forces h (fun r => List.mem_append_right _) ih) (force_of h (fun r => List.mem_append_right _) hr)
  | .keys (os := os) hx hl hv h ho => by
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine .rigid fun v hv => rigidT L.round (L.closed.good hC) (hv ▸ hT) (by simp [Expr.IsSizeOf])
        fun Γ T h => by cases h; exact ⟨_, rfl, rfl⟩
    · by_cases hv' : ∃ v, o = .val v
      · obtain ⟨v, rfl⟩ := hv'
        obtain ⟨vs, hvs, hk⟩ := strict_val_of ho
        exact L.index hC hT (fun hC => MayOut.full L hC hl) hv hk fun rows hrows r hr =>
          KeysW.full L h hvs _ hrows r hr
      · exact .rigid fun v hv => absurd ⟨v, hv⟩ hv'

theorem KeysW.full (L : Last w A Ch C) : ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome},
    Ir.KeysW (w.truth Ch) ts rs os → ∀ {vs : List Value}, os.mapM Outcome.value? = some vs →
      ∀ (fuel : Nat) {rows : List (Instance × List Value)}, w.ctx.prog.parseRows fuel vs = some rows →
        ∀ r ∈ rows, ∃ t ∈ ts, FV w C t (.val (.inst r.1))
  | _, _, _, .nil, vs, hvs, fuel, rows, hrows => by
    simp at hvs; subst hvs
    cases fuel <;> simp [Program.parseRows] at hrows <;> subst hrows <;> simp
  | _, _, _, .cons (j := j) (ps := ps) (oks := oks) (os := os) hf hp hl _ hr,
      vs, hvs, fuel, rows, hrows => by
    obtain ⟨D, hD, hpl⟩ := QuerySimStepList.keyPlaces_length hp
    obtain ⟨vks, vrs, hvks, hvrs, hvsplit⟩ : ∃ vks vrs, oks.mapM Outcome.value? = some vks ∧
        os.mapM Outcome.value? = some vrs ∧ vs = .inst j :: (vks ++ vrs) := by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Outcome.value?] at hvs
      obtain ⟨-, rfl, us, hus, rfl⟩ := hvs
      obtain ⟨vks, vrs, h1, h2, rfl⟩ := Lemma.Ir.ListKeysProof.mapM_append_some hus
      exact ⟨vks, vrs, h1, h2, rfl⟩
    have hlen : vks.length = D.key.length := by
      rw [Lemma.Ir.FKeyed.mapM_length hvks, hl, hpl]
    subst hvsplit
    cases fuel with
    | zero => simp [Program.parseRows] at hrows
    | succ fuel =>
      have hD' : w.ctx.prog.definitions[j.definition]? = some D := hD
      simp only [Program.parseRows, Program.keyLen, hD', Option.map_some, Option.bind_some] at hrows
      have hnlt : ¬ (vks ++ vrs).length < D.key.length := by simp [hlen]
      simp only [hnlt, ↓reduceIte, Option.map_eq_some_iff] at hrows
      obtain ⟨rest', hrest, rfl⟩ := hrows
      rw [show (vks ++ vrs).drop D.key.length = vrs by rw [← hlen]; simp] at hrest
      intro r hrm
      rcases List.mem_cons.mp hrm with rfl | hrm
      · exact ⟨_, List.mem_cons_self, ForceOut.full L hf⟩
      · obtain ⟨t', ht', hF'⟩ := KeysW.full L hr hvrs fuel hrest r hrm
        exact ⟨t', List.mem_cons_of_mem _ ht', hF'⟩
  | _, _, _, .none (o := o) _ hn _, vs, hvs, _, _, _ => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hvs
    obtain ⟨v, hv, -⟩ := hvs
    cases o with
    | val x => exact absurd rfl (hn x)
    | violation _ _ => simp [Outcome.value?] at hv

/-- **An outcome of a closed place is one that the last round finds**, as far as it is an instance or
holds elements. -/
theorem MayOut.full (L : Last w A Ch C) {π : Place} {o : Outcome} (hC : C π) :
    Ir.MayOut (w.truth Ch) π o → Val w C π o
  | .step h hr => by
    have hT := Ir.MayOut.step h hr
    by_cases hch : w.Changes π
    · exact AStep.full L hC hch hT hr (fun r hm x hx hCr => MayOut.full L hCr (hr r hm x hx)) h
    · exact .still (L.round.still (L.closed.good hC) hch hT) hch
  | .free _ _ hv => .rigid hv
  | .split _ _ _ hv => .rigid hv
  | .opened _ _ _ _ hv => .rigid hv
  | .unknown _ hv => .rigid hv
  | .element hk ht ho => .elem L.round (L.closed.good hC) trivial (.element hk ht ho) fun j h' => by
    have E := ElemFrom.full L (L.closed.list hC hk) ht
    have F := ForceOut.full L ho
    cases h'
    obtain ⟨u, hu, ho'⟩ := L.element E F
      fun e Ψ h => L.closed.element hC hk h
    exact .element hk hu ho'
  | .pick (Φ := Φ) (l := l) hx h₁ hp ht ho =>
    .elem L.round (L.closed.good hC) (elemExpr_pick hx) (.pick hx h₁ hp ht ho) fun j h' => by
    have E := ElemFrom.full L (L.closed.pickList hC hx) ht
    have F := ForceOut.full L ho
    cases h'
    have hgl := (good_operand L.round.hyp (L.closed.good hC) (Or.inr (Or.inl hx))).1
    exact L.pick hC hx ((L.round.at _ hgl).top ⟨_, h₁, hp⟩) E F
  | .pickFree _ _ _ hv => .rigid hv
  | .product h₁ hp ho => .rigid fun v hv => rigidT L.round (L.closed.good hC)
      (hv ▸ Ir.MayOut.product h₁ hp ho) (by simp [Expr.IsSizeOf]) fun Γ T h => by
        cases h with
        | product _ _ hT => rcases hT with rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  | .changing _ _ hv => .rigid hv

theorem ForceOut.full (L : Last w A Ch C) {t : Thunk} {o : Outcome} :
    Ir.ForceOut (w.truth Ch) t o → FV w C t o
  | .ready => .inl ⟨_, rfl, rfl⟩
  | .pending h => .inr ⟨_, _, rfl, fun hC => MayOut.full L hC h⟩

/-- **An element of a closed place is one that the last round finds**, or the instance that a pending
one may be. -/
theorem ElemFrom.full (L : Last w A Ch C) {π : Place} {t : Thunk} (hC : C π) :
    Ir.ElemFrom (w.truth Ch) π t → El w C π t
  | .list h hv ht => (MayOut.full L hC h).list _ _ rfl hv _ ht
  | .map h₁ hp => .inl (by
      have hgl := (good_operand L.round.hyp (L.closed.good hC) (Or.inl rfl)).1
      obtain ⟨p, hp, hpp⟩ := (L.round.at _ hgl).top ⟨_, h₁, hp⟩
      exact .map hp hpp)
  | .pass hr hf ht => by
    by_cases hE : ElemExpr π.expr
    · exact (noElemT L.round (L.closed.good hC) hE (.pass hr hf ht)).elim
    · have hrd := flow_read L.round (L.closed.good hC) hE hf hr
      exact (ElemFrom.full L (L.closed.read hC hrd) ht).map fun u hu => .pass hrd hf hu
  | .member hj hD hm hr ht => by
    obtain ⟨o, ho⟩ := member_some hr
    have hCe := L.closed.read hC (project_operand L.round (L.closed.good hC) hj hD hm ho)
    obtain ⟨hCm, -, hu⟩ := L.member hC ((MayOut.full L hCe hj).inst _ rfl) hD hm ho
    exact (ElemFrom.full L hCm ht).map hu
  | .picked hx h₁ hp hl ht =>
    (noElemT L.round (L.closed.good hC) (elemExpr_pick hx) (.picked hx h₁ hp hl ht)).elim
  | .head hl hv ho ht => (noElemT L.round (L.closed.good hC) trivial (.head hl hv ho ht)).elim
  | .tail hl hv hlt ho ht => (noElemT L.round (L.closed.good hC) trivial (.tail hl hv hlt ho ht)).elim
  | .found hl hv hk hf hc hch ho ht =>
    (noElemT L.round (L.closed.good hC) trivial (.found hl hv hk hf hc hch ho ht)).elim
  | .fallback hb hq ho ht => by
    have R := L.round
    obtain ⟨z, hz⟩ := R.some (good_fallback R (L.closed.good hC)).1 ho
    have hCr := L.closed.read hC (.step (.step (.givenFallback hb hq (single_eq _ z))
      (Lemma.Ir.QueryDepthW.QueryTwo.not_element fun _ h => by cases h) (no_body rfl))
      (fun r _ x hx => single_valid hz r x hx) List.mem_cons_self)
    exact (ElemFrom.full L hCr ht).map fun u hu => .fallback hb hq hz hu

end

/-- **The instances that a closed place may have** are those that the last round finds. -/
theorem Last.insts (L : Last w A Ch C) (I : Into w A Ch) {π : Place} (hC : C π) {j : Instance} :
    MayOut w π (.val (.inst j)) ↔ Ir.MayOut (w.truth Ch) π (.val (.inst j)) :=
  ⟨MayOut.into L.round I (L.closed.good hC), fun h => (MayOut.full L hC h).inst j rfl⟩

end Late

end Lemma.Ir
