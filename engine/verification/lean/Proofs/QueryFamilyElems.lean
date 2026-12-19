module
public import Proofs.QueryFamilyLists
public import Specification.Ir.QueryAbs

/-! What a record holds of the elements of a place.

`ElemFromE` is the explicit part: the rules of `ElemFrom`, where `list` is taken only at a place that
may have no `present` source (its one list, L.1), the lists of rows a `given` makes itself
(`GivenRows`) are taken at any place, and `head`, `tail` only over a list that may have no `present`
source. `FamOf ρ σ`: the `Top` place `σ` whose family `ρ` takes the ready elements of: `ρ` itself
when it is `Top` and no `RowsGiven`, passed on along `pass`, `member`, `picked`, `head`, `tail`,
`found`, `fallback`.

- `fam_elems`: for a good place, `ElemFrom ρ t ↔ ElemFromE ρ t ∨ ∃ σ, FamOf ρ σ ∧ ReadyOf σ t`
  (the condition `ARec.Rep.elems` of `QueryAbs`).
- `fam_insts`: a ready instance among the elements of a good place is the forced value of an
  explicit element (the last row of the table of L.2). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Family

open QueryTwo Rank

variable {w : Late.World} {A : Annotations}

/-- The explicit elements of a place. -/
inductive ElemFromE (w : Late.World) : Place → Thunk → Prop where
  | list {π : Place} {v : Value} {ts : List Thunk} {t : Thunk} (h : Late.MayOut w π (.val v))
      (hv : v.asList? = some ts) (ht : t ∈ ts) (hn : ¬ Late.MayBePresent w π) : ElemFromE w π t
  | rows {π : Place} {v : Value} {ts : List Thunk} {t : Thunk} (h : Late.MayOut w π (.val v))
      (hr : GivenRows w π v) (hv : v.asList? = some ts) (ht : t ∈ ts) : ElemFromE w π t
  | map {Φ : Frame} {l b : Expr} {o₁ : Outcome} (h₁ : Late.MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent) :
      ElemFromE w ⟨Φ, .map l b⟩ (.pending b (Φ.extend (.map l b) (.pending l Φ) 0))
  | pass {π ρ : Place} {t : Thunk} (hr : Late.MayRead' w π ρ) (hf : Place.Flows π ρ)
      (ht : ElemFromE w ρ t) : ElemFromE w π t
  | member {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance}
      {D : Definition} {m : MemberDecl} {t : Thunk} (hj : Late.MayOut w ⟨Φ, e⟩ (.val (.inst j)))
      (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
      (hr : Late.MayRead' w ⟨Φ, .project e l ds ty⟩ ⟨j.frame l, m.expr⟩)
      (ht : ElemFromE w ⟨j.frame l, m.expr⟩ t) : ElemFromE w ⟨Φ, .project e l ds ty⟩ t
  | picked {Φ : Frame} {x l e : Expr} {Ψ : Frame} {o₁ : Outcome} {t : Thunk}
      (hx : x.picksFrom? = some l) (h₁ : Late.MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent)
      (hl : ElemFromE w ⟨Φ, l⟩ (.pending e Ψ)) (ht : ElemFromE w ⟨Ψ, e⟩ t) (hn : ¬ w.cut) :
      ElemFromE w ⟨Φ, x⟩ t
  | head {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {o : Outcome}
      {t : Thunk} (hl : Late.MayOut w ⟨Φ, l⟩ (.val v)) (hn : ¬ Late.MayBePresent w ⟨Φ, l⟩)
      (hv : v.asList? = some (.pending e Ψ :: ts)) (ho : Late.MayOut w ⟨Ψ, e⟩ o)
      (ht : ElemFromE w ⟨Ψ, e⟩ t) : ElemFromE w ⟨Φ, .first l⟩ t
  | tail {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {o : Outcome}
      {t : Thunk} (hl : Late.MayOut w ⟨Φ, l⟩ (.val v)) (hn : ¬ Late.MayBePresent w ⟨Φ, l⟩)
      (hv : v.asList? = some ts) (hlt : ts.getLast? = some (.pending e Ψ)) (ho : Late.MayOut w ⟨Ψ, e⟩ o)
      (ht : ElemFromE w ⟨Ψ, e⟩ t) : ElemFromE w ⟨Φ, .last l⟩ t
  | found {Φ : Frame} {l cond e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {k : Nat}
      {o : Outcome} {t : Thunk} (hl : Late.MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
      (hk : ts[k]? = some (.pending e Ψ))
      (hf : ∀ k' t', k' < k → ts[k']? = some t' →
        Late.MayOut w ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool false)))
      (hc : Late.MayOut w ⟨Φ.extend (.find l cond) (.pending e Ψ) (k + 1), cond⟩ (.val (.bool true)))
      (hch : ¬ w.Changes ⟨Φ, l⟩) (ho : Late.MayOut w ⟨Ψ, e⟩ o) (ht : ElemFromE w ⟨Ψ, e⟩ t) :
      ElemFromE w ⟨Φ, .find l cond⟩ t
  | fallback {Φ : Frame} {l : Nat} {e : Expr} {o : Outcome} {t : Thunk}
      (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = none)
      (ho : Late.MayOut w ⟨Φ, e⟩ o) (ht : ElemFromE w ⟨Φ, e⟩ t) :
      ElemFromE w ⟨Φ, .given l (some e)⟩ t
  | lateMember {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance}
      {D : Definition} {m : MemberDecl} {t : Thunk} (hl : w.CutAt Φ e)
      (hj : Late.MayOut w ⟨Φ, e⟩ (.val (.inst j))) (hp : j.path = rowPath)
      (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
      (ht : w.elem ⟨j.frame l, m.expr⟩ t) : ElemFromE w ⟨Φ, .project e l ds ty⟩ t
  | lateElement {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} {op e : Expr} {Ψ' : Frame} {t : Thunk}
      (hl : w.cut) (hk : Φ.bound[k]? = some ((.pending l Ψ, 0), op))
      (he : Late.ElemFrom w ⟨Ψ, l⟩ (.pending e Ψ')) (ht : w.elem ⟨Ψ', e⟩ t) :
      ElemFromE w ⟨Φ, .binder k⟩ t
  | latePicked {Φ : Frame} {x l e : Expr} {Ψ : Frame} {o₁ : Outcome} {t : Thunk} (hc : w.cut)
      (hx : x.picksFrom? = some l) (h₁ : Late.MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent)
      (hl : Late.ElemFrom w ⟨Φ, l⟩ (.pending e Ψ)) (ht : w.elem ⟨Ψ, e⟩ t) : ElemFromE w ⟨Φ, x⟩ t

/-- The `Top` places whose families a place takes the ready elements of. -/
inductive FamOf (w : Late.World) : Place → Place → Prop where
  | self {π : Place} (hm : Late.MayBePresent w π) (hn : ¬ RowsGiven w π) : FamOf w π π
  | pass {π ρ σ : Place} (hr : Late.MayRead' w π ρ) (hf : Place.Flows π ρ) (h : FamOf w ρ σ) :
      FamOf w π σ
  | member {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance}
      {D : Definition} {m : MemberDecl} {σ : Place} (hj : Late.MayOut w ⟨Φ, e⟩ (.val (.inst j)))
      (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
      (hr : Late.MayRead' w ⟨Φ, .project e l ds ty⟩ ⟨j.frame l, m.expr⟩)
      (h : FamOf w ⟨j.frame l, m.expr⟩ σ) : FamOf w ⟨Φ, .project e l ds ty⟩ σ
  | picked {Φ : Frame} {x l e : Expr} {Ψ : Frame} {o₁ : Outcome} {σ : Place}
      (hx : x.picksFrom? = some l) (h₁ : Late.MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent)
      (hl : ElemFromE w ⟨Φ, l⟩ (.pending e Ψ)) (h : FamOf w ⟨Ψ, e⟩ σ) : FamOf w ⟨Φ, x⟩ σ
  | head {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {o : Outcome}
      {σ : Place} (hl : Late.MayOut w ⟨Φ, l⟩ (.val v)) (hn : ¬ Late.MayBePresent w ⟨Φ, l⟩)
      (hv : v.asList? = some (.pending e Ψ :: ts)) (ho : Late.MayOut w ⟨Ψ, e⟩ o)
      (h : FamOf w ⟨Ψ, e⟩ σ) : FamOf w ⟨Φ, .first l⟩ σ
  | tail {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {o : Outcome}
      {σ : Place} (hl : Late.MayOut w ⟨Φ, l⟩ (.val v)) (hn : ¬ Late.MayBePresent w ⟨Φ, l⟩)
      (hv : v.asList? = some ts) (hlt : ts.getLast? = some (.pending e Ψ)) (ho : Late.MayOut w ⟨Ψ, e⟩ o)
      (h : FamOf w ⟨Ψ, e⟩ σ) : FamOf w ⟨Φ, .last l⟩ σ
  | found {Φ : Frame} {l cond e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {k : Nat}
      {o : Outcome} {σ : Place} (hl : Late.MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
      (hk : ts[k]? = some (.pending e Ψ))
      (hf : ∀ k' t', k' < k → ts[k']? = some t' →
        Late.MayOut w ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool false)))
      (hc : Late.MayOut w ⟨Φ.extend (.find l cond) (.pending e Ψ) (k + 1), cond⟩ (.val (.bool true)))
      (hch : ¬ w.Changes ⟨Φ, l⟩) (ho : Late.MayOut w ⟨Ψ, e⟩ o) (h : FamOf w ⟨Ψ, e⟩ σ) :
      FamOf w ⟨Φ, .find l cond⟩ σ
  | fallback {Φ : Frame} {l : Nat} {e : Expr} {o : Outcome} {σ : Place}
      (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = none)
      (ho : Late.MayOut w ⟨Φ, e⟩ o) (h : FamOf w ⟨Φ, e⟩ σ) : FamOf w ⟨Φ, .given l (some e)⟩ σ

/-! ## Soundness -/

/-- A place that may have no `present` source does not change. -/
theorem tight_of_not_top (F : FamWorld w A) {π : Place} (hn : ¬ Late.MayBePresent w π) : w.Tight π :=
  fun _ hc => hn (F.changes π hc)

theorem not_cutAt_of_not_top (F : FamWorld w A) {Φ : Frame} {l : Expr}
    (hn : ¬ Late.MayBePresent w ⟨Φ, l⟩) : ¬ w.CutAt Φ l :=
  fun h => hn (F.changes _ h.2)

/-- The rows a `given` makes itself are elements of it. -/
theorem givenRows_elem (F : FamWorld w A) {π : Place} {v : Value} {ts : List Thunk} {t : Thunk}
    (h : Late.MayOut w π (.val v)) (hr : GivenRows w π v) (hv : v.asList? = some ts) (ht : t ∈ ts) :
    Late.ElemFrom w π t := by
  by_cases hc : w.cut
  · cases hr with
    | supplied hb hD hm hs hT =>
      simp only [Value.asList?, Option.some.injEq] at hv
      subst hv
      rw [List.mem_singleton] at ht
      subst ht
      exact Late.ElemFrom.lateRows hc hb hD hm hs hT
    | rowsInst _ _ _ hr =>
      rw [F.noReq hc] at hr
      cases hr
  · exact Late.ElemFrom.list h hv ht fun h => absurd h hc

theorem elemFromE_sound (F : FamWorld w A) {π : Place} {t : Thunk} (h : ElemFromE w π t) :
    Late.ElemFrom w π t := by
  induction h with
  | list h hv ht hn => exact Late.ElemFrom.list h hv ht (tight_of_not_top F hn)
  | rows h hr hv ht => exact givenRows_elem F h hr hv ht
  | lateMember hl hj hp hD hm ht => exact Late.ElemFrom.lateMember hl hj hp hD hm ht
  | lateElement hl hk he ht => exact Late.ElemFrom.lateElement hl hk he ht
  | latePicked hc hx h₁ hp hl ht => exact Late.ElemFrom.latePicked hc hx h₁ hp hl ht
  | map h₁ hp => exact Late.ElemFrom.map h₁ hp
  | pass hr hf _ ih => exact Late.ElemFrom.pass hr hf ih
  | member hj hD hm hr _ ih => exact Late.ElemFrom.member hj hD hm hr ih
  | picked hx h₁ hp _ _ hn ihl iht => exact Late.ElemFrom.picked hx h₁ hp ihl iht hn
  | head hl hn hv ho _ ih => exact Late.ElemFrom.head hl hv ho ih (not_cutAt_of_not_top F hn)
  | tail hl hn hv hlt ho _ ih =>
    exact Late.ElemFrom.tail hl hv hlt ho ih (not_cutAt_of_not_top F hn)
  | found hl hv hk hf hc hch ho _ ih => exact Late.ElemFrom.found hl hv hk hf hc hch ho ih
  | fallback hb hr ho _ ih => exact Late.ElemFrom.fallback hb hr ho ih

theorem famOf_sound (F : FamWorld w A) (hc : ¬ w.cut) {π σ : Place} (h : FamOf w π σ) :
    ∀ t, Late.ReadyOf w σ t → Late.ElemFrom w π t := by
  induction h with
  | self =>
    rintro t ⟨v, ts, x, hm, hv, -, ht⟩
    exact Late.ElemFrom.list hm hv ht fun h => absurd h hc
  | pass hr' hf _ ih => exact fun t hr => Late.ElemFrom.pass hr' hf (ih t hr)
  | member hj hD hm hr' _ ih => exact fun t hr => Late.ElemFrom.member hj hD hm hr' (ih t hr)
  | picked hx h₁ hp hl _ ih =>
    exact fun t hr => Late.ElemFrom.picked hx h₁ hp (elemFromE_sound F hl) (ih t hr) hc
  | head hl _ hv ho _ ih => exact fun t hr => Late.ElemFrom.head hl hv ho (ih t hr) fun h => hc h.1
  | tail hl _ hv hlt ho _ ih => exact fun t hr => Late.ElemFrom.tail hl hv hlt ho (ih t hr) fun h => hc h.1
  | found hl hv hk hf hc hch ho _ ih =>
    exact fun t hr => Late.ElemFrom.found hl hv hk hf hc hch ho (ih t hr)
  | fallback hb hr' ho _ ih => exact fun t hr => Late.ElemFrom.fallback hb hr' ho (ih t hr)

theorem readyOf_pending {σ : Place} {e : Expr} {Ψ : Frame} : ¬ Late.ReadyOf w σ (.pending e Ψ) := by
  rintro ⟨_, _, _, _, _, h, _⟩
  cases h

/-- A `given` that takes its fallback is no leaf. -/
theorem fallback_not_leaf {Φ : Frame} {l : Nat} {e : Expr} (hr : w.ctx.req (Φ.keyOf l) = none) :
    ¬ LeafW w ⟨Φ, .given l (some e)⟩ := by
  rintro (⟨f, n, args, h⟩ | ⟨l', fb, D, m, dd, hx, -, -, -, -, hreq⟩)
  · cases h
  · cases hx
    rcases hreq with ⟨n, hn⟩ | hn
    · rw [hr] at hn
      cases hn
    · cases hn

/-! ## Completeness -/

/-- **L.3, elements.** For a good place, its elements are the explicit ones and the ready elements
of the lists of the `Top` places whose families it takes; in a world with late reads the explicit ones
alone. -/
theorem fam_elems_mp (F : FamWorld w A) :
    ∀ ρ, Late.GoodP w A ρ → ∀ t, Late.ElemFrom w ρ t →
      ElemFromE w ρ t ∨ (¬ w.cut ∧ ∃ σ, FamOf w ρ σ ∧ Late.ReadyOf w σ t) := by
  intro ρ
  induction ρ using (InvImage.wf (μ w A) wellFounded_lt).induction with
  | _ ρ IH =>
  intro hg t h
  have pend : ∀ ρ', μ w A ρ' < μ w A ρ → Late.GoodP w A ρ' → ∀ e Ψ, Late.ElemFrom w ρ' (.pending e Ψ) →
      ElemFromE w ρ' (.pending e Ψ) := fun ρ' hlt hg' e Ψ h' =>
    (IH ρ' hlt hg' _ h').resolve_right fun ⟨_, _, _, hr⟩ => readyOf_pending hr
  cases h with
  | list hm hv ht hn =>
    by_cases hnp : Late.MayBePresent w ρ
    · have hnc : ¬ w.cut := fun h => hn h (top_changes F hg hnp)
      cases t with
      | ready x =>
        by_cases hrg : RowsGiven w ρ
        · exact Or.inl (ElemFromE.rows hm (rowsGiven_lists hrg hm hv) hv ht)
        · exact Or.inr ⟨hnc, ρ, FamOf.self hnp hrg, _, _, x, hm, hv, rfl, ht⟩
      | pending e Ψ =>
        left
        cases fam_pending F hnc hg hnp hm hv ht with
        | pass hr hf ht' =>
          obtain ⟨hg', hlt⟩ := F.ranked.read hg hr
          exact ElemFromE.pass hr hf (pend _ hlt hg' _ _ ht')
        | member hj hD hm' hr ht' =>
          obtain ⟨hg', hlt⟩ := F.ranked.read hg hr
          exact ElemFromE.member hj hD hm' hr (pend _ hlt hg' _ _ ht')
        | fallback hb hr ho ht' =>
          obtain ⟨hg', hlt⟩ := RKP.fallback_lt F.hyp hg.1 (fallback_not_leaf hr)
          exact ElemFromE.fallback hb hr ho (pend _ hlt ⟨hg', hg.2⟩ _ _ ht')
    · exact Or.inl (ElemFromE.list hm hv ht hnp)
  | map h₁ hp => exact Or.inl (ElemFromE.map h₁ hp)
  | pass hr hf ht =>
    obtain ⟨hg', hlt⟩ := F.ranked.read hg hr
    rcases IH _ hlt hg' t ht with h | ⟨hncut, σ, hσ, hrd⟩
    · exact Or.inl (ElemFromE.pass hr hf h)
    · exact Or.inr ⟨hncut, σ, FamOf.pass hr hf hσ, hrd⟩
  | member hj hD hm hr ht =>
    obtain ⟨hg', hlt⟩ := F.ranked.read hg hr
    rcases IH _ hlt hg' t ht with h | ⟨hncut, σ, hσ, hrd⟩
    · exact Or.inl (ElemFromE.member hj hD hm hr h)
    · exact Or.inr ⟨hncut, σ, FamOf.member hj hD hm hr hσ, hrd⟩
  | picked hx h₁ hp hl ht hnc =>
    obtain ⟨hgl, hltl⟩ := F.ranked.operand hg (Or.inr (Or.inl hx))
    have hl' := pend _ hltl hgl _ _ hl
    obtain ⟨hge, hlee⟩ := F.ranked.elem hgl hl
    have hlee := hlee (Late.tight_of_not_cut hnc _)
    rcases IH _ (lt_of_le_of_lt hlee hltl) hge t ht with h | ⟨hncut, σ, hσ, hrd⟩
    · exact Or.inl (ElemFromE.picked hx h₁ hp hl' h hnc)
    · exact Or.inr ⟨hncut, σ, FamOf.picked hx h₁ hp hl' hσ, hrd⟩
  | @head Φ l e Ψ v ts o _ hl hv ho ht hnc =>
    obtain ⟨hgl, hltl⟩ := F.ranked.operand hg (Or.inr (Or.inl rfl))
    have hel := Late.ElemFrom.list hl hv List.mem_cons_self (notCut hnc)
    obtain ⟨hge, hlee⟩ := F.ranked.elem hgl hel
    have hlee := hlee (notCut hnc)
    have IHe := IH _ (lt_of_le_of_lt hlee hltl) hge t ht
    by_cases hn : Late.MayBePresent w ⟨Φ, l⟩
    · have hcc : ¬ w.cut := fun h => hnc ⟨h, top_changes F hgl hn⟩
      obtain ⟨p, hp, hpp⟩ := hn
      have hl' := pend _ hltl hgl _ _ hel
      rcases IHe with h | ⟨hncut, σ, hσ, hrd⟩
      · exact Or.inl (ElemFromE.picked rfl hp hpp hl' h hcc)
      · exact Or.inr ⟨hncut, σ, FamOf.picked rfl hp hpp hl' hσ, hrd⟩
    · rcases IHe with h | ⟨hncut, σ, hσ, hrd⟩
      · exact Or.inl (ElemFromE.head hl hn hv ho h)
      · exact Or.inr ⟨hncut, σ, FamOf.head hl hn hv ho hσ, hrd⟩
  | @tail Φ l e Ψ v ts o _ hl hv hlt ho ht hnc =>
    obtain ⟨hgl, hltl⟩ := F.ranked.operand hg (Or.inr (Or.inl rfl))
    have hel := Late.ElemFrom.list hl hv (List.mem_of_getLast? hlt) (notCut hnc)
    obtain ⟨hge, hlee⟩ := F.ranked.elem hgl hel
    have hlee := hlee (notCut hnc)
    have IHe := IH _ (lt_of_le_of_lt hlee hltl) hge t ht
    by_cases hn : Late.MayBePresent w ⟨Φ, l⟩
    · have hcc : ¬ w.cut := fun h => hnc ⟨h, top_changes F hgl hn⟩
      obtain ⟨p, hp, hpp⟩ := hn
      have hl' := pend _ hltl hgl _ _ hel
      rcases IHe with h | ⟨hncut, σ, hσ, hrd⟩
      · exact Or.inl (ElemFromE.picked rfl hp hpp hl' h hcc)
      · exact Or.inr ⟨hncut, σ, FamOf.picked rfl hp hpp hl' hσ, hrd⟩
    · rcases IHe with h | ⟨hncut, σ, hσ, hrd⟩
      · exact Or.inl (ElemFromE.tail hl hn hv hlt ho h)
      · exact Or.inr ⟨hncut, σ, FamOf.tail hl hn hv hlt ho hσ, hrd⟩
  | found hl hv hk hf hc hch ho ht =>
    obtain ⟨hgl, hltl⟩ := F.ranked.operand hg (Or.inr (Or.inl rfl))
    have hel := Late.ElemFrom.list hl hv (List.mem_of_getElem? hk) fun _ => hch
    obtain ⟨hge, hlee⟩ := F.ranked.elem hgl hel
    have hlee := hlee fun _ => hch
    rcases IH _ (lt_of_le_of_lt hlee hltl) hge t ht with h | ⟨hncut, σ, hσ, hrd⟩
    · exact Or.inl (ElemFromE.found hl hv hk hf hc hch ho h)
    · exact Or.inr ⟨hncut, σ, FamOf.found hl hv hk hf hc hch ho hσ, hrd⟩
  | lateRows hl hb hD hm hs hT =>
    exact Or.inl (ElemFromE.rows
      (Late.MayOut.step (M := fun _ => none) (Late.AStep.supplied hb hD hm hs (Supplied.rows hT))
        (none_reads _))
      (GivenRows.supplied hb hD hm hs hT) rfl List.mem_cons_self)
  | lateMember hl hj hp hD hm ht => exact Or.inl (ElemFromE.lateMember hl hj hp hD hm ht)
  | lateElement hl hk he ht => exact Or.inl (ElemFromE.lateElement hl hk he ht)
  | latePicked hc hx h₁ hp hl ht => exact Or.inl (ElemFromE.latePicked hc hx h₁ hp hl ht)
  | fallback hb hr ho ht =>
    obtain ⟨hg', hlt⟩ := RKP.fallback_lt F.hyp hg.1 (fallback_not_leaf hr)
    rcases IH _ hlt ⟨hg', hg.2⟩ t ht with h | ⟨hncut, σ, hσ, hrd⟩
    · exact Or.inl (ElemFromE.fallback hb hr ho h)
    · exact Or.inr ⟨hncut, σ, FamOf.fallback hb hr ho hσ, hrd⟩

/-- **L.3, elements** (`ARec.Rep.elems`): for a good place, the elements of its lists are exactly
its explicit elements and the ready elements of the lists of the `Top` places whose families it
takes. -/
theorem fam_elems (F : FamWorld w A) {ρ : Place} (hg : Late.GoodP w A ρ) (t : Thunk) :
    Late.ElemFrom w ρ t ↔ ElemFromE w ρ t ∨ (¬ w.cut ∧ ∃ σ, FamOf w ρ σ ∧ Late.ReadyOf w σ t) := by
  refine ⟨fam_elems_mp F ρ hg t, ?_⟩
  rintro (h | ⟨hc, σ, hσ, hr⟩)
  · exact elemFromE_sound F h
  · exact famOf_sound F hc hσ t hr

/-- The places whose families a place takes are `Top`. -/
theorem famOf_top {π σ : Place} (h : FamOf w π σ) : Late.MayBePresent w σ := by
  induction h with
  | self hm => exact hm
  | pass _ _ _ ih => exact ih
  | member _ _ _ _ _ ih => exact ih
  | picked _ _ _ _ _ ih => exact ih
  | head _ _ _ _ _ ih => exact ih
  | tail _ _ _ _ _ _ ih => exact ih
  | found _ _ _ _ _ _ _ _ ih => exact ih
  | fallback _ _ _ _ ih => exact ih

/-! ## Instances (L.2, last row) -/

/-- **L.2, last row; L.3, instances.** A ready instance among the elements of a good place is the
forced value of an explicit element of the place, in a world with no late read. -/
theorem fam_insts (F : FamWorld w A) (hcut : ¬ w.cut) :
    ∀ ρ, Late.GoodP w A ρ → ∀ r, Late.ElemFrom w ρ (.ready (.inst r)) →
      ∃ t, ElemFromE w ρ t ∧ Late.ForceOut w t (.val (.inst r)) := by
  intro ρ
  induction ρ using (InvImage.wf (μ w A) wellFounded_lt).induction with
  | _ ρ IH =>
  intro hg r h
  cases h with
  | list hm hv ht =>
    by_cases hnp : Late.MayBePresent w ρ
    · rcases fam_elem_list F hcut hg hnp hm rfl hv ht with h | h | h | ⟨x, hx, hxr⟩
      · cases h with
        | pass hr hf ht' =>
          obtain ⟨hg', hlt⟩ := F.ranked.read hg hr
          obtain ⟨t', h', hfo⟩ := IH _ hlt hg' r ht'
          exact ⟨t', ElemFromE.pass hr hf h', hfo⟩
        | member hj hD hm' hr ht' =>
          obtain ⟨hg', hlt⟩ := F.ranked.read hg hr
          obtain ⟨t', h', hfo⟩ := IH _ hlt hg' r ht'
          exact ⟨t', ElemFromE.member hj hD hm' hr h', hfo⟩
        | fallback hb hr ho ht' =>
          obtain ⟨hg', hlt⟩ := RKP.fallback_lt F.hyp hg.1 (fallback_not_leaf hr)
          obtain ⟨t', h', hfo⟩ := IH _ hlt ⟨hg', hg.2⟩ r ht'
          exact ⟨t', ElemFromE.fallback hb hr ho h', hfo⟩
      · exact ⟨_, ElemFromE.rows hm h hv ht, Late.ForceOut.ready⟩
      · obtain ⟨Φ, l, t', r', rfl, hrr, hrd, ht', hfo⟩ := h
        cases hrr
        obtain ⟨hgl, hltl⟩ := F.ranked.operand hg (Or.inr (Or.inr (Or.inr rfl)))
        cases t' with
        | pending e Ψ =>
          exact ⟨_, ElemFromE.pass hrd rfl
            ((fam_elems_mp F _ hgl _ ht').resolve_right fun ⟨_, _, _, h⟩ =>
              readyOf_pending (e := e) (Ψ := Ψ) h), hfo⟩
        | ready x =>
          cases hfo
          obtain ⟨t'', h'', hfo''⟩ := IH _ hltl hgl _ ht'
          exact ⟨t'', ElemFromE.pass hrd rfl h'', hfo''⟩
      · cases hx
        exact absurd rfl (hxr r)
    · exact ⟨_, ElemFromE.list hm hv ht hnp, Late.ForceOut.ready⟩
  | pass hr hf ht =>
    obtain ⟨hg', hlt⟩ := F.ranked.read hg hr
    obtain ⟨t', h', hfo⟩ := IH _ hlt hg' r ht
    exact ⟨t', ElemFromE.pass hr hf h', hfo⟩
  | member hj hD hm hr ht =>
    obtain ⟨hg', hlt⟩ := F.ranked.read hg hr
    obtain ⟨t', h', hfo⟩ := IH _ hlt hg' r ht
    exact ⟨t', ElemFromE.member hj hD hm hr h', hfo⟩
  | picked hx h₁ hp hl ht hnc =>
    obtain ⟨hgl, hltl⟩ := F.ranked.operand hg (Or.inr (Or.inl hx))
    have hl' := (fam_elems_mp F _ hgl _ hl).resolve_right fun ⟨_, _, _, h⟩ => readyOf_pending h
    obtain ⟨hge, hlee⟩ := F.ranked.elem hgl hl
    have hlee := hlee (Late.tight_of_not_cut hnc _)
    obtain ⟨t', h', hfo⟩ := IH _ (lt_of_le_of_lt hlee hltl) hge r ht
    exact ⟨t', ElemFromE.picked hx h₁ hp hl' h' hnc, hfo⟩
  | @head Φ l e Ψ v ts o _ hl hv ho ht hnc =>
    obtain ⟨hgl, hltl⟩ := F.ranked.operand hg (Or.inr (Or.inl rfl))
    have hel := Late.ElemFrom.list hl hv List.mem_cons_self (notCut hnc)
    obtain ⟨hge, hlee⟩ := F.ranked.elem hgl hel
    have hlee := hlee (notCut hnc)
    obtain ⟨t', h', hfo⟩ := IH _ (lt_of_le_of_lt hlee hltl) hge r ht
    by_cases hn : Late.MayBePresent w ⟨Φ, l⟩
    · have hncut : ¬ w.cut := fun h => hnc ⟨h, top_changes F hgl hn⟩
      obtain ⟨p, hp, hpp⟩ := hn
      have hl' := (fam_elems_mp F _ hgl _ hel).resolve_right fun ⟨_, _, _, h⟩ => readyOf_pending h
      exact ⟨t', ElemFromE.picked rfl hp hpp hl' h' hncut, hfo⟩
    · exact ⟨t', ElemFromE.head hl hn hv ho h', hfo⟩
  | @tail Φ l e Ψ v ts o _ hl hv hlt ho ht hnc =>
    obtain ⟨hgl, hltl⟩ := F.ranked.operand hg (Or.inr (Or.inl rfl))
    have hel := Late.ElemFrom.list hl hv (List.mem_of_getLast? hlt) (notCut hnc)
    obtain ⟨hge, hlee⟩ := F.ranked.elem hgl hel
    have hlee := hlee (notCut hnc)
    obtain ⟨t', h', hfo⟩ := IH _ (lt_of_le_of_lt hlee hltl) hge r ht
    by_cases hn : Late.MayBePresent w ⟨Φ, l⟩
    · have hncut : ¬ w.cut := fun h => hnc ⟨h, top_changes F hgl hn⟩
      obtain ⟨p, hp, hpp⟩ := hn
      have hl' := (fam_elems_mp F _ hgl _ hel).resolve_right fun ⟨_, _, _, h⟩ => readyOf_pending h
      exact ⟨t', ElemFromE.picked rfl hp hpp hl' h' hncut, hfo⟩
    · exact ⟨t', ElemFromE.tail hl hn hv hlt ho h', hfo⟩
  | found hl hv hk hf hc hch ho ht =>
    obtain ⟨hgl, hltl⟩ := F.ranked.operand hg (Or.inr (Or.inl rfl))
    have hel := Late.ElemFrom.list hl hv (List.mem_of_getElem? hk) fun _ => hch
    obtain ⟨hge, hlee⟩ := F.ranked.elem hgl hel
    have hlee := hlee fun _ => hch
    obtain ⟨t', h', hfo⟩ := IH _ (lt_of_le_of_lt hlee hltl) hge r ht
    exact ⟨t', ElemFromE.found hl hv hk hf hc hch ho h', hfo⟩
  | lateRows hl => exact absurd hl hcut
  | lateMember hl => exact absurd hl.1 hcut
  | lateElement hl => exact absurd hl hcut
  | latePicked hl => exact absurd hl hcut
  | fallback hb hr ho ht =>
    obtain ⟨hg', hlt⟩ := RKP.fallback_lt F.hyp hg.1 (fallback_not_leaf hr)
    obtain ⟨t', h', hfo⟩ := IH _ hlt ⟨hg', hg.2⟩ r ht
    exact ⟨t', ElemFromE.fallback hb hr ho h', hfo⟩

end Family

end QueryDepthW

end Lemma.Ir
