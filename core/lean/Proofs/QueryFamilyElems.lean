module
public import Proofs.QueryFamilyLists
public import Specification.Ir.QueryAbs

/-! L2d, part 3b (design q5, revision 3, L.3): what a record holds of the elements of a place.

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

variable {w : World} {A : Annotations} {L : Limits}

/-- The explicit elements of a place (design L.3). -/
inductive ElemFromE (w : World) : Place → Thunk → Prop where
  | list {π : Place} {v : Value} {ts : List Thunk} {t : Thunk} (h : MayOut w π (.val v))
      (hv : v.asList? = some ts) (ht : t ∈ ts) (hn : ¬ MayBePresent w π) : ElemFromE w π t
  | rows {π : Place} {v : Value} {ts : List Thunk} {t : Thunk} (h : MayOut w π (.val v))
      (hr : GivenRows w π v) (hv : v.asList? = some ts) (ht : t ∈ ts) : ElemFromE w π t
  | map {Φ : Frame} {l b : Expr} {o₁ : Outcome} (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent) :
      ElemFromE w ⟨Φ, .map l b⟩ (.pending b (Φ.extend (.map l b) (.pending l Φ) 0))
  | pass {π ρ : Place} {t : Thunk} (hr : MayRead' w π ρ) (hf : Place.Flows π ρ)
      (ht : ElemFromE w ρ t) : ElemFromE w π t
  | member {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance}
      {D : Definition} {m : MemberDecl} {t : Thunk} (hj : MayOut w ⟨Φ, e⟩ (.val (.inst j)))
      (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
      (hr : MayRead' w ⟨Φ, .project e l ds ty⟩ ⟨j.frame l, m.expr⟩)
      (ht : ElemFromE w ⟨j.frame l, m.expr⟩ t) : ElemFromE w ⟨Φ, .project e l ds ty⟩ t
  | picked {Φ : Frame} {x l e : Expr} {Ψ : Frame} {o₁ : Outcome} {t : Thunk}
      (hx : x.picksFrom? = some l) (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent)
      (hl : ElemFromE w ⟨Φ, l⟩ (.pending e Ψ)) (ht : ElemFromE w ⟨Ψ, e⟩ t) : ElemFromE w ⟨Φ, x⟩ t
  | head {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {o : Outcome}
      {t : Thunk} (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hn : ¬ MayBePresent w ⟨Φ, l⟩)
      (hv : v.asList? = some (.pending e Ψ :: ts)) (ho : MayOut w ⟨Ψ, e⟩ o)
      (ht : ElemFromE w ⟨Ψ, e⟩ t) : ElemFromE w ⟨Φ, .first l⟩ t
  | tail {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {o : Outcome}
      {t : Thunk} (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hn : ¬ MayBePresent w ⟨Φ, l⟩)
      (hv : v.asList? = some ts) (hlt : ts.getLast? = some (.pending e Ψ)) (ho : MayOut w ⟨Ψ, e⟩ o)
      (ht : ElemFromE w ⟨Ψ, e⟩ t) : ElemFromE w ⟨Φ, .last l⟩ t
  | found {Φ : Frame} {l cond e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {k : Nat}
      {o : Outcome} {t : Thunk} (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
      (hk : ts[k]? = some (.pending e Ψ))
      (hf : ∀ k' t', k' < k → ts[k']? = some t' →
        MayOut w ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool false)))
      (hc : MayOut w ⟨Φ.extend (.find l cond) (.pending e Ψ) (k + 1), cond⟩ (.val (.bool true)))
      (hch : ¬ w.Changes ⟨Φ, l⟩) (ho : MayOut w ⟨Ψ, e⟩ o) (ht : ElemFromE w ⟨Ψ, e⟩ t) :
      ElemFromE w ⟨Φ, .find l cond⟩ t
  | fallback {Φ : Frame} {l : Nat} {e : Expr} {o : Outcome} {t : Thunk}
      (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = none)
      (ho : MayOut w ⟨Φ, e⟩ o) (ht : ElemFromE w ⟨Φ, e⟩ t) :
      ElemFromE w ⟨Φ, .given l (some e)⟩ t

/-- The `Top` places whose families a place takes the ready elements of (design L.3). -/
inductive FamOf (w : World) : Place → Place → Prop where
  | self {π : Place} (hm : MayBePresent w π) (hn : ¬ RowsGiven w π) : FamOf w π π
  | pass {π ρ σ : Place} (hr : MayRead' w π ρ) (hf : Place.Flows π ρ) (h : FamOf w ρ σ) :
      FamOf w π σ
  | member {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance}
      {D : Definition} {m : MemberDecl} {σ : Place} (hj : MayOut w ⟨Φ, e⟩ (.val (.inst j)))
      (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
      (hr : MayRead' w ⟨Φ, .project e l ds ty⟩ ⟨j.frame l, m.expr⟩)
      (h : FamOf w ⟨j.frame l, m.expr⟩ σ) : FamOf w ⟨Φ, .project e l ds ty⟩ σ
  | picked {Φ : Frame} {x l e : Expr} {Ψ : Frame} {o₁ : Outcome} {σ : Place}
      (hx : x.picksFrom? = some l) (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent)
      (hl : ElemFromE w ⟨Φ, l⟩ (.pending e Ψ)) (h : FamOf w ⟨Ψ, e⟩ σ) : FamOf w ⟨Φ, x⟩ σ
  | head {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {o : Outcome}
      {σ : Place} (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hn : ¬ MayBePresent w ⟨Φ, l⟩)
      (hv : v.asList? = some (.pending e Ψ :: ts)) (ho : MayOut w ⟨Ψ, e⟩ o)
      (h : FamOf w ⟨Ψ, e⟩ σ) : FamOf w ⟨Φ, .first l⟩ σ
  | tail {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {o : Outcome}
      {σ : Place} (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hn : ¬ MayBePresent w ⟨Φ, l⟩)
      (hv : v.asList? = some ts) (hlt : ts.getLast? = some (.pending e Ψ)) (ho : MayOut w ⟨Ψ, e⟩ o)
      (h : FamOf w ⟨Ψ, e⟩ σ) : FamOf w ⟨Φ, .last l⟩ σ
  | found {Φ : Frame} {l cond e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {k : Nat}
      {o : Outcome} {σ : Place} (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
      (hk : ts[k]? = some (.pending e Ψ))
      (hf : ∀ k' t', k' < k → ts[k']? = some t' →
        MayOut w ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool false)))
      (hc : MayOut w ⟨Φ.extend (.find l cond) (.pending e Ψ) (k + 1), cond⟩ (.val (.bool true)))
      (hch : ¬ w.Changes ⟨Φ, l⟩) (ho : MayOut w ⟨Ψ, e⟩ o) (h : FamOf w ⟨Ψ, e⟩ σ) :
      FamOf w ⟨Φ, .find l cond⟩ σ
  | fallback {Φ : Frame} {l : Nat} {e : Expr} {o : Outcome} {σ : Place}
      (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = none)
      (ho : MayOut w ⟨Φ, e⟩ o) (h : FamOf w ⟨Φ, e⟩ σ) : FamOf w ⟨Φ, .given l (some e)⟩ σ

/-! ## Soundness -/

theorem elemFromE_sound {π : Place} {t : Thunk} (h : ElemFromE w π t) : ElemFrom w π t := by
  induction h with
  | list h hv ht => exact ElemFrom.list h hv ht
  | rows h _ hv ht => exact ElemFrom.list h hv ht
  | map h₁ hp => exact ElemFrom.map h₁ hp
  | pass hr hf _ ih => exact ElemFrom.pass hr hf ih
  | member hj hD hm hr _ ih => exact ElemFrom.member hj hD hm hr ih
  | picked hx h₁ hp _ _ ihl iht => exact ElemFrom.picked hx h₁ hp ihl iht
  | head hl _ hv ho _ ih => exact ElemFrom.head hl hv ho ih
  | tail hl _ hv hlt ho _ ih => exact ElemFrom.tail hl hv hlt ho ih
  | found hl hv hk hf hc hch ho _ ih => exact ElemFrom.found hl hv hk hf hc hch ho ih
  | fallback hb hr ho _ ih => exact ElemFrom.fallback hb hr ho ih

theorem famOf_sound {π σ : Place} (h : FamOf w π σ) :
    ∀ t, ReadyOf w σ t → ElemFrom w π t := by
  induction h with
  | self =>
    rintro t ⟨v, ts, x, hm, hv, -, ht⟩
    exact ElemFrom.list hm hv ht
  | pass hr' hf _ ih => exact fun t hr => ElemFrom.pass hr' hf (ih t hr)
  | member hj hD hm hr' _ ih => exact fun t hr => ElemFrom.member hj hD hm hr' (ih t hr)
  | picked hx h₁ hp hl _ ih =>
    exact fun t hr => ElemFrom.picked hx h₁ hp (elemFromE_sound hl) (ih t hr)
  | head hl _ hv ho _ ih => exact fun t hr => ElemFrom.head hl hv ho (ih t hr)
  | tail hl _ hv hlt ho _ ih => exact fun t hr => ElemFrom.tail hl hv hlt ho (ih t hr)
  | found hl hv hk hf hc hch ho _ ih =>
    exact fun t hr => ElemFrom.found hl hv hk hf hc hch ho (ih t hr)
  | fallback hb hr' ho _ ih => exact fun t hr => ElemFrom.fallback hb hr' ho (ih t hr)

theorem readyOf_pending {σ : Place} {e : Expr} {Ψ : Frame} : ¬ ReadyOf w σ (.pending e Ψ) := by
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
of the lists of the `Top` places whose families it takes. -/
theorem fam_elems_mp (F : FamWorld w A L) :
    ∀ ρ, GoodP w A ρ → ∀ t, ElemFrom w ρ t → ElemFromE w ρ t ∨ ∃ σ, FamOf w ρ σ ∧ ReadyOf w σ t := by
  intro ρ
  induction ρ using (InvImage.wf (μ w A) wellFounded_lt).induction with
  | _ ρ IH =>
  intro hg t h
  have pend : ∀ ρ', μ w A ρ' < μ w A ρ → GoodP w A ρ' → ∀ e Ψ, ElemFrom w ρ' (.pending e Ψ) →
      ElemFromE w ρ' (.pending e Ψ) := fun ρ' hlt hg' e Ψ h' =>
    (IH ρ' hlt hg' _ h').resolve_right fun ⟨_, _, hr⟩ => readyOf_pending hr
  cases h with
  | list hm hv ht =>
    by_cases hnp : MayBePresent w ρ
    · cases t with
      | ready x =>
        by_cases hrg : RowsGiven w ρ
        · exact Or.inl (ElemFromE.rows hm (rowsGiven_lists hrg hm hv) hv ht)
        · exact Or.inr ⟨ρ, FamOf.self hnp hrg, _, _, x, hm, hv, rfl, ht⟩
      | pending e Ψ =>
        left
        cases fam_pending F hg hnp hm hv ht with
        | pass hr hf ht' =>
          obtain ⟨hg', hlt⟩ := F.ranked.read hg hr
          exact ElemFromE.pass hr hf (pend _ hlt hg' _ _ ht')
        | member hj hD hm' hr ht' =>
          obtain ⟨hg', hlt⟩ := F.ranked.read hg hr
          exact ElemFromE.member hj hD hm' hr (pend _ hlt hg' _ _ ht')
        | fallback hb hr ho ht' =>
          obtain ⟨hg', hlt⟩ := RKP.fallback_lt F.hyp hg (fallback_not_leaf hr)
          exact ElemFromE.fallback hb hr ho (pend _ hlt hg' _ _ ht')
    · exact Or.inl (ElemFromE.list hm hv ht hnp)
  | map h₁ hp => exact Or.inl (ElemFromE.map h₁ hp)
  | pass hr hf ht =>
    obtain ⟨hg', hlt⟩ := F.ranked.read hg hr
    rcases IH _ hlt hg' t ht with h | ⟨σ, hσ, hrd⟩
    · exact Or.inl (ElemFromE.pass hr hf h)
    · exact Or.inr ⟨σ, FamOf.pass hr hf hσ, hrd⟩
  | member hj hD hm hr ht =>
    obtain ⟨hg', hlt⟩ := F.ranked.read hg hr
    rcases IH _ hlt hg' t ht with h | ⟨σ, hσ, hrd⟩
    · exact Or.inl (ElemFromE.member hj hD hm hr h)
    · exact Or.inr ⟨σ, FamOf.member hj hD hm hr hσ, hrd⟩
  | picked hx h₁ hp hl ht =>
    obtain ⟨hgl, hltl⟩ := F.ranked.operand hg (Or.inr (Or.inl hx))
    have hl' := pend _ hltl hgl _ _ hl
    obtain ⟨hge, hlee⟩ := F.ranked.elem hgl hl
    rcases IH _ (lt_of_le_of_lt hlee hltl) hge t ht with h | ⟨σ, hσ, hrd⟩
    · exact Or.inl (ElemFromE.picked hx h₁ hp hl' h)
    · exact Or.inr ⟨σ, FamOf.picked hx h₁ hp hl' hσ, hrd⟩
  | @head Φ l e Ψ v ts o _ hl hv ho ht =>
    obtain ⟨hgl, hltl⟩ := F.ranked.operand hg (Or.inr (Or.inl rfl))
    have hel := ElemFrom.list hl hv List.mem_cons_self
    obtain ⟨hge, hlee⟩ := F.ranked.elem hgl hel
    have IHe := IH _ (lt_of_le_of_lt hlee hltl) hge t ht
    by_cases hn : MayBePresent w ⟨Φ, l⟩
    · obtain ⟨p, hp, hpp⟩ := hn
      have hl' := pend _ hltl hgl _ _ hel
      rcases IHe with h | ⟨σ, hσ, hrd⟩
      · exact Or.inl (ElemFromE.picked rfl hp hpp hl' h)
      · exact Or.inr ⟨σ, FamOf.picked rfl hp hpp hl' hσ, hrd⟩
    · rcases IHe with h | ⟨σ, hσ, hrd⟩
      · exact Or.inl (ElemFromE.head hl hn hv ho h)
      · exact Or.inr ⟨σ, FamOf.head hl hn hv ho hσ, hrd⟩
  | @tail Φ l e Ψ v ts o _ hl hv hlt ho ht =>
    obtain ⟨hgl, hltl⟩ := F.ranked.operand hg (Or.inr (Or.inl rfl))
    have hel := ElemFrom.list hl hv (List.mem_of_getLast? hlt)
    obtain ⟨hge, hlee⟩ := F.ranked.elem hgl hel
    have IHe := IH _ (lt_of_le_of_lt hlee hltl) hge t ht
    by_cases hn : MayBePresent w ⟨Φ, l⟩
    · obtain ⟨p, hp, hpp⟩ := hn
      have hl' := pend _ hltl hgl _ _ hel
      rcases IHe with h | ⟨σ, hσ, hrd⟩
      · exact Or.inl (ElemFromE.picked rfl hp hpp hl' h)
      · exact Or.inr ⟨σ, FamOf.picked rfl hp hpp hl' hσ, hrd⟩
    · rcases IHe with h | ⟨σ, hσ, hrd⟩
      · exact Or.inl (ElemFromE.tail hl hn hv hlt ho h)
      · exact Or.inr ⟨σ, FamOf.tail hl hn hv hlt ho hσ, hrd⟩
  | found hl hv hk hf hc hch ho ht =>
    obtain ⟨hgl, hltl⟩ := F.ranked.operand hg (Or.inr (Or.inl rfl))
    have hel := ElemFrom.list hl hv (List.mem_of_getElem? hk)
    obtain ⟨hge, hlee⟩ := F.ranked.elem hgl hel
    rcases IH _ (lt_of_le_of_lt hlee hltl) hge t ht with h | ⟨σ, hσ, hrd⟩
    · exact Or.inl (ElemFromE.found hl hv hk hf hc hch ho h)
    · exact Or.inr ⟨σ, FamOf.found hl hv hk hf hc hch ho hσ, hrd⟩
  | fallback hb hr ho ht =>
    obtain ⟨hg', hlt⟩ := RKP.fallback_lt F.hyp hg (fallback_not_leaf hr)
    rcases IH _ hlt hg' t ht with h | ⟨σ, hσ, hrd⟩
    · exact Or.inl (ElemFromE.fallback hb hr ho h)
    · exact Or.inr ⟨σ, FamOf.fallback hb hr ho hσ, hrd⟩

/-- **L.3, elements** (`ARec.Rep.elems`): for a good place, the elements of its lists are exactly
its explicit elements and the ready elements of the lists of the `Top` places whose families it
takes. -/
theorem fam_elems (F : FamWorld w A L) {ρ : Place} (hg : GoodP w A ρ) (t : Thunk) :
    ElemFrom w ρ t ↔ ElemFromE w ρ t ∨ ∃ σ, FamOf w ρ σ ∧ ReadyOf w σ t := by
  refine ⟨fam_elems_mp F ρ hg t, ?_⟩
  rintro (h | ⟨σ, hσ, hr⟩)
  · exact elemFromE_sound h
  · exact famOf_sound hσ t hr

/-- The places whose families a place takes are `Top`. -/
theorem famOf_top {π σ : Place} (h : FamOf w π σ) : MayBePresent w σ := by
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
forced value of an explicit element of the place. -/
theorem fam_insts (F : FamWorld w A L) :
    ∀ ρ, GoodP w A ρ → ∀ r, ElemFrom w ρ (.ready (.inst r)) →
      ∃ t, ElemFromE w ρ t ∧ ForceOut w t (.val (.inst r)) := by
  intro ρ
  induction ρ using (InvImage.wf (μ w A) wellFounded_lt).induction with
  | _ ρ IH =>
  intro hg r h
  cases h with
  | list hm hv ht =>
    by_cases hnp : MayBePresent w ρ
    · rcases fam_elem_list F hg hnp hm rfl hv ht with h | h | h | ⟨x, hx, hxr⟩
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
          obtain ⟨hg', hlt⟩ := RKP.fallback_lt F.hyp hg (fallback_not_leaf hr)
          obtain ⟨t', h', hfo⟩ := IH _ hlt hg' r ht'
          exact ⟨t', ElemFromE.fallback hb hr ho h', hfo⟩
      · exact ⟨_, ElemFromE.rows hm h hv ht, ForceOut.ready⟩
      · obtain ⟨Φ, l, t', r', rfl, hrr, hrd, ht', hfo⟩ := h
        cases hrr
        obtain ⟨hgl, hltl⟩ := F.ranked.operand hg (Or.inr (Or.inr (Or.inr rfl)))
        cases t' with
        | pending e Ψ =>
          exact ⟨_, ElemFromE.pass hrd rfl
            ((fam_elems_mp F _ hgl _ ht').resolve_right fun ⟨_, _, h⟩ =>
              readyOf_pending (e := e) (Ψ := Ψ) h), hfo⟩
        | ready x =>
          cases hfo
          obtain ⟨t'', h'', hfo''⟩ := IH _ hltl hgl _ ht'
          exact ⟨t'', ElemFromE.pass hrd rfl h'', hfo''⟩
      · cases hx
        exact absurd rfl (hxr r)
    · exact ⟨_, ElemFromE.list hm hv ht hnp, ForceOut.ready⟩
  | pass hr hf ht =>
    obtain ⟨hg', hlt⟩ := F.ranked.read hg hr
    obtain ⟨t', h', hfo⟩ := IH _ hlt hg' r ht
    exact ⟨t', ElemFromE.pass hr hf h', hfo⟩
  | member hj hD hm hr ht =>
    obtain ⟨hg', hlt⟩ := F.ranked.read hg hr
    obtain ⟨t', h', hfo⟩ := IH _ hlt hg' r ht
    exact ⟨t', ElemFromE.member hj hD hm hr h', hfo⟩
  | picked hx h₁ hp hl ht =>
    obtain ⟨hgl, hltl⟩ := F.ranked.operand hg (Or.inr (Or.inl hx))
    have hl' := (fam_elems_mp F _ hgl _ hl).resolve_right fun ⟨_, _, h⟩ => readyOf_pending h
    obtain ⟨hge, hlee⟩ := F.ranked.elem hgl hl
    obtain ⟨t', h', hfo⟩ := IH _ (lt_of_le_of_lt hlee hltl) hge r ht
    exact ⟨t', ElemFromE.picked hx h₁ hp hl' h', hfo⟩
  | @head Φ l e Ψ v ts o _ hl hv ho ht =>
    obtain ⟨hgl, hltl⟩ := F.ranked.operand hg (Or.inr (Or.inl rfl))
    have hel := ElemFrom.list hl hv List.mem_cons_self
    obtain ⟨hge, hlee⟩ := F.ranked.elem hgl hel
    obtain ⟨t', h', hfo⟩ := IH _ (lt_of_le_of_lt hlee hltl) hge r ht
    by_cases hn : MayBePresent w ⟨Φ, l⟩
    · obtain ⟨p, hp, hpp⟩ := hn
      have hl' := (fam_elems_mp F _ hgl _ hel).resolve_right fun ⟨_, _, h⟩ => readyOf_pending h
      exact ⟨t', ElemFromE.picked rfl hp hpp hl' h', hfo⟩
    · exact ⟨t', ElemFromE.head hl hn hv ho h', hfo⟩
  | @tail Φ l e Ψ v ts o _ hl hv hlt ho ht =>
    obtain ⟨hgl, hltl⟩ := F.ranked.operand hg (Or.inr (Or.inl rfl))
    have hel := ElemFrom.list hl hv (List.mem_of_getLast? hlt)
    obtain ⟨hge, hlee⟩ := F.ranked.elem hgl hel
    obtain ⟨t', h', hfo⟩ := IH _ (lt_of_le_of_lt hlee hltl) hge r ht
    by_cases hn : MayBePresent w ⟨Φ, l⟩
    · obtain ⟨p, hp, hpp⟩ := hn
      have hl' := (fam_elems_mp F _ hgl _ hel).resolve_right fun ⟨_, _, h⟩ => readyOf_pending h
      exact ⟨t', ElemFromE.picked rfl hp hpp hl' h', hfo⟩
    · exact ⟨t', ElemFromE.tail hl hn hv hlt ho h', hfo⟩
  | found hl hv hk hf hc hch ho ht =>
    obtain ⟨hgl, hltl⟩ := F.ranked.operand hg (Or.inr (Or.inl rfl))
    have hel := ElemFrom.list hl hv (List.mem_of_getElem? hk)
    obtain ⟨hge, hlee⟩ := F.ranked.elem hgl hel
    obtain ⟨t', h', hfo⟩ := IH _ (lt_of_le_of_lt hlee hltl) hge r ht
    exact ⟨t', ElemFromE.found hl hv hk hf hc hch ho h', hfo⟩
  | fallback hb hr ho ht =>
    obtain ⟨hg', hlt⟩ := RKP.fallback_lt F.hyp hg (fallback_not_leaf hr)
    obtain ⟨t', h', hfo⟩ := IH _ hlt hg' r ht
    exact ⟨t', ElemFromE.fallback hb hr ho h', hfo⟩

end Family

end QueryDepthW

end Lemma.Ir
