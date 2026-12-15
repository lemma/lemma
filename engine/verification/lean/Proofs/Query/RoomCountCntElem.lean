module
public import Proofs.Query.RoomCountCntInv

/-! Layer 9 of the room (route B), CNT, `cnt_sound` part 3: **where the elements of a place come
from**.

`elem_cases`: an element of a good place is
- an element by a rule that reads no list of the place (`ElemStep`: `pass`, `member`, `fallback`),
- an element of a list of rows that a `given` makes itself (`GivenRows`),
- an instance of a row of `index`, forced from an element of its list (`KeyedFrom`),
- a supplied ready value that is no instance (`SupScalar`),
- an element of a `list` or of a `map` of a list value (`LMCase`), or
- the body of a `map` at the unknown element (`ElemFrom.map`, `MapA`).

`elem_list_cases` is `fam_elem_list` (`QueryFamilyLists`) for every good place, not only one that may
have a `present` source: a `list` and a `map` of a list value then add their elements (`LMCase`). -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo

variable {w : World} {A : Annotations} {L : Limits}

/-- The elements of a `list`, and those of a `map` of a list value: its body at each element. -/
inductive LMCase (w : World) : Place → Thunk → Prop where
  | lst {Φ : Frame} {es : List Expr} {ty : Elem} {e : Expr} (he : e ∈ es) :
      LMCase w ⟨Φ, .list es ty⟩ (.pending e Φ)
  | mapV {Φ : Frame} {l b : Expr} {v : Value} {ts : List Thunk} {j : Nat} {t : Thunk}
      (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) (hj : ts[j]? = some t)
      (hch : ¬ w.Changes ⟨Φ, l⟩) :
      LMCase w ⟨Φ, .map l b⟩ (.pending b (Φ.extend (.map l b) t (j + 1)))

/-- An element of a list value of a good place (`fam_elem_list` with no `present` source asked). -/
theorem elem_list_origins (F : FamWorld w A L) {ρ : Place} (hg : GoodP w A ρ) {o : Outcome} (h : MayOut w ρ o) {v : Value} (ho : o = .val v)
    {ts : List Thunk} (hv : v.asList? = some ts) {t : Thunk} (ht : t ∈ ts) :
    ElemStep w ρ t ∨ GivenRows w ρ v ∨ KeyedFrom w ρ t ∨ (SupScalar t ∧ ∃ l v, w.ctx.req (ρ.frame.keyOf l) = some v) ∨ LMCase w ρ t := by
  have hv' : v.asList? ≠ none := by rw [hv]; simp
  have hrig : ¬ v.Rigid := fun hr => hv' hr.asList_none
  by_cases hE : ElemExpr ρ.expr
  · subst ho
    exact absurd (elemExpr_noList F.hyp hg hE h) hv'
  cases h with
  | free _ _ hv'' => exact absurd (hv'' v ho) hrig
  | split _ _ _ hv'' => exact absurd (hv'' v ho) hrig
  | opened _ _ _ _ hv'' => exact absurd (hv'' v ho) hrig
  | unknown _ hv'' => exact absurd (hv'' v ho) hrig
  | pickFree _ _ _ hv'' => exact absurd (hv'' v ho) hrig
  | changing _ _ hv'' => exact absurd (hv'' v ho) hrig
  | element => exact absurd trivial hE
  | product => exact absurd trivial hE
  | pick hx => exact absurd (elemExpr_pick hx) hE
  | step hA hr =>
    cases hA with
    | supplied hb hD hm' hs hS =>
      cases hS with
      | shape => exact absurd ho (raise_not_val _ _ _ v)
      | rows hT hN =>
        cases ho
        exact Or.inr (Or.inl (GivenRows.supplied hb hD hm' hs hT hN))
    | openReads => exact absurd ho (raise_not_val _ _ _ v)
    | member hj hD hm' hM =>
      subst ho
      exact Or.inl (ElemStep.member hj hD hm' (MayRead'.step (AStep.member hj hD hm' hM) hr
        (by simp)) (ElemFrom.list (hr _ (by simp) _ hM) hv ht))
    | head => exact absurd trivial hE
    | tail => exact absurd trivial hE
    | found => exact absurd trivial hE
    | keys hx hl hvl hK hko =>
      have hx' := hx
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
      · exact absurd trivial hE
      · subst ho
        obtain ⟨vs, hvs, hf⟩ := strict_val_of hko
        obtain ⟨rows, r, hrows, hr', rfl⟩ := keyedOut_rows hf hv ht
        obtain ⟨t', ht', hfo⟩ := keysW_rows _ hK hvs _ hrows r hr'
        exact Or.inr (Or.inr (Or.inl ⟨_, _, t', r.1, rfl, rfl,
          MayRead'.step (AStep.keys hx' hl hvl hK hko) hr List.mem_cons_self,
          ElemFrom.list hl hvl ht', hfo⟩))
    | step hs hE' hC hD' =>
      have hrd := fun {r} (hm' : r ∈ _) => MayRead'.step (AStep.step hs hE' hC hD') hr hm'
      cases hs with
      | boolean => exact absurd trivial hE
      | number => exact absurd trivial hE
      | text => exact absurd trivial hE
      | self => exact absurd trivial hE
      | «name» hD hm' hM =>
        subst ho
        exact Or.inl (ElemStep.pass (hrd (List.mem_singleton_self _)) trivial
          (ElemFrom.list (hr _ (List.mem_singleton_self _) _ hM) hv ht))
      | binder => exact absurd trivial hE
      | project hj hD hm' hM =>
        subst ho
        exact Or.inl (ElemStep.member (hr _ (by simp) _ hj) hD hm' (hrd (by simp))
          (ElemFrom.list (hr _ (by simp) _ hM) hv ht))
      | projectNone _ hn => exact absurd ho (hn v)
      | apply => exact absurd trivial hE
      | givenBound hb hF =>
        cases hF with
        | ready =>
          obtain ⟨e', Ψ', h'⟩ := good_argument hg hb
          cases h'
        | pending hM =>
          subst ho
          exact Or.inl (ElemStep.pass (hrd (List.mem_singleton_self _)) ⟨_, _, hb, rfl⟩
            (ElemFrom.list (hr _ (List.mem_singleton_self _) _ hM) hv ht))
      | givenSupplied hb hD hm' hreq hR =>
        subst ho
        rcases givenSupplied_lists hb hD hm' hreq hR hv with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h t ht,_,_,hreq⟩)))
      | givenFallback hb hreq hM =>
        subst ho
        exact Or.inl (ElemStep.fallback hb hreq (hr _ (List.mem_singleton_self _) _ hM)
          (ElemFrom.list (hr _ (List.mem_singleton_self _) _ hM) hv ht))
      | givenPresent => exact absurd ho (raise_not_val _ _ _ v)
      | unit => exact absurd trivial hE
      | sizeOf _ _ _ _ hso =>
        subst ho
        exact absurd (sizeOut_noList hso) hv'
      | prim => exact absurd trivial hE
      | range => exact absurd trivial hE
      | lower => exact absurd trivial hE
      | upper => exact absurd trivial hE
      | member => exact absurd trivial hE
      | and => exact absurd trivial hE
      | or => exact absurd trivial hE
      | choose hC =>
        subst ho
        rcases chooses_out hC with ⟨q, hq, hM, hf, hx⟩ | hn
        · refine Or.inl (ElemStep.pass (hrd hq) ⟨hf, ?_⟩ (ElemFrom.list (hr _ hq _ hM) hv ht))
          rcases hx with hx | hx
          · exact Or.inl hx
          · exact Or.inr (by simpa [List.map_reverse] using hx)
        · exact absurd rfl (hn v)
      | violate _ hvo =>
        subst ho
        obtain ⟨vs, -, hf⟩ := strict_val_of hvo
        exact absurd (Option.some.inj hf) (raise_not_val _ _ _ v)
      | list =>
        cases ho
        simp only [Value.asList?, Option.some.injEq] at hv
        subst hv
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
        exact Or.inr (Or.inr (Or.inr (Or.inr (LMCase.lst he))))
      | append hgt hao =>
        subst ho
        obtain ⟨x, y, rfl, hMx, hMy⟩ := gets_pair hgt
        obtain ⟨vs, hvs, hf⟩ := strict_val_of hao
        obtain ⟨a, b, rfl, rfl, rfl⟩ := mapM_pair hvs
        obtain ⟨a', b', hab, xa, yb, hxa, hyb, hmem⟩ := appendOut_mem hf hv
        cases hab
        rcases hmem _ ht with hin | hin
        · exact Or.inl (ElemStep.pass (hrd (by simp)) (Or.inl rfl)
            (ElemFrom.list (hr _ (by simp) _ hMx) hxa hin))
        · exact Or.inl (ElemStep.pass (hrd (by simp)) (Or.inr rfl)
            (ElemFrom.list (hr _ (by simp) _ hMy) hyb hin))
      | map hl hvl =>
        cases ho
        simp only [Value.asList?, Option.some.injEq] at hv
        subst hv
        obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp ht
        exact Or.inr (Or.inr (Or.inr (Or.inr (LMCase.mapV (hr _ List.mem_cons_self _ hl) hvl
          (List.getElem?_eq_getElem hj) (hC _ _ rfl)))))
      | mapNone _ hn => exact absurd ho (hn v)
      | filter hl hvl _ hfo =>
        subst ho
        obtain ⟨vs, -, hf⟩ := strict_val_of hfo
        simp only [Option.some.injEq, Outcome.val.injEq] at hf
        subst hf
        simp only [Value.asList?, Option.some.injEq] at hv
        subst hv
        exact Or.inl (ElemStep.pass (hrd List.mem_cons_self) rfl
          (ElemFrom.list (hr _ List.mem_cons_self _ hl) hvl (FIter.keep_mem ht)))
      | filterNone _ hn => exact absurd ho (hn v)
      | sort hl hvl _ hso =>
        subst ho
        obtain ⟨vs, -, hf⟩ := strict_val_of hso
        simp only [Option.some.injEq, Outcome.val.injEq] at hf
        subst hf
        simp only [Value.asList?, Option.some.injEq] at hv
        subst hv
        exact Or.inl (ElemStep.pass (hrd List.mem_cons_self) rfl
          (ElemFrom.list (hr _ List.mem_cons_self _ hl) hvl (FIter.sortThunks_mem ht)))
      | sortNone _ hn => exact absurd ho (hn v)
      | find => exact absurd trivial hE
      | findNone => exact absurd trivial hE
      | any => exact absurd trivial hE
      | anyNone => exact absurd trivial hE
      | all => exact absurd trivial hE
      | allNone => exact absurd trivial hE
      | sum => exact absurd trivial hE
      | sumNone => exact absurd trivial hE
      | product => exact absurd trivial hE
      | productNone => exact absurd trivial hE
      | top hgt hto =>
        subst ho
        obtain ⟨x, y, rfl, hMx, -⟩ := gets_pair hgt
        obtain ⟨vs, hvs, hf⟩ := strict_val_of hto
        obtain ⟨a, b, rfl, rfl, rfl⟩ := mapM_pair hvs
        obtain ⟨a', n, hab, ts₀, ha, hmem⟩ := topOut_mem hf hv
        cases hab
        exact Or.inl (ElemStep.pass (hrd (by simp)) rfl
          (ElemFrom.list (hr _ (by simp) _ hMx) ha (hmem _ ht)))
      | first => exact absurd trivial hE
      | firstEmpty => exact absurd trivial hE
      | firstNone => exact absurd trivial hE
      | last => exact absurd trivial hE
      | lastEmpty => exact absurd trivial hE
      | lastNone => exact absurd trivial hE
      | unique => exact absurd trivial hE
      | uniqueNone => exact absurd trivial hE
      | index hl hvl hK hio =>
        subst ho
        obtain ⟨vs, hvs, hf⟩ := strict_val_of hio
        obtain ⟨rows, r, hrows, hr', rfl⟩ := keyedOut_rows hf hv ht
        obtain ⟨t', ht', rt, hF, hsub⟩ := QuerySimStepList.keys_rows hK hvs _ hrows r hr'
        have hfo := (forceOutC_of_forces hF (fun x hx => List.mem_cons_of_mem _ (hsub x hx)) hr).1
        exact Or.inr (Or.inr (Or.inl ⟨_, _, t', r.1, rfl, rfl, hrd List.mem_cons_self,
          ElemFrom.list (hr _ List.mem_cons_self _ hl) hvl ht', hfo⟩))
      | indexNone _ hn => exact absurd ho (hn v)
      | lookup => exact absurd trivial hE

theorem elem_list_cases (F : FamWorld w A L) {ρ : Place} (hg : GoodP w A ρ) {o : Outcome} (h : MayOut w ρ o) {v : Value} (ho : o = .val v)
    {ts : List Thunk} (hv : v.asList? = some ts) {t : Thunk} (ht : t ∈ ts) :
    ElemStep w ρ t ∨ GivenRows w ρ v ∨ KeyedFrom w ρ t ∨ SupScalar t ∨ LMCase w ρ t := by
  exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_left And.left)))
    (elem_list_origins F hg h ho hv ht)

/-- The body of a `map` at the unknown element (`ElemFrom.map`). -/
def MapA (w : World) (π : Place) (t : Thunk) : Prop :=
  ∃ Φ l b o₁, π = ⟨Φ, .map l b⟩ ∧ MayOut w ⟨Φ, l⟩ o₁ ∧ o₁.HasPresent ∧
    t = .pending b (Φ.extend (.map l b) (.pending l Φ) 0)

/-- **Where an element of a good place comes from.** -/
theorem elem_origins (F : FamWorld w A L) {π : Place} (hg : GoodP w A π) {t : Thunk}
    (h : ElemFrom w π t) :
    ElemStep w π t ∨ (∃ v ts, MayOut w π (.val v) ∧ GivenRows w π v ∧ v.asList? = some ts ∧
      t ∈ ts) ∨ KeyedFrom w π t ∨ (SupScalar t ∧ ∃ l v, w.ctx.req (π.frame.keyOf l) = some v) ∨ LMCase w π t ∨ MapA w π t := by
  by_cases hE : ElemExpr π.expr
  · exact absurd h (elemExpr_noElem F.hyp hg hE t)
  cases h with
  | list hm hv ht =>
    rcases elem_list_origins F hg hm rfl hv ht with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨_, _, hm, h, hv, ht⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  | map h₁ hp => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, rfl, h₁, hp, rfl⟩))))
  | pass hr hf ht => exact Or.inl (ElemStep.pass hr hf ht)
  | member hj hD hm hr ht => exact Or.inl (ElemStep.member hj hD hm hr ht)
  | picked hx => exact absurd (elemExpr_pick hx) hE
  | head => exact absurd trivial hE
  | tail => exact absurd trivial hE
  | found => exact absurd trivial hE
  | fallback hb hr ho ht => exact Or.inl (ElemStep.fallback hb hr ho ht)


theorem elem_cases (F : FamWorld w A L) {π : Place} (hg : GoodP w A π) {t : Thunk}
    (h : ElemFrom w π t) :
    ElemStep w π t ∨ (∃ v ts, MayOut w π (.val v) ∧ GivenRows w π v ∧ v.asList? = some ts ∧
      t ∈ ts) ∨ KeyedFrom w π t ∨ SupScalar t ∨ LMCase w π t ∨ MapA w π t := by
  exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_left And.left)))
    (elem_origins F hg h)

end Lemma.Link.RoomCount.CntS
