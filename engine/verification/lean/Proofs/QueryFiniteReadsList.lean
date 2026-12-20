module
public import Proofs.QueryFiniteReadsStep

/-! The rules that read a list: a list operator reads its list and
its body at the elements of a list its list may have, at positions up to its length; `find` also
forces the element found; `first` and `last` force an element; `unique` and `index` force every
element and read the members of the key of the instance it may be. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations}

/-- What a rule that reads the list `l` reads: the list, and the element places of a list it may
have with the body `b`, and what forcing an element of it reads. -/
def finBListCover (w : World) (A : Annotations) (π : Place) (Φ : Frame) (e l b : Expr) :
    Set Place :=
  {⟨Φ, l⟩} ∪ ⋃ ts ∈ finBLists w A π ⟨Φ, l⟩,
    (finBElemPlaces e b Φ ts ∪ ⋃ t ∈ {t | t ∈ ts}, {ρ | ρ ∈ t.reads})

theorem finB_listCover_finite {π : Place} (hIH : finIH w A π) (Φ : Frame) (e l b : Expr) :
    (finBListCover w A π Φ e l b).Finite :=
  (Set.finite_singleton _).union (Set.Finite.biUnion (finB_lists_finite hIH) fun ts _ =>
    (finB_elemPlaces_finite e b Φ ts).union
      (Set.Finite.biUnion (List.finite_toSet ts) fun t _ => List.finite_toSet t.reads))

theorem finB_cover_elem {π : Place} {Φ : Frame} {e l b : Expr} {ts : List Thunk} {ρ : Place}
    (hts : ts ∈ finBLists w A π ⟨Φ, l⟩) (hρ : ρ ∈ finBElemPlaces e b Φ ts) :
    ρ ∈ finBListCover w A π Φ e l b :=
  Or.inr (Set.mem_biUnion hts (Or.inl hρ))

theorem finB_cover_reads {π : Place} {Φ : Frame} {e l b : Expr} {ts : List Thunk} {t : Thunk}
    {ρ : Place} (hts : ts ∈ finBLists w A π ⟨Φ, l⟩) (ht : t ∈ ts) (hρ : ρ ∈ t.reads) :
    ρ ∈ finBListCover w A π Φ e l b :=
  Or.inr (Set.mem_biUnion hts (Or.inr (Set.mem_biUnion (s := {t | t ∈ ts}) ht hρ)))

theorem finB_cover_places {π : Place} {Φ : Frame} {e l b : Expr} {ts : List Thunk} {ρ : Place}
    (hts : ts ∈ finBLists w A π ⟨Φ, l⟩) (hρ : ρ ∈ elementPlaces e Φ ts b) :
    ρ ∈ finBListCover w A π Φ e l b :=
  finB_cover_elem hts (finB_elementPlaces_mem hρ)

/-- A read of a list rule: its list, or an element place, or what forcing an element reads. -/
theorem finB_cover_cons {π : Place} {Φ : Frame} {e l b : Expr} {ts : List Thunk} {ρ : Place}
    (hts : ts ∈ finBLists w A π ⟨Φ, l⟩) (hρ : ρ ∈ (⟨Φ, l⟩ : Place) :: elementPlaces e Φ ts b) :
    ρ ∈ finBListCover w A π Φ e l b := by
  rcases List.mem_cons.mp hρ with rfl | hρ
  · exact Or.inl rfl
  · exact finB_cover_places hts hρ

theorem finB_reads_listOp (hR : RankedWorld w A) {Φ : Frame} {e l b : Expr}
    (hb : e.bodyOp? = some (l, b)) (hg : GoodP w A ⟨Φ, e⟩) (hIH : finIH w A ⟨Φ, e⟩) :
    (finBReads w ⟨Φ, e⟩).Finite := by
  refine (finB_listCover_finite hIH Φ e l b).subset ?_
  rintro ρ ⟨M, rs, o, h, hr, hρ⟩
  have hlow := fun x (hx : x ∈ rs) => finB_low hR hg h hr hx
  cases e <;> simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hb <;>
    obtain ⟨rfl, rfl⟩ := hb
  · -- map
    have hs := finB_step_or h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    cases hs <;> (simp only [List.mem_singleton] at hρ; exact Or.inl hρ)
  · -- filter
    have hs := finB_step_or h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    cases hs with
    | filter hl hv _ _ =>
      exact finB_cover_cons ⟨hlow _ List.mem_cons_self, _, hr _ List.mem_cons_self _ hl, hv⟩ hρ
    | filterNone => simp only [List.mem_singleton] at hρ; exact Or.inl hρ
  · -- sort
    have hs := finB_step_or h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    cases hs with
    | sort hl hv _ _ =>
      exact finB_cover_cons ⟨hlow _ List.mem_cons_self, _, hr _ List.mem_cons_self _ hl, hv⟩ hρ
    | sortNone => simp only [List.mem_singleton] at hρ; exact Or.inl hρ
  · -- find
    cases h with
    | step hs =>
      cases hs with
      | find hl hv hF =>
        have hts : _ ∈ finBLists w A _ _ :=
          ⟨hlow _ List.mem_cons_self, _, hr _ List.mem_cons_self _ hl, hv⟩
        rcases List.mem_cons.mp hρ with rfl | hρ
        · exact Or.inl rfl
        · rcases finB_finds_mem hF ρ hρ with ⟨j, t, hj, rfl⟩ | ⟨t, ht, hρ⟩
          · refine finB_cover_elem hts ⟨t, List.mem_of_getElem? hj, 1 + j, ?_, rfl⟩
            have := (List.getElem?_eq_some_iff.mp hj).1
            omega
          · exact finB_cover_reads hts ht hρ
      | findNone => simp only [List.mem_singleton] at hρ; exact Or.inl hρ
    | found hl hv ht _ _ hF _ =>
      have hts : _ ∈ finBLists w A _ _ :=
        ⟨hlow _ (List.mem_append_left _ List.mem_cons_self), _, hl, hv⟩
      rcases List.mem_append.mp hρ with hρ | hρ
      · rcases List.mem_cons.mp hρ with rfl | hρ
        · exact Or.inl rfl
        · obtain ⟨t', ht', n, hn, rfl⟩ := finB_elementPlaces_mem hρ
          exact finB_cover_elem hts ⟨t', List.mem_of_mem_take ht', n,
            le_trans hn (by rw [List.length_take]; omega), rfl⟩
      · rw [Lemma.Ir.QuerySimStepList.forces_reads hF] at hρ
        exact finB_cover_reads hts (List.mem_of_getElem? ht) hρ
    | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
  · -- any
    have hs := finB_step_or h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    cases hs with
    | any hl hv hJ _ =>
      have hts : _ ∈ finBLists w A _ _ :=
        ⟨hlow _ List.mem_cons_self, _, hr _ List.mem_cons_self _ hl, hv⟩
      rcases List.mem_cons.mp hρ with rfl | hρ
      · exact Or.inl rfl
      · exact finB_cover_places hts (Lemma.Ir.QueryDepthW.TS.seekGetJunction_sub hJ ρ hρ)
    | anyNone => simp only [List.mem_singleton] at hρ; exact Or.inl hρ
  · -- all
    have hs := finB_step_or h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    cases hs with
    | all hl hv hJ _ =>
      have hts : _ ∈ finBLists w A _ _ :=
        ⟨hlow _ List.mem_cons_self, _, hr _ List.mem_cons_self _ hl, hv⟩
      rcases List.mem_cons.mp hρ with rfl | hρ
      · exact Or.inl rfl
      · exact finB_cover_places hts (Lemma.Ir.QueryDepthW.TS.seekGetJunction_sub hJ ρ hρ)
    | allNone => simp only [List.mem_singleton] at hρ; exact Or.inl hρ
  · -- sum
    have hs := finB_step_or h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    cases hs with
    | sum hl hv _ _ =>
      exact finB_cover_cons ⟨hlow _ List.mem_cons_self, _, hr _ List.mem_cons_self _ hl, hv⟩ hρ
    | sumNone => simp only [List.mem_singleton] at hρ; exact Or.inl hρ
  · -- product
    have hs := finB_step_or h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    cases hs with
    | product hl hv _ _ =>
      exact finB_cover_cons ⟨hlow _ List.mem_cons_self, _, hr _ List.mem_cons_self _ hl, hv⟩ hρ
    | productNone => simp only [List.mem_singleton] at hρ; exact Or.inl hρ

/-! ## Picks -/

theorem finB_reads_first (hR : RankedWorld w A) {Φ : Frame} {l : Expr}
    (hg : GoodP w A ⟨Φ, .first l⟩) (hIH : finIH w A ⟨Φ, .first l⟩) :
    (finBReads w ⟨Φ, .first l⟩).Finite := by
  refine (finB_listCover_finite hIH Φ (.first l) l l).subset ?_
  rintro ρ ⟨M, rs, o, h, hr, hρ⟩
  have hlow := fun x (hx : x ∈ rs) => finB_low hR hg h hr hx
  cases h with
  | step hs =>
    cases hs with
    | first hl hv hF =>
      have hts : _ ∈ finBLists w A _ _ :=
        ⟨hlow _ List.mem_cons_self, _, hr _ List.mem_cons_self _ hl, hv⟩
      rcases List.mem_cons.mp hρ with rfl | hρ
      · exact Or.inl rfl
      · rw [Lemma.Ir.QuerySimStepList.forces_reads hF] at hρ
        exact finB_cover_reads hts List.mem_cons_self hρ
    | firstEmpty => simp only [List.mem_singleton] at hρ; exact Or.inl hρ
    | firstNone => simp only [List.mem_singleton] at hρ; exact Or.inl hρ
  | head hl hv hF =>
    have hts : _ ∈ finBLists w A _ _ := ⟨hlow _ List.mem_cons_self, _, hl, hv⟩
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact Or.inl rfl
    · rw [Lemma.Ir.QuerySimStepList.forces_reads hF] at hρ
      exact finB_cover_reads hts List.mem_cons_self hρ
  | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx

theorem finB_reads_last (hR : RankedWorld w A) {Φ : Frame} {l : Expr}
    (hg : GoodP w A ⟨Φ, .last l⟩) (hIH : finIH w A ⟨Φ, .last l⟩) :
    (finBReads w ⟨Φ, .last l⟩).Finite := by
  refine (finB_listCover_finite hIH Φ (.last l) l l).subset ?_
  rintro ρ ⟨M, rs, o, h, hr, hρ⟩
  have hlow := fun x (hx : x ∈ rs) => finB_low hR hg h hr hx
  cases h with
  | step hs =>
    cases hs with
    | last hl hv ht hF =>
      have hts : _ ∈ finBLists w A _ _ :=
        ⟨hlow _ List.mem_cons_self, _, hr _ List.mem_cons_self _ hl, hv⟩
      rcases List.mem_cons.mp hρ with rfl | hρ
      · exact Or.inl rfl
      · rw [Lemma.Ir.QuerySimStepList.forces_reads hF] at hρ
        exact finB_cover_reads hts (List.mem_of_getLast? ht) hρ
    | lastEmpty => simp only [List.mem_singleton] at hρ; exact Or.inl hρ
    | lastNone => simp only [List.mem_singleton] at hρ; exact Or.inl hρ
  | tail hl hv ht hF =>
    have hts : _ ∈ finBLists w A _ _ := ⟨hlow _ List.mem_cons_self, _, hl, hv⟩
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact Or.inl rfl
    · rw [Lemma.Ir.QuerySimStepList.forces_reads hF] at hρ
      exact finB_cover_reads hts (List.mem_of_getLast? ht) hρ
  | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx

/-! ## Keys -/

/-- What `unique` and `index` of the list `l` read: the list, what forcing an element of a list it
may have reads, and the members of the key of an instance that such an element may be. -/
def finBKeysCover (w : World) (A : Annotations) (π : Place) (Φ : Frame) (l : Expr) : Set Place :=
  {⟨Φ, l⟩} ∪ ⋃ t ∈ finBElems w A π ⟨Φ, l⟩, ({ρ | ρ ∈ t.reads} ∪
    ⋃ j ∈ {j | ForceOut w t (.val (.inst j))}, {ρ | ρ ∈ (keyPlaces w.ctx.prog j).getD []})

theorem finB_keysCover_finite (hR : RankedWorld w A) {π : Place} (hIH : finIH w A π) (Φ : Frame)
    (l : Expr) : (finBKeysCover w A π Φ l).Finite :=
  (Set.finite_singleton _).union (Set.Finite.biUnion (finB_elems_finite hIH) fun t ht =>
    (List.finite_toSet t.reads).union (Set.Finite.biUnion (finB_thunkInsts_finite hR hIH ht)
      fun j _ => List.finite_toSet ((keyPlaces w.ctx.prog j).getD [])))

theorem finB_keysCover_mem {π : Place} {Φ : Frame} {l : Expr} {ts : List Thunk} {ρ : Place}
    (hts : ts ∈ finBLists w A π ⟨Φ, l⟩)
    (h : ∃ t ∈ ts, ρ ∈ t.reads ∨
      ∃ j ps, ForceOut w t (.val (.inst j)) ∧ keyPlaces w.ctx.prog j = some ps ∧ ρ ∈ ps) :
    ρ ∈ finBKeysCover w A π Φ l := by
  obtain ⟨t, ht, h⟩ := h
  refine Or.inr (Set.mem_biUnion (x := t) ⟨ts, hts, ht⟩ ?_)
  rcases h with h | ⟨j, ps, hj, hp, hρ⟩
  · exact Or.inl h
  · exact Or.inr (Set.mem_biUnion (x := j) hj (by simp [hp, hρ]))

theorem finB_reads_keys (hR : RankedWorld w A) {Φ : Frame} {x l : Expr}
    (hx : x = .unique l ∨ x = .index l) (hg : GoodP w A ⟨Φ, x⟩) (hIH : finIH w A ⟨Φ, x⟩) :
    (finBReads w ⟨Φ, x⟩).Finite := by
  refine (finB_keysCover_finite hR hIH Φ l).subset ?_
  rintro ρ ⟨M, rs, o, h, hr, hρ⟩
  have hlow := fun x (hx : x ∈ rs) => finB_low hR hg h hr hx
  rcases hx with rfl | rfl
  · cases h with
    | step hs =>
      cases hs with
      | unique hl hv hK _ =>
        have hts : _ ∈ finBLists w A _ _ :=
          ⟨hlow _ List.mem_cons_self, _, hr _ List.mem_cons_self _ hl, hv⟩
        rcases List.mem_cons.mp hρ with rfl | hρ
        · exact Or.inl rfl
        · exact finB_keysCover_mem hts
            (finB_keys_mem hK (fun r h' => hr r (List.mem_cons_of_mem _ h')) ρ hρ)
      | uniqueNone => simp only [List.mem_singleton] at hρ; exact Or.inl hρ
    | keys hx' hl hv hK _ =>
      rcases hx' with ⟨hx', -⟩ | ⟨hx', -⟩ <;> cases hx'
      have hts : _ ∈ finBLists w A _ _ := ⟨hlow _ List.mem_cons_self, _, hl, hv⟩
      rcases List.mem_cons.mp hρ with rfl | hρ
      · exact Or.inl rfl
      · exact finB_keysCover_mem hts (finB_keysW_mem hK ρ hρ)
  · cases h with
    | step hs =>
      cases hs with
      | index hl hv hK _ =>
        have hts : _ ∈ finBLists w A _ _ :=
          ⟨hlow _ List.mem_cons_self, _, hr _ List.mem_cons_self _ hl, hv⟩
        rcases List.mem_cons.mp hρ with rfl | hρ
        · exact Or.inl rfl
        · exact finB_keysCover_mem hts
            (finB_keys_mem hK (fun r h' => hr r (List.mem_cons_of_mem _ h')) ρ hρ)
      | indexNone => simp only [List.mem_singleton] at hρ; exact Or.inl hρ
    | keys hx' hl hv hK _ =>
      rcases hx' with ⟨hx', -⟩ | ⟨hx', -⟩ <;> cases hx'
      have hts : _ ∈ finBLists w A _ _ := ⟨hlow _ List.mem_cons_self, _, hl, hv⟩
      rcases List.mem_cons.mp hρ with rfl | hρ
      · exact Or.inl rfl
      · exact finB_keysCover_mem hts (finB_keysW_mem hK ρ hρ)

end Rank

end QueryDepthW

end Lemma.Ir
