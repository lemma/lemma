module
public import Proofs.QueryFiniteSkelStep

/-! Part Fin (a): the lists that a rule (`AStep`) at a good place may give are finitely many
(`finStepSkel`), when the places below it are finite (`finIH`) and the places that a rule at a good
place reads are finitely many (`finStepReads`, part (b)). Every such list is a list of boundedly
many thunks of the lists that the places it reads pass on, the `map` of such a list, a list that the
expression alone gives, a list that a supplied value is read as, or the row at the position `0` of a
list that may still change (`Supplied.rows`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations}

/-! ## More sets -/

/-- The row at the position `0` of a list of the `given` of `π` that may still change. -/
def finARows (w : World) (π : Place) : Set (List Thunk) :=
  {x | ∃ l fb D m dd, π.expr = .given l fb ∧
    w.ctx.prog.definitions[π.frame.instance.definition]? = some D ∧ D.member l = some m ∧
    (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) ∧
    x = [.ready (.inst (.mk dd (π.frame.keyOf l ++ [.position 0]) []))]}

theorem finARows_finite (w : World) (π : Place) : (finARows w π).Finite := by
  refine Set.Subsingleton.finite ?_
  rintro x ⟨l, fb, D, m, dd, he, hD, hm, hT, rfl⟩ x' ⟨l', fb', D', m', dd', he', hD', hm', hT', rfl⟩
  rw [he] at he'
  cases he'
  rw [hD] at hD'
  cases hD'
  rw [hm] at hm'
  cases hm'
  rcases hT with h | h <;> rcases hT' with h' | h' <;> rw [h] at h'
  · simp only [Ty.list.injEq, Elem.inst.injEq, Finset.singleton_inj] at h'
    subst h'
    rfl
  · cases h'
  · cases h'
  · simp only [Ty.list.injEq, Elem.row.injEq] at h'
    subst h'
    rfl

/-- The places that a rule at `π` reads. -/
def finAReads (w : World) (π : Place) : Set Place :=
  {ρ | ∃ M rs o, AStep w M π rs o ∧ (∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') ∧ ρ ∈ rs}

/-- The lists that the places a rule at `π` reads pass on. -/
def finAB (w : World) (π : Place) : Set (List Thunk) :=
  ⋃ ρ ∈ finAReads w π, {x | finSkelOut w ρ x}

/-- The lists that the ready thunks of the lists of `B` pass on. -/
def finAReady (B : Set (List Thunk)) : Set (List Thunk) :=
  {z | ∃ y ∈ B, ∃ u, Thunk.ready u ∈ y ∧ finSkel u z}

/-- The lists that the ready thunks of the binders and arguments of the frame of `π` pass on. -/
def finAFix (π : Place) : Set (List Thunk) :=
  {z | ∃ u, (Thunk.ready u ∈ π.frame.binders ∨
    ∃ l, (l, Thunk.ready u) ∈ π.frame.instance.arguments) ∧ finSkel u z}

theorem finA_thunk_finite (t : Thunk) : {z | ∃ u, t = .ready u ∧ finSkel u z}.Finite := by
  cases t with
  | ready u =>
    refine (fin_skel_finite u).subset ?_
    rintro z ⟨u', hu, hz⟩
    cases hu
    exact hz
  | pending e Ψ =>
    refine Set.finite_empty.subset ?_
    rintro z ⟨u', hu, -⟩
    cases hu

theorem finAReady_finite {B : Set (List Thunk)} (hB : B.Finite) : (finAReady B).Finite := by
  refine (Set.Finite.biUnion hB fun y _ => Set.Finite.biUnion (List.finite_toSet y)
    fun t _ => finA_thunk_finite t).subset ?_
  rintro z ⟨y, hy, u, hu, hz⟩
  exact Set.mem_biUnion hy (Set.mem_biUnion hu ⟨u, rfl, hz⟩)

theorem finAFix_finite (π : Place) : (finAFix π).Finite := by
  refine (Set.Finite.biUnion (List.finite_toSet (π.frame.binders ++
    π.frame.instance.arguments.map Prod.snd)) fun t _ => finA_thunk_finite t).subset ?_
  rintro z ⟨u, hu, hz⟩
  refine Set.mem_biUnion (x := Thunk.ready u) ?_ ⟨u, rfl, hz⟩
  rcases hu with hu | ⟨l, hl⟩
  · exact List.mem_append_left _ hu
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hl, rfl⟩)

/-! ## `unique` and `index` in the world -/

theorem finA_keysW {K : Set (List Thunk)} :
    ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome}, KeysW w ts rs os →
      (∀ p ∈ rs, ∀ u, MayOut w p (.val u) → ∀ y, finSkel u y → y ∈ K) →
      (∀ t ∈ ts, ∃ y ∈ K, t ∈ y) →
      (∀ j, Outcome.val (.inst j) ∈ os → ∃ y ∈ K, Thunk.ready (.inst j) ∈ y) ∧
        os.length ≤ ts.length * (1 + finAKeys w.ctx.prog)
  | [], _, _, h, _, _ => by cases h; simp
  | t :: rest, _, _, h, hM, hts => by
    cases h with
    | cons hf hp hl hk hr =>
      rename_i j ps rr oks os
      obtain ⟨ih1, ih2⟩ := finA_keysW hr (fun p hp' => hM p (by simp [hp']))
        (fun t' ht' => hts t' (by simp [ht']))
      have hps := finA_keyPlaces hp
      refine ⟨?_, ?_⟩
      · intro j' hj'
        rcases List.mem_cons.mp hj' with hj' | hj'
        · cases hj'
          cases hf with
          | ready => exact hts _ (by simp)
          | pending h => exact ⟨_, hM _ (by simp [Thunk.reads]) _ h _ .inst, by simp⟩
        · rcases List.mem_append.mp hj' with hj' | hj'
          · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hj'
            have hlt : n < ps.length := by
              rw [← hl]
              exact (List.getElem?_eq_some_iff.mp hn).1
            obtain ⟨p, hpn⟩ : ∃ p, ps[n]? = some p := ⟨ps[n], List.getElem?_eq_getElem hlt⟩
            exact ⟨_, hM p (by simp [List.mem_of_getElem? hpn]) _ (hk n p _ hpn hn) _ .inst,
              by simp⟩
          · exact ih1 j' hj'
      · simp only [List.length_cons, List.length_append, Nat.succ_mul]
        omega
    | none hf hn hr =>
      obtain ⟨ih1, ih2⟩ := finA_keysW hr (fun p hp' => hM p (by simp [hp']))
        (fun t' ht' => hts t' (by simp [ht']))
      refine ⟨?_, ?_⟩
      · intro j' hj'
        rcases List.mem_cons.mp hj' with hj' | hj'
        · exact absurd hj'.symm (hn _)
        · exact ih1 j' hj'
      · simp only [List.length_cons, Nat.succ_mul]
        omega

/-! ## The rules of the world -/

/-- Every list that a rule of the world at `π` gives is in the finite sets. -/
theorem finA_astep_cover {M : Memo} {π : Place} {rs : List Place} {v : Value}
    {x : List Thunk} {B K : Set (List Thunk)} {N : Nat}
    (h : AStep w M π rs (.val v)) (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o')
    (hx : finSkel v x) (hBK : B ⊆ K)
    (hW : ∀ p ∈ rs, ∀ u, MayOut w p (.val u) → ∀ y, finSkel u y → y ∈ B)
    (hready : ∀ y ∈ B, ∀ u, Thunk.ready u ∈ y → ∀ z, finSkel u z → z ∈ K)
    (hfix : ∀ u, (Thunk.ready u ∈ π.frame.binders ∨
      ∃ l, (l, Thunk.ready u) ∈ π.frame.instance.arguments) → ∀ z, finSkel u z → z ∈ K)
    (hN : ∀ y ∈ K, y.length ≤ N) :
    x ∈ finAG K (N * (2 + finAKeys w.ctx.prog) + 1) ∪ finAMaps K π ∪ finAConst π ∪
      finASup w.ctx π ∪ finARows w π := by
  obtain ⟨hn1, -, hn3, -⟩ := finA_n N (finAKeys w.ctx.prog)
  have ofK : ∀ y ∈ K, y ∈ finAG K (N * (2 + finAKeys w.ctx.prog) + 1) ∪ finAMaps K π ∪
      finAConst π ∪ finASup w.ctx π ∪ finARows w π :=
    fun y hy => Or.inl (Or.inl (Or.inl (Or.inl ⟨(hN y hy).trans hn1, fun t ht => ⟨y, hy, ht⟩⟩)))
  have rd : ∀ p ∈ rs, ∀ u, MayOut w p (.val u) → ∀ y, finSkel u y →
      y ∈ finAG K (N * (2 + finAKeys w.ctx.prog) + 1) ∪ finAMaps K π ∪ finAConst π ∪
        finASup w.ctx π ∪ finARows w π :=
    fun p hp u hu y hy => ofK y (hBK (hW p hp u hu y hy))
  -- forcing an element of a list that a place read may have
  have elem : ∀ p ∈ rs, ∀ u ts t rt, MayOut w p (.val u) → u.asList? = some ts → t ∈ ts →
      (∀ q ∈ rt, q ∈ rs) → Forces M t rt (.val v) →
      x ∈ finAG K (N * (2 + finAKeys w.ctx.prog) + 1) ∪ finAMaps K π ∪ finAConst π ∪
        finASup w.ctx π ∪ finARows w π := by
    intro p hp u ts t rt hu hts ht hrt hf
    rcases finA_forces hf with rfl | ⟨q, hq, hqm⟩
    · exact ofK x (hready ts (hW p hp u hu ts (fin_skel_asList hts)) v ht x hx)
    · exact rd q (hrt q hq) v (hr q (hrt q hq) _ hqm) x hx
  generalize ho : Outcome.val v = o at h
  cases h with
  | step h _ _ _ =>
    subst ho
    have := finA_step_cover h hx hBK (fun p hp u hu y hy => hW p hp u (hr p hp _ hu) y hy) hready
      hfix hN
    rcases this with ((h1 | h1) | h1) | h1
    · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
    · exact Or.inl (Or.inl (Or.inr h1))
    · exact Or.inl (Or.inr h1)
  | supplied hb hD hm hs hso =>
    subst ho
    cases hso with
    | rows hT _ =>
      cases hx
      exact Or.inr ⟨_, _, _, _, _, rfl, hD, hm, hT, rfl⟩
  | openReads => exact absurd ho.symm QuerySimGiven.raise_ne_val
  | member hj hD hm h =>
    subst ho
    exact rd _ (by simp) _ (hr _ (by simp) _ h) x hx
  | head hl hv hf =>
    subst ho
    exact elem _ (by simp) _ _ _ _ hl hv (by simp) (fun q hq => by simp [hq]) hf
  | tail hl hv ht hf =>
    subst ho
    exact elem _ (by simp) _ _ _ _ hl hv (List.mem_of_getLast? ht) (fun q hq => by simp [hq]) hf
  | found hl hv ht _ _ hf _ =>
    subst ho
    exact elem _ (by simp) _ _ _ _ hl hv (List.mem_of_getElem? ht) (fun q hq => by simp [hq]) hf
  | keys _ hl hv hk hso =>
    subst ho
    obtain ⟨vs, hos, hf⟩ := BoundProof.strict_val hso
    have hK := hBK (hW _ (by simp) _ hl _ (fin_skel_asList hv))
    obtain ⟨hk1, hk2⟩ := finA_keysW hk
      (fun p hp u hu y hy => hBK (hW p (by simp [hp]) u hu y hy)) (fun t ht => ⟨_, hK, ht⟩)
    obtain ⟨hxl, hxm⟩ := finA_keyedOut hf hx
    refine Or.inl (Or.inl (Or.inl (Or.inl ⟨?_, ?_⟩)))
    · have h1 := congrArg List.length hos
      simp only [List.length_map] at h1
      have h2 := hN _ hK
      have h3 : _ * (1 + finAKeys w.ctx.prog) ≤ N * (1 + finAKeys w.ctx.prog) :=
        Nat.mul_le_mul_right _ h2
      omega
    · intro t ht
      obtain ⟨j, rfl, hj⟩ := hxm t ht
      exact hk1 j (hos ▸ List.mem_map_of_mem hj)

/-! ## (a) -/

/-- (a) In a ranked world whose rules at good places read finitely many places (part (b)), the
lists that a rule at a good place may give are finitely many. -/
theorem finA_stepSkel (hR : RankedWorld w A) (hb : finStepReads w A) : finStepSkel w A := by
  intro π hg hIH
  have hBf : (finAB w π).Finite := by
    refine Set.Finite.biUnion (hb π hg hIH) fun ρ hρ => ?_
    obtain ⟨M, rs, o, h, hr, hρ'⟩ := hρ
    obtain ⟨hgρ, hlt⟩ := hR.step hg h hr ρ hρ'
    exact (hIH ρ hgρ hlt).2.1
  have hKf : (finAB w π ∪ finAReady (finAB w π) ∪ finAFix π).Finite :=
    (hBf.union (finAReady_finite hBf)).union (finAFix_finite π)
  obtain ⟨N, hN⟩ := (hKf.image List.length).bddAbove
  refine (((((finAG_finite hKf (N * (2 + finAKeys w.ctx.prog) + 1)).union (finAMaps_finite hKf π)).union (finAConst_finite π)).union
    (finASup_finite w.ctx π)).union (finARows_finite w π)).subset ?_
  rintro x ⟨M, rs, v, h, hr, hx⟩
  refine finA_astep_cover (N := N) h hr hx (fun y hy => Or.inl (Or.inl hy)) ?_ ?_ ?_ ?_
  · intro p hp u hu y hy
    exact Set.mem_biUnion ⟨M, rs, _, h, hr, hp⟩ ⟨u, hu, hy⟩
  · intro y hy u hu z hz
    exact Or.inl (Or.inr ⟨y, hy, u, hu, hz⟩)
  · intro u hu z hz
    exact Or.inr ⟨u, hu, hz⟩
  · intro y hy
    exact hN ⟨y, hy, rfl⟩

/-- (a) for the world of the requests that widen `c`. -/
theorem fin_stepSkel_widening {c : Ctx} {L : Limits} (hS : Setup c A L)
    (hb : finStepReads (c.widening A L) A) : finStepSkel (c.widening A L) A :=
  finA_stepSkel (ranked_widening hS _) hb

/-- (a) for the world of the requests that a plan of the program of `c` may accept. -/
theorem fin_stepSkel_accepting {c : Ctx} {L : Limits} (hS : Setup c A L)
    (hb : finStepReads (c.accepting A L) A) : finStepSkel (c.accepting A L) A :=
  finA_stepSkel (ranked_accepting hS _) hb

end Rank

end QueryDepthW

end Lemma.Ir
