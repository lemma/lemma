module
public import Proofs.QueryFiniteSkelBase

/-! Part Fin (a), the rules (`Step`): every list that the rule of a place gives is a list of at most
a bound of thunks of the lists that the places it reads pass on (`finAG`), the `map` of such a
list (`finAMaps`), a list that its expression alone gives (`finAConst`), or a list that a supplied
value is read as (`finASup`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

/-! ## The sets -/

/-- The lists of at most `n` thunks, each in a list of `K`. -/
def finAG (K : Set (List Thunk)) (n : Nat) : Set (List Thunk) :=
  {x | x.length ≤ n ∧ ∀ t ∈ x, ∃ y ∈ K, t ∈ y}

/-- The `map` of a list of `K` at the place `π`. -/
def finAMaps (K : Set (List Thunk)) (π : Place) : Set (List Thunk) :=
  {x | ∃ l b ts, π.expr = .map l b ∧ ts ∈ K ∧
    x = ts.mapIdx fun j t => Thunk.pending b (π.frame.extend (.map l b) t (j + 1))}

/-- The lists that the expression of `π` gives by itself: the instance of its frame, an
application and a list of expressions. -/
def finAConst (π : Place) : Set (List Thunk) :=
  {x | x = [.ready (.inst π.frame.instance)]} ∪
  {x | ∃ f n args, π.expr = .apply f n args ∧
    x = [.ready (.inst (.mk f (π.frame.instance.path ++ [.application n] ++
      π.frame.positions.map .position) (args.map fun a => (a.1, Thunk.pending a.2 π.frame))))]} ∪
  {x | ∃ es ty, π.expr = .list es ty ∧ x = es.map fun e => Thunk.pending e π.frame}

/-- The lists that a value that the request supplies for the `given` of `π` is read as. -/
def finASup (c : Ctx) (π : Place) : Set (List Thunk) :=
  {x | ∃ l fb D m rv M rr v, π.expr = .given l fb ∧
    c.prog.definitions[π.frame.instance.definition]? = some D ∧ D.member l = some m ∧
    c.req (π.frame.instance.path ++ [.label l]) = some rv ∧
    ReadsSup c M π.frame π.frame.instance l m.ty m.ty rv rr (.val v) ∧ finSkel v x}

theorem finAG_finite {K : Set (List Thunk)} (hK : K.Finite) (n : Nat) : (finAG K n).Finite := by
  refine (finA_lists (Set.Finite.biUnion hK fun y _ => List.finite_toSet y) n).subset ?_
  rintro x ⟨hl, hm⟩
  refine ⟨hl, fun t ht => ?_⟩
  obtain ⟨y, hy, ht'⟩ := hm t ht
  exact Set.mem_biUnion hy ht'

theorem finAMaps_finite {K : Set (List Thunk)} (hK : K.Finite) (π : Place) :
    (finAMaps K π).Finite := by
  refine (Set.Finite.biUnion hK fun ts _ =>
    (show {x : List Thunk | ∃ l b, π.expr = .map l b ∧
        x = ts.mapIdx fun j t => Thunk.pending b (π.frame.extend (.map l b) t (j + 1))}.Subsingleton by
      rintro x ⟨l, b, he, rfl⟩ x' ⟨l', b', he', rfl⟩
      rw [he] at he'
      cases he'
      rfl).finite).subset ?_
  rintro x ⟨l, b, ts, he, hts, rfl⟩
  exact Set.mem_biUnion hts ⟨l, b, he, rfl⟩

theorem finAConst_finite (π : Place) : (finAConst π).Finite := by
  refine ((Set.finite_singleton _).union ?_).union ?_
  · refine Set.Subsingleton.finite ?_
    rintro x ⟨f, n, args, he, rfl⟩ x' ⟨f', n', args', he', rfl⟩
    rw [he] at he'
    cases he'
    rfl
  · refine Set.Subsingleton.finite ?_
    rintro x ⟨es, ty, he, rfl⟩ x' ⟨es', ty', he', rfl⟩
    rw [he] at he'
    cases he'
    rfl

theorem finASup_finite (c : Ctx) (π : Place) : (finASup c π).Finite := by
  have hP : {p : Nat × MemberDecl × ReqVal | ∃ fb D, π.expr = .given p.1 fb ∧
      c.prog.definitions[π.frame.instance.definition]? = some D ∧ D.member p.1 = some p.2.1 ∧
      c.req (π.frame.instance.path ++ [.label p.1]) = some p.2.2}.Finite := by
    refine Set.Subsingleton.finite ?_
    rintro ⟨l, m, rv⟩ ⟨fb, D, he, hD, hm, hr⟩ ⟨l', m', rv'⟩ ⟨fb', D', he', hD', hm', hr'⟩
    rw [he] at he'
    cases he'
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    rw [hr] at hr'
    cases hr'
    rfl
  refine (Set.Finite.biUnion hP fun p _ => finA_sup_finite c π.frame π.frame.instance p.1 p.2.1.ty
    p.2.1.ty p.2.2).subset ?_
  rintro x ⟨l, fb, D, m, rv, M, rr, v, he, hD, hm, hr, h, hx⟩
  exact Set.mem_biUnion (x := (l, m, rv)) ⟨fb, D, he, hD, hm, hr⟩ ⟨M, rr, v, h, hx⟩

/-! ## Reading -/

theorem finA_gets {M : Memo} : ∀ {ps : List Place} {os : List Outcome}, Gets M ps os →
    os.length = ps.length ∧ ∀ o ∈ os, ∃ p ∈ ps, M p = some o
  | [], _, h => by cases h; simp
  | p :: ps, _, h => by
    cases h with
    | cons hp hr =>
      obtain ⟨hl, hm⟩ := finA_gets hr
      refine ⟨by simp [hl], ?_⟩
      intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · exact ⟨p, by simp, hp⟩
      · obtain ⟨q, hq, hq'⟩ := hm o ho
        exact ⟨q, by simp [hq], hq'⟩

theorem finA_forces {M : Memo} {t : Thunk} {rt : List Place} {u : Value}
    (h : Forces M t rt (.val u)) : t = .ready u ∨ ∃ p ∈ rt, M p = some (.val u) := by
  cases h with
  | ready => exact Or.inl rfl
  | pending h => exact Or.inr ⟨_, by simp, h⟩

theorem finA_chooses {M : Memo} {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr}
    {rs : List Place} {o : Outcome} (h : Chooses M Φ bs d rs o) :
    ∀ u, o = .val u → ∃ p ∈ rs, M p = some (.val u) := by
  induction h with
  | default h => intro u hu; subst hu; exact ⟨_, by simp, h⟩
  | isTrue _ hb => intro u hu; subst hu; exact ⟨_, by simp, hb⟩
  | isFalse _ _ ih =>
    intro u hu
    obtain ⟨p, hp, hp'⟩ := ih u hu
    exact ⟨p, by simp [hp], hp'⟩
  | other _ hn => intro u hu; exact absurd hu (hn u)

theorem finA_finds {c : Ctx} {M : Memo} {op : Expr} {Φ : Frame} {cond : Expr} {k : Nat}
    {ts : List Thunk} {rs : List Place} {o : Outcome} (h : Finds c M op Φ cond k ts rs o) :
    ∀ u, o = .val u → ∃ t ∈ ts, ∃ rt, (∀ p ∈ rt, p ∈ rs) ∧ Forces M t rt (.val u) := by
  induction h with
  | nil => intro u hu; exact absurd hu QuerySimGiven.raise_ne_val
  | isTrue _ h =>
    intro u hu
    subst hu
    exact ⟨_, by simp, _, fun p hp => by simp [hp], h⟩
  | isFalse _ _ ih =>
    intro u hu
    obtain ⟨t, ht, rt, hrt, hf⟩ := ih u hu
    exact ⟨t, by simp [ht], rt, fun p hp => by simp [hrt p hp], hf⟩
  | other _ hn => intro u hu; exact absurd hu (hn u)

/-- The outcomes that `unique` and `index` read: their instances are in the lists of `K`, and they
are at most as many as the elements times one more than the key parts of the program. -/
theorem finA_keys {c : Ctx} {M : Memo} {K : Set (List Thunk)} :
    ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome}, Keys c M ts rs os →
      (∀ p ∈ rs, ∀ u, M p = some (.val u) → ∀ y, finSkel u y → y ∈ K) →
      (∀ t ∈ ts, ∃ y ∈ K, t ∈ y) →
      (∀ j, Outcome.val (.inst j) ∈ os → ∃ y ∈ K, Thunk.ready (.inst j) ∈ y) ∧
        os.length ≤ ts.length * (1 + finAKeys c.prog)
  | [], _, _, h, _, _ => by cases h; simp
  | t :: rest, _, _, h, hM, hts => by
    cases h with
    | cons hf hp hk hr =>
      rename_i j ps rt rr oks os
      obtain ⟨ih1, ih2⟩ := finA_keys hr (fun p hp' => hM p (by simp [hp']))
        (fun t' ht' => hts t' (by simp [ht']))
      obtain ⟨hkl, hkm⟩ := finA_gets hk
      have hps := finA_keyPlaces hp
      refine ⟨?_, ?_⟩
      · intro j' hj'
        rcases List.mem_cons.mp hj' with hj' | hj'
        · cases hj'
          rcases finA_forces hf with rfl | ⟨p, hp', hpm⟩
          · exact hts _ (by simp)
          · exact ⟨_, hM p (by simp [hp']) _ hpm _ .inst, by simp⟩
        · rcases List.mem_append.mp hj' with hj' | hj'
          · obtain ⟨p, hp', hpm⟩ := hkm _ hj'
            exact ⟨_, hM p (by simp [hp']) _ hpm _ .inst, by simp⟩
          · exact ih1 j' hj'
      · simp only [List.length_cons, List.length_append, Nat.succ_mul]
        omega
    | none hf hn hr =>
      obtain ⟨ih1, ih2⟩ := finA_keys hr (fun p hp' => hM p (by simp [hp']))
        (fun t' ht' => hts t' (by simp [ht']))
      refine ⟨?_, ?_⟩
      · intro j' hj'
        rcases List.mem_cons.mp hj' with hj' | hj'
        · exact absurd hj'.symm (hn _)
        · exact ih1 j' hj'
      · simp only [List.length_cons, Nat.succ_mul]
        omega

theorem finA_lookupOut {c : Ctx} {Φ : Frame} {vs : List Value} {v : Value}
    (h : lookupOut c Φ vs = some (.val v)) :
    ∃ rows rest r key, vs = .keyed rows :: rest ∧ (r, key) ∈ rows ∧ v = .inst r := by
  unfold lookupOut at h
  split at h
  · rename_i rows rest
    obtain ⟨ks, -, h⟩ := Option.map_eq_some_iff.mp h
    split at h
    · rename_i hc
      simp only [Outcome.val.injEq] at h
      obtain ⟨key, hk, -⟩ := hc.choose_spec
      exact ⟨rows, rest, _, key, rfl, hk, h.symm⟩
    · simp [Ctx.raise] at h
  · cases h

theorem finA_appendOut {vs : List Value} {v : Value} (h : appendOut vs = some (.val v)) :
    ∃ a b xa xb, vs = [a, b] ∧ a.asList? = some xa ∧ b.asList? = some xb ∧ v = .list (xa ++ xb) := by
  unfold appendOut at h
  split at h
  · obtain ⟨xa, hxa, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xb, hxb, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    exact ⟨_, _, xa, xb, rfl, hxa, hxb, rfl⟩
  · cases h

theorem finA_n (N K : Nat) : N ≤ N * (2 + K) + 1 ∧ N + N ≤ N * (2 + K) + 1 ∧
    N * (1 + K) ≤ N * (2 + K) + 1 ∧ 1 ≤ N * (2 + K) + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-! ## The rules -/

/-- Every list that the rule of a place gives, from outcomes of the places it reads whose lists
are in `B`, is in the finite sets. -/
theorem finA_step_cover {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {v : Value}
    {x : List Thunk} {B K : Set (List Thunk)} {N : Nat}
    (h : Step c M π rs (.val v)) (hx : finSkel v x) (hBK : B ⊆ K)
    (hM : ∀ p ∈ rs, ∀ u, M p = some (.val u) → ∀ y, finSkel u y → y ∈ B)
    (hready : ∀ y ∈ B, ∀ u, Thunk.ready u ∈ y → ∀ z, finSkel u z → z ∈ K)
    (hfix : ∀ u, (Thunk.ready u ∈ π.frame.binders ∨
      ∃ l, (l, Thunk.ready u) ∈ π.frame.instance.arguments) → ∀ z, finSkel u z → z ∈ K)
    (hN : ∀ y ∈ K, y.length ≤ N) :
    x ∈ finAG K (N * (2 + finAKeys c.prog) + 1) ∪ finAMaps K π ∪ finAConst π ∪ finASup c π := by
  obtain ⟨hn1, hn2, hn3, hn4⟩ := finA_n N (finAKeys c.prog)
  have inG : ∀ y, y ∈ finAG K (N * (2 + finAKeys c.prog) + 1) →
      y ∈ finAG K (N * (2 + finAKeys c.prog) + 1) ∪ finAMaps K π ∪ finAConst π ∪ finASup c π :=
    fun y hy => Or.inl (Or.inl (Or.inl hy))
  have ofK : ∀ y ∈ K, y ∈ finAG K (N * (2 + finAKeys c.prog) + 1) ∪ finAMaps K π ∪
      finAConst π ∪ finASup c π :=
    fun y hy => inG y ⟨(hN y hy).trans hn1, fun t ht => ⟨y, hy, ht⟩⟩
  have rd : ∀ p ∈ rs, ∀ u, M p = some (.val u) → ∀ y, finSkel u y →
      y ∈ finAG K (N * (2 + finAKeys c.prog) + 1) ∪ finAMaps K π ∪ finAConst π ∪ finASup c π :=
    fun p hp u hu y hy => ofK y (hBK (hM p hp u hu y hy))
  -- forcing an element of a list read at `p`
  have elem : ∀ p ∈ rs, ∀ u ts t rt, M p = some (.val u) → u.asList? = some ts → t ∈ ts →
      (∀ q ∈ rt, q ∈ rs) → ∀ u', Forces M t rt (.val u') → finSkel u' x →
      x ∈ finAG K (N * (2 + finAKeys c.prog) + 1) ∪ finAMaps K π ∪ finAConst π ∪ finASup c π := by
    intro p hp u ts t rt hu hts ht hrt u' hf hx'
    rcases finA_forces hf with rfl | ⟨q, hq, hqm⟩
    · exact ofK x (hready ts (hM p hp u hu ts (fin_skel_asList hts)) u' ht x hx')
    · exact rd q (hrt q hq) u' hqm x hx'
  -- a list read at `p`, and a list of its thunks
  have sub : ∀ p ∈ rs, ∀ u ts, M p = some (.val u) → u.asList? = some ts →
      x.length ≤ ts.length → (∀ t ∈ x, t ∈ ts) →
      x ∈ finAG K (N * (2 + finAKeys c.prog) + 1) ∪ finAMaps K π ∪ finAConst π ∪ finASup c π := by
    intro p hp u ts hu hts hl hm
    have hK := hBK (hM p hp u hu ts (fin_skel_asList hts))
    exact inG x ⟨hl.trans ((hN ts hK).trans hn1), fun t ht => ⟨ts, hK, hm t ht⟩⟩
  generalize ho : Outcome.val v = o at h
  cases h with
  | boolean => cases ho; cases hx
  | number => cases ho; cases hx
  | text => cases ho; cases hx
  | self => cases ho; cases hx; exact Or.inl (Or.inr (Or.inl (Or.inl rfl)))
  | «name» _ _ h => subst ho; exact rd _ (by simp) _ h x hx
  | binder ht h =>
    subst ho
    rcases finA_forces h with rfl | ⟨q, hq, hqm⟩
    · exact ofK x (hfix _ (Or.inl (List.mem_of_getElem? ht)) x hx)
    · exact rd q hq _ hqm x hx
  | project _ _ _ h => subst ho; exact rd _ (by simp) _ h x hx
  | projectNone _ hn => exact absurd ho.symm (hn v)
  | apply =>
    cases ho
    cases hx
    exact Or.inl (Or.inr (Or.inl (Or.inr ⟨_, _, _, rfl, rfl⟩)))
  | givenBound hb h =>
    subst ho
    rcases finA_forces h with rfl | ⟨q, hq, hqm⟩
    · exact ofK x (hfix _ (Or.inr ⟨_, RKP.argument_mem hb⟩) x hx)
    · exact rd q hq _ hqm x hx
  | givenSupplied _ hD hm hr h =>
    subst ho
    exact Or.inr ⟨_, _, _, _, _, _, _, _, rfl, hD, hm, hr, h, hx⟩
  | givenFallback _ _ h => subst ho; exact rd _ (by simp) _ h x hx
  | givenPresent => exact absurd ho.symm QuerySimGiven.raise_ne_val
  | unit _ _ hso =>
    subst ho
    obtain ⟨vs, -, hf⟩ := BoundProof.strict_val hso
    exact absurd hx (fin_skel_rigid (QuerySimStepStrict.unitOut_scalar hf))
  | @sizeOf Φ' m u D e oe o' _ _ _ h hso =>
    subst ho
    cases oe with
    | violation S hS => simp [sizeOut] at hso
    | val u =>
      simp only [sizeOut] at hso
      split at hso
      · split at hso
        · exact absurd (Option.some.inj hso) QuerySimGiven.raise_ne_val
        · cases hso
          exact rd _ (by simp) _ h x hx
      · cases hso
  | prim _ hso =>
    subst ho
    obtain ⟨vs, -, hf⟩ := BoundProof.strict_val hso
    exact absurd hx (fin_skel_rigid (TS.GivenP.primOut_rigid hf))
  | range hg hso =>
    subst ho
    obtain ⟨vs, hos, hf⟩ := BoundProof.strict_val hso
    rcases vs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [rangeOut] at hf
    obtain ⟨-, hgm⟩ := finA_gets hg
    rw [hos] at hgm
    obtain ⟨pa, hpa, hpam⟩ := hgm (.val a) (by simp)
    obtain ⟨pb, hpb, hpbm⟩ := hgm (.val b) (by simp)
    have hpa' : pa ∈ ([⟨_, _⟩, ⟨_, _⟩] : List Place) := hpa
    have hpb' : pb ∈ ([⟨_, _⟩, ⟨_, _⟩] : List Place) := hpb
    subst hf
    unfold orderedRange at hx
    split at hx
    · cases hx with
      | lo h => exact rd pb hpb' _ hpbm x h
      | hi h => exact rd pa hpa' _ hpam x h
    · cases hx with
      | lo h => exact rd pa hpa' _ hpam x h
      | hi h => exact rd pb hpb' _ hpbm x h
  | lower hg hso =>
    subst ho
    obtain ⟨vs, hos, hf⟩ := BoundProof.strict_val hso
    rcases vs with _ | ⟨a, _ | _⟩ <;> simp [endOut] at hf
    · obtain ⟨-, hgm⟩ := finA_gets hg
      rw [hos] at hgm
      cases a <;> simp at hf
      rename_i lo hi
      subst hf
      obtain ⟨p, hp, hpm⟩ := hgm (.val (.range lo hi)) (by simp)
      exact rd p hp _ hpm x (.lo hx)
  | upper hg hso =>
    subst ho
    obtain ⟨vs, hos, hf⟩ := BoundProof.strict_val hso
    rcases vs with _ | ⟨a, _ | _⟩ <;> simp [endOut] at hf
    · obtain ⟨-, hgm⟩ := finA_gets hg
      rw [hos] at hgm
      cases a <;> simp at hf
      rename_i lo hi
      subst hf
      obtain ⟨p, hp, hpm⟩ := hgm (.val (.range lo hi)) (by simp)
      exact rd p hp _ hpm x (.hi hx)
  | member _ hso =>
    subst ho
    obtain ⟨vs, -, hf⟩ := BoundProof.strict_val hso
    exact absurd hx (fin_skel_rigid (QuerySimStepStrict.memberOut_scalar hf))
  | and _ hj => exact absurd hx (fin_skel_rigid (QuerySimStepList.junction_scalar hj v ho.symm))
  | or _ hj => exact absurd hx (fin_skel_rigid (QuerySimStepList.junction_scalar hj v ho.symm))
  | choose hc =>
    obtain ⟨p, hp, hpm⟩ := finA_chooses hc v ho.symm
    exact rd p hp _ hpm x hx
  | violate _ hso =>
    subst ho
    obtain ⟨vs, -, hf⟩ := BoundProof.strict_val hso
    exact absurd (Option.some.inj hf) QuerySimGiven.raise_ne_val
  | list =>
    cases ho
    cases hx
    exact Or.inl (Or.inr (Or.inr ⟨_, _, rfl, rfl⟩))
  | append hg hso =>
    subst ho
    obtain ⟨vs, hos, hf⟩ := BoundProof.strict_val hso
    obtain ⟨a, b, xa, xb, rfl, hxa, hxb, rfl⟩ := finA_appendOut hf
    cases hx
    obtain ⟨-, hgm⟩ := finA_gets hg
    rw [hos] at hgm
    obtain ⟨pa, hpa, hpam⟩ := hgm (.val a) (by simp)
    obtain ⟨pb, hpb, hpbm⟩ := hgm (.val b) (by simp)
    have hKa := hBK (hM pa hpa _ hpam xa (fin_skel_asList hxa))
    have hKb := hBK (hM pb hpb _ hpbm xb (fin_skel_asList hxb))
    refine inG _ ⟨?_, ?_⟩
    · simp only [List.length_append]
      have := hN xa hKa
      have := hN xb hKb
      omega
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact ⟨xa, hKa, ht⟩
      · exact ⟨xb, hKb, ht⟩
  | map hl hv =>
    cases ho
    cases hx
    exact Or.inl (Or.inl (Or.inr ⟨_, _, _, rfl,
      hBK (hM _ (by simp) _ hl _ (fin_skel_asList hv)), rfl⟩))
  | mapNone _ hn => exact absurd ho.symm (hn v)
  | filter hl hv _ hso =>
    subst ho
    obtain ⟨vs, -, hf⟩ := BoundProof.strict_val hso
    simp only [Option.some.injEq, Outcome.val.injEq] at hf
    subst hf
    cases hx
    exact sub _ (by simp) _ _ hl hv (finA_keep _ _).1 (finA_keep _ _).2
  | filterNone _ hn => exact absurd ho.symm (hn v)
  | sort hl hv _ hso =>
    subst ho
    obtain ⟨vs, -, hf⟩ := BoundProof.strict_val hso
    simp only [Option.some.injEq, Outcome.val.injEq] at hf
    subst hf
    cases hx
    exact sub _ (by simp) _ _ hl hv (finA_sort _ _ _).1 (finA_sort _ _ _).2
  | sortNone _ hn => exact absurd ho.symm (hn v)
  | find hl hv hfd =>
    obtain ⟨t, ht, rt, hrt, hf⟩ := finA_finds hfd v ho.symm
    exact elem _ (by simp) _ _ t rt hl hv ht (fun q hq => by simp [hrt q hq]) v hf hx
  | findNone _ hn => exact absurd ho.symm (hn v)
  | any _ _ _ hj => exact absurd hx (fin_skel_rigid (QuerySimStepList.junction_scalar hj v ho.symm))
  | anyNone _ hn => exact absurd ho.symm (hn v)
  | all _ _ _ hj => exact absurd hx (fin_skel_rigid (QuerySimStepList.junction_scalar hj v ho.symm))
  | allNone _ hn => exact absurd ho.symm (hn v)
  | sum _ _ _ hso =>
    subst ho
    obtain ⟨vs, -, hf⟩ := BoundProof.strict_val hso
    exact absurd hx (fin_skel_rigid (QuerySimStepList.sumOut_scalar hf))
  | sumNone _ hn => exact absurd ho.symm (hn v)
  | product _ _ hg hso =>
    subst ho
    obtain ⟨vs, hos, hf⟩ := BoundProof.strict_val hso
    rcases QuerySimStepList.productOut_single hf with hr | rfl
    · exact absurd hx (fin_skel_rigid hr)
    · obtain ⟨-, hgm⟩ := finA_gets hg
      rw [hos] at hgm
      obtain ⟨p, hp, hpm⟩ := hgm (.val v) (by simp)
      exact rd p (by simp [hp]) _ hpm x hx
  | productNone _ hn => exact absurd ho.symm (hn v)
  | top hg hso =>
    subst ho
    obtain ⟨vs, hos, hf⟩ := BoundProof.strict_val hso
    obtain ⟨l, q, ts, n, rfl, hlt, rfl⟩ := QuerySimStepStrict.topOut_inv hf
    cases hx
    obtain ⟨-, hgm⟩ := finA_gets hg
    rw [hos] at hgm
    obtain ⟨p, hp, hpm⟩ := hgm (.val l) (by simp)
    exact sub p hp _ _ hpm hlt (by rw [List.length_take]; omega) (fun t ht => List.mem_of_mem_take ht)
  | first hl hv hf =>
    subst ho
    exact elem _ (by simp) _ _ _ _ hl hv (by simp) (fun q hq => by simp [hq]) v hf hx
  | firstEmpty => exact absurd ho.symm QuerySimGiven.raise_ne_val
  | firstNone _ hn => exact absurd ho.symm (hn v)
  | last hl hv ht hf =>
    subst ho
    exact elem _ (by simp) _ _ _ _ hl hv (List.mem_of_getLast? ht) (fun q hq => by simp [hq]) v hf hx
  | lastEmpty => exact absurd ho.symm QuerySimGiven.raise_ne_val
  | lastNone _ hn => exact absurd ho.symm (hn v)
  | unique hl hv hk hso =>
    subst ho
    obtain ⟨vs, hos, hf⟩ := BoundProof.strict_val hso
    have hK := hBK (hM _ (by simp) _ hl _ (fin_skel_asList hv))
    obtain ⟨hk1, hk2⟩ := finA_keys hk (fun p hp u hu y hy => hBK (hM p (by simp [hp]) u hu y hy))
      (fun t ht => ⟨_, hK, ht⟩)
    obtain ⟨hxl, hxm⟩ := finA_keyedOut hf hx
    refine inG _ ⟨?_, ?_⟩
    · have h1 := congrArg List.length hos
      simp only [List.length_map] at h1
      have h2 := hN _ hK
      have h3 : _ * (1 + finAKeys c.prog) ≤ N * (1 + finAKeys c.prog) := Nat.mul_le_mul_right _ h2
      omega
    · intro t ht
      obtain ⟨j, rfl, hj⟩ := hxm t ht
      exact hk1 j (hos ▸ List.mem_map_of_mem hj)
  | uniqueNone _ hn => exact absurd ho.symm (hn v)
  | index hl hv hk hso =>
    subst ho
    obtain ⟨vs, hos, hf⟩ := BoundProof.strict_val hso
    have hK := hBK (hM _ (by simp) _ hl _ (fin_skel_asList hv))
    obtain ⟨hk1, hk2⟩ := finA_keys hk (fun p hp u hu y hy => hBK (hM p (by simp [hp]) u hu y hy))
      (fun t ht => ⟨_, hK, ht⟩)
    obtain ⟨hxl, hxm⟩ := finA_keyedOut hf hx
    refine inG _ ⟨?_, ?_⟩
    · have h1 := congrArg List.length hos
      simp only [List.length_map] at h1
      have h2 := hN _ hK
      have h3 : _ * (1 + finAKeys c.prog) ≤ N * (1 + finAKeys c.prog) := Nat.mul_le_mul_right _ h2
      omega
    · intro t ht
      obtain ⟨j, rfl, hj⟩ := hxm t ht
      exact hk1 j (hos ▸ List.mem_map_of_mem hj)
  | indexNone _ hn => exact absurd ho.symm (hn v)
  | lookup hg hso =>
    subst ho
    obtain ⟨vs, hos, hf⟩ := BoundProof.strict_val hso
    obtain ⟨rows, rest, r, key, rfl, hr, rfl⟩ := finA_lookupOut hf
    cases hx
    obtain ⟨-, hgm⟩ := finA_gets hg
    rw [hos] at hgm
    obtain ⟨p, hp, hpm⟩ := hgm (.val (.keyed rows)) (by simp)
    have hK := hBK (hM p hp _ hpm _ .keyed)
    refine inG _ ⟨by simp, ?_⟩
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨_, hK, List.mem_map.mpr ⟨(r, key), hr, rfl⟩⟩

end Rank

end QueryDepthW

end Lemma.Ir
