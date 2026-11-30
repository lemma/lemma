module
public import Proofs.TypeSound.Spec

/-! A supplied value is read to an outcome of the type of its member (`CORE.md` 7.8, 7.13). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## Strict operators -/

theorem violationOf_violation {S : List Source} {o : Outcome} (h : violationOf S = some o) :
    ∃ S' h', o = .violation S' h' := by
  unfold violationOf at h
  split_ifs at h
  cases h
  exact ⟨_, _, rfl⟩

theorem strict_cases {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (h : strict os f = some o) :
    (∃ S h', o = .violation S h') ∨ ∃ vs, os.mapM Outcome.value? = some vs ∧ f vs = some o := by
  unfold strict at h
  split_ifs at h
  · cases hm : os.mapM Outcome.value? with
    | none => simp [hm] at h
    | some vs =>
      rw [hm] at h
      exact Or.inr ⟨vs, rfl, by simpa using h⟩
  · exact Or.inl (violationOf_violation h)

theorem mapM_value {os : List Outcome} {vs : List Value} (h : os.mapM Outcome.value? = some vs) :
    vs.length = os.length ∧ ∀ v ∈ vs, Outcome.val v ∈ os := by
  induction os generalizing vs with
  | nil => simp at h; subst h; simp
  | cons o os ih =>
    cases o with
    | violation _ _ => simp [Outcome.value?] at h
    | val v =>
      simp only [List.mapM_cons, Outcome.value?] at h
      cases hm : os.mapM Outcome.value? with
      | none => simp [hm] at h
      | some vs' =>
        simp [hm] at h
        subst h
        obtain ⟨h1, h2⟩ := ih hm
        refine ⟨by simp [h1], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · exact List.mem_cons_of_mem _ (h2 x hx)

theorem mapM_value_two {oa ob : Outcome} {vs : List Value}
    (h : [oa, ob].mapM Outcome.value? = some vs) :
    ∃ va vb, oa = .val va ∧ ob = .val vb ∧ vs = [va, vb] := by
  cases oa <;> cases ob <;> simp [Outcome.value?] at h
  rename_i va vb
  exact ⟨va, vb, rfl, rfl, h.symm⟩

theorem unitProduct_fits {acc p : ℚ} {l : List (ℚ × Int)} (hacc : Fits acc)
    (h : unitProduct acc l = .ok p) : Fits p := by
  induction l generalizing acc with
  | nil => simp [unitProduct] at h; subst h; exact hacc
  | cons x l ih =>
    obtain ⟨s, e⟩ := x
    unfold unitProduct at h
    split_ifs at h with h1 h2
    exact ih h2 h

theorem suppliedProduct_fits {n p : ℚ} {l : List (ℚ × Int)}
    (h : suppliedProduct n l = .ok p) : Fits p := by
  unfold suppliedProduct at h
  cases hu : unitProduct 1 l with
  | error e => rw [hu] at h; cases h
  | ok q =>
    rw [hu] at h
    by_cases hf : Fits (n * q)
    · simp only [hf, ite_true, Except.ok.injEq] at h
      subst h; exact hf
    · simp [hf] at h

/-! ## Ranges -/

theorem scOf_cmp {E : Elem} {va vb : Value} (hE : E = .number ∨ ∃ m, E = .measure m)
    (ha : va.OfElem E) (hb : vb.OfElem E) :
    ∃ a b, scOf va = some a ∧ scOf vb = some b ∧ ∃ ord, a.cmp b = some ord := by
  rcases hE with rfl | ⟨m, rfl⟩
  · obtain ⟨x, rfl, _⟩ := ofElem_number.mp ha
    obtain ⟨y, rfl, _⟩ := ofElem_number.mp hb
    exact ⟨.num x, .num y, rfl, rfl, _, rfl⟩
  · obtain ⟨x, rfl, _⟩ := ofElem_measure.mp ha
    obtain ⟨y, rfl, _⟩ := ofElem_measure.mp hb
    cases m with
    | ratio => exact ⟨.ratio x, .ratio y, rfl, rfl, _, rfl⟩
    | dimension d => exact ⟨.num x, .num y, rfl, rfl, _, rfl⟩

theorem Sc.cmp_swap {a b : Sc} {ord : Ordering} (h : a.cmp b = some ord) :
    b.cmp a = some ord.swap := by
  cases a <;> cases b <;> simp [Sc.cmp] at h ⊢
  all_goals
    subst h
    exact Std.OrientedOrd.eq_swap

theorem orderedRange_ofElem {r : RangeOf} {va vb : Value} (ha : va.OfElem r.elem)
    (hb : vb.OfElem r.elem) : (orderedRange va vb).OfElem (.range r) := by
  have hE : r.elem = .number ∨ ∃ m, r.elem = .measure m := by
    cases r with
    | number => exact Or.inl rfl
    | measure m => exact Or.inr ⟨m, rfl⟩
  obtain ⟨a, b, hsa, hsb, ord, hord⟩ := scOf_cmp hE ha hb
  have hop : opCmp va vb = some ord := by simp [opCmp, hsa, hsb, hord]
  unfold orderedRange
  rw [hop]
  cases ord with
  | lt => exact ⟨ha, hb, a, b, hsa, hsb, Or.inl hord⟩
  | eq => exact ⟨ha, hb, a, b, hsa, hsb, Or.inr hord⟩
  | gt =>
    refine ⟨hb, ha, b, a, hsb, hsa, Or.inl ?_⟩
    simpa using Sc.cmp_swap hord

theorem InstancesAt.typed {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo}
    (hI : InstanceAtTyped) (hSet : Setup c A L) (hSnd : SoundIn c A Mi) {ps : List Key}
    {js : List Instance} {rs : List Place} (h : InstancesAt c Mi ps js rs) :
    ∀ j ∈ js, InstTy c.prog A j := by
  induction h with
  | nil => simp
  | cons hi _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hI c A L _ _ _ _ hSet hSnd hi
    · exact ih j hj

theorem ratio_ty {c : Ctx} {Φ : Frame} {n : ℚ} {u : RatioUnit} {o : Outcome}
    (ho : (primOut c Φ .mul [.num n, .num u.size]).map (fun r => match r with
          | .val (.num q) => .val (.amt q .ratio) | other => other) = some o) :
    ∀ v, o = .val v → v.OfElem (.measure .ratio) := by
  obtain ⟨o1, h1, h2⟩ := Option.map_eq_some_iff.mp ho
  unfold primOut at h1
  obtain ⟨r, hr, hro⟩ := Option.map_eq_some_iff.mp h1
  have hap : Op.apply c.δ .mul [.num n, .num u.size] =
      some (exact .num (0 + 0) (n * u.size)) := by
    simp [Op.apply, view]
  rw [hap] at hr
  cases hr
  intro v hv
  by_cases hf : Fits (n * u.size)
  · simp [exact, hf, make] at hro
    subst hro
    simp at h2
    subst h2
    cases hv
    exact ⟨rfl, hf⟩
  · simp [exact, hf] at hro
    subst hro hv
    simp [Ctx.raise] at h2

/-! ## Reading a supplied value -/

theorem ValTy.ofElem_range {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {r : RangeOf}
    {n : Nat} (h : ValTy P A Φ v (.elem r.elem) n) : v.OfElem r.elem := by
  cases r <;> simp only [RangeOf.elem] at h <;> cases h <;> assumption

theorem member_row {c : Ctx} {A : Annotations} {L : Limits} (hSet : Setup c A L) {d l dd : Nat}
    {D : Definition} {m : MemberDecl} (hD : c.prog.definitions[d]? = some D)
    (hm : D.member l = some m) (hty : m.ty = .list (.row dd)) :
    dd = d ∧ m ∈ D.members ∧ m.label = l := by
  have hmem : m ∈ D.members := List.mem_of_find?_eq_some hm
  have hl : m.label = l := by simpa using List.find?_some hm
  have := hSet.planned.haccepted.htyped.2.2 d D hD
  exact ⟨(this.2.1 m hmem).2.2.1.1 dd hty |>.1, hmem, hl⟩

mutual

theorem readsSup_ty {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo} {Φ : Frame}
    {l : Nat} {T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome} {n : Nat} {i : Instance}
    (hSet : Setup c A L) (hi : Φ.instance = i)
    (h : ReadsSup c Mi Φ i l Tm T rv rs o)
    (hw : ∀ E, T = .list E → T.Suppliable → rv.weight ≤ n)
    (hrow : ∀ dd, T = .list (.row dd) → ∃ (D : Definition) (m : MemberDecl),
      c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧ m.ty = T) :
    OutcomeTy c.prog A Φ T n o := by
  cases h with
  | wrong _ => exact trivial
  | bool => exact ValTy.scalar trivial
  | num hf => exact ValTy.scalar hf
  | text hs =>
    cases hs with
    | text h1 h2 => exact ValTy.scalar ⟨h1, h2⟩
  | amount hs hj hg ho =>
    rename_i M' n' fs os osS rj
    cases hs with
    | amount h1 hf hu hd =>
      subst hd
      rcases strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, hm, hf'⟩
      · exact trivial
      · unfold suppliedOut at hf'
        obtain ⟨qs, hq, hro⟩ := Option.bind_eq_some_iff.mp hf'
        have hne : (fs.map fun f => f.2.2.2) ≠ [] := by simpa using hf
        split_ifs at hro with hneg
        · cases hp' : suppliedProduct n' (qs.zip (fs.map fun f => f.2.2.2)) with
          | error cause =>
            rw [hp'] at hro
            cases hro
            exact trivial
          | ok p =>
            rw [hp'] at hro
            cases hro
            refine ValTy.scalar ?_
            exact ⟨rfl, suppliedProduct_fits hp'⟩
  | ratio hs ho =>
    rename_i n' u
    cases o with
    | val v => exact ValTy.scalar (ratio_ty ho v rfl)
    | violation _ _ => exact trivial
  | range hs ha hb ho =>
    rename_i r a b ra rb oa ob
    have iha := readsSup_ty hSet hi ha (n := n) (fun _ h => by cases h)
      (fun _ h => by cases h)
    have ihb := readsSup_ty hSet hi hb (n := n) (fun _ h => by cases h)
      (fun _ h => by cases h)
    rcases strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, hm, hf⟩
    · exact trivial
    · obtain ⟨va, vb, rfl, rfl, rfl⟩ := mapM_value_two hm
      simp [rangeOut] at hf
      subst hf
      exact ValTy.scalar (orderedRange_ofElem iha.ofElem_range ihb.ofElem_range)
  | list hs hr ho =>
    rename_i e items os
    have hsup : (Ty.list e).Suppliable := by
      cases hs with
      | list he _ => exact Or.inl he
    obtain ⟨hty, hlen⟩ := readsItems_ty hSet hi rfl hr
    have hn := hw e rfl hsup
    rcases strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, hm, hf⟩
    · exact trivial
    · obtain ⟨hl, hmem⟩ := mapM_value hm
      cases hf
      refine ValTy.list ?_ ?_
      · simp only [List.length_map]
        have : items.length ≤ n := hn
        omega
      · intro t ht
        simp only [List.mem_map] at ht
        obtain ⟨v, hv, rfl⟩ := ht
        exact ThunkTy.ready (hty _ (hmem v hv))
  | rowsInst hS =>
    rename_i S dd r
    subst hS
    subst hi
    have hn := hw _ rfl (Or.inr (Or.inl ⟨dd, rfl⟩))
    refine ValTy.list (by simpa [ReqVal.weight] using hn) ?_
    intro t ht
    simp only [List.mem_map, List.mem_range] at ht
    obtain ⟨j, _, rfl⟩ := ht
    exact ThunkTy.ready (ValTy.inst (InstTy.mk (by simp) (by simp)) (by simp [Instance.definition]))
  | rowsRow =>
    rename_i dd r
    subst hi
    have hn := hw _ rfl (Or.inr (Or.inr ⟨dd, rfl⟩))
    obtain ⟨D, m, hD, hm, hty⟩ := hrow dd rfl
    obtain ⟨hdd, hmem, hl⟩ := member_row hSet hD hm hty
    refine ValTy.list (by simpa [ReqVal.weight] using hn) ?_
    intro t ht
    simp only [List.mem_map, List.mem_range] at ht
    obtain ⟨j, _, rfl⟩ := ht
    refine ThunkTy.ready (ValTy.row (InstTy.mk (by simp) (by simp)) rfl ?_)
    exact ⟨D, m, j + 1, hD, hmem, by rw [hty, hdd], by omega, by rw [hl, hdd]⟩

theorem readsItems_ty {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo} {Φ : Frame}
    {l : Nat} {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    {i : Instance} {T' : Ty}
    (hSet : Setup c A L) (hi : Φ.instance = i) (hE : T' = .elem e)
    (h : ReadsItems c Mi Φ i l Tm e xs rs os) :
    (∀ o' ∈ os, OutcomeTy c.prog A Φ T' 0 o') ∧ os.length ≤ xs.length := by
  cases h with
  | nil => simp
  | cons hx hr =>
    subst hE
    obtain ⟨h1, h2⟩ := readsItems_ty hSet hi rfl hr
    refine ⟨?_, by simpa using h2⟩
    intro o' ho'
    rcases List.mem_cons.mp ho' with rfl | ho'
    · exact readsSup_ty hSet hi hx (fun _ h => by cases h) (fun _ h => by cases h)
    · exact h1 o' ho'

end

theorem weight_le_rows {c : Ctx} {A : Annotations} {L : Limits} (hSet : Setup c A L) {k : Key}
    {rv : ReqVal} (hreq : c.req k = some rv) : rv.weight ≤ L.rows := by
  obtain ⟨ks, hks, hsum⟩ := hSet.intake.2.2
  have hk : k ∈ ks := hks k (by rw [hreq]; simp)
  have := Finset.single_le_sum (f := fun k => ((c.req k).map ReqVal.weight).getD 0)
    (fun _ _ => Nat.zero_le _) hk
  simp only [hreq, Option.map_some, Option.getD_some] at this
  omega

/-- A request value is read to an outcome of the type of its member. The proof needs only the plan
(`Setup`); the infrastructure statements of the task are not used, and an unused hypothesis is a
linter warning. -/
theorem readsSupTyped : ReadsSupTyped := by
  intro c A L Mi Φ l T rv rs o n hSet hSnd h hex hreq hrows
  obtain ⟨D, m, hDef, hm, hty, _⟩ := hex
  refine readsSup_ty hSet rfl h ?_ ?_
  · intro E hE hsup
    exact le_trans (weight_le_rows hSet hreq) (hrows (by rw [hE]; trivial) hsup)
  · intro dd _
    exact ⟨D, m, hDef, hm, hty⟩

end Lemma.Ir
