module
public import Proofs.TypeSound.Spec
public import Proofs.RecursiveRowAdmission
public import Proofs.Common
public import Proofs.PrimitiveDefined
public import Proofs.Math.NumericView

/-! A supplied value is read to an outcome of the type of its member. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## Strict operators -/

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
    (h : ValTy P A Φ v (.elem r.elem)) : v.OfElem r.elem := by
  cases r <;> simp only [RangeOf.elem] at h <;> cases h <;> assumption

theorem member_row {c : Ctx} {A : Annotations} (hSet : WellTyped c.prog A) {d l dd : Nat}
    {D : Definition} {m : MemberDecl} (hD : c.prog.definitions[d]? = some D)
    (hm : D.member l = some m) (hty : m.ty = .list (.row dd)) :
    dd = d ∧ m ∈ D.members ∧ m.label = l := by
  have hmem : m ∈ D.members := List.mem_of_find?_eq_some hm
  have hl : m.label = l := by simpa using List.find?_some hm
  have := hSet.2.2 d D hD
  exact ⟨(this.2.1 m hmem).2.2.1.1 dd hty |>.1, hmem, hl⟩

mutual

theorem readsSup_ty {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame}
    {l : Nat} {T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome} {i : Instance}
    (hSet : WellTyped c.prog A) (hi : Φ.instance = i)
    (h : ReadsSup c Mi Φ i l Tm T rv rs o)
    (hrow : ∀ e, T = .list e → ∀ ts, o = .val (.list ts) → InstTy c.prog A Φ.instance ∧
      ∃ (D : Definition) (m : MemberDecl),
      c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧ m.ty = T) :
    OutcomeTy c.prog A Φ T o := by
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
      rcases Lemma.Ir.FSeek.strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, hm, hf'⟩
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
    have iha := readsSup_ty hSet hi ha (fun _ h => by cases h)
    have ihb := readsSup_ty hSet hi hb (fun _ h => by cases h)
    rcases Lemma.Ir.FSeek.strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, hm, hf⟩
    · exact trivial
    · obtain ⟨va, vb, rfl, rfl, rfl⟩ := mapM_value_two hm
      simp [rangeOut] at hf
      subst hf
      exact ValTy.scalar (orderedRange_ofElem iha.ofElem_range ihb.ofElem_range)
  | list hs hr ho =>
    rename_i e items os
    obtain ⟨hty, hlen⟩ := readsItems_ty hSet hi rfl hr
    rcases Lemma.Ir.FSeek.strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, hm, hf⟩
    · exact trivial
    · obtain ⟨hl, hmem⟩ := mapM_value hm
      cases hf
      refine ValTy.list ?_
      intro t ht
      simp only [List.mem_map] at ht
      obtain ⟨v, hv, rfl⟩ := ht
      exact ThunkTy.ready (hty _ (hmem v hv))
  | rowsInst hS =>
    rename_i S dd r
    subst hS
    subst hi
    obtain ⟨owner,D,m,hD,hm,hty⟩ := hrow _ rfl _ rfl
    refine ValTy.list ?_
    intro t ht
    simp only [List.mem_map, List.mem_range] at ht
    obtain ⟨j, _, rfl⟩ := ht
    have decl := (hSet.2.2 _ D hD).2.1 m (List.mem_of_find?_eq_some hm)
    exact ThunkTy.ready (ValTy.inst (RecursiveRows.row_typed hD hm (Or.inl hty)
      decl.2.2.2.2.2.2.2.2.2 owner
      (fun s hs => ((hSet.2.2 _ D hD).2.1 s hs).2.2.2.1) (j + 1))
      (by simp [Program.rowInstance, Instance.definition]))
  | rowsRow =>
    rename_i dd r
    subst hi
    obtain ⟨owner,D,m,hD,hm,hty⟩ := hrow _ rfl _ rfl
    obtain ⟨hdd, hmem, hl⟩ := member_row hSet hD hm hty
    refine ValTy.list ?_
    intro t ht
    simp only [List.mem_map, List.mem_range] at ht
    obtain ⟨j, _, rfl⟩ := ht
    have decl := (hSet.2.2 _ D hD).2.1 m hmem
    refine ThunkTy.ready (ValTy.row (RecursiveRows.row_typed hD hm (Or.inr hty)
      decl.2.2.2.2.2.2.2.2.2 owner
      (fun s hs => ((hSet.2.2 _ D hD).2.1 s hs).2.2.2.1) (j + 1)) rfl ?_)
    exact ⟨D, m, j + 1, hD, hmem, by rw [hty, hdd], by omega, by rw [hl, hdd]⟩

theorem readsItems_ty {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame}
    {l : Nat} {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    {i : Instance} {T' : Ty}
    (hSet : WellTyped c.prog A) (hi : Φ.instance = i) (hE : T' = .elem e)
    (h : ReadsItems c Mi Φ i l Tm e xs rs os) :
    (∀ o' ∈ os, OutcomeTy c.prog A Φ T' o') ∧ os.length ≤ xs.length := by
  cases h with
  | nil => simp
  | cons hx hr =>
    subst hE
    obtain ⟨h1, h2⟩ := readsItems_ty hSet hi rfl hr
    refine ⟨?_, by simpa using h2⟩
    intro o' ho'
    rcases List.mem_cons.mp ho' with rfl | ho'
    · exact readsSup_ty hSet hi hx (fun _ h => by cases h)
    · exact h1 o' ho'

end

/-- A rigid result contains no supplied row, so no frame information is
needed for a captured owner. -/
theorem readsSup_rigid_ty {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame}
    {l : Nat} {T : Ty} {rv : ReqVal} {rs : List Place} {v : Value}
    (wt : WellTyped c.prog A) (h : ReadsSup c Mi Φ Φ.instance l Tm T rv rs (.val v))
    (rigid : v.Rigid) : ValTy c.prog A Φ v T := by
  refine readsSup_ty wt rfl h ?_
  intro e eq ts hv
  cases hv
  cases rigid with
  | scalar visible => exact False.elim (visible rfl)

/-- A request value is read to an outcome of the type of its member. -/
theorem readsSupTyped : ReadsSupTyped := by
  intro c A Mi Φ l T rv rs o hSet hSnd owner h hex hreq
  obtain ⟨D, m, hDef, hm, hty, _⟩ := hex
  refine readsSup_ty hSet.typed rfl h ?_
  intro e _ ts _
  exact ⟨owner,D,m,hDef,hm,hty⟩

end Lemma.Ir
