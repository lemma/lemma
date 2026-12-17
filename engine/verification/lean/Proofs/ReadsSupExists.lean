module
public import Proofs.InstanceAtExists
public import Proofs.PassedList
public import Proofs.TypeSound.P_ReadsSup

/-! Theorem 2, the answer exists: a supplied value is read.

Every request value at a key of a member has a reading (`ReadsSup`) when the memo `M` holds what the
walks to the instances that an amount names read, and the sizes of the units it names. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## Strict operators are total on what they are given -/

theorem dedup_ne_nil {ss : List Source} (h : ss ≠ []) : Sources.dedup ss ≠ [] := by
  intro hd
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil ss h
  have := (Sources.mem_dedup (ss := ss) (x := x)).mpr hx
  rw [hd] at this
  simp at this

/-- Some operand has no value: there is a violation of them. -/
theorem combined_isSome {os : List Outcome} (h : ¬ os.all Outcome.IsVal = true) :
    ∃ o, Outcome.combined os = some o := by
  have hne : os.flatMap Outcome.sources ≠ [] := by
    simp only [List.all_eq_true, not_forall] at h
    obtain ⟨o, ho, hv⟩ := h
    cases o with
    | val v => simp [Outcome.IsVal] at hv
    | violation S hS =>
      intro hnil
      have := List.flatMap_eq_nil_iff.mp hnil _ ho
      simp [Outcome.sources] at this
      exact hS this
  unfold Outcome.combined violationOf
  have h1 := dedup_ne_nil hne
  split
  · next h2 => exact absurd h2 h1
  · exact ⟨_, rfl⟩

theorem all_isVal {os : List Outcome} (h : os.all Outcome.IsVal = true) :
    ∃ vs, os.mapM Outcome.value? = some vs := by
  induction os with
  | nil => exact ⟨[], rfl⟩
  | cons o os ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases o with
    | violation S hS => simp [Outcome.IsVal] at h
    | val v =>
      obtain ⟨vs, hvs⟩ := ih h.2
      exact ⟨v :: vs, by simp [List.mapM_cons, Outcome.value?, hvs]⟩

theorem strict_exists {os : List Outcome} {f : List Value → Option Outcome}
    (hf : ∀ vs, os.mapM Outcome.value? = some vs → ∃ o, f vs = some o) :
    ∃ o, strict os f = some o := by
  unfold strict
  split
  · next h =>
    obtain ⟨vs, hvs⟩ := all_isVal h
    obtain ⟨o, ho⟩ := hf vs hvs
    exact ⟨o, by simp [hvs, ho]⟩
  · next h => exact combined_isSome h

/-! ## Gets, and the sizes -/

theorem gets_exists {M : Memo} {ps : List Place} (h : ∀ p ∈ ps, ∃ o, M p = some o) :
    ∃ os, Gets M ps os := by
  induction ps with
  | nil => exact ⟨[], Gets.nil⟩
  | cons p ps ih =>
    obtain ⟨o, ho⟩ := h p (by simp)
    obtain ⟨os, hos⟩ := ih fun q hq => h q (by simp [hq])
    exact ⟨o :: os, Gets.cons ho hos⟩

theorem Gets.length_eq {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    os.length = ps.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Gets.mem_out {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    ∀ o ∈ os, ∃ p ∈ ps, M p = some o := by
  induction h with
  | nil => intro o ho; simp at ho
  | cons hm _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact ⟨_, by simp, hm⟩
    · obtain ⟨p, hp, hpm⟩ := ih o ho
      exact ⟨p, List.mem_cons_of_mem _ hp, hpm⟩

theorem sizePlaces_length {names : List (Nat × Nat)} {os : List Outcome}
    (hl : os.length = names.length) (hall : ∀ o ∈ os, ∃ j, o = .val (.inst j)) :
    (sizePlaces names os).length = names.length := by
  induction names generalizing os with
  | nil => simp [sizePlaces]
  | cons nm names ih =>
    cases os with
    | nil => simp at hl
    | cons o os =>
      obtain ⟨j, rfl⟩ := hall o (by simp)
      have := ih (os := os) (by simpa using hl) (fun o ho => hall o (by simp [ho]))
      simp only [sizePlaces, List.zip_cons_cons, List.filterMap_cons] at this ⊢
      simp [this]

/-! ## The paths of an amount -/

section Paths

variable {c : Ctx} {A : Annotations} {L : Limits} {M : Memo}

theorem pathsReadW_length {w : Outcome} {qs : List Key} {os : List Outcome} {rr : List Place}
    (h : PathsReadW c M w qs os rr) : os.length = qs.length := by
  induction h with
  | nil => rfl
  | read _ _ _ ih => simp [ih]
  | wrong _ _ ih => simp [ih]

theorem pathsReadW_vals {w : Outcome} {qs : List Key} {os : List Outcome} {rr : List Place}
    (h : PathsReadW c M w qs os rr) (hw : ∃ S h', w = .violation S h') :
    ∀ o ∈ os, (∃ j, o = .val (.inst j)) ∨ ∃ S h', o = .violation S h' := by
  induction h with
  | nil => intro o ho; simp at ho
  | read _ hp _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · cases hp with
      | inst hi hm => exact Or.inl ⟨_, rfl⟩
      | missing => exact Or.inr ⟨_, _, rfl⟩
    · exact ih o ho
  | wrong _ _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact Or.inr hw
    · exact ih o ho

theorem pathsReadW_exists' (hS : Setup c A L)
    (hRules : ∀ π o, M π = some o → ∃ rs, Step c M π rs o)
    (hApp : ∀ p i rs n l f args, InstanceAt c M p i rs →
      c.evidence.application i.definition n = some (l, .apply f n args) →
      ∃ o, M ⟨i.frameOf l, .apply f n args⟩ = some o)
    (hRow : ∀ p i rs l D m, InstanceAt c M p i rs →
      c.prog.definitions[i.definition]? = some D → D.member l = some m →
      ((∃ k, c.req (p ++ [.label l]) = some (.rows k)) ∨ (c.req (p ++ [.label l]) = none ∧ m.expr = .given l none)) →
      i.argument l = none →
      ∃ o, M ⟨i.frame l, m.expr⟩ = some o)
    (w : Outcome) (qs : List Key) (hq : ∀ q ∈ qs, ∃ d, c.evidence.site q = some d) :
    ∃ os rr, PathsReadW c M w qs os rr := by
  induction qs with
  | nil => exact ⟨[], [], PathsReadW.nil⟩
  | cons q rest ih =>
    obtain ⟨os, rr, hos⟩ := ih fun q' h => hq q' (by simp [h])
    by_cases hok : c.PathMade q ∨ c.PathPending q
    · obtain ⟨d, hd⟩ := hq q (by simp)
      obtain ⟨o, r, ho⟩ := pathRead_exists hS hRules hApp hRow hd hok
      exact ⟨o :: os, r ++ rr, PathsReadW.read hok ho hos⟩
    · exact ⟨w :: os, rr, PathsReadW.wrong hok hos⟩

end Paths

/-! ## An amount -/

theorem scaleFactors_of_all {vs : List Value} (h : ∀ v ∈ vs, ∃ x, scaleFactor v = some x) :
    (∃ ss, vs.mapM scaleFactor = some ss) ∧
    ∀ qs, vs.mapM numOf = some qs → qs.length = vs.length ∧ ∀ q ∈ qs, 0 < q := by
  induction vs with
  | nil => exact ⟨⟨[], rfl⟩, by simp⟩
  | cons v vs ih =>
    obtain ⟨x, hx⟩ := h v (by simp)
    obtain ⟨⟨ss,hs⟩,ih⟩ := ih (fun w hw => h w (by simp [hw]))
    refine ⟨⟨x :: ss, by simp [hx,hs]⟩,?_⟩
    intro qs eq
    simp only [List.mapM_cons,Option.bind_eq_bind] at eq
    obtain ⟨q,hq,eq⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨ys,hy,eq⟩ := Option.bind_eq_some_iff.mp eq
    cases eq
    obtain ⟨hl,hp⟩ := ih ys hy
    have pos : 0 < q := by
      cases v with
      | num => simp [numOf] at hq; subst q; simp [scaleFactor] at hx; exact hx.1
      | amt a m =>
        simp [numOf] at hq
        subst q
        cases m <;> simp [scaleFactor] at hx
        exact hx.1
      | _ => simp [numOf] at hq
    exact ⟨by simp [hl],by simpa [pos] using hp⟩

theorem suppliedOut_isSome {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {n : ℚ}
    {exps : List Int} {dim : Dimension} {vs : List Value}
    (he : names.length = exps.length) (h : ∀ v ∈ vs, ∃ x, scaleFactor v = some x)
    (hl : vs.length = names.length) :
    ∃ o, suppliedOut c Φ names n exps dim vs = some o := by
  obtain ⟨⟨ss,hs⟩,nums⟩ := scaleFactors_of_all h
  unfold suppliedOut
  cases eq : vs.mapM numOf with
  | none => simp [he, symbolicAmount, hl, hs]
  | some qs =>
    obtain ⟨hl', hp⟩ := nums qs eq
    simp only [ite_eq_left (show qs.length = names.length ∧ ∀ q ∈ qs, 0 < q from ⟨hl'.trans hl,hp⟩)]
    split <;> exact ⟨_,rfl⟩


theorem mapM_value_all {os : List Outcome} {vs : List Value}
    (h : os.mapM Outcome.value? = some vs) : ∀ o ∈ os, ∃ v, o = .val v := by
  induction os generalizing vs with
  | nil => intro o ho; simp at ho
  | cons o os ih =>
    intro x hx
    cases o with
    | violation S hS => simp [Outcome.value?] at h
    | val v =>
      cases hm : os.mapM Outcome.value? with
      | none => simp [List.mapM_cons, Outcome.value?, hm] at h
      | some vs' =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨v, rfl⟩
        · exact ih hm x hx

/-- The sizes of the units that an amount names, in the instances at the paths it names, have outcomes
that are numbers greater than zero when they are values: the rank of a unit is lower than that of the
member (`Shape`). -/
def SizesDefined (c : Ctx) (M : Memo) (d l : Nat) : Prop :=
  ∀ (q : Key) (j : Instance) (rs : List Place) (m u dd : Nat) (e : Expr),
    InstanceAt c M q j rs → c.evidence.site q = some dd →
    (c.prog.definitions[dd]?).bind (·.size m u) = some e →
    c.evidence.unit dd m u < c.evidence.member d l →
    ∃ o, M ⟨j.sizeFrame, .sizeOf m u⟩ = some o ∧
      ∀ v, o = .val v → ∃ x, scaleFactor v = some x

theorem readsSup_amount_exists {c : Ctx} {A : Annotations} {L : Limits} {M : Memo}
    (hS : Setup c A L)
    (hRules : ∀ π o, M π = some o → ∃ rs, Step c M π rs o)
    (hApp : ∀ p i rs n l f args, InstanceAt c M p i rs →
      c.evidence.application i.definition n = some (l, .apply f n args) →
      ∃ o, M ⟨i.frameOf l, .apply f n args⟩ = some o)
    (hRow : ∀ p i rs l D m, InstanceAt c M p i rs →
      c.prog.definitions[i.definition]? = some D → D.member l = some m →
      ((∃ k, c.req (p ++ [.label l]) = some (.rows k)) ∨ (c.req (p ++ [.label l]) = none ∧ m.expr = .given l none)) →
      i.argument l = none →
      ∃ o, M ⟨i.frame l, m.expr⟩ = some o)
    (Φ : Frame) (i : Instance) (l : Nat) (Tm : Ty) (hsz : SizesDefined c M i.definition l)
    {M' : Meas} {n : ℚ} {fs : List (Key × Nat × Nat × Int)}
    (hs : Shape c i.definition l (.elem (.measure M')) (.amount n fs)) :
    ∃ rr o, ReadsSup c M Φ i l Tm (.elem (.measure M')) (.amount n fs) rr o := by
  have hs' := hs
  cases hs with
  | amount hfit hne hu hd =>
    have hsite : ∀ q ∈ fs.map (·.1), ∃ dd, c.evidence.site q = some dd := by
      intro q hq
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
      obtain ⟨dd, e, hsd, -⟩ := hu f hf
      exact ⟨dd, hsd⟩
    obtain ⟨os, rj, hj⟩ := pathsReadW_exists' hS hRules hApp hRow (c.raise Φ (.shape Tm)) _ hsite
    have hwv : ∃ S h', c.raise Φ (.shape Tm) = .violation S h' := ⟨_, _, rfl⟩
    have hlen : os.length = fs.length := by simpa using pathsReadW_length hj
    have hinst := pathsReadW_inst (g := fun f : Key × Nat × Nat × Int => f.1) hwv hj
    have hvals := pathsReadW_vals hj hwv
    have hdef : ∀ p ∈ sizePlaces (fs.map fun f => (f.2.1, f.2.2.1)) os, ∃ o, M p = some o ∧
        ∀ v, o = .val v → ∃ x, scaleFactor v = some x := by
      intro p hp
      obtain ⟨f, j, hmem, rfl⟩ :=
        mem_sizePlaces_fs (g := fun f : Key × Nat × Nat × Int => (f.2.1, f.2.2.1)) hp
      obtain ⟨rs, hrs⟩ := hinst f j hmem
      obtain ⟨dd, e, hsd, he, hr⟩ := hu f (List.of_mem_zip hmem).1
      exact hsz f.1 j rs f.2.1 f.2.2.1 dd e hrs hsd he hr
    obtain ⟨osS, hG⟩ := gets_exists fun p hp => (hdef p hp).imp fun o h => h.1
    have hnumS : ∀ o ∈ osS, ∀ v, o = .val v → ∃ x, scaleFactor v = some x := by
      intro o ho v hv
      obtain ⟨p, hp, hm⟩ := hG.mem_out o ho
      obtain ⟨o', hm', hn⟩ := hdef p hp
      rw [hm] at hm'
      cases hm'
      exact hn v hv
    have hex : ∃ o, strict (os ++ osS) (fun vs => suppliedOut c Φ (fs.map fun f => (f.2.1, f.2.2.1)) n
        (fs.map fun f => f.2.2.2) (c.prog.factorsDim fs) (vs.drop fs.length)) = some o := by
      apply strict_exists
      intro vs hvs
      rw [List.mapM_append] at hvs
      cases h1 : os.mapM Outcome.value? with
      | none => simp [h1] at hvs
      | some vs1 =>
        cases h2 : osS.mapM Outcome.value? with
        | none => simp [h1, h2] at hvs
        | some vs2 =>
          simp [h1, h2] at hvs
          subst hvs
          have hl1 : vs1.length = fs.length := (mapM_value h1).1.trans hlen
          rw [List.drop_left' hl1]
          have hall : ∀ o ∈ os, ∃ j, o = .val (.inst j) := by
            intro o ho
            obtain ⟨v, rfl⟩ := mapM_value_all h1 o ho
            rcases hvals _ ho with h | ⟨S, h', h⟩
            · exact h
            · simp at h
          refine suppliedOut_isSome (by simp) ?_ ?_
          · intro v hv
            exact hnumS _ ((mapM_value h2).2 v hv) v rfl
          · rw [(mapM_value h2).1, hG.length_eq]
            simpa using sizePlaces_length (names := fs.map fun f => (f.2.1, f.2.2.1)) (os := os)
              (by simpa using hlen) hall
    obtain ⟨o, ho⟩ := hex
    exact ⟨_, o, ReadsSup.amount hs' hj hG ho⟩

/-! ## Every request value is read -/

theorem readsItems_exists {c : Ctx} {M : Memo} (Φ : Frame) (i : Instance) (l : Nat) (Tm : Ty)
    (e : Elem) (items : List ReqVal)
    (h : ∀ x ∈ items, ∃ rr o, ReadsSup c M Φ i l Tm (.elem e) x rr o) :
    ∃ rs os, ReadsItems c M Φ i l Tm e items rs os := by
  induction items with
  | nil => exact ⟨[], [], ReadsItems.nil⟩
  | cons x rest ih =>
    obtain ⟨rr, o, ho⟩ := h x (by simp)
    obtain ⟨rs, os, hos⟩ := ih fun y hy => h y (by simp [hy])
    exact ⟨_, _, ReadsItems.cons ho hos⟩

/-- **A supplied value is read.** A request value at a member has a reading, when the memo holds what
the walks to the instances that an amount names read, and the sizes of the units it names. A value
that has not the shape of the type is the violation `shape`, and a row count reads nothing. -/
theorem readsSup_exists {c : Ctx} {A : Annotations} {L : Limits} {M : Memo}
    (hS : Setup c A L)
    (hRules : ∀ π o, M π = some o → ∃ rs, Step c M π rs o)
    (hApp : ∀ p i rs n l f args, InstanceAt c M p i rs →
      c.evidence.application i.definition n = some (l, .apply f n args) →
      ∃ o, M ⟨i.frameOf l, .apply f n args⟩ = some o)
    (hRow : ∀ p i rs l D m, InstanceAt c M p i rs →
      c.prog.definitions[i.definition]? = some D → D.member l = some m →
      ((∃ k, c.req (p ++ [.label l]) = some (.rows k)) ∨ (c.req (p ++ [.label l]) = none ∧ m.expr = .given l none)) →
      i.argument l = none →
      ∃ o, M ⟨i.frame l, m.expr⟩ = some o)
    (Φ : Frame) (i : Instance) (l : Nat) (Tm : Ty) (hsz : SizesDefined c M i.definition l) :
    ∀ (n : Nat) (rv : ReqVal) (T : Ty), sizeOf rv < n → ∃ rr o, ReadsSup c M Φ i l Tm T rv rr o := by
  intro n
  induction n with
  | zero => intro rv T h; omega
  | succ n ih =>
    intro rv T hn
    by_cases hsh : Shape c i.definition l T rv
    · have hsh' := hsh
      cases hsh with
      | boolean => exact ⟨[], _, ReadsSup.bool⟩
      | number h => exact ⟨[], _, ReadsSup.num h⟩
      | text h hs => exact ⟨[], _, ReadsSup.text hsh'⟩
      | amount hfit hne hu hd =>
        exact readsSup_amount_exists hS hRules hApp hRow Φ i l Tm hsz hsh'
      | ratio h =>
        rename_i n' u
        obtain ⟨r, hr⟩ : ∃ r, Op.apply c.δ .mul [.num n', .num u.size] = some r := by
          simp [Op.apply, view]
        obtain ⟨o, ho⟩ : ∃ o, (primOut c Φ .mul [.num n', .num u.size]).map (fun r : Outcome => match r with
            | .val (.num q) => Outcome.val (.amt q .ratio) | other => other) = some o := by
          simp only [primOut, hr, Option.map_some]
          exact ⟨_, rfl⟩
        exact ⟨[], o, ReadsSup.ratio hsh' ho⟩
      | range ha hb =>
        rename_i r a b
        have hna : sizeOf a < n := by simp at hn; omega
        have hnb : sizeOf b < n := by simp at hn; omega
        obtain ⟨ra, oa, hra⟩ := ih a (.elem r.elem) hna
        obtain ⟨rb, ob, hrb⟩ := ih b (.elem r.elem) hnb
        obtain ⟨o, ho⟩ : ∃ o, strict [oa, ob] rangeOut = some o := by
          refine strict_exists fun vs hvs => ?_
          obtain ⟨va, vb, -, -, rfl⟩ := mapM_value_two hvs
          exact ⟨_, rfl⟩
        exact ⟨_, o, ReadsSup.range hsh' hra hrb ho⟩
      | list he hi =>
        rename_i e items
        obtain ⟨rs, os, hos⟩ := readsItems_exists Φ i l Tm e items fun x hx =>
          ih x (.elem e) (by
            have := List.sizeOf_lt_of_mem hx
            simp at hn
            omega)
        obtain ⟨o, ho⟩ : ∃ o, strict os (fun vs => some (.val (.list (vs.map Thunk.ready)))) = some o :=
          strict_exists fun vs _ => ⟨_, rfl⟩
        exact ⟨_, o, ReadsSup.list hsh' hos ho⟩
      | rowsInst => exact ⟨[], _, ReadsSup.rowsInst rfl⟩
      | rowsRow => exact ⟨[], _, ReadsSup.rowsRow⟩
    · exact ⟨[], _, ReadsSup.wrong hsh⟩

end Lemma.Ir
