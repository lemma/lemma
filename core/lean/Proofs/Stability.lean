module
public import Proofs.TypeSound.Main5
public import Proofs.Determinism
public import Proofs.FinalIsFinal
public import Proofs.ExtendedPaths

/-! Theorem 7, stability (`Stability`, `Extends`): when a request is extended by keys of members
without a fallback, a place that has an entry in both answers keeps its value, and a violation whose
sources are all final keeps them among the sources of the new one. In fact such a place keeps its
outcome exactly when that outcome is a value or a violation whose sources are all final
(`stabilityExact_of_sited'`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## What a later outcome owes an earlier one -/

/-- Every source of the outcome is final. -/
def Outcome.AllFinal (o : Outcome) : Prop := ∀ s ∈ o.sources, s.IsFinal = true

/-- The outcome `o'` keeps what `o` has to keep: a value stays the same value, and when every
source of `o` is final (a value included), `o'` is `o` itself. -/
def Ob (o o' : Outcome) : Prop :=
  (∀ v, o = .val v → o' = .val v) ∧ (o.AllFinal → o' = o)

theorem Ob.refl (o : Outcome) : Ob o o := ⟨fun _ h => h, fun _ => rfl⟩

/-- A value has no source, so every source of it is final. -/
theorem Outcome.allFinal_val (v : Value) : (Outcome.val v).AllFinal := by
  intro s hs
  simp [Outcome.sources] at hs

/-- An outcome that is kept when all its sources are final keeps what it owes. -/
theorem Ob.of_eq {o o' : Outcome} (h : o.AllFinal → o' = o) : Ob o o' :=
  ⟨fun v hv => by subst hv; exact h (Outcome.allFinal_val v), h⟩

theorem Ob.val_left {v : Value} {o' : Outcome} (h : Ob (.val v) o') : o' = .val v := h.1 v rfl

theorem Outcome.sources_nonempty_of_noValue {o : Outcome} (h : o.NoValue) : o.sources ≠ [] := by
  cases o with
  | val v => exact (h v rfl).elim
  | violation S hS => exact hS

theorem Ob.no_final {o : Outcome} {v : Value} (h : Ob o (.val v)) (hn : o.NoValue) :
    ¬ o.AllFinal := by
  intro hA
  exact hn v (h.2 hA).symm

theorem Ob.triv {o o' : Outcome} (hv : o.NoValue) (hf : ¬ o.AllFinal) : Ob o o' :=
  ⟨fun v h => absurd h (hv v), fun h => absurd h hf⟩

theorem Ob.novalue {o o' : Outcome} {s : Source} (h : Ob o o') (hA : o.AllFinal)
    (hs : s ∈ o.sources) : o'.NoValue := by
  intro v hv
  rw [h.2 hA] at hv
  rw [hv] at hs
  simp [Outcome.sources] at hs

theorem Outcome.NoValue.violation {S : List Source} {h : S ≠ []} : (Outcome.violation S h).NoValue :=
  fun _ hv => by cases hv

/-- Every place that both memos have keeps what it owes. -/
def Memo.Rel (M M' : Memo) : Prop := ∀ π o o', M π = some o → M' π = some o' → Ob o o'

theorem Memo.Rel.val {M M' : Memo} (hR : M.Rel M') {π : Place} {v : Value} {o' : Outcome}
    (hm : M π = some (.val v)) (hm' : M' π = some o') : o' = .val v :=
  (hR π _ _ hm hm').val_left

theorem Source.isFinal_of_ne {s : Source} (h : s.requirement ≠ .present) : s.IsFinal = true := by
  unfold Source.IsFinal
  cases hr : s.requirement with
  | present => exact (h hr).elim
  | _ => rfl

/-! ## Operators that read all their operands -/

/-- The operands of a violation of operands hold its sources, and hold no other. -/
theorem combined_src {os : List Outcome} {o : Outcome} {s : Source}
    (h : Outcome.combined os = some o) : s ∈ o.sources ↔ ∃ x ∈ os, s ∈ x.sources := by
  obtain ⟨hso, _⟩ := violationOf_sources h
  rw [hso, Sources.mem_dedup, List.mem_flatMap]

/-- An operand of a violation of operands whose sources are all final has only final sources. -/
theorem combined_allFinal {os : List Outcome} {o : Outcome} (h : Outcome.combined os = some o)
    (hA : o.AllFinal) : ∀ x ∈ os, x.AllFinal :=
  fun x hx s hs => hA s ((combined_src h).mpr ⟨x, hx, hs⟩)

theorem Outcome.isVal_false_of_source {x : Outcome} {s : Source} (h : s ∈ x.sources) :
    x.IsVal = false := by
  cases x with
  | val v => simp [Outcome.sources] at h
  | violation S hS => rfl

theorem Outcome.eq_val_of_isVal {x : Outcome} (h : x.IsVal = true) : ∃ v, x = .val v := by
  cases x with
  | val v => exact ⟨v, rfl⟩
  | violation S hS => simp [Outcome.IsVal] at h

theorem Outcome.eq_val_of_isBool {x : Outcome} {b : Bool} (h : x.IsBool b = true) :
    ∃ v, x = .val v := by
  cases x with
  | val v => exact ⟨v, rfl⟩
  | violation S hS => simp [Outcome.IsBool] at h

/-- When every outcome is a value, every source of every outcome is final. -/
theorem allFinal_of_all_isVal {os : List Outcome} (h : os.all Outcome.IsVal = true) :
    ∀ x ∈ os, x.AllFinal := by
  intro x hx
  obtain ⟨v, rfl⟩ := Outcome.eq_val_of_isVal (List.all_eq_true.mp h x hx)
  exact Outcome.allFinal_val v

/-- The outcomes of the operands `os'` keep what the outcomes of the operands `os` have: when every
source of every operand of `os` is final, `os'` is `os`. -/
def Dom (os os' : List Outcome) : Prop := (∀ x ∈ os, x.AllFinal) → os' = os

theorem Dom.of_forall₂ {os os' : List Outcome} (h : List.Forall₂ Ob os os') : Dom os os' := by
  intro hall
  induction h with
  | nil => rfl
  | @cons a b l l' hab hr ih =>
    rw [hab.2 (hall a (List.mem_cons_self ..)), ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]

theorem strict_ob {os os' : List Outcome} {f f' : List Value → Option Outcome} {o o' : Outcome}
    (hD : Dom os os') (h : strict os f = some o) (h' : strict os' f' = some o')
    (hf : ∀ vs, f' vs = f vs) : Ob o o' := by
  apply Ob.of_eq
  intro hA
  have hos : ∀ x ∈ os, x.AllFinal := by
    by_cases hall : os.all Outcome.IsVal = true
    · exact allFinal_of_all_isVal hall
    · have ho : Outcome.combined os = some o := by
        unfold strict at h
        simpa [hall] using h
      exact combined_allFinal ho hA
  have e := hD hos
  subst e
  have h2 : f' = f := funext hf
  subst h2
  exact Option.some.inj (h'.symm.trans h)

theorem Gets.ob {M M' : Memo} (hR : M.Rel M') {ps : List Place} {os os' : List Outcome}
    (h : Gets M ps os) (h' : Gets M' ps os') : List.Forall₂ Ob os os' := by
  induction h generalizing os' with
  | nil => cases h' with | nil => exact List.Forall₂.nil
  | cons hm hr ih =>
    cases h' with
    | cons hm' hr' => exact List.Forall₂.cons (hR _ _ _ hm hm') (ih hr')

theorem Forces.ob {M M' : Memo} (hR : M.Rel M') {t : Thunk} {rs rs' : List Place}
    {o o' : Outcome} (h : Forces M t rs o) (h' : Forces M' t rs' o') : Ob o o' := by
  cases h with
  | ready => cases h' with | ready => exact Ob.refl _
  | pending hm => cases h' with | pending hm' => exact hR _ _ _ hm hm'

/-! ## Junctions -/

theorem GetJunction.shape {M M' : Memo} (hR : M.Rel M') {b : Bool} {ps rs rs' : List Place}
    {os os' : List Outcome} (h : GetJunction M b ps rs os) (h' : GetJunction M' b ps rs' os') :
    List.Forall₂ Ob os os' ∨
      ∃ (pre : List Outcome) (a : Outcome), os' = pre ++ [a] ∧ a.IsBool b = true ∧
        ∃ x ∈ os, x.IsVal = false ∧ ¬ x.AllFinal := by
  induction h generalizing rs' os' with
  | nil => cases h' with | nil => exact Or.inl List.Forall₂.nil
  | @hit π ps o0 hm hd =>
    obtain ⟨v, rfl⟩ := Outcome.eq_val_of_isBool hd
    cases h' with
    | @hit _ _ o0' hm' hd' =>
      have := (hR _ _ _ hm hm').val_left
      subst this
      exact Or.inl (List.Forall₂.cons (Ob.refl _) List.Forall₂.nil)
    | @next _ _ _ o0' _ hm' hd' hr' =>
      have := (hR _ _ _ hm hm').val_left
      subst this
      rw [hd] at hd'
      cases hd'
  | @next π ps rs0 o0 os0 hm hd hr ih =>
    cases h' with
    | @hit _ _ o0' hm' hd' =>
      obtain ⟨v', rfl⟩ := Outcome.eq_val_of_isBool hd'
      have hob := hR _ _ _ hm hm'
      cases o0 with
      | val w =>
        have := hob.val_left
        cases this
        rw [hd] at hd'
        cases hd'
      | violation S hS =>
        exact Or.inr ⟨[], .val v', rfl, hd', _, List.mem_cons_self ..,
          rfl, hob.no_final Outcome.NoValue.violation⟩
    | @next _ _ _ o0' _ hm' hd' hr' =>
      rcases ih hr' with h1 | ⟨pre, a, e1, e2, x, hx, hx2, hx3⟩
      · exact Or.inl (List.Forall₂.cons (hR _ _ _ hm hm') h1)
      · exact Or.inr ⟨o0' :: pre, a, by simp [e1], e2, x, List.mem_cons_of_mem _ hx, hx2, hx3⟩

theorem Forall₂.exists_left {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) : ∀ x ∈ as, ∃ y ∈ bs, R x y := by
  induction h with
  | nil => simp
  | cons hab hr ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨y, hy, hxy⟩ := ih x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

theorem Forall₂.exists_right {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) : ∀ y ∈ bs, ∃ x ∈ as, R x y := by
  induction h with
  | nil => simp
  | cons hab hr ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨x, hx, hxy⟩ := ih y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

theorem junction_cases {b : Bool} {os : List Outcome} {o : Outcome} (h : junction b os = some o) :
    (o = .val (.bool b) ∧ os.any (Outcome.IsBool b) = true) ∨
    (o = .val (.bool (!b)) ∧ ¬ os.any (Outcome.IsBool b) = true ∧ os.all Outcome.IsVal = true) ∨
    (Outcome.combined os = some o ∧ ¬ os.any (Outcome.IsBool b) = true ∧
      ¬ os.all Outcome.IsVal = true) := by
  unfold junction at h
  by_cases h1 : os.any (Outcome.IsBool b) = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h
    exact Or.inl ⟨h.symm, h1⟩
  · simp only [h1] at h
    by_cases h2 : os.all Outcome.IsVal = true
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      exact Or.inr (Or.inl ⟨h.symm, h1, h2⟩)
    · simp only [h2] at h
      exact Or.inr (Or.inr ⟨h, h1, h2⟩)

theorem junction_ob {M M' : Memo} (hR : M.Rel M') {b : Bool} {ps rs rs' : List Place}
    {os os' : List Outcome} {o o' : Outcome} (h : GetJunction M b ps rs os)
    (h' : GetJunction M' b ps rs' os') (ho : junction b os = some o)
    (ho' : junction b os' = some o') : Ob o o' := by
  apply Ob.of_eq
  intro hAo
  rcases h.shape hR h' with hA | ⟨pre, a, e1, e2, x, hx, hxv, hxf⟩
  · rcases junction_cases ho with ⟨rfl, hany⟩ | ⟨rfl, hany, hall⟩ | ⟨hmy, hany, hall⟩
    · have hany' : os'.any (Outcome.IsBool b) = true := by
        obtain ⟨x, hx, hxb⟩ := List.any_eq_true.mp hany
        obtain ⟨y, hy, hxy⟩ := Forall₂.exists_left hA x hx
        obtain ⟨v, rfl⟩ := Outcome.eq_val_of_isBool hxb
        have := hxy.val_left
        subst this
        exact List.any_eq_true.mpr ⟨_, hy, hxb⟩
      rcases junction_cases ho' with ⟨rfl, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩
      · rfl
      · exact (h2 hany').elim
      · exact (h2 hany').elim
    · have := Dom.of_forall₂ hA (allFinal_of_all_isVal hall)
      subst this
      exact Option.some.inj (ho'.symm.trans ho)
    · have := Dom.of_forall₂ hA (combined_allFinal hmy hAo)
      subst this
      exact Option.some.inj (ho'.symm.trans ho)
  · have hany' : os'.any (Outcome.IsBool b) = true := by
      rw [e1]
      simp [List.any_append, e2]
    rcases junction_cases ho' with ⟨rfl, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩
    · rcases junction_cases ho with ⟨rfl, _⟩ | ⟨rfl, _, hall⟩ | ⟨hmy, _, _⟩
      · rfl
      · have := List.all_eq_true.mp hall x hx
        rw [hxv] at this
        simp at this
      · exact (hxf (combined_allFinal hmy hAo x hx)).elim
    · exact (h2 hany').elim
    · exact (h2 hany').elim

/-! ## The same request but for its values -/

theorem Shape.toWith {c : Ctx} {r : Key → Option ReqVal} {d l : Nat} {T : Ty} {rv : ReqVal}
    (h : Shape c d l T rv) : Shape (c.withReq r) d l T rv := by
  induction h with
  | boolean => exact Shape.boolean
  | number h => exact Shape.number h
  | text h hs => exact Shape.text h hs
  | amount h hf hu hd => exact Shape.amount h hf hu hd
  | ratio h => exact Shape.ratio h
  | range ha hb iha ihb => exact Shape.range iha ihb
  | list he hi ih => exact Shape.list he ih
  | rowsInst => exact Shape.rowsInst
  | rowsRow => exact Shape.rowsRow

theorem Shape.ofWith {c : Ctx} {r : Key → Option ReqVal} {d l : Nat} {T : Ty} {rv : ReqVal}
    (h : Shape (c.withReq r) d l T rv) : Shape c d l T rv := by
  induction h with
  | boolean => exact Shape.boolean
  | number h => exact Shape.number h
  | text h hs => exact Shape.text h hs
  | amount h hf hu hd => exact Shape.amount h hf hu hd
  | ratio h => exact Shape.ratio h
  | range ha hb iha ihb => exact Shape.range iha ihb
  | list he hi ih => exact Shape.list he ih
  | rowsInst => exact Shape.rowsInst
  | rowsRow => exact Shape.rowsRow

theorem Memo.Rel.noValue {M M' : Memo} (hR : M.Rel M') {π : Place} {v : Value} {o : Outcome}
    (a : M π = some (.val v)) (b : M' π = some o) (hn : o.NoValue) : False :=
  hn v (hR.val a b)

theorem Chooses.ob {M M' : Memo} (hR : M.Rel M') {Φ : Frame} {bs : List (Expr × Expr)}
    {d : Expr} {rs rs' : List Place} {o o' : Outcome} (h : Chooses M Φ bs d rs o)
    (h' : Chooses M' Φ bs d rs' o') : Ob o o' := by
  induction h generalizing rs' o' with
  | default hm => cases h' with | default hm' => exact hR _ _ _ hm hm'
  | isTrue hc hb =>
    cases h' with
    | isTrue hc' hb' => exact hR _ _ _ hb hb'
    | isFalse hc' _ => have := hR.val hc hc'; simp at this
    | other hc' hn => have := hR.val hc hc'; exact absurd this (hn _)
  | isFalse hc hr ih =>
    cases h' with
    | isTrue hc' hb' => have := hR.val hc hc'; simp at this
    | isFalse hc' hr' => exact ih hr'
    | other hc' hn => have := hR.val hc hc'; exact absurd this (hn _)
  | other hc hn =>
    cases h' with
    | isTrue hc' hb' => exact Ob.triv hn ((hR _ _ _ hc hc').no_final hn)
    | isFalse hc' _ => exact Ob.triv hn ((hR _ _ _ hc hc').no_final hn)
    | other hc' hn' => exact hR _ _ _ hc hc'

theorem Finds.ob {c : Ctx} {op : Expr} {r' : Key → Option ReqVal} {M M' : Memo} (hR : M.Rel M') {Φ : Frame}
    {cond : Expr} {k : Nat} {ts : List Thunk} {rs rs' : List Place} {o o' : Outcome}
    (h : Finds c M op Φ cond k ts rs o) (h' : Finds (c.withReq r') M' op Φ cond k ts rs' o') :
    Ob o o' := by
  induction h generalizing rs' o' with
  | nil => cases h' with | nil => exact Ob.refl _
  | isTrue hc hf =>
    cases h' with
    | isTrue hc' hf' => exact hf.ob hR hf'
    | isFalse hc' _ => have := hR.val hc hc'; simp at this
    | other hc' hn => have := hR.val hc hc'; exact absurd this (hn _)
  | isFalse hc hr ih =>
    cases h' with
    | isTrue hc' hf' => have := hR.val hc hc'; simp at this
    | isFalse hc' hr' => exact ih hr'
    | other hc' hn => have := hR.val hc hc'; exact absurd this (hn _)
  | other hc hn =>
    cases h' with
    | isTrue hc' hf' => exact Ob.triv hn ((hR _ _ _ hc hc').no_final hn)
    | isFalse hc' _ => exact Ob.triv hn ((hR _ _ _ hc hc').no_final hn)
    | other hc' hn' => exact hR _ _ _ hc hc'

theorem Keys.dom {c : Ctx} {r' : Key → Option ReqVal} {M M' : Memo} (hR : M.Rel M')
    {ts : List Thunk} {rs rs' : List Place} {os os' : List Outcome} (h : Keys c M ts rs os)
    (h' : Keys (c.withReq r') M' ts rs' os') : Dom os os' := by
  induction h generalizing rs' os' with
  | nil => cases h' with | nil => exact fun _ => rfl
  | @cons t rest j ps rt rr oks osr hf hp hk hr ih =>
    cases h' with
    | cons hf' hp' hk' hr' =>
      rename_i j' ps' rt' rr' oks' osr'
      have hob := hf.ob hR hf'
      have hj : j' = j := by
        have := hob.val_left
        cases this
        rfl
      subst hj
      have hps := hp.symm.trans hp'
      cases hps
      have hF := Dom.of_forall₂ (Gets.ob hR hk hk')
      have hD := ih hr'
      intro hall
      rw [hF (fun x hx => hall x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))),
        hD (fun x hx => hall x (List.mem_cons_of_mem _ (List.mem_append_right _ hx)))]
    | none hf' hn' hr' =>
      have hob := hf.ob hR hf'
      exact (hn' _ hob.val_left).elim
  | @none t rest o rt rr osr hf hn hr ih =>
    cases h' with
    | cons hf' hp' hk' hr' =>
      have hob := hf.ob hR hf'
      intro hall
      exact (hob.no_final hn (hall _ (List.mem_cons_self ..))).elim
    | none hf' hn' hr' =>
      have hob := hf.ob hR hf'
      have hD := ih hr'
      intro hall
      rw [hob.2 (hall _ (List.mem_cons_self ..)),
        hD (fun x hx => hall x (List.mem_cons_of_mem _ hx))]

theorem Forces.eq {M M' : Memo} (hR : M.Rel M') {t : Thunk} {rs rs' : List Place} {v : Value}
    {o' : Outcome} (h : Forces M t rs (.val v)) (h' : Forces M' t rs' o') :
    rs = rs' ∧ o' = .val v := by
  cases h with
  | ready => cases h' with | ready => exact ⟨rfl, rfl⟩
  | pending hm => cases h' with | pending hm' => exact ⟨rfl, hR.val hm hm'⟩

theorem InstanceAt.eq {c : Ctx} {r' : Key → Option ReqVal} {M M' : Memo} (hR : M.Rel M')
    {q : Key} {i i' : Instance} {rs rs' : List Place} (h : InstanceAt c M q i rs)
    (h' : InstanceAt (c.withReq r') M' q i' rs') : i = i' ∧ rs = rs' := by
  induction h generalizing i' rs' with
  | root hq =>
    cases h' with
    | root _ => exact ⟨rfl, rfl⟩
    | app _ _ _ _ hq' => subst hq; simp at hq'
    | row _ _ _ _ _ _ _ hq' => subst hq; simp at hq'
  | app hi he hm hp hq ih =>
    cases h' with
    | root hq' => subst hq'; simp at hq
    | app hi' he' hm' hp' hq' =>
      have e1 := List.append_inj' (hq.symm.trans hq') (by simp)
      obtain ⟨hpp, hn⟩ := e1
      simp only [List.cons.injEq, and_true] at hn
      subst hpp
      obtain ⟨a, b⟩ := ih hi'
      subst a b
      cases hn
      have e2 := he.symm.trans he'
      cases e2
      have := hR.val hm hm'
      cases this
      exact ⟨rfl, rfl⟩
    | row _ _ _ _ _ _ _ hq' =>
      have := hq.symm.trans hq'
      have h2 := congrArg List.getLast? this
      simp at h2
  | row hi hD hmm hm ht hf hp hq ih =>
    cases h' with
    | root hq' => subst hq'; simp at hq
    | app _ _ _ _ hq' =>
      have := hq.symm.trans hq'
      have h2 := congrArg List.getLast? this
      simp at h2
    | row hi' hD' hmm' hm' ht' hf' hp' hq' =>
      have e1 := List.append_inj' (hq.symm.trans hq') (by simp)
      obtain ⟨hpp, hn⟩ := e1
      simp only [List.cons.injEq, Segment.position.injEq, and_true, Segment.label.injEq] at hn
      subst hpp
      obtain ⟨a, b⟩ := ih hi'
      subst a b
      obtain ⟨hl, hk⟩ := hn
      subst hl
      have hk' : _ = _ := Nat.succ.inj hk
      subst hk'
      have e2 := hD.symm.trans hD'
      cases e2
      rw [hmm] at hmm'
      cases hmm'
      have := hR.val hm hm'
      cases this
      rw [ht] at ht'
      cases ht'
      obtain ⟨x, y⟩ := hf.eq hR hf'
      cases y
      exact ⟨rfl, by rw [x]⟩

theorem InstancesAt.eq {c : Ctx} {r' : Key → Option ReqVal} {M M' : Memo} (hR : M.Rel M')
    {ks : List Key} {js js' : List Instance} {rs rs' : List Place} (h : InstancesAt c M ks js rs)
    (h' : InstancesAt (c.withReq r') M' ks js' rs') : js = js' ∧ rs = rs' := by
  induction h generalizing js' rs' with
  | nil => cases h' with | nil => exact ⟨rfl, rfl⟩
  | cons hi _ ih =>
    cases h' with
    | cons hi' hr' =>
      obtain ⟨a, b⟩ := hi.eq hR hi'
      obtain ⟨c1, c2⟩ := ih hr'
      subst a b c1 c2
      exact ⟨rfl, rfl⟩

theorem raise_present_ob (c : Ctx) (Φ : Frame) (o' : Outcome) : Ob (c.raise Φ .present) o' :=
  Ob.triv Outcome.NoValue.violation (fun hA => by
    have := hA _ (List.mem_singleton_self _)
    simp [Source.IsFinal] at this)

theorem sizeOut_ob {c : Ctx} {r' : Key → Option ReqVal} {Φ : Frame} {m u : Nat}
    {oe oe' o o' : Outcome} (hob : Ob oe oe') (h : sizeOut c Φ m u oe = some o)
    (h' : sizeOut (c.withReq r') Φ m u oe' = some o') : Ob o o' := by
  cases oe with
  | val v =>
    have hv := hob.val_left
    subst hv
    have e : sizeOut (c.withReq r') Φ m u (.val v) = sizeOut c Φ m u (.val v) := rfl
    rw [e, h] at h'
    cases h'
    exact Ob.refl _
  | violation S hS =>
    simp only [sizeOut, Option.some.injEq] at h
    subst h
    apply Ob.of_eq
    intro hf
    have e := hob.2 hf
    subst e
    simp only [sizeOut, Option.some.injEq] at h'
    exact h'.symm

theorem Gets.place_out {M : Memo} {ps : List Place} {os : List Outcome} {p : Place}
    (h : Gets M ps os) (hp : p ∈ ps) : ∃ o ∈ os, M p = some o := by
  induction h with
  | nil => simp at hp
  | @cons π ps o os hm hr ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨o, List.mem_cons_self .., hm⟩
    · obtain ⟨o', ho', hm'⟩ := ih hp
      exact ⟨o', List.mem_cons_of_mem _ ho', hm'⟩

theorem sizePlaces_ob {names : List (Nat × Nat)} {os os' : List Outcome}
    (h : List.Forall₂ Ob os os') : ∀ p ∈ sizePlaces names os, p ∈ sizePlaces names os' := by
  induction h generalizing names with
  | nil => intro p hp; simp [sizePlaces] at hp
  | @cons a b l l' hab hr ih =>
    intro p hp
    cases names with
    | nil => simp [sizePlaces] at hp
    | cons nm names =>
      have hsub : ∀ q ∈ sizePlaces names l', q ∈ sizePlaces (nm :: names) (b :: l') := by
        intro q hq
        unfold sizePlaces at hq ⊢
        simp only [List.zip_cons_cons, List.filterMap_cons]
        split <;> simp_all
      cases a with
      | violation S hS =>
        have hp' : p ∈ sizePlaces names l := by
          unfold sizePlaces at hp ⊢
          simpa [List.zip_cons_cons, List.filterMap_cons] using hp
        exact hsub p (ih p hp')
      | val v =>
        have hb := hab.val_left
        subst hb
        cases v with
        | inst j =>
          unfold sizePlaces at hp ⊢
          simp only [List.zip_cons_cons, List.filterMap_cons] at hp ⊢
          rcases List.mem_cons.mp hp with hp | hp
          · simp [hp]
          · have := ih p (by unfold sizePlaces; exact hp)
            unfold sizePlaces at this
            simp [this]
        | _ =>
          have hp' : p ∈ sizePlaces names l := by
            unfold sizePlaces at hp ⊢
            simpa [List.zip_cons_cons, List.filterMap_cons] using hp
          exact hsub p (ih p hp')

theorem Dom.append_sizes {M M' : Memo} (hR : M.Rel M') {names : List (Nat × Nat)}
    {os os' osS osS' : List Outcome} (ho : List.Forall₂ Ob os os')
    (hs : Gets M (sizePlaces names os) osS) (hs' : Gets M' (sizePlaces names os') osS') :
    Dom (os ++ osS) (os' ++ osS') := by
  intro hall
  have e := Dom.of_forall₂ ho (fun x hx => hall x (List.mem_append_left _ hx))
  subst e
  have e2 := Dom.of_forall₂ (Gets.ob hR hs hs') (fun x hx => hall x (List.mem_append_right _ hx))
  subst e2
  rfl

theorem PathRead.ob {c : Ctx} {r' : Key → Option ReqVal}
    (hext : ∀ k v, c.req k = some v → r' k = some v) {M M' : Memo} (hR : M.Rel M')
    {q : Key} {o o' : Outcome} {rs rs' : List Place} (h : PathRead c M q o rs)
    (h' : PathRead (c.withReq r') M' q o' rs') : Ob o o' := by
  cases h with
  | inst hi hm =>
    cases h' with
    | inst hi' _ =>
      obtain ⟨a, b⟩ := hi.eq hR hi'
      subst a
      exact Ob.refl _
    | missing _ _ _ _ _ _ hr' hq' _ =>
      obtain ⟨n, hn, -⟩ := (hm.ext hext) _ _ _ _ hq'
      rw [hr'] at hn
      cases hn
  | missing _ _ _ _ _ _ _ _ _ => exact raise_present_ob _ _ _

theorem PathsReadW.ob {c : Ctx} {r' : Key → Option ReqVal}
    (hext : ∀ k v, c.req k = some v → r' k = some v) (hnew : NewKeysOk c r') {M M' : Memo}
    (hR : M.Rel M') {w w' : Outcome} (hw : Ob w w') {ks : List Key} {os os' : List Outcome}
    {rs rs' : List Place} (h : PathsReadW c M w ks os rs)
    (h' : PathsReadW (c.withReq r') M' w' ks os' rs') : List.Forall₂ Ob os os' := by
  induction h generalizing os' rs' with
  | nil => cases h' with | nil => exact List.Forall₂.nil
  | read hok hp _ ih =>
    cases h' with
    | read _ hp' hr' => exact List.Forall₂.cons (PathRead.ob hext hR hp hp') (ih hr')
    | wrong hw' hr' =>
      refine List.Forall₂.cons ?_ (ih hr')
      cases hp with
      | inst hi hm => exact (hw' (Or.inl (hm.ext hext))).elim
      | missing _ _ _ _ _ _ _ _ _ => exact raise_present_ob _ _ _
  | wrong hw0 _ ih =>
    cases h' with
    | read hok' hp' hr' => exact (hw0 (path_ext hext hnew hok')).elim
    | wrong _ hr' => exact List.Forall₂.cons hw (ih hr')

mutual

theorem ReadsSup.ob {c : Ctx} {r' : Key → Option ReqVal}
    (hext : ∀ k v, c.req k = some v → r' k = some v) (hnew : NewKeysOk c r') {M M' : Memo}
    (hR : M.Rel M')
    {Φ : Frame} {i : Instance} {l : Nat} {T : Ty} {rv : ReqVal} {rs rs' : List Place}
    {o o' : Outcome} (h : ReadsSup c M Φ i l Tm T rv rs o)
    (h' : ReadsSup (c.withReq r') M' Φ i l Tm T rv rs' o') : Ob o o' := by
  cases h with
  | wrong hn =>
    cases h' with
    | wrong _ => exact Ob.refl _
    | bool => exact (hn Shape.boolean).elim
    | num hf => exact (hn (Shape.number hf)).elim
    | text hs => exact (hn hs.ofWith).elim
    | amount hs => exact (hn hs.ofWith).elim
    | ratio hs => exact (hn hs.ofWith).elim
    | range hs => exact (hn hs.ofWith).elim
    | list hs => exact (hn hs.ofWith).elim
    | rowsInst hS => subst hS; exact (hn Shape.rowsInst).elim
    | rowsRow => exact (hn Shape.rowsRow).elim
  | bool =>
    cases h' with
    | wrong hn => exact (hn Shape.boolean).elim
    | bool => exact Ob.refl _
  | num hf =>
    cases h' with
    | wrong hn => exact (hn (Shape.number hf)).elim
    | num _ => exact Ob.refl _
  | text hs =>
    cases h' with
    | wrong hn => exact (hn hs.toWith).elim
    | text _ => exact Ob.refl _
  | amount hs hj hg ho =>
    cases h' with
    | wrong hn => exact (hn hs.toWith).elim
    | amount _ hj' hg' ho' =>
      exact strict_ob (Dom.append_sizes hR (PathsReadW.ob hext hnew hR (Ob.refl _) hj hj') hg hg')
        ho ho' (fun _ => rfl)
  | ratio hs ho =>
    cases h' with
    | wrong hn => exact (hn hs.toWith).elim
    | ratio _ ho' =>
      have := ho.symm.trans ho'
      cases this
      exact Ob.refl _
  | range hs ha hb ho =>
    cases h' with
    | wrong hn => exact (hn hs.toWith).elim
    | range _ ha' hb' ho' =>
      exact strict_ob (Dom.of_forall₂ (List.Forall₂.cons (ReadsSup.ob hext hnew hR ha ha')
        (List.Forall₂.cons (ReadsSup.ob hext hnew hR hb hb') List.Forall₂.nil))) ho ho' (fun _ => rfl)
  | list hs hi ho =>
    cases h' with
    | wrong hn => exact (hn hs.toWith).elim
    | list _ hi' ho' =>
      exact strict_ob (Dom.of_forall₂ (ReadsItems.ob hext hnew hR hi hi')) ho ho' (fun _ => rfl)
  | rowsInst hS =>
    cases h' with
    | wrong hn => subst hS; exact (hn Shape.rowsInst).elim
    | rowsInst hS' =>
      rw [hS] at hS'
      have := Finset.singleton_inj.mp hS'
      subst this
      exact Ob.refl _
  | rowsRow =>
    cases h' with
    | wrong hn => exact (hn Shape.rowsRow).elim
    | rowsRow => exact Ob.refl _

theorem ReadsItems.ob {c : Ctx} {r' : Key → Option ReqVal}
    (hext : ∀ k v, c.req k = some v → r' k = some v) (hnew : NewKeysOk c r') {M M' : Memo}
    (hR : M.Rel M')
    {Φ : Frame} {i : Instance} {l : Nat} {e : Elem} {xs : List ReqVal} {rs rs' : List Place}
    {os os' : List Outcome} (h : ReadsItems c M Φ i l Tm e xs rs os)
    (h' : ReadsItems (c.withReq r') M' Φ i l Tm e xs rs' os') : List.Forall₂ Ob os os' := by
  cases h with
  | nil => cases h' with | nil => exact List.Forall₂.nil
  | cons hx hr =>
    cases h' with
    | cons hx' hr' => exact List.Forall₂.cons (ReadsSup.ob hext hnew hR hx hx') (ReadsItems.ob hext hnew hR hr hr')

end

/-! ## Folds do not depend on the request -/

theorem foldOut_withReq (c : Ctx) (r : Key → Option ReqVal) (Φ : Frame) (op : Op) :
    ∀ (vs : List Value) (acc : Value),
      foldOut (c.withReq r) Φ op acc vs = foldOut c Φ op acc vs
  | [], acc => rfl
  | v :: vs, acc => by
    simp only [foldOut]
    have hδ : (c.withReq r).δ = c.δ := rfl
    rw [hδ]
    cases hm : op.apply c.δ [acc, v] with
    | none => rfl
    | some res =>
      cases res with
      | ok r' => exact foldOut_withReq c r Φ op vs r'
      | error cause => rfl

theorem sumOut_withReq (c : Ctx) (r : Key → Option ReqVal) (Φ : Frame) (ty : Elem)
    (vs : List Value) : sumOut (c.withReq r) Φ ty vs = sumOut c Φ ty vs := by
  unfold sumOut
  simp only [foldOut_withReq]

theorem productOut_withReq (c : Ctx) (r : Key → Option ReqVal) (Φ : Frame) (vs : List Value) :
    productOut (c.withReq r) Φ vs = productOut c Φ vs := by
  cases vs with
  | nil => rfl
  | cons v vs => exact foldOut_withReq c r Φ _ vs v

/-! ## The rule of a place -/

theorem mapM_inst_val {os : List Outcome} {js : List Instance} (h : os.mapM Outcome.inst? = some js) :
    ∀ y ∈ os, ∃ j, y = .val (.inst j) := by
  induction os generalizing js with
  | nil => simp
  | cons x os ih =>
    intro y hy
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨j, hj, rest, hrest, _⟩ := h
    rcases List.mem_cons.mp hy with rfl | hy
    · cases y with
      | val v =>
        cases v <;> simp [Outcome.inst?] at hj
        exact ⟨_, rfl⟩
      | violation S hS => simp [Outcome.inst?] at hj
    · exact ih hrest y hy

theorem all_isVal_of_inst {os : List Outcome} {js : List Instance}
    (h : os.mapM Outcome.inst? = some js) : os.all Outcome.IsVal = true := by
  apply List.all_eq_true.mpr
  intro y hy
  obtain ⟨j, rfl⟩ := mapM_inst_val h y hy
  rfl

theorem Step.ob {c : Ctx} {r' : Key → Option ReqVal} {M M' : Memo} (hR : M.Rel M')
    (hext : ∀ k v, c.req k = some v → r' k = some v) (hnew : NewKeysOk c r')
    {π : Place}
    (hg : ∀ Φ l e, π = ⟨Φ, .given l (some e)⟩ → c.req (Φ.instance.path ++ [.label l]) = none →
      r' (Φ.instance.path ++ [.label l]) = none)
    {rs rs' : List Place} {o o' : Outcome} (h : Step c M π rs o)
    (h' : Step (c.withReq r') M' π rs' o') : Ob o o' := by
  cases h with
  | boolean => cases h'; exact Ob.refl _
  | number => cases h'; exact Ob.refl _
  | text => cases h'; exact Ob.refl _
  | self => cases h'; exact Ob.refl _
  | apply => cases h'; exact Ob.refl _
  | list => cases h'; exact Ob.refl _
  | givenPresent hb hr => exact raise_present_ob _ _ _
  | violate hg0 ho =>
    cases h' with
    | violate hg' ho' => exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (fun _ => rfl)
  | name hD hm hh =>
    cases h' with
    | name hD' hm' hh' =>
      have e1 := hD.symm.trans hD'
      cases e1
      have e2 := hm.symm.trans hm'
      cases e2
      exact hR _ _ _ hh hh'
  | binder ht hf =>
    cases h' with
    | binder ht' hf' =>
      have e := ht.symm.trans ht'
      cases e
      exact hf.ob hR hf'
  | project he hD hm hh =>
    cases h' with
    | project he' hD' hm' hh' =>
      have e := hR.val he he'
      cases e
      have e1 := hD.symm.trans hD'
      cases e1
      have e2 := hm.symm.trans hm'
      cases e2
      exact hR _ _ _ hh hh'
    | projectNone he' hn => exact (hR.noValue he he' hn).elim
  | projectNone he hn =>
    cases h' with
    | project he' _ _ _ => exact Ob.triv hn ((hR _ _ _ he he').no_final hn)
    | projectNone he' hn' => exact hR _ _ _ he he'
  | givenBound hb hf =>
    cases h' with
    | givenBound hb' hf' =>
      have e := hb.symm.trans hb'
      cases e
      exact hf.ob hR hf'
    | givenSupplied hb' _ _ _ _ => have e := hb.symm.trans hb'; cases e
    | givenFallback hb' _ _ => have e := hb.symm.trans hb'; cases e
    | givenPresent hb' _ => have e := hb.symm.trans hb'; cases e
  | givenSupplied hb hD hm hr hs =>
    cases h' with
    | givenBound hb' _ => have e := hb.symm.trans hb'; cases e
    | givenSupplied hb' hD' hm' hr' hs' =>
      have e1 := hD.symm.trans hD'
      cases e1
      have e2 := hm.symm.trans hm'
      cases e2
      have e3 := (hext _ _ hr).symm.trans hr'
      cases e3
      exact ReadsSup.ob hext hnew hR hs hs'
    | givenFallback hb' hr' _ => have e := (hext _ _ hr).symm.trans hr'; cases e
    | givenPresent hb' hr' => have e := (hext _ _ hr).symm.trans hr'; cases e
  | givenFallback hb hr hh =>
    cases h' with
    | givenBound hb' _ => have e := hb.symm.trans hb'; cases e
    | givenSupplied hb' hD' hm' hr' _ =>
      have e := (hg _ _ _ rfl hr).symm.trans hr'
      cases e
    | givenFallback hb' hr' hh' => exact hR _ _ _ hh hh'
  | unit hg0 hs ho =>
    cases h' with
    | unit hg' hs' ho' =>
      have hob := Gets.ob hR hg0 hg'
      exact strict_ob (Dom.append_sizes hR hob hs hs') ho ho' (fun _ => rfl)
  | sizeOf hΦ hD he hh ho =>
    cases h' with
    | sizeOf hΦ' hD' he' hh' ho' =>
      rw [hD] at hD'
      cases hD'
      rw [he] at he'
      cases he'
      exact sizeOut_ob (hR _ _ _ hh hh') ho ho'
  | prim hg0 ho =>
    cases h' with
    | prim hg' ho' => exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (fun _ => rfl)
  | range hg0 ho =>
    cases h' with
    | range hg' ho' => exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (fun _ => rfl)
  | lower hg0 ho =>
    cases h' with
    | lower hg' ho' => exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (fun _ => rfl)
  | upper hg0 ho =>
    cases h' with
    | upper hg' ho' => exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (fun _ => rfl)
  | member hg0 ho =>
    cases h' with
    | member hg' ho' => exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (fun _ => rfl)
  | and hg0 ho =>
    cases h' with
    | and hg' ho' => exact junction_ob hR hg0 hg' ho ho'
  | or hg0 ho =>
    cases h' with
    | or hg' ho' => exact junction_ob hR hg0 hg' ho ho'
  | choose hc =>
    cases h' with
    | choose hc' => exact hc.ob hR hc'
  | append hg0 ho =>
    cases h' with
    | append hg' ho' => exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (fun _ => rfl)
  | map hl hv =>
    cases h' with
    | map hl' hv' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact Ob.refl _
    | mapNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | mapNone hl hn =>
    cases h' with
    | map hl' hv' => exact Ob.triv hn ((hR _ _ _ hl hl').no_final hn)
    | mapNone hl' hn' => exact hR _ _ _ hl hl'
  | filter hl hv hg0 ho =>
    cases h' with
    | filter hl' hv' hg' ho' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (fun _ => rfl)
    | filterNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | filterNone hl hn =>
    cases h' with
    | filter hl' hv' _ _ => exact Ob.triv hn ((hR _ _ _ hl hl').no_final hn)
    | filterNone hl' hn' => exact hR _ _ _ hl hl'
  | sort hl hv hg0 ho =>
    cases h' with
    | sort hl' hv' hg' ho' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (fun _ => rfl)
    | sortNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | sortNone hl hn =>
    cases h' with
    | sort hl' hv' _ _ => exact Ob.triv hn ((hR _ _ _ hl hl').no_final hn)
    | sortNone hl' hn' => exact hR _ _ _ hl hl'
  | find hl hv hf =>
    cases h' with
    | find hl' hv' hf' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact hf.ob hR hf'
    | findNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | findNone hl hn =>
    cases h' with
    | find hl' hv' _ => exact Ob.triv hn ((hR _ _ _ hl hl').no_final hn)
    | findNone hl' hn' => exact hR _ _ _ hl hl'
  | any hl hv hg0 ho =>
    cases h' with
    | any hl' hv' hg' ho' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact junction_ob hR hg0 hg' ho ho'
    | anyNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | anyNone hl hn =>
    cases h' with
    | any hl' hv' _ _ => exact Ob.triv hn ((hR _ _ _ hl hl').no_final hn)
    | anyNone hl' hn' => exact hR _ _ _ hl hl'
  | all hl hv hg0 ho =>
    cases h' with
    | all hl' hv' hg' ho' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact junction_ob hR hg0 hg' ho ho'
    | allNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | allNone hl hn =>
    cases h' with
    | all hl' hv' _ _ => exact Ob.triv hn ((hR _ _ _ hl hl').no_final hn)
    | allNone hl' hn' => exact hR _ _ _ hl hl'
  | sum hl hv hg0 ho =>
    cases h' with
    | sum hl' hv' hg' ho' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (sumOut_withReq c r' _ _)
    | sumNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | sumNone hl hn =>
    cases h' with
    | sum hl' hv' _ _ => exact Ob.triv hn ((hR _ _ _ hl hl').no_final hn)
    | sumNone hl' hn' => exact hR _ _ _ hl hl'
  | product hl hv hg0 ho =>
    cases h' with
    | product hl' hv' hg' ho' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (productOut_withReq c r' _)
    | productNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | productNone hl hn =>
    cases h' with
    | product hl' hv' _ _ => exact Ob.triv hn ((hR _ _ _ hl hl').no_final hn)
    | productNone hl' hn' => exact hR _ _ _ hl hl'
  | top hg0 ho =>
    cases h' with
    | top hg' ho' => exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (fun _ => rfl)
  | first hl hv hf =>
    cases h' with
    | first hl' hv' hf' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact hf.ob hR hf'
    | firstEmpty hl' hv' => have e := hR.val hl hl'; cases e; rw [hv] at hv'; cases hv'
    | firstNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | firstEmpty hl hv =>
    cases h' with
    | first hl' hv' _ => have e := hR.val hl hl'; cases e; rw [hv] at hv'; cases hv'
    | firstEmpty hl' hv' => exact Ob.refl _
    | firstNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | firstNone hl hn =>
    cases h' with
    | first hl' hv' _ => exact Ob.triv hn ((hR _ _ _ hl hl').no_final hn)
    | firstEmpty hl' hv' => exact Ob.triv hn ((hR _ _ _ hl hl').no_final hn)
    | firstNone hl' hn' => exact hR _ _ _ hl hl'
  | last hl hv ht hf =>
    cases h' with
    | last hl' hv' ht' hf' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      have e2 := ht.symm.trans ht'
      cases e2
      exact hf.ob hR hf'
    | lastEmpty hl' hv' => have e := hR.val hl hl'; cases e; rw [hv] at hv'; cases hv'; simp at ht
    | lastNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | lastEmpty hl hv =>
    cases h' with
    | last hl' hv' ht' _ => have e := hR.val hl hl'; cases e; rw [hv] at hv'; cases hv'; simp at ht'
    | lastEmpty hl' hv' => exact Ob.refl _
    | lastNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | lastNone hl hn =>
    cases h' with
    | last hl' hv' _ _ => exact Ob.triv hn ((hR _ _ _ hl hl').no_final hn)
    | lastEmpty hl' hv' => exact Ob.triv hn ((hR _ _ _ hl hl').no_final hn)
    | lastNone hl' hn' => exact hR _ _ _ hl hl'
  | unique hl hv hk ho =>
    cases h' with
    | unique hl' hv' hk' ho' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact strict_ob (Keys.dom hR hk hk') ho ho' (fun _ => rfl)
    | uniqueNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | uniqueNone hl hn =>
    cases h' with
    | unique hl' hv' _ _ => exact Ob.triv hn ((hR _ _ _ hl hl').no_final hn)
    | uniqueNone hl' hn' => exact hR _ _ _ hl hl'
  | index hl hv hk ho =>
    cases h' with
    | index hl' hv' hk' ho' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact strict_ob (Keys.dom hR hk hk') ho ho' (fun _ => rfl)
    | indexNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | indexNone hl hn =>
    cases h' with
    | index hl' hv' _ _ => exact Ob.triv hn ((hR _ _ _ hl hl').no_final hn)
    | indexNone hl' hn' => exact hR _ _ _ hl hl'
  | lookup hg0 ho =>
    cases h' with
    | lookup hg' ho' => exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (fun _ => rfl)

/-! ## Two answers -/

/-- A place that both answers have keeps what it owes. -/
theorem stability_core {c : Ctx} {r' : Key → Option ReqVal} {es es' : List Entry}
    (hext : ∀ k v, c.req k = some v → r' k = some v) (hnew : NewKeysOk c r')
    (hg : ∀ e ∈ es, ∀ Φ l fb, e.place = ⟨Φ, .given l (some fb)⟩ →
      c.req (Φ.instance.path ++ [.label l]) = none → r' (Φ.instance.path ++ [.label l]) = none)
    (hA : IsAnswer c es) (hA' : IsAnswer (c.withReq r') es') :
    ∀ e ∈ es, ∀ e' ∈ es', e.place = e'.place → Ob e.outcome e'.outcome := by
  intro e he e' he' hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he'
  suffices key : ∀ n i j (e e' : Entry), i + j = n → es[i]? = some e → es'[j]? = some e' →
      e.place = e'.place → Ob e.outcome e'.outcome from key _ i j e e' rfl hi hj hp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i j e e' hn hi hj hp
    have s1 := hA.2 i e hi
    have s2 := hA'.2 j e' hj
    rw [hp] at s1
    have hR : (Memo.ofEntries (es.take i)).Rel (Memo.ofEntries (es'.take j)) := by
      intro π o o' ho ho'
      obtain ⟨k, a, hk, hka, hap, hao⟩ := Memo.ofEntries_take ho
      obtain ⟨k', a', hk', hka', hap', hao'⟩ := Memo.ofEntries_take ho'
      have := ih (k + k') (by omega) k k' a a' rfl hka hka' (hap.trans hap'.symm)
      rw [← hao, ← hao']
      exact this
    refine Step.ob hR hext hnew ?_ s1 s2
    intro Φ l fb hπ hr
    exact hg e (List.mem_of_getElem? hi) Φ l fb (hp.trans hπ) hr

/-! ## Theorem 7 -/

/-- The instance of the frame of every place of an answer is at the site of its path: if the
evidence has a site for the path, it is the definition of the instance. -/
def FramesSited (c : Ctx) (es : List Entry) : Prop :=
  ∀ e ∈ es, ∀ d, c.evidence.site e.place.frame.instance.path = some d →
    d = e.place.frame.instance.definition

theorem Ctx.eq_withReq {c c' : Ctx} (hprog : c'.prog = c.prog) (hδ : c'.δ = c.δ)
    (hev : c'.ann = c.ann) : c' = c.withReq c'.req := by
  obtain ⟨P, r, δ, ev⟩ := c
  obtain ⟨P', r', δ', ev'⟩ := c'
  simp only at hprog hδ hev
  subst hprog hδ hev
  rfl

/-- A `given` of a place of an answer is the expression of a member of the definition of its
instance (theorem 1). -/
theorem given_member {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) {e : Entry} (he : e ∈ es)
    {Φ : Frame} {l : Nat} {fb : Option Expr} (hp : e.place = ⟨Φ, .given l fb⟩) :
    ∃ (D : Definition) (m : MemberDecl), c.prog.definitions[Φ.instance.definition]? = some D ∧
      D.member l = some m ∧ m.expr = .given l fb := by
  obtain ⟨d, Γ, a, ns, hocc, hF, -⟩ := typeSoundness' hS hA hall e he
  rw [hp] at hocc hF
  obtain ⟨hΓ, hns, ha, D, m, hD, hm, hmexpr, hml⟩ :=
    infra.occGivenRoot c A L d Γ ns l fb a hS hocc
  subst hΓ hns
  cases hF with
  | mk hw hi hd hl hn hb =>
    have hnd := (hS.planned.haccepted.htyped.2.2 d D hD).1.1
    have hmem : D.member l = some m := FGiven.member_eq hnd hm hml
    have hd' : Φ.instance.definition = d := hd
    rw [hd']
    exact ⟨D, m, hD, hmem, hmexpr⟩

/-- When the instances of the frames of the places of the first answer are at their sites, a place
that both answers have keeps what it owes (`Ob`). -/
theorem stabilityOb_of_sited' (c c' : Ctx) (A : Annotations) (L : Limits) (es es' : List Entry)
    (hsited : FramesSited c es) (hS : Setup c A L) (hS' : Setup c' A L) (hLA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i)
    (hLA' : IsAnswer c' es') (hExt : Extends c c') : ∀ e ∈ es, ∀ e' ∈ es',
    e.place = e'.place → Ob e.outcome e'.outcome := by
  intro e he e' he' hp
  obtain ⟨hprog, hδ, hev, hreq, hnew⟩ := hExt
  have hc' := Ctx.eq_withReq hprog hδ hev
  have hA' : IsAnswer (c.withReq c'.req) es' := by
    rw [← hc']; exact hLA'
  have hnew' : NewKeysOk c c'.req := by
    intro k hk hk'
    obtain ⟨p, l, d, D, m, hkk, hsite, hD, hm, hexpr⟩ := hnew k hk hk'
    obtain ⟨p', l', d', D', m', hkk', hsite', hD', hm', -, -, hseal⟩ := hS'.intake.1 k hk'
    have hev' : c'.evidence = c.evidence := by
      unfold Ctx.evidence
      rw [hprog, hev]
    rw [hev'] at hseal
    obtain ⟨rfl, hl⟩ := List.append_inj' (hkk.symm.trans hkk') (by simp)
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
    subst hl
    exact ⟨p, l, d, D, m, hkk, hsite, hD, hm, hexpr, hseal⟩
  have hg : ∀ e ∈ es, ∀ Φ l fb, e.place = ⟨Φ, .given l (some fb)⟩ →
      c.req (Φ.instance.path ++ [.label l]) = none →
      c'.req (Φ.instance.path ++ [.label l]) = none := by
    intro e he Φ l fb hpl hnone
    by_contra hne
    obtain ⟨p, l', d, D2, m2, hk, hsite, hD2, hm2, hexpr⟩ := hnew _ hnone hne
    have hk' := List.append_inj' hk (by simp)
    obtain ⟨rfl, hl'⟩ := hk'
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl'
    subst hl'
    have hsd := hsited e he d (by rw [hpl]; exact hsite)
    obtain ⟨D, m, hD, hmem, hmexpr⟩ := given_member hS hLA hall he hpl
    rw [hpl] at hsd
    have hdd : d = Φ.instance.definition := hsd
    rw [← hdd] at hD
    rw [hD] at hD2
    cases hD2
    rw [hmem] at hm2
    cases hm2
    rw [hexpr] at hmexpr
    cases hmexpr
  exact stability_core hreq hnew' hg hLA hA' e he e' he' hp

/-- **Theorem 7, stability**, when the instances of the frames of the places of the first answer are
at their sites. -/
theorem stability_of_sited' (c c' : Ctx) (A : Annotations) (L : Limits) (es es' : List Entry)
    (hsited : FramesSited c es) (hS : Setup c A L) (hS' : Setup c' A L) (hLA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i)
    (hLA' : IsAnswer c' es') (hExt : Extends c c') : ∀ e ∈ es, ∀ e' ∈ es',
    e.place = e'.place →
      (∀ v, e.outcome = .val v → e'.outcome = .val v) ∧
      ((∀ s ∈ e.outcome.sources, s.IsFinal = true) →
        ∀ s ∈ e.outcome.sources, s ∈ e'.outcome.sources) := by
  intro e he e' he' hp
  have hob := stabilityOb_of_sited' c c' A L es es' hsited hS hS' hLA hall hLA' hExt e he e' he' hp
  refine ⟨hob.1, fun hA s hs => ?_⟩
  rw [hob.2 hA]
  exact hs

/-- **Theorem 7, exact stability**, when the instances of the frames of the places of the first
answer are at their sites: under an extension of the request by keys of members without a fallback,
a place that both answers have and whose first outcome is a value or a violation whose sources are
all final has the same outcome in the second answer. -/
theorem stabilityExact_of_sited' (c c' : Ctx) (A : Annotations) (L : Limits) (es es' : List Entry)
    (hsited : FramesSited c es) (hS : Setup c A L) (hS' : Setup c' A L) (hLA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i)
    (hLA' : IsAnswer c' es') (hExt : Extends c c') : ∀ e ∈ es, ∀ e' ∈ es',
    e.place = e'.place → e.outcome.AllFinal → e'.outcome = e.outcome :=
  fun e he e' he' hp =>
    (stabilityOb_of_sited' c c' A L es es' hsited hS hS' hLA hall hLA' hExt e he e' he' hp).2

theorem stability_of_sited (c c' : Ctx) (A : Annotations) (L : Limits) (es es' : List Entry)
    (hsited : FramesSited c es) : Stability c c' A L es es' :=
  fun hS hS' hL hL' hExt =>
    stability_of_sited' c c' A L es es' hsited hS hS' hL.1 hL.placedIn hL'.1 hExt

end Lemma.Ir
