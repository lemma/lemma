module
public import Specification.Ir.Theorems
public import Proofs.Paths

/-! Theorem 3, determinism (`CORE.md` 12): the rule of a place gives the same reads and the same
outcome from memos that agree on the places they have in common, so two answers agree on every place
they share. -/

@[expose] public section

namespace Lemma.Ir

/-- Two memos agree: a place that both have has the same outcome in both. -/
def Memo.Agree (M M' : Memo) : Prop := ∀ π o o', M π = some o → M' π = some o' → o = o'

theorem Memo.Agree.eq {M M' : Memo} (h : M.Agree M') {π : Place} {o o' : Outcome}
    (a : M π = some o) (b : M' π = some o') : o = o' := h π o o' a b

theorem Forces.det {M M' : Memo} (hA : M.Agree M') {t : Thunk} {r r' : List Place} {o o' : Outcome}
    (h : Forces M t r o) (h' : Forces M' t r' o') : r = r' ∧ o = o' := by
  cases h with
  | ready => cases h' with | ready => exact ⟨rfl, rfl⟩
  | pending hm => cases h' with | pending hm' => exact ⟨rfl, hA.eq hm hm'⟩

theorem GetJunction.det {M M' : Memo} (hA : M.Agree M') {b : Bool} {ps rs rs' : List Place}
    {os os' : List Outcome} (h : GetJunction M b ps rs os) (h' : GetJunction M' b ps rs' os') :
    rs = rs' ∧ os = os' := by
  induction h generalizing rs' os' with
  | nil => cases h' with | nil => exact ⟨rfl, rfl⟩
  | hit hm hd =>
    cases h' with
    | hit hm' hd' => exact ⟨rfl, by rw [hA.eq hm hm']⟩
    | next hm' hd' _ =>
      have := hA.eq hm hm'
      subst this
      simp_all
  | next hm hd _ ih =>
    cases h' with
    | hit hm' hd' =>
      have := hA.eq hm hm'
      subst this
      simp_all
    | next hm' hd' hr' =>
      have := hA.eq hm hm'
      subst this
      obtain ⟨a, b⟩ := ih hr'
      exact ⟨by rw [a], by rw [b]⟩

theorem Gets.det {M M' : Memo} (hA : M.Agree M') {ps : List Place} {os os' : List Outcome}
    (h : Gets M ps os) (h' : Gets M' ps os') : os = os' := by
  induction h generalizing os' with
  | nil => cases h' with | nil => rfl
  | cons hm _ ih =>
    cases h' with
    | cons hm' hr' => rw [hA.eq hm hm', ih hr']

theorem Keys.det {c : Ctx} {M M' : Memo} (hA : M.Agree M') {ts : List Thunk} {rs rs' : List Place}
    {os os' : List Outcome} (h : Keys c M ts rs os) (h' : Keys c M' ts rs' os') :
    rs = rs' ∧ os = os' := by
  induction h generalizing rs' os' with
  | nil => cases h' with | nil => exact ⟨rfl, rfl⟩
  | cons hf hp hk hr ih =>
    cases h' with
    | cons hf' hp' hk' hr' =>
      obtain ⟨a, b⟩ := hf.det hA hf'
      cases b
      rw [hp] at hp'
      cases hp'
      have c2 := hk.det hA hk'
      obtain ⟨d1, d2⟩ := ih hr'
      subst a c2 d1 d2
      exact ⟨rfl, rfl⟩
    | none hf' hn' hr' =>
      obtain ⟨a, b⟩ := hf.det hA hf'
      exact (hn' _ b.symm).elim
  | none hf hn hr ih =>
    cases h' with
    | cons hf' hp' hk' hr' =>
      obtain ⟨a, b⟩ := hf.det hA hf'
      exact (hn _ b).elim
    | none hf' hn' hr' =>
      obtain ⟨a, b⟩ := hf.det hA hf'
      obtain ⟨d1, d2⟩ := ih hr'
      subst a b d1 d2
      exact ⟨rfl, rfl⟩

theorem Chooses.det {M M' : Memo} (hA : M.Agree M') {Φ : Frame} {bs : List (Expr × Expr)}
    {d : Expr} {rs rs' : List Place} {o o' : Outcome} (h : Chooses M Φ bs d rs o)
    (h' : Chooses M' Φ bs d rs' o') : rs = rs' ∧ o = o' := by
  induction h generalizing rs' o' with
  | default hm => cases h' with | default hm' => exact ⟨rfl, hA.eq hm hm'⟩
  | isTrue hc hb =>
    cases h' with
    | isTrue hc' hb' => exact ⟨rfl, hA.eq hb hb'⟩
    | isFalse hc' _ => have := hA.eq hc hc'; cases this
    | other hc' hn => have := hA.eq hc hc'; exact absurd this.symm (hn _)
  | isFalse hc hr ih =>
    cases h' with
    | isTrue hc' hb' => have := hA.eq hc hc'; cases this
    | isFalse hc' hr' =>
      obtain ⟨a, b⟩ := ih hr'
      exact ⟨by rw [a], b⟩
    | other hc' hn => have := hA.eq hc hc'; exact absurd this.symm (hn _)
  | other hc hn =>
    cases h' with
    | isTrue hc' hb' => have := hA.eq hc hc'; exact absurd this (hn _)
    | isFalse hc' _ => have := hA.eq hc hc'; exact absurd this (hn _)
    | other hc' hn' => exact ⟨rfl, hA.eq hc hc'⟩

theorem Finds.det {c : Ctx} {op : Expr} {M M' : Memo} (hA : M.Agree M') {Φ : Frame} {cond : Expr} {k : Nat}
    {ts : List Thunk} {rs rs' : List Place} {o o' : Outcome} (h : Finds c M op Φ cond k ts rs o)
    (h' : Finds c M' op Φ cond k ts rs' o') : rs = rs' ∧ o = o' := by
  induction h generalizing rs' o' with
  | nil => cases h' with | nil => exact ⟨rfl, rfl⟩
  | isTrue hc hf =>
    cases h' with
    | isTrue hc' hf' =>
      obtain ⟨a, b⟩ := hf.det hA hf'
      exact ⟨by rw [a], b⟩
    | isFalse hc' _ => have := hA.eq hc hc'; cases this
    | other hc' hn => have := hA.eq hc hc'; exact absurd this.symm (hn _)
  | isFalse hc hr ih =>
    cases h' with
    | isTrue hc' hf' => have := hA.eq hc hc'; cases this
    | isFalse hc' hr' =>
      obtain ⟨a, b⟩ := ih hr'
      exact ⟨by rw [a], b⟩
    | other hc' hn => have := hA.eq hc hc'; exact absurd this.symm (hn _)
  | other hc hn =>
    cases h' with
    | isTrue hc' hf' => have := hA.eq hc hc'; exact absurd this (hn _)
    | isFalse hc' _ => have := hA.eq hc hc'; exact absurd this (hn _)
    | other hc' hn' => exact ⟨rfl, hA.eq hc hc'⟩

theorem InstanceAt.det {c : Ctx} {M M' : Memo} (hA : M.Agree M') {q : Key} {i i' : Instance}
    {rs rs' : List Place} (h : InstanceAt c M q i rs) (h' : InstanceAt c M' q i' rs') :
    i = i' ∧ rs = rs' := by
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
      rw [he] at he'
      cases he'
      have := hA.eq hm hm'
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
      rw [hD] at hD'
      cases hD'
      rw [hmm] at hmm'
      cases hmm'
      have := hA.eq hm hm'
      cases this
      rw [ht] at ht'
      cases ht'
      obtain ⟨x, y⟩ := hf.det hA hf'
      cases y
      exact ⟨rfl, by rw [x]⟩

theorem InstancesAt.det {c : Ctx} {M M' : Memo} (hA : M.Agree M') {ks : List Key}
    {js js' : List Instance} {rs rs' : List Place} (h : InstancesAt c M ks js rs)
    (h' : InstancesAt c M' ks js' rs') : js = js' ∧ rs = rs' := by
  induction h generalizing js' rs' with
  | nil => cases h' with | nil => exact ⟨rfl, rfl⟩
  | cons hi _ ih =>
    cases h' with
    | cons hi' hr' =>
      obtain ⟨a, b⟩ := hi.det hA hi'
      obtain ⟨c1, c2⟩ := ih hr'
      subst a b c1 c2
      exact ⟨rfl, rfl⟩

theorem PathRead.det {c : Ctx} {M M' : Memo} (hA : M.Agree M') {q : Key} {o o' : Outcome}
    {rs rs' : List Place} (h : PathRead c M q o rs) (h' : PathRead c M' q o' rs') :
    o = o' ∧ rs = rs' := by
  cases h with
  | inst hi hm =>
    cases h' with
    | inst hi' _ =>
      obtain ⟨a, b⟩ := hi.det hA hi'
      subst a b
      exact ⟨rfl, rfl⟩
    | missing _ _ _ _ _ _ hr hq _ =>
      obtain ⟨n, hn, -⟩ := hm _ _ _ _ hq
      rw [hr] at hn
      cases hn
  | missing hi hmp hD hmm hg hb hr hq hM =>
    cases h' with
    | inst _ hm' =>
      obtain ⟨n, hn', -⟩ := hm' _ _ _ _ hq
      rw [hr] at hn'
      cases hn'
    | missing hi' hmp' hD' hmm' hg' hb' hr' hq' hM' =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := missing_unique hmp hmp' hr hr' (hq.symm.trans hq')
      obtain ⟨a, b⟩ := hi.det hA hi'
      subst a b
      rw [hD] at hD'
      cases hD'
      rw [hmm] at hmm'
      cases hmm'
      exact ⟨rfl, rfl⟩

theorem PathsRead.det {c : Ctx} {M M' : Memo} (hA : M.Agree M') {ks : List Key}
    {os os' : List Outcome} {rs rs' : List Place} (h : PathsRead c M ks os rs)
    (h' : PathsRead c M' ks os' rs') : os = os' ∧ rs = rs' := by
  induction h generalizing os' rs' with
  | nil => cases h' with | nil => exact ⟨rfl, rfl⟩
  | cons h _ ih =>
    cases h' with
    | cons h1 hr' =>
      obtain ⟨a, b⟩ := h.det hA h1
      obtain ⟨c1, c2⟩ := ih hr'
      subst a b c1 c2
      exact ⟨rfl, rfl⟩

theorem PathsReadW.det {c : Ctx} {M M' : Memo} (hA : M.Agree M') {w : Outcome} {ks : List Key}
    {os os' : List Outcome} {rs rs' : List Place} (h : PathsReadW c M w ks os rs)
    (h' : PathsReadW c M' w ks os' rs') : os = os' ∧ rs = rs' := by
  induction h generalizing os' rs' with
  | nil => cases h' with | nil => exact ⟨rfl, rfl⟩
  | read hok h1 _ ih =>
    cases h' with
    | read _ h1' hr' =>
      obtain ⟨a, b⟩ := h1.det hA h1'
      obtain ⟨c1, c2⟩ := ih hr'
      subst a b c1 c2
      exact ⟨rfl, rfl⟩
    | wrong hw _ => exact (hw hok).elim
  | wrong hw _ ih =>
    cases h' with
    | read hok _ _ => exact (hw hok).elim
    | wrong _ hr' =>
      obtain ⟨c1, c2⟩ := ih hr'
      subst c1 c2
      exact ⟨rfl, rfl⟩

mutual

theorem ReadsSup.det {c : Ctx} {M M' : Memo} (hA : M.Agree M') {Φ : Frame} {i : Instance}
    {l : Nat} {T : Ty} {rv : ReqVal} {rs rs' : List Place} {o o' : Outcome}
    (h : ReadsSup c M Φ i l Tm T rv rs o) (h' : ReadsSup c M' Φ i l Tm T rv rs' o') :
    rs = rs' ∧ o = o' := by
  cases h with
  | wrong hn =>
    cases h' with
    | wrong _ => exact ⟨rfl, rfl⟩
    | bool => exact (hn Shape.boolean).elim
    | num hf => exact (hn (Shape.number hf)).elim
    | text hs => exact (hn hs).elim
    | amount hs => exact (hn hs).elim
    | ratio hs => exact (hn hs).elim
    | range hs => exact (hn hs).elim
    | list hs => exact (hn hs).elim
    | rowsInst hS => subst hS; exact (hn Shape.rowsInst).elim
    | rowsRow => exact (hn Shape.rowsRow).elim
  | bool =>
    cases h' with
    | wrong hn => exact (hn Shape.boolean).elim
    | bool => exact ⟨rfl, rfl⟩
  | num hf =>
    cases h' with
    | wrong hn => exact (hn (Shape.number hf)).elim
    | num _ => exact ⟨rfl, rfl⟩
  | text hs =>
    cases h' with
    | wrong hn => exact (hn hs).elim
    | text _ => exact ⟨rfl, rfl⟩
  | amount hs hj hg ho =>
    cases h' with
    | wrong hn => exact (hn hs).elim
    | amount _ hj' hg' ho' =>
      obtain ⟨a, b⟩ := hj.det hA hj'
      subst a b
      have c1 := hg.det hA hg'
      subst c1
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
  | ratio hs ho =>
    cases h' with
    | wrong hn => exact (hn hs).elim
    | ratio _ ho' =>
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
  | range hs ha hb ho =>
    cases h' with
    | wrong hn => exact (hn hs).elim
    | range _ ha' hb' ho' =>
      obtain ⟨a1, a2⟩ := ReadsSup.det hA ha ha'
      obtain ⟨b1, b2⟩ := ReadsSup.det hA hb hb'
      subst a1 a2 b1 b2
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
  | list hs hi ho =>
    cases h' with
    | wrong hn => exact (hn hs).elim
    | list _ hi' ho' =>
      obtain ⟨a, b⟩ := ReadsItems.det hA hi hi'
      subst a b
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
  | rowsInst hS =>
    cases h' with
    | wrong hn => subst hS; exact (hn Shape.rowsInst).elim
    | rowsInst hS' =>
      rw [hS] at hS'
      have := Finset.singleton_inj.mp hS'
      subst this
      exact ⟨rfl, rfl⟩
  | rowsRow =>
    cases h' with
    | wrong hn => exact (hn Shape.rowsRow).elim
    | rowsRow => exact ⟨rfl, rfl⟩

theorem ReadsItems.det {c : Ctx} {M M' : Memo} (hA : M.Agree M') {Φ : Frame} {i : Instance}
    {l : Nat} {e : Elem} {xs : List ReqVal} {rs rs' : List Place} {os os' : List Outcome}
    (h : ReadsItems c M Φ i l Tm e xs rs os) (h' : ReadsItems c M' Φ i l Tm e xs rs' os') :
    rs = rs' ∧ os = os' := by
  cases h with
  | nil => cases h' with | nil => exact ⟨rfl, rfl⟩
  | cons hx hr =>
    cases h' with
    | cons hx' hr' =>
      obtain ⟨a, b⟩ := ReadsSup.det hA hx hx'
      obtain ⟨c1, c2⟩ := ReadsItems.det hA hr hr'
      subst a b c1 c2
      exact ⟨rfl, rfl⟩

end

/-- A place with a value in one memo has no outcome without a value in an agreeing one. -/
theorem Memo.Agree.noValue {M M' : Memo} (hA : M.Agree M') {π : Place} {v : Value} {o : Outcome}
    (a : M π = some (.val v)) (b : M' π = some o) (hn : o.NoValue) : False :=
  hn v (hA.eq a b).symm

theorem Memo.Agree.noValue' {M M' : Memo} (hA : M.Agree M') {π : Place} {v : Value} {o : Outcome}
    (a : M π = some o) (b : M' π = some (.val v)) (hn : o.NoValue) : False :=
  hn v (hA.eq a b)

theorem Step.det {c : Ctx} {M M' : Memo} (hA : M.Agree M') {π : Place} {rs rs' : List Place}
    {o o' : Outcome} (h : Step c M π rs o) (h' : Step c M' π rs' o') : rs = rs' ∧ o = o' := by
  cases h with
  | boolean => cases h'; exact ⟨rfl, rfl⟩
  | number => cases h'; exact ⟨rfl, rfl⟩
  | text => cases h'; exact ⟨rfl, rfl⟩
  | self => cases h'; exact ⟨rfl, rfl⟩
  | apply => cases h'; exact ⟨rfl, rfl⟩
  | list => cases h'; exact ⟨rfl, rfl⟩
  | givenPresent hb hr =>
    cases h' with
    | givenBound hb' _ => rw [hb] at hb'; cases hb'
    | givenSupplied hb' hD' hm' hr' _ => rw [hr] at hr'; cases hr'
    | givenPresent _ _ => exact ⟨rfl, rfl⟩
  | violate hg ho =>
    cases h' with
    | violate hg' ho' =>
      have a := hg.det hA hg'
      subst a
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
  | name hD hm hh =>
    cases h' with
    | name hD' hm' hh' =>
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      exact ⟨rfl, hA.eq hh hh'⟩
  | binder ht hf =>
    cases h' with
    | binder ht' hf' =>
      rw [ht] at ht'
      cases ht'
      exact hf.det hA hf'
  | project he hD hm hh =>
    cases h' with
    | project he' hD' hm' hh' =>
      have e := hA.eq he he'
      cases e
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      exact ⟨rfl, hA.eq hh hh'⟩
    | projectNone he' hn => exact (hA.noValue he he' hn).elim
  | projectNone he hn =>
    cases h' with
    | project he' _ _ _ => exact (hA.noValue' he he' hn).elim
    | projectNone he' hn' => exact ⟨rfl, hA.eq he he'⟩
  | givenBound hb hf =>
    cases h' with
    | givenBound hb' hf' =>
      rw [hb] at hb'
      cases hb'
      exact hf.det hA hf'
    | givenSupplied hb' _ _ _ _ => rw [hb] at hb'; cases hb'
    | givenFallback hb' _ _ => rw [hb] at hb'; cases hb'
    | givenPresent hb' _ => rw [hb] at hb'; cases hb'
  | givenSupplied hb hD hm hr hs =>
    cases h' with
    | givenBound hb' _ => rw [hb] at hb'; cases hb'
    | givenSupplied hb' hD' hm' hr' hs' =>
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      rw [hr] at hr'
      cases hr'
      exact ReadsSup.det hA hs hs'
    | givenFallback hb' hr' _ => rw [hr] at hr'; cases hr'
    | givenPresent hb' hr' => rw [hr] at hr'; cases hr'
  | givenFallback hb hr hh =>
    cases h' with
    | givenBound hb' _ => rw [hb] at hb'; cases hb'
    | givenSupplied hb' hD' hm' hr' _ => rw [hr] at hr'; cases hr'
    | givenFallback hb' hr' hh' => exact ⟨rfl, hA.eq hh hh'⟩
  | unit hg hs ho =>
    cases h' with
    | unit hg' hs' ho' =>
      have a := hg.det hA hg'
      subst a
      have c1 := hs.det hA hs'
      subst c1
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
  | sizeOf hΦ hD he hh ho =>
    cases h' with
    | sizeOf hΦ' hD' he' hh' ho' =>
      rw [hD] at hD'
      cases hD'
      rw [he] at he'
      cases he'
      have e := hA.eq hh hh'
      subst e
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
  | prim hg ho =>
    cases h' with
    | prim hg' ho' =>
      have a := hg.det hA hg'
      subst a
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
  | range hg ho =>
    cases h' with
    | range hg' ho' =>
      have a := hg.det hA hg'
      subst a
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
  | lower hg ho =>
    cases h' with
    | lower hg' ho' =>
      have a := hg.det hA hg'
      subst a
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
  | upper hg ho =>
    cases h' with
    | upper hg' ho' =>
      have a := hg.det hA hg'
      subst a
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
  | member hg ho =>
    cases h' with
    | member hg' ho' =>
      have a := hg.det hA hg'
      subst a
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
  | and hg ho =>
    cases h' with
    | and hg' ho' =>
      obtain ⟨a, b⟩ := hg.det hA hg'
      subst a b
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
  | or hg ho =>
    cases h' with
    | or hg' ho' =>
      obtain ⟨a, b⟩ := hg.det hA hg'
      subst a b
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
  | choose hc =>
    cases h' with
    | choose hc' => exact hc.det hA hc'
  | append hg ho =>
    cases h' with
    | append hg' ho' =>
      have a := hg.det hA hg'
      subst a
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
  | map hl hv =>
    cases h' with
    | map hl' hv' =>
      have e := hA.eq hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact ⟨rfl, rfl⟩
    | mapNone hl' hn => exact (hA.noValue hl hl' hn).elim
  | mapNone hl hn =>
    cases h' with
    | map hl' hv' => exact (hA.noValue' hl hl' hn).elim
    | mapNone hl' hn' => exact ⟨rfl, hA.eq hl hl'⟩
  | filter hl hv hg ho =>
    cases h' with
    | filter hl' hv' hg' ho' =>
      have e := hA.eq hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      have a := hg.det hA hg'
      subst a
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
    | filterNone hl' hn => exact (hA.noValue hl hl' hn).elim
  | filterNone hl hn =>
    cases h' with
    | filter hl' hv' _ _ => exact (hA.noValue' hl hl' hn).elim
    | filterNone hl' hn' => exact ⟨rfl, hA.eq hl hl'⟩
  | sort hl hv hg ho =>
    cases h' with
    | sort hl' hv' hg' ho' =>
      have e := hA.eq hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      have a := hg.det hA hg'
      subst a
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
    | sortNone hl' hn => exact (hA.noValue hl hl' hn).elim
  | sortNone hl hn =>
    cases h' with
    | sort hl' hv' _ _ => exact (hA.noValue' hl hl' hn).elim
    | sortNone hl' hn' => exact ⟨rfl, hA.eq hl hl'⟩
  | find hl hv hf =>
    cases h' with
    | find hl' hv' hf' =>
      have e := hA.eq hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      obtain ⟨a, b⟩ := hf.det hA hf'
      subst a b
      exact ⟨rfl, rfl⟩
    | findNone hl' hn => exact (hA.noValue hl hl' hn).elim
  | findNone hl hn =>
    cases h' with
    | find hl' hv' _ => exact (hA.noValue' hl hl' hn).elim
    | findNone hl' hn' => exact ⟨rfl, hA.eq hl hl'⟩
  | any hl hv hg ho =>
    cases h' with
    | any hl' hv' hg' ho' =>
      have e := hA.eq hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      obtain ⟨a, b⟩ := hg.det hA hg'
      subst a b
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
    | anyNone hl' hn => exact (hA.noValue hl hl' hn).elim
  | anyNone hl hn =>
    cases h' with
    | any hl' hv' _ => exact (hA.noValue' hl hl' hn).elim
    | anyNone hl' hn' => exact ⟨rfl, hA.eq hl hl'⟩
  | all hl hv hg ho =>
    cases h' with
    | all hl' hv' hg' ho' =>
      have e := hA.eq hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      obtain ⟨a, b⟩ := hg.det hA hg'
      subst a b
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
    | allNone hl' hn => exact (hA.noValue hl hl' hn).elim
  | allNone hl hn =>
    cases h' with
    | all hl' hv' _ => exact (hA.noValue' hl hl' hn).elim
    | allNone hl' hn' => exact ⟨rfl, hA.eq hl hl'⟩
  | sum hl hv hg ho =>
    cases h' with
    | sum hl' hv' hg' ho' =>
      have e := hA.eq hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      have a := hg.det hA hg'
      subst a
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
    | sumNone hl' hn => exact (hA.noValue hl hl' hn).elim
  | sumNone hl hn =>
    cases h' with
    | sum hl' hv' _ _ => exact (hA.noValue' hl hl' hn).elim
    | sumNone hl' hn' => exact ⟨rfl, hA.eq hl hl'⟩
  | product hl hv hg ho =>
    cases h' with
    | product hl' hv' hg' ho' =>
      have e := hA.eq hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      have a := hg.det hA hg'
      subst a
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
    | productNone hl' hn => exact (hA.noValue hl hl' hn).elim
  | productNone hl hn =>
    cases h' with
    | product hl' hv' _ _ => exact (hA.noValue' hl hl' hn).elim
    | productNone hl' hn' => exact ⟨rfl, hA.eq hl hl'⟩
  | top hg ho =>
    cases h' with
    | top hg' ho' =>
      have a := hg.det hA hg'
      subst a
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
  | first hl hv hf =>
    cases h' with
    | first hl' hv' hf' =>
      have e := hA.eq hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      obtain ⟨a, b⟩ := hf.det hA hf'
      subst a b
      exact ⟨rfl, rfl⟩
    | firstEmpty hl' hv' => have e := hA.eq hl hl'; cases e; rw [hv] at hv'; cases hv'
    | firstNone hl' hn => exact (hA.noValue hl hl' hn).elim
  | firstEmpty hl hv =>
    cases h' with
    | first hl' hv' _ => have e := hA.eq hl hl'; cases e; rw [hv] at hv'; cases hv'
    | firstEmpty hl' hv' => exact ⟨rfl, rfl⟩
    | firstNone hl' hn => exact (hA.noValue hl hl' hn).elim
  | firstNone hl hn =>
    cases h' with
    | first hl' hv' _ => exact (hA.noValue' hl hl' hn).elim
    | firstEmpty hl' hv' => exact (hA.noValue' hl hl' hn).elim
    | firstNone hl' hn' => exact ⟨rfl, hA.eq hl hl'⟩
  | last hl hv ht hf =>
    cases h' with
    | last hl' hv' ht' hf' =>
      have e := hA.eq hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      rw [ht] at ht'
      cases ht'
      obtain ⟨a, b⟩ := hf.det hA hf'
      subst a b
      exact ⟨rfl, rfl⟩
    | lastEmpty hl' hv' => have e := hA.eq hl hl'; cases e; rw [hv] at hv'; cases hv'; simp at ht
    | lastNone hl' hn => exact (hA.noValue hl hl' hn).elim
  | lastEmpty hl hv =>
    cases h' with
    | last hl' hv' ht' _ => have e := hA.eq hl hl'; cases e; rw [hv] at hv'; cases hv'; simp at ht'
    | lastEmpty hl' hv' => exact ⟨rfl, rfl⟩
    | lastNone hl' hn => exact (hA.noValue hl hl' hn).elim
  | lastNone hl hn =>
    cases h' with
    | last hl' hv' _ _ => exact (hA.noValue' hl hl' hn).elim
    | lastEmpty hl' hv' => exact (hA.noValue' hl hl' hn).elim
    | lastNone hl' hn' => exact ⟨rfl, hA.eq hl hl'⟩
  | unique hl hv hk ho =>
    cases h' with
    | unique hl' hv' hk' ho' =>
      have e := hA.eq hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      obtain ⟨a, b⟩ := hk.det hA hk'
      subst a b
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
    | uniqueNone hl' hn => exact (hA.noValue hl hl' hn).elim
  | uniqueNone hl hn =>
    cases h' with
    | unique hl' hv' _ _ => exact (hA.noValue' hl hl' hn).elim
    | uniqueNone hl' hn' => exact ⟨rfl, hA.eq hl hl'⟩
  | index hl hv hk ho =>
    cases h' with
    | index hl' hv' hk' ho' =>
      have e := hA.eq hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      obtain ⟨a, b⟩ := hk.det hA hk'
      subst a b
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩
    | indexNone hl' hn => exact (hA.noValue hl hl' hn).elim
  | indexNone hl hn =>
    cases h' with
    | index hl' hv' _ _ => exact (hA.noValue' hl hl' hn).elim
    | indexNone hl' hn' => exact ⟨rfl, hA.eq hl hl'⟩
  | lookup hg ho =>
    cases h' with
    | lookup hg' ho' =>
      have a := hg.det hA hg'
      subst a
      rw [ho] at ho'
      cases ho'
      exact ⟨rfl, rfl⟩

/-- A place that a memo of the first entries has an outcome for has an entry among them, earlier. -/
theorem Memo.ofEntries_take {es : List Entry} {i : Nat} {π : Place} {o : Outcome}
    (h : Memo.ofEntries (es.take i) π = some o) :
    ∃ k a, k < i ∧ es[k]? = some a ∧ a.place = π ∧ a.outcome = o := by
  unfold Memo.ofEntries at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨a, ha, rfl⟩ := h
  rw [List.find?_eq_some_iff_getElem] at ha
  obtain ⟨hp, k, hk, rfl, _⟩ := ha
  simp only [decide_eq_true_eq] at hp
  refine ⟨k, es.take i |>.get ⟨k, hk⟩, ?_, ?_, hp, rfl⟩
  · have := List.length_take_le i es
    omega
  · simp [List.length_take] at hk ⊢

/-- Theorem 3: two answers agree on every place they share. -/
theorem determinism (c : Ctx) : Determinism c := by
  intro es es' hes hes' e he e' he' hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he'
  suffices key : ∀ n i j (e e' : Entry), i + j = n → es[i]? = some e → es'[j]? = some e' →
      e.place = e'.place → e.outcome = e'.outcome ∧ e.reads = e'.reads from key _ i j e e' rfl hi hj hp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i j e e' hn hi hj hp
    have s1 := hes.2 i e hi
    have s2 := hes'.2 j e' hj
    rw [hp] at s1
    have hA : (Memo.ofEntries (es.take i)).Agree (Memo.ofEntries (es'.take j)) := by
      intro π o o' ho ho'
      obtain ⟨k, a, hk, hka, hap, hao⟩ := Memo.ofEntries_take ho
      obtain ⟨k', a', hk', hka', hap', hao'⟩ := Memo.ofEntries_take ho'
      have := (ih (k + k') (by omega) k k' a a' rfl hka hka' (hap.trans hap'.symm)).1
      rw [← hao, ← hao', this]
    obtain ⟨r, o⟩ := Step.det hA s1 s2
    exact ⟨o, r⟩

/-- Two answers of one context give every place they share the same outcome (the outcome clause of
theorem 0 for `explain`, 7.1). -/
theorem explainAgrees (c : Ctx) {es es' : List Entry} (h : IsAnswer c es) (h' : IsAnswer c es') :
    Entries.Agree es es' :=
  fun e he e' he' hp => (determinism c es es' h h' e he e' he' hp).1

/-- Whatever implementation meets the laws of `eval`, `sweep` and `explain` gives the explanation of a
swept place the outcomes of `eval` and `sweep`. -/
theorem explainOutcomes (F : Functions) (c : Ctx) (A : Annotations) (L : Limits) (π : Place)
    (hex : ExplainLaw c π (F.explain c A L π)) (hsw : SweepLaw c (c.prog.bound A L.rows) (F.sweep c A L))
    (hev : EvalLaw c (c.prog.bound A L.rows) (F.eval c A L)) :
    Entries.Agree (F.explain c A L π) (F.sweep c A L) ∧
      Entries.Agree (F.explain c A L π) (F.eval c A L) :=
  ⟨explainAgrees c hex.1 hsw.1, explainAgrees c hex.1 hev.1⟩

end Lemma.Ir
