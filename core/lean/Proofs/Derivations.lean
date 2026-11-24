import Specification.Analysis

/-! The analyses of `Specification/Analysis.lean` (`CORE.md` 10). -/

namespace Lemma.Meaning

variable {P : Program} {σ : Request}

/-! ## A site has at most one analysis -/

/-- Reads of one site have one analysis. -/
def Agree (rs rs' : List Read) : Prop :=
  ∀ r ∈ rs, ∀ r' ∈ rs', r.site = r'.site → r.analysis = r'.analysis

theorem Agree.head {s : Site} {a a' : Analysis} {w w' : Prop} {rs rs' : List Read}
    (h : Agree (⟨s, a, w⟩ :: rs) (⟨s, a', w'⟩ :: rs')) : a = a' :=
  h _ List.mem_cons_self _ List.mem_cons_self rfl

theorem Agree.tail {r r' : Read} {rs rs' : List Read} (h : Agree (r :: rs) (r' :: rs')) :
    Agree rs rs' :=
  fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)

theorem Agree.parts {l₁ l₂ l₁' l₂' : List Read} (h : Agree (l₁ ++ l₂) (l₁' ++ l₂')) :
    Agree l₁ l₁' ∧ Agree l₂ l₂' :=
  ⟨fun x hx y hy => h x (List.mem_append_left _ hx) y (List.mem_append_left _ hy),
    fun x hx y hy => h x (List.mem_append_right _ hx) y (List.mem_append_right _ hy)⟩

/-- Of reads that agree there is one, with one analysis. -/
def Determined (R : Analysis → List Read → Prop) : Prop :=
  ∀ {a a' : Analysis} {rs rs' : List Read}, R a rs → R a' rs' → Agree rs rs' → a = a' ∧ rs = rs'

theorem Walk.site {stops ends : Analysis → Prop} {w : Prop} {ss : List Site} {rs : List Read}
    (h : Walk stops ends w ss rs) : ∀ (n : Nat) (r : Read), rs[n]? = some r → ss[n]? = some r.site := by
  induction h with
  | done => intro n r h; simp at h
  | stop =>
    intro n r h
    cases n with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h ⊢; rw [← h]
    | succ n => simp at h
  | go _ _ ih =>
    intro n r h
    cases n with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h ⊢; rw [← h]
    | succ n => simp only [List.getElem?_cons_succ] at h ⊢; exact ih n r h

theorem Walk.unique {stops ends : Analysis → Prop} {w : Prop} {ss : List Site} {rs : List Read}
    (h : Walk stops ends w ss rs) : ∀ {rs' : List Read}, Walk stops ends w ss rs' →
      (∀ (n : Nat) (r r' : Read), rs[n]? = some r → rs'[n]? = some r' → r.analysis = r'.analysis) →
      rs = rs' := by
  induction h with
  | done => intro rs' h' _; cases h'; rfl
  | stop hs =>
    intro rs' h' same
    cases h' with
    | stop _ => cases same 0 _ _ rfl rfl; rfl
    | go hs' _ => cases same 0 _ _ rfl rfl; exact absurd hs hs'
  | go hs _ ih =>
    intro rs' h' same
    cases h' with
    | stop hs' => cases same 0 _ _ rfl rfl; exact absurd hs' hs
    | go _ hw =>
      cases same 0 _ _ rfl rfl
      rw [ih hw fun n r r' hr hr' => same (n + 1) r r' (by simpa using hr) (by simpa using hr')]

theorem Walk.agree {stops ends : Analysis → Prop} {w : Prop} {ss : List Site} {rs rs' : List Read}
    (h : Walk stops ends w ss rs) (h' : Walk stops ends w ss rs') (ag : Agree rs rs') : rs = rs' := by
  refine h.unique h' fun n r r' hr hr' => ?_
  have e := (h.site n r hr).symm.trans (h'.site n r' hr')
  exact ag r (List.mem_of_getElem? hr) r' (List.mem_of_getElem? hr') (Option.some.inj e)

/-- The first that has a property is at one place. -/
theorem first_unique {α : Type*} {p : α → Prop} {a a' : α} {after after' : List α} (ha : p a) (ha' : p a') :
    ∀ {before before' : List α}, (∀ b ∈ before, ¬ p b) → (∀ b ∈ before', ¬ p b) →
      before ++ a :: after = before' ++ a' :: after' → a = a'
  | [], [], _, _, e => (List.cons.inj e).1
  | [], b :: _, _, h', e => by
    have e := (List.cons.inj e).1
    exact absurd (e ▸ ha) (h' b List.mem_cons_self)
  | b :: _, [], h, _, e => by
    have e := (List.cons.inj e).1
    exact absurd (e ▸ ha') (h b List.mem_cons_self)
  | _ :: _, _ :: _, h, h', e =>
    first_unique ha ha' (fun b hb => h b (List.mem_cons_of_mem _ hb))
      (fun b hb => h' b (List.mem_cons_of_mem _ hb)) (List.cons.inj e).2

theorem values {l : List Analysis} {vs : List Value} (h : l.map (·.outcome) = vs.map .value) :
    ∀ a ∈ l, a.IsValue := by
  intro a ha
  have : a.outcome ∈ vs.map Outcome.value := h ▸ List.mem_map_of_mem ha
  obtain ⟨v, _, e⟩ := List.mem_map.mp this
  exact ⟨v, e.symm⟩

theorem values_inj {vs vs' : List Value} (h : vs.map Outcome.value = vs'.map .value) : vs = vs' :=
  List.map_injective_iff.mpr (fun _ _ e => by cases e; rfl) h

theorem Analysis.IsValue.soft {a : Analysis} (h : a.IsValue) : ¬ a.Hard := by
  rintro ⟨r, hr, _⟩
  obtain ⟨v, hv⟩ := h
  rw [hv] at hr
  cases hr

theorem StrictOut.unique {f : List Value → Option Outcome} {l : List Analysis} {o o' : Outcome}
    (h : StrictOut f l o) (h' : StrictOut f l o') : o = o' := by
  generalize hl : l = l' at h'
  cases h with
  | @stop before a after r hb ha hr =>
    cases h' with
    | stop hb' ha' hr' =>
      have e := first_unique (p := Analysis.Hard) ⟨_, ha, hr⟩ ⟨_, ha', hr'⟩ hb hb' hl
      rw [← ha, ← ha', e]
    | missing hs _ => exact absurd ⟨_, ha, hr⟩ (hs a (hl ▸ by simp))
    | value hv _ => exact absurd ⟨_, ha, hr⟩ (values hv a (hl ▸ by simp)).soft
  | missing hs hn =>
    cases h' with
    | stop hb' ha' hr' => exact absurd ⟨_, ha', hr'⟩ (hs _ (by rw [hl]; simp))
    | missing _ _ => rw [hl]
    | value hv _ =>
      obtain ⟨a, ha, hn⟩ := hn
      exact absurd (values hv a (hl ▸ ha)) hn
  | value hv hf =>
    cases h' with
    | stop hb' ha' hr' => exact absurd ⟨_, ha', hr'⟩ (values hv _ (by rw [hl]; simp)).soft
    | missing _ hn =>
      obtain ⟨a, ha, hn⟩ := hn
      exact absurd (values hv a (hl ▸ ha)) hn
    | value hv' hf' =>
      have e := values_inj (hv.symm.trans ((congrArg _ hl).trans hv'))
      rw [e] at hf
      exact Option.some.inj (hf.symm.trans hf')

theorem JunctionOut.unique {β : Bool} {l : List Analysis} {o o' : Outcome}
    (h : JunctionOut β l o) (h' : JunctionOut β l o') : o = o' := by
  have opposite : ∀ {a : Analysis}, a.Absorbs β → a.outcome = .value (.boolean !β) → False := by
    intro a h h'
    rw [h] at h'
    cases β <;> cases h'
  generalize hl : l = l' at h'
  cases h with
  | absorbed _ ha =>
    cases h' with
    | absorbed _ _ => rfl
    | veto hn _ _ => exact absurd ha (hn _ (hl ▸ by simp)).2
    | all hs => exact (opposite ha (hs _ (hl ▸ by simp))).elim
  | veto hn hb ha =>
    cases h' with
    | absorbed _ ha' => exact absurd ha' (hn _ (hl ▸ by simp)).2
    | veto hn' hb' ha' =>
      have e := first_unique (p := fun a => ¬ a.IsValue)
        (by rintro ⟨v, hv⟩; rw [ha] at hv; cases hv) (by rintro ⟨v, hv⟩; rw [ha'] at hv; cases hv)
        (fun b h => not_not_intro (hb b h)) (fun b h => not_not_intro (hb' b h)) hl
      rw [← ha, ← ha', e]
    | all hs =>
      have := hs _ (hl ▸ List.mem_append_right _ List.mem_cons_self)
      rw [ha] at this
      cases this
  | all hs =>
    cases h' with
    | absorbed _ ha' => exact (opposite ha' (hs _ (hl ▸ by simp))).elim
    | veto _ _ ha' =>
      have := hs _ (hl.symm ▸ List.mem_append_right _ List.mem_cons_self)
      rw [ha'] at this
      cases this
    | all _ => rfl

theorem Strictly.determined {ss : List Site} {f : List Value → Option Outcome} :
    Determined (Strictly ss f) := by
  intro a a' rs rs' h h' ag
  cases h with
  | mk hw ho =>
    cases h' with
    | mk hw' ho' =>
      cases hw.agree hw' ag
      rw [ho.unique ho']
      exact ⟨rfl, rfl⟩

theorem Joined.determined {β : Bool} {ss : List Site} : Determined (Joined β ss) := by
  intro a a' rs rs' h h' ag
  cases h with
  | mk hw ho =>
    cases h' with
    | mk hw' ho' =>
      cases hw.agree hw' ag
      rw [ho.unique ho']
      exact ⟨rfl, rfl⟩

theorem Headed.determined {s : Site} {rest : Value → Analysis → List Read → Prop}
    (hd : ∀ v, Determined (rest v)) : Determined (Headed s rest) := by
  intro a a' rs rs' h h' ag
  cases h with
  | value hv hr =>
    cases h' with
    | value hv' hr' =>
      cases ag.head
      cases hv.symm.trans hv'
      obtain ⟨rfl, rfl⟩ := hd _ hr hr' ag.tail
      exact ⟨rfl, rfl⟩
    | veto hv' => cases ag.head; cases hv.symm.trans hv'
  | veto hv =>
    cases h' with
    | value hv' _ => cases ag.head; cases hv.symm.trans hv'
    | veto _ => cases ag.head; exact ⟨rfl, rfl⟩

theorem Chosen.determined {last : Prop → Analysis → List Read → Prop}
    (hd : ∀ w, Determined (last w)) {w : Prop} {cs : List (Site × Site)} :
    Determined (Chosen last w cs) := by
  intro a a' rs rs' h
  induction h generalizing a' rs' with
  | last hl => intro h' ag; cases h' with | last hl' => exact hd _ hl hl' ag
  | yes hs hv =>
    intro h' ag
    cases h' with
    | yes _ _ => cases ag.head; cases ag.tail.head; exact ⟨rfl, rfl⟩
    | no _ hv' _ => cases ag.head; cases hv.symm.trans hv'
    | fixed _ hv' => cases ag.head; cases hv.symm.trans hv'
    | unsettled hs' => cases ag.head; exact absurd hs hs'
  | no hs hv _ ih =>
    intro h' ag
    cases h' with
    | yes _ hv' => cases ag.head; cases hv.symm.trans hv'
    | no _ _ hr =>
      cases ag.head
      obtain ⟨rfl, rfl⟩ := ih hr ag.tail
      exact ⟨rfl, rfl⟩
    | fixed _ hv' => cases ag.head; cases hv.symm.trans hv'
    | unsettled hs' => cases ag.head; exact absurd hs hs'
  | fixed hs hv =>
    intro h' ag
    cases h' with
    | yes _ hv' => cases ag.head; cases hv.symm.trans hv'
    | no _ hv' _ => cases ag.head; cases hv.symm.trans hv'
    | fixed _ hv' => cases ag.head; cases hv.symm.trans hv'; exact ⟨rfl, rfl⟩
    | unsettled hs' => cases ag.head; exact absurd hs hs'
  | unsettled hs _ _ ih =>
    intro h' ag
    cases h' with
    | yes hs' _ => cases ag.head; exact absurd hs' hs
    | no hs' _ _ => cases ag.head; exact absurd hs' hs
    | fixed hs' _ => cases ag.head; exact absurd hs' hs
    | unsettled _ _ hr =>
      cases ag.head
      cases ag.tail.head
      obtain ⟨rfl, rfl⟩ := ih hr ag.tail.tail
      exact ⟨rfl, rfl⟩

theorem Follows.determined {s : Site} (w : Prop) : Determined (Follows s w) := by
  intro a a' rs rs' h h' ag
  cases h
  cases h'
  cases ag.head
  exact ⟨rfl, rfl⟩

theorem Forced.determined {ℓ : Thunk} : Determined (Forced ℓ) := by
  intro a a' rs rs' h h' ag
  cases h with
  | ready => cases h'; exact ⟨rfl, rfl⟩
  | term => cases h'; cases ag.head; exact ⟨rfl, rfl⟩

theorem Owned.determined {Φ : Frame} {ω : Option Term}
    {rest : Option Instance → Analysis → List Read → Prop} (hd : ∀ w, Determined (rest w)) :
    Determined (Owned Φ ω rest) := by
  intro a a' rs rs' h h' ag
  cases h with
  | nobody hω hr =>
    cases h' with
    | nobody _ hr' => exact hd _ hr hr' ag
    | somebody hω' _ => cases hω.symm.trans hω'
  | somebody hω hr =>
    cases h' with
    | nobody hω' _ => cases hω.symm.trans hω'
    | somebody hω' hr' =>
      cases hω.symm.trans hω'
      refine Headed.determined (fun v => ?_) hr hr' ag
      rintro a a' rs rs' ⟨w, rfl, h⟩ ⟨w', hw, h'⟩ ag
      cases hw
      exact hd _ h h' ag

theorem Sized.determined {F : Nat} {us : List Nat} {f : (Nat → ℚ) → Option Outcome}
    (w : Option Instance) : Determined (Sized P F us f w) := by
  intro a a' rs rs' h h' ag
  cases h with
  | literals hf => cases h' with | literals hf' => cases hf.symm.trans hf'; exact ⟨rfl, rfl⟩
  | scales hs => cases h' with | scales hs' => exact Strictly.determined hs hs' ag

theorem Gives'.determined {i : Instance} {x : Nat} {p : Parameter} {f f' : Nat → Reason}
    {a a' : Analysis} {rs rs' : List Read} (h : Gives' σ i x p f a rs) (h' : Gives' σ i x p f' a' rs')
    (ag : Agree rs rs') : f = f' ∧ a = a' ∧ rs = rs' := by
  cases h with
  | argument ha =>
    cases h' with
    | argument ha' => cases ha.symm.trans ha'; cases ag.head; exact ⟨rfl, rfl, rfl⟩
    | request ha' => cases ha.symm.trans ha'
    | default ha' => cases ha.symm.trans ha'
    | nothing ha' => cases ha.symm.trans ha'
  | request ha hg =>
    cases h' with
    | argument ha' => cases ha.symm.trans ha'
    | request _ _ => cases ag.head; exact ⟨rfl, rfl, rfl⟩
    | default _ hg' => cases hg.symm.trans hg'
    | nothing _ hg' => cases hg.symm.trans hg'
  | default ha hg hd =>
    cases h' with
    | argument ha' => cases ha.symm.trans ha'
    | request _ hg' => cases hg.symm.trans hg'
    | default _ _ hd' => cases hd.symm.trans hd'; cases ag.head; exact ⟨rfl, rfl, rfl⟩
    | nothing _ _ hd' => cases hd.symm.trans hd'
  | nothing ha hg hd =>
    cases h' with
    | argument ha' => cases ha.symm.trans ha'
    | request _ hg' => cases hg.symm.trans hg'
    | default _ _ hd' => cases hd.symm.trans hd'
    | nothing _ _ _ => cases ag.head; exact ⟨rfl, rfl, rfl⟩

theorem Provides.determined {i : Instance} {p : Parameter} : Determined (Provides P σ i p) := by
  intro a a' rs rs' h h' ag
  cases h with
  | plain hg hm _ ho =>
    cases h' with
    | plain hg' _ _ ho' =>
      cases hg.symm.trans hg'
      cases ho.symm.trans ho'
      exact ⟨rfl, rfl⟩
    | measures _ hm' => cases hm.symm.trans hm'
    | rows hg' => cases hg.symm.trans hg'; cases ho
    | noElements hg' => cases hg.symm.trans hg'
    | nothing hg' => cases hg.symm.trans hg'
  | measures hg hm hn hr =>
    cases h' with
    | plain _ hm' => cases hm.symm.trans hm'
    | measures hg' hm' _ hr' =>
      cases hg.symm.trans hg'
      cases hm.symm.trans hm'
      exact Owned.determined (fun w => by exact Sized.determined w) hr hr' ag
    | rows _ _ hm' => cases hm.symm.trans hm'
    | noElements hg' => cases hg.symm.trans hg'
    | nothing hg' => cases hg.symm.trans hg'
  | rows hg hd hm =>
    cases h' with
    | plain hg' _ _ ho' => cases hg.symm.trans hg'; cases ho'
    | measures _ hm' => cases hm.symm.trans hm'
    | rows hg' hd' _ => cases hg.symm.trans hg'; cases hd.symm.trans hd'; exact ⟨rfl, rfl⟩
    | noElements hg' => cases hg.symm.trans hg'
    | nothing hg' => cases hg.symm.trans hg'
  | noElements hg hl =>
    cases h' with
    | plain hg' => cases hg.symm.trans hg'
    | measures hg' => cases hg.symm.trans hg'
    | rows hg' => cases hg.symm.trans hg'
    | noElements _ _ => exact ⟨rfl, rfl⟩
    | nothing _ hl' => cases hl.symm.trans hl'
  | nothing hg hl =>
    cases h' with
    | plain hg' => cases hg.symm.trans hg'
    | measures hg' => cases hg.symm.trans hg'
    | rows hg' => cases hg.symm.trans hg'
    | noElements _ hl' => cases hl.symm.trans hl'
    | nothing _ _ => exact ⟨rfl, rfl⟩

/-- The reads of predicates and their checks, at one position. -/
theorem refined_at {i : Instance} {refusal : Nat → Reason} {cs : List Predicate} {v : Value}
    {rs checks : List Read} (hl : checks.length = rs.length)
    (hc : ∀ (n : Nat) (c : Predicate) (r k : Read), cs[n]? = some c → rs[n]? = some r →
      checks[n]? = some k → k.site = r.site ∧ k.demanded = r.demanded ∧
      k.analysis = checked (refusal c.message) r.analysis)
    (hw : Walk Analysis.Definitive Analysis.Hard True
      (cs.map fun c => .term (.mk i [.ready v]) c.condition) checks)
    (n : Nat) (k : Read) (hk : checks[n]? = some k) :
    ∃ c r, cs[n]? = some c ∧ rs[n]? = some r ∧ k.site = .term (.mk i [.ready v]) c.condition ∧
      r = ⟨k.site, r.analysis, k.demanded⟩ ∧ k.analysis = checked (refusal c.message) r.analysis := by
  have hs := hw.site n k hk
  rw [List.getElem?_map, Option.map_eq_some_iff] at hs
  obtain ⟨c, hn, hs⟩ := hs
  have hlt : n < rs.length := by
    rw [← hl]
    exact (List.getElem?_eq_some_iff.mp hk).1
  have hr := List.getElem?_eq_getElem hlt
  obtain ⟨e₁, e₂, e₃⟩ := hc n c _ k hn hr hk
  exact ⟨c, rs[n], hn, hr, hs.symm, by rw [e₁, e₂], e₃⟩

theorem Refined.determined {i : Instance} {refusal : Nat → Reason} {cs : List Predicate} {v : Value} :
    Determined (Refined i refusal cs v) := by
  intro a a' rs rs' h h' ag
  cases h with
  | mk h =>
    cases h' with
    | mk h' =>
      obtain ⟨ks, hl, hc, hs⟩ := h
      obtain ⟨ks', hl', hc', hs'⟩ := h'
      cases hs with
      | mk hw ho =>
        cases hs' with
        | mk hw' ho' =>
          have e : ks = ks' := by
            refine hw.unique hw' fun n k k' hk hk' => ?_
            obtain ⟨c, r, hn, hr, es, er, e⟩ := refined_at hl hc hw n k hk
            obtain ⟨c', r', hn', hr', es', er', e'⟩ := refined_at hl' hc' hw' n k' hk'
            cases hn.symm.trans hn'
            have : r.analysis = r'.analysis :=
              ag r (List.mem_of_getElem? hr) r' (List.mem_of_getElem? hr') (by
                rw [er, er']
                exact es.trans es'.symm)
            rw [e, e', this]
          subst e
          refine ⟨by rw [ho.unique ho'], ?_⟩
          refine List.ext_getElem? fun n => ?_
          cases hk : ks[n]? with
          | none =>
            have hn : ks.length ≤ n := List.getElem?_eq_none_iff.mp hk
            rw [List.getElem?_eq_none (hl ▸ hn), List.getElem?_eq_none (hl' ▸ hn)]
          | some k =>
            obtain ⟨c, r, hn, hr, es, er, e⟩ := refined_at hl hc hw n k hk
            obtain ⟨c', r', hn', hr', es', er', e'⟩ := refined_at hl' hc' hw' n k hk
            have : r.analysis = r'.analysis :=
              ag r (List.mem_of_getElem? hr) r' (List.mem_of_getElem? hr') (by rw [er, er'])
            rw [hr, hr', er, er', this]

theorem Each'.determined {Φ : Frame} {b : Term} {ls : List Thunk} {op : ListOperator} :
    Determined (Each' P Φ b ls op) := by
  intro a a' rs rs' h h' ag
  have none : ∀ w : Prop, Determined fun a rs =>
      a = fixed (.computation .noMatch) ∧ rs = ([] : List Read) := by
    rintro w a a' rs rs' ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ _
    exact ⟨rfl, rfl⟩
  cases h with
  | map =>
    cases h' with
    | map => exact ⟨rfl, rfl⟩
    | collect ho _ => simp at ho
  | collect ho hs =>
    cases h' with
    | map => simp at ho
    | collect _ hs' => exact Strictly.determined hs hs' ag
    | find _ => simp at ho
    | quantifier _ => simp at ho
  | find hc =>
    cases h' with
    | collect ho _ => simp at ho
    | find hc' => exact Chosen.determined none hc hc' ag
  | quantifier hj =>
    cases h' with
    | collect ho _ => simp at ho
    | quantifier hj' => exact Joined.determined hj hj' ag

theorem Rule.determined {s : Site} : Determined (Rule P σ s) := by
  intro a a' rs rs' h h' ag
  cases h with
  | boolean => cases h'; exact ⟨rfl, rfl⟩
  | number => cases h'; exact ⟨rfl, rfl⟩
  | ratio => cases h'; exact ⟨rfl, rfl⟩
  | text => cases h'; exact ⟨rfl, rfl⟩
  | date => cases h'; exact ⟨rfl, rfl⟩
  | time => cases h'; exact ⟨rfl, rfl⟩
  | «instant» => cases h'; exact ⟨rfl, rfl⟩
  | self hi => cases h' with | self hi' => cases hi.symm.trans hi'; exact ⟨rfl, rfl⟩
  | apply => cases h'; exact ⟨rfl, rfl⟩
  | list => cases h'; exact ⟨rfl, rfl⟩
  | user => cases h'; exact ⟨rfl, rfl⟩
  | computation => cases h'; exact ⟨rfl, rfl⟩
  | binder hk hf =>
    cases h' with
    | binder hk' hf' => cases hk.symm.trans hk'; exact Forced.determined hf hf' ag
  | read hi =>
    cases h' with
    | read hi' => cases hi.symm.trans hi'; cases ag.head; exact ⟨rfl, rfl⟩
  | result hi hD hr =>
    cases h' with
    | result hi' hD' hr' =>
      cases hi.symm.trans hi'
      cases hD.symm.trans hD'
      cases hr.symm.trans hr'
      cases ag.head
      exact ⟨rfl, rfl⟩
  | implicit hb =>
    cases h' with
    | implicit hb' => cases hb.symm.trans hb'; cases ag.head; exact ⟨rfl, rfl⟩
    | rootBinding hb' _ => cases hb.symm.trans hb'
  | rootBinding hb ht =>
    cases h' with
    | implicit hb' => cases hb.symm.trans hb'
    | rootBinding _ ht' => cases ht.symm.trans ht'; cases ag.head; exact ⟨rfl, rfl⟩
  | parameter hD hp hg hn =>
    cases h' with
    | parameter hD' hp' hg' _ =>
      cases hD.symm.trans hD'
      cases hp.symm.trans hp'
      exact (hg.determined hg' ag).2
    | refined hD' hp' hg' hv' hn' _ =>
      cases hD.symm.trans hD'
      cases hp.symm.trans hp'
      obtain ⟨_, rfl, _⟩ := hg.determined hg' (fun x hx y hy => ag x hx y (List.mem_append_left _ hy))
      rcases hn with hn | hn
      · exact absurd ⟨_, hv'⟩ hn
      · exact absurd hn hn'
  | refined hD hp hg hv hn hr =>
    cases h' with
    | parameter hD' hp' hg' hn' =>
      cases hD.symm.trans hD'
      cases hp.symm.trans hp'
      obtain ⟨_, rfl, _⟩ := hg.determined hg' (fun x hx y hy => ag x (List.mem_append_left _ hx) y hy)
      rcases hn' with hn' | hn'
      · exact absurd ⟨_, hv⟩ hn'
      · exact absurd hn' hn
    | refined hD' hp' hg' hv' hn' hr' =>
      cases hD.symm.trans hD'
      cases hp.symm.trans hp'
      obtain ⟨rfl, rfl, rfl⟩ := hg.determined hg' ag.parts.1
      cases hv.symm.trans hv'
      obtain ⟨rfl, rfl⟩ := Refined.determined hr hr' ag.parts.2
      exact ⟨rfl, rfl⟩
  | «given» hD hp hr =>
    cases h' with
    | «given» hD' hp' hr' =>
      cases hD.symm.trans hD'
      cases hp.symm.trans hp'
      exact Provides.determined hr hr' ag
  | project hh =>
    cases h' with
    | project hh' =>
      refine Headed.determined (fun v => ?_) hh hh' ag
      rintro a a' rs rs' ⟨i, s, rfl, hs, rfl⟩ ⟨i', s', e, hs', rfl⟩ ag
      cases e
      cases hs.symm.trans hs'
      cases ag.head
      exact ⟨rfl, rfl⟩
  | primitive hs => cases h' with | primitive hs' => exact Strictly.determined hs hs' ag
  | junction hj => cases h' with | junction hj' => exact Joined.determined hj hj' ag
  | choose hc =>
    cases h' with | choose hc' => exact Chosen.determined (fun w => Follows.determined w) hc hc' ag
  | probe => cases h' with | probe => cases ag.head; exact ⟨rfl, rfl⟩
  | each hh =>
    cases h' with
    | each hh' =>
      refine Headed.determined (fun v => ?_) hh hh' ag
      rintro a a' rs rs' ⟨ls, rfl, h⟩ ⟨ls', e, h'⟩ ag
      cases e
      exact Each'.determined h h' ag
  | «end» hh =>
    cases h' with
    | «end» hh' =>
      refine Headed.determined (fun v => ?_) hh hh' ag
      rintro a a' rs rs' ⟨ls, rfl, h⟩ ⟨ls', e, h'⟩ ag
      cases e
      split at h
      · rename_i e
        simp only [e] at h'
        exact Forced.determined h h' ag
      · rename_i e
        simp only [e] at h'
        exact ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩
  | quantity ho =>
    cases h' with
    | quantity ho' => exact Owned.determined (fun w => by exact Sized.determined w) ho ho' ag
  | magnitude hh =>
    cases h' with
    | magnitude hh' =>
      refine Headed.determined (fun v => ?_) hh hh' ag
      rintro a a' rs rs' ⟨q, F', w, rfl, h⟩ ⟨q', F'', w', e, h'⟩ ag
      cases e
      exact Sized.determined _ h h' ag
  | keep hs => cases h' with | keep hs' => exact Strictly.determined hs hs' ag
  | fresh ho =>
    cases h' with
    | fresh ho' => exact Owned.determined (fun w => by exact Strictly.determined) ho ho' ag
  | total hh =>
    cases h' with
    | total hh' =>
      refine Headed.determined (fun v => ?_) hh hh' ag
      rintro a a' rs rs' ⟨ls, rfl, h⟩ ⟨ls', e, h'⟩ ag
      cases e
      exact Owned.determined (fun w => by exact Strictly.determined) h h' ag

/-- A site has at most one analysis. -/
theorem Derives.unique {s : Site} {a a' : Analysis} (h : Derives P σ s a) (h' : Derives P σ s a') :
    a = a' := by
  induction h generalizing a' with
  | mk hr _ ih =>
    cases h' with
    | mk hr' hd' =>
      refine (Rule.determined hr hr' fun r hm r' hm' e => ?_).1
      exact ih r hm (e ▸ hd' r' hm')

/-! ## The keys of an analysis -/

/-- It is no veto for missing data. -/
def Outcome.Full : Outcome → Prop
  | .veto (.missing _) => False
  | _ => True

/-- A function gives no veto for missing data. -/
def Total (f : List Value → Option Outcome) : Prop := ∀ vs o, f vs = some o → o.Full

theorem exact_full {kind : Amount} {q : ℚ} : (exact kind q).Full := by
  unfold exact; split <;> exact trivial

theorem divided_full {kind : Amount} {q d : ℚ} : (divided kind q d).Full := by
  unfold divided; split
  · exact trivial
  · exact exact_full

theorem stepped_full {kind : Amount} {f : ℚ → Int} {q d : ℚ} : (stepped kind f q d).Full := by
  unfold stepped; split
  · exact exact_full
  · exact trivial

theorem holds_full {b : Prop} [Decidable b] : (holds b).Full := trivial

theorem first_full {ls : List Thunk} {q : ℚ} : (first ls q).Full := by
  unfold first; split <;> exact trivial

theorem dated_full {d : Date} : (dated d).Full := by unfold dated; split <;> exact trivial

theorem datedRange_full {a b : Date} : (datedRange a b).Full := by
  unfold datedRange; split <;> exact trivial

theorem shiftDuration_full {d : Date} {q : ℚ} : (shiftDuration d q).Full := by
  unfold shiftDuration; split
  · exact dated_full
  · exact trivial

theorem shiftCalendar_full {d : Date} {q : ℚ} : (shiftCalendar d q).Full := by
  unfold shiftCalendar; split
  · split <;> exact trivial
  · exact trivial

theorem ranged_full {a b : Value} : (ranged a b).Full := by unfold ranged; split <;> exact trivial

theorem entryOut_full {i : Instance} {key : List Part} : (entryOut i key).Full := by
  unfold entryOut; split <;> exact trivial

theorem uniqueOut_full {vs : List Value} : (uniqueOut vs).Full := by
  unfold uniqueOut; split <;> exact trivial

theorem indexOut_full {vs : List Value} : (indexOut vs).Full := by
  unfold indexOut; split
  · split <;> exact trivial
  · exact trivial

theorem lookupOut_full {es : List (Instance × List Part)} {key : List Part} :
    (lookupOut es key).Full := by
  unfold lookupOut; split
  · split <;> exact trivial
  · exact trivial

theorem approximate_full {δ : Precision} {kind : Amount} {op : Operator} {x y : ℚ} :
    (approximate δ kind op x y).Full := by
  unfold approximate; split
  · exact trivial
  split
  · split
    · exact exact_full
    split
    · exact exact_full
    · exact trivial
  · exact trivial

theorem arithmetic_full {kind : Amount} {op : Operator} {a b : ℚ} {o : Outcome}
    (h : arithmetic kind op a b = some o) : o.Full := by
  unfold arithmetic at h
  split at h <;> cases h <;>
    first | exact exact_full | exact divided_full | exact stepped_full | exact holds_full

theorem single_full {kind : Amount} {op : Operator} {a : ℚ} {o : Outcome}
    (h : single kind op a = some o) : o.Full := by
  unfold single at h
  split at h <;> cases h <;> first | exact trivial | exact stepped_full

theorem ordered_full {op : Operator} {c : Option Ordering} {o : Outcome} (h : ordered op c = some o) :
    o.Full := by
  unfold ordered at h
  split at h <;> cases h <;> exact trivial

theorem applyApproximate_full {δ : Precision} {op : Operator} {vs : List Value} {o : Outcome}
    (h : applyApproximate δ op vs = some o) : o.Full := by
  unfold applyApproximate at h
  split at h <;> cases h <;> exact approximate_full

theorem applyDates_full {op : Operator} {vs : List Value} {o : Outcome}
    (h : applyDates op vs = some o) : o.Full := by
  unfold applyDates at h
  split at h
  all_goals first
    | exact ordered_full h
    | (cases h; done)
    | (cases h; first
      | exact trivial | exact datedRange_full | exact shiftDuration_full
      | exact shiftCalendar_full | exact ranged_full | (split <;> exact trivial))
    | (obtain ⟨q, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact trivial)

theorem applyPlain_full {op : Operator} {vs : List Value} {o : Outcome}
    (h : applyPlain op vs = some o) : o.Full := by
  unfold applyPlain at h
  split at h
  all_goals first
    | (cases h; done)
    | exact arithmetic_full h
    | exact single_full h
    | (cases h; first
      | exact exact_full | exact divided_full | exact trivial | exact first_full)

theorem applyIndex_full {op : Operator} {vs : List Value} {o : Outcome}
    (h : applyIndex op vs = some o) : o.Full := by
  unfold applyIndex at h
  split at h
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact entryOut_full
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact lookupOut_full
  · cases h

theorem apply_full {δ : Precision} {op : Operator} : Total (apply δ op) := by
  intro vs o h
  unfold apply at h
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
    · exact applyApproximate_full h
    · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
      · exact applyDates_full h
      · exact applyPlain_full h
  · exact applyIndex_full h

theorem applied_full {δ : Precision} {op : Operator} : Total (applied δ op) := by
  intro vs o h
  unfold applied at h
  split at h <;> exact apply_full _ _ h

theorem fold_full {δ : Precision} {op : Operator} {a : Value} : Total (fold δ op a) := by
  intro vs
  induction vs generalizing a with
  | nil => intro o h; cases h; exact trivial
  | cons v vs ih =>
    intro o h
    simp only [fold] at h
    split at h
    · exact ih o h
    · exact apply_full _ _ h

theorem measured_full {F : Nat} {w : Option Instance} {o : Option Outcome} {o' : Outcome}
    (ho : ∀ o', o = some o' → o'.Full) (h : measured F w o = some o') : o'.Full := by
  unfold measured at h
  split at h
  · cases h; exact trivial
  · cases h; exact ho _ rfl
  · cases h

theorem kept'_full {δ : Precision} {op : Operator} {j : Nat} : Total (kept' δ op j) := by
  intro vs o h
  unfold kept' at h
  split at h
  · exact measured_full (fun o' h' => applied_full _ _ h') h
  · cases h

theorem collect_full {δ : Precision} {op : ListOperator} {ls : List Thunk} :
    Total (collect δ op ls) := by
  intro vs o h
  unfold collect at h
  split at h
  · cases h; exact trivial
  · cases h
    unfold sorted
    split <;> exact trivial
  · exact fold_full _ _ h
  · cases h; exact uniqueOut_full
  · cases h; exact indexOut_full
  · split at h
    · cases h; exact trivial
    · exact fold_full _ _ h
  · cases h

theorem inUnit_full {F : Nat} {w : Option Instance} {n s : ℚ} : (inUnit F w n s).Full := by
  unfold inUnit; split
  · split <;> exact trivial
  · exact trivial

theorem magnitudeIn_full {q s : ℚ} : (magnitudeIn q s).Full := by
  unfold magnitudeIn; split
  · split <;> exact trivial
  · exact trivial

theorem itemOut_full {offset : Int} {F : Nat} {w : Option Instance} {scale : Nat → ℚ} :
    ∀ g : GivenItem, (itemOut offset F w scale g).Full
  | .value _ => trivial
  | .magnitude _ _ => inUnit_full
  | .date _ _ => trivial
  | .time _ _ => trivial
  | .range a b => by
    have ha := itemOut_full (offset := offset) (F := F) (w := w) (scale := scale) a
    have hb := itemOut_full (offset := offset) (F := F) (w := w) (scale := scale) b
    simp only [itemOut]
    unfold rangeOut
    split
    · exact ranged_full
    · rename_i e; rw [e] at ha; exact ha
    · rename_i e _; rw [e] at hb; exact hb

theorem listOf_full : ∀ {os : List Outcome}, (∀ o ∈ os, o.Full) → (listOf os).Full
  | [], _ => trivial
  | .veto r :: _, h => h (.veto r) List.mem_cons_self
  | .value v :: os, h => by
    have ih := listOf_full fun o ho => h o (List.mem_cons_of_mem _ ho)
    simp only [listOf]
    split
    · exact trivial
    · exact ih

theorem givenOut_full {offset : Int} {F : Nat} {w : Option Instance} {scale : Nat → ℚ} {g : Given}
    {o : Outcome} (h : givenOut offset F w scale g = some o) : o.Full := by
  unfold givenOut at h
  split at h
  · cases h; exact itemOut_full _
  · cases h
    refine listOf_full fun o ho => ?_
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp ho
    exact itemOut_full g
  · cases h

/-- The keys of an analysis are as they should be. -/
structure Analysis.Good (a : Analysis) : Prop where
  asked : a.asked ⊆ a.opened
  value : ∀ v, a.outcome = .value v → a.asked = ∅
  missing : ∀ K, a.outcome = .veto (.missing K) → K ⊆ a.opened

/-- What a rule gives is good when what it reads is. -/
def Sound (R : Analysis → List Read → Prop) : Prop :=
  ∀ {a : Analysis} {rs : List Read}, R a rs → (∀ r ∈ rs, r.analysis.Good) → a.Good

theorem mk_outcome {o : Outcome} {K A : Set Key} : (mk o K A).outcome = o := by cases o <;> rfl

theorem mk_good {o : Outcome} {K A : Set Key} (hA : A ⊆ K)
    (hm : ∀ K', o = .veto (.missing K') → K' ⊆ K) : (mk o K A).Good := by
  cases o with
  | value v => exact ⟨Set.empty_subset _, fun _ _ => rfl, fun _ h => by cases h⟩
  | veto r =>
    refine ⟨hA, ?_, fun K' h => hm K' h⟩
    intro v h
    cases h

theorem settledValue_good {v : Value} : (settledValue v).Good :=
  ⟨Set.empty_subset _, fun _ _ => rfl, fun _ h => by cases h⟩

theorem constant_good {o : Outcome} (h : o.Full) : (constant o).Good := by
  refine ⟨Set.empty_subset _, fun _ _ => rfl, fun K e => ?_⟩
  change o = _ at e
  rw [e] at h
  exact h.elim

theorem fixed_good {r : Reason} (h : Outcome.Full (.veto r)) : (fixed r).Good := constant_good h

theorem mem_union {l : List (Set Key)} {s : Set Key} (h : s ∈ l) : s ⊆ union l :=
  fun _ hk => ⟨s, h, hk⟩

theorem Analysis.Good.askOrOpen {a : Analysis} (h : a.Good) : a.askOrOpen ⊆ a.opened := by
  unfold Analysis.askOrOpen
  split
  · exact subset_rfl
  · exact h.asked

theorem strictOf_good {f : List Value → Option Outcome} (hf : Total f) {l : List Analysis}
    {o : Outcome} (h : StrictOut f l o) (hg : ∀ a ∈ l, a.Good) : (strictOf l o).Good := by
  refine mk_good ?_ fun K e => ?_
  · split
    · exact Set.empty_subset _
    · rintro k ⟨s, hs, hk⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
      exact mem_union (List.mem_map_of_mem ha) ((hg a ha).askOrOpen hk)
  · cases h with
    | stop _ _ hr => cases e; exact hr.elim
    | missing _ _ =>
      cases e
      rintro k ⟨a, ha, K, hK, hk⟩
      exact mem_union (List.mem_map_of_mem ha) ((hg a ha).missing K hK hk)
    | value _ ho =>
      have := hf _ _ ho
      rw [e] at this
      exact this.elim

theorem dependent_good {a b : Analysis} (hb : b.Good) : (dependent a b).Good :=
  mk_good (Set.union_subset_union_right _ hb.asked)
    fun K e => (hb.missing K e).trans Set.subset_union_right

theorem junctionOf_good {β : Bool} {l : List Analysis} {o : Outcome} (h : JunctionOut β l o)
    (hg : ∀ a ∈ l, a.Good) : (junctionOf β l o).Good := by
  unfold junctionOf
  split
  · exact settledValue_good
  · refine mk_good subset_rfl fun K e => ?_
    cases h with
    | absorbed _ _ => cases e
    | @veto before a after r _ _ ha =>
      cases e
      have hm : a ∈ before ++ a :: after := by simp
      exact ((hg a hm).missing K ha).trans (mem_union (List.mem_map_of_mem hm))
    | all _ => cases e

theorem branchOf_good {c b d : Analysis} (hc : c.Good) (hb : b.Good) (hd : d.Good) :
    (branchOf c b d).Good := by
  refine mk_good ?_ fun K e => ?_
  · split
    · refine Set.union_subset_union (Set.union_subset_union subset_rfl ?_) ?_
      · split
        · exact hb.asked
        · exact Set.empty_subset _
      · split
        · exact hd.asked
        · exact Set.empty_subset _
    · exact Set.empty_subset _
  · unfold branchOut at e
    split at e
    · exact (hb.missing K e).trans (Set.subset_union_right.trans Set.subset_union_left)
    · exact (hd.missing K e).trans Set.subset_union_right
    · rename_i hr
      cases e
      exact (hc.missing K hr).trans (Set.subset_union_left.trans Set.subset_union_left)

theorem probe_good {a : Analysis} : (probe a).Good := by
  refine ⟨Set.empty_subset _, fun _ _ => rfl, fun K e => ?_⟩
  cases e

theorem checked_good {r : Reason} (hr : Outcome.Full (.veto r)) {a : Analysis} (h : a.Good) :
    (checked r a).Good := by
  unfold checked
  split
  · refine ⟨subset_rfl, fun v e => ?_, fun K e => ?_⟩
    · cases e
    · cases e
      exact hr.elim
  · exact h

theorem analyses_good {rs : List Read} (h : ∀ r ∈ rs, r.analysis.Good) : ∀ a ∈ analyses rs, a.Good := by
  intro a ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  exact h r hr

theorem Strictly.sound {ss : List Site} {f : List Value → Option Outcome} (hf : Total f) :
    Sound (Strictly ss f) := by
  intro a rs h hg
  cases h with
  | mk _ ho => exact strictOf_good hf ho (analyses_good hg)

theorem Joined.sound {β : Bool} {ss : List Site} : Sound (Joined β ss) := by
  intro a rs h hg
  cases h with
  | mk _ ho => exact junctionOf_good ho (analyses_good hg)

theorem Headed.sound {s : Site} {rest : Value → Analysis → List Read → Prop}
    (hr : ∀ v, Sound (rest v)) : Sound (Headed s rest) := by
  intro a rs h hg
  cases h with
  | value _ h => exact dependent_good (hr _ h fun r hm => hg r (List.mem_cons_of_mem _ hm))
  | veto _ => exact hg _ List.mem_cons_self

theorem Chosen.sound {last : Prop → Analysis → List Read → Prop} (hl : ∀ w, Sound (last w)) {w : Prop}
    {cs : List (Site × Site)} : Sound (Chosen last w cs) := by
  intro a rs h
  induction h with
  | last h => exact hl _ h
  | yes _ _ => intro hg; exact hg _ (List.mem_cons_of_mem _ List.mem_cons_self)
  | no _ _ _ ih => intro hg; exact ih fun r hm => hg r (List.mem_cons_of_mem _ hm)
  | @fixed w c b cs a r hs hv =>
    intro hg
    refine ⟨Set.empty_subset _, fun _ _ => rfl, fun K e => ?_⟩
    cases e
    have := (hg _ List.mem_cons_self).missing K hv
    rw [show a.opened = ∅ from hs] at this
    exact this
  | unsettled _ _ _ ih =>
    intro hg
    exact branchOf_good (hg _ List.mem_cons_self) (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (ih fun r hm => hg r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))

theorem Follows.sound {s : Site} (w : Prop) : Sound (Follows s w) := by
  intro a rs h hg
  cases h
  exact hg _ List.mem_cons_self

theorem Forced.sound {ℓ : Thunk} : Sound (Forced ℓ) := by
  intro a rs h hg
  cases h with
  | ready => exact settledValue_good
  | term => exact hg _ List.mem_cons_self

theorem Owned.sound {Φ : Frame} {ω : Option Term} {rest : Option Instance → Analysis → List Read → Prop}
    (hr : ∀ w, Sound (rest w)) : Sound (Owned Φ ω rest) := by
  intro a rs h hg
  cases h with
  | nobody _ h => exact hr _ h hg
  | somebody _ h =>
    refine Headed.sound (fun v => ?_) h hg
    rintro a rs ⟨w, rfl, h⟩ hg
    exact hr _ h hg

theorem Sized.sound {F : Nat} {us : List Nat} {f : (Nat → ℚ) → Option Outcome}
    (hf : ∀ s o, f s = some o → o.Full) (w : Option Instance) : Sound (Sized P F us f w) := by
  intro a rs h hg
  cases h with
  | literals h => exact constant_good (hf _ _ h)
  | scales h => exact Strictly.sound (fun vs o h => hf _ o h) h hg

theorem Gives'.sound {i : Instance} {x : Nat} {p : Parameter} {f : Nat → Reason} {a : Analysis}
    {rs : List Read} (h : Gives' σ i x p f a rs) (hg : ∀ r ∈ rs, r.analysis.Good) :
    a.Good ∧ ∀ m, Outcome.Full (.veto (f m)) := by
  cases h <;> exact ⟨hg _ List.mem_cons_self, fun _ => trivial⟩

theorem Provides.sound {i : Instance} {p : Parameter} : Sound (Provides P σ i p) := by
  intro a rs h hg
  cases h with
  | plain _ _ _ h => exact constant_good (givenOut_full h)
  | measures _ _ _ h =>
    exact Owned.sound (fun w => by exact Sized.sound (fun s o h => givenOut_full h) w) h hg
  | rows => exact settledValue_good
  | noElements => exact settledValue_good
  | nothing =>
    refine ⟨subset_rfl, fun v e => ?_, fun K e => ?_⟩
    · cases e
    · cases e
      exact subset_rfl

theorem Refined.sound {i : Instance} {f : Nat → Reason} (hf : ∀ m, Outcome.Full (.veto (f m)))
    {cs : List Predicate} {v : Value} : Sound (Refined i f cs v) := by
  intro a rs h hg
  cases h with
  | mk h =>
    obtain ⟨ks, hl, hc, hs⟩ := h
    refine Strictly.sound (fun vs o e => ?_) hs ?_
    · cases e
      exact trivial
    · cases hs with
      | mk hw ho =>
        intro k hk
        obtain ⟨n, hk⟩ := List.mem_iff_getElem?.mp hk
        obtain ⟨c, r, _, hr, _, _, e⟩ := refined_at hl hc hw n k hk
        rw [e]
        exact checked_good (hf _) (hg r (List.mem_of_getElem? hr))

theorem Each'.sound {Φ : Frame} {b : Term} {ls : List Thunk} {op : ListOperator} :
    Sound (Each' P Φ b ls op) := by
  intro a rs h hg
  cases h with
  | map => exact settledValue_good
  | collect _ h => exact Strictly.sound collect_full h hg
  | find h =>
    refine Chosen.sound (fun w => ?_) h hg
    rintro a rs ⟨rfl, _⟩ _
    exact fixed_good trivial
  | quantifier h => exact Joined.sound h hg

theorem Rule.sound {s : Site} : Sound (Rule P σ s) := by
  intro a rs h hg
  cases h with
  | boolean => exact settledValue_good
  | number => exact settledValue_good
  | ratio => exact settledValue_good
  | text => exact settledValue_good
  | date => exact settledValue_good
  | time => exact settledValue_good
  | «instant» => exact settledValue_good
  | self => exact settledValue_good
  | apply => exact settledValue_good
  | list => exact settledValue_good
  | user => exact fixed_good trivial
  | computation => exact fixed_good trivial
  | binder _ h => exact Forced.sound h hg
  | read => exact hg _ List.mem_cons_self
  | result => exact hg _ List.mem_cons_self
  | implicit => exact hg _ List.mem_cons_self
  | rootBinding => exact hg _ List.mem_cons_self
  | parameter _ _ h => exact (h.sound hg).1
  | refined _ _ h _ _ hr =>
    exact dependent_good (Refined.sound (h.sound fun r hm => hg r (List.mem_append_left _ hm)).2 hr
      fun r hm => hg r (List.mem_append_right _ hm))
  | «given» _ _ h => exact Provides.sound h hg
  | project h =>
    refine Headed.sound (fun v => ?_) h hg
    rintro a rs ⟨i, s, rfl, _, rfl⟩ hg
    exact hg _ List.mem_cons_self
  | primitive h => exact Strictly.sound applied_full h hg
  | junction h => exact Joined.sound h hg
  | choose h => exact Chosen.sound (fun w => Follows.sound w) h hg
  | probe => exact probe_good
  | each h =>
    refine Headed.sound (fun v => ?_) h hg
    rintro a rs ⟨ls, rfl, h⟩ hg
    exact Each'.sound h hg
  | «end» h =>
    refine Headed.sound (fun v => ?_) h hg
    rintro a rs ⟨ls, rfl, h⟩ hg
    split at h
    · exact Forced.sound h hg
    · rw [h.1]
      exact fixed_good trivial
  | quantity h =>
    refine Owned.sound (fun w => ?_) h hg
    exact Sized.sound (fun s o e => by cases e; exact inUnit_full) w
  | magnitude h =>
    refine Headed.sound (fun v => ?_) h hg
    rintro a rs ⟨q, F', w, rfl, h⟩ hg
    exact Sized.sound (fun s o e => by cases e; exact magnitudeIn_full) w h hg
  | keep h => exact Strictly.sound kept'_full h hg
  | fresh h =>
    refine Owned.sound (fun w => ?_) h hg
    exact Strictly.sound fun vs o e => measured_full (fun o' h' => applied_full _ _ h') e
  | total h =>
    refine Headed.sound (fun v => ?_) h hg
    rintro a rs ⟨ls, rfl, h⟩ hg
    refine Owned.sound (fun w => ?_) h hg
    exact Strictly.sound fun vs o e => measured_full (fun o' h' => fold_full _ _ h') e

theorem Derives.good {s : Site} {a : Analysis} (h : Derives P σ s a) : a.Good := by
  induction h with
  | mk hr _ ih => exact Rule.sound hr ih

/-- The asked keys are open, a value asks for nothing, and the keys of a veto for missing data are
open. -/
theorem Derives.keys {s : Site} {a : Analysis} (h : Derives P σ s a) :
    a.asked ⊆ a.opened ∧ (∀ v, a.outcome = .value v → a.asked = ∅) ∧
      ∀ K, a.outcome = .veto (.missing K) → K ⊆ a.opened :=
  ⟨h.good.asked, h.good.value, h.good.missing⟩

/-! ## The outcome of an analysis -/

variable (P σ) in
/-- The place of a site has an outcome. -/
def Meets : Site → Outcome → Prop
  | .term Φ t, o => Evaluates P σ Φ t o
  | .parameter i x, o => ∀ Φ : Frame, Φ.inst = some i → Evaluates P σ Φ (.parameter x) o
  | .given i x, o => ∀ D p, P.definitionOf i = some D → D.parameters[x]? = some p →
    i.argument x = none →
    (∀ g, σ (i.path ++ [.label p.label]) = some g →
      Gives P σ i x p (ofData (i.path ++ [.label p.label])) o) ∧
    (σ (i.path ++ [.label p.label]) = none → p.default = none → Gives P σ i x p ofComputation o)

/-- The first with a property is at its index. -/
theorem find_index {α : Type} {f : α → Bool} : ∀ {l : List α} {x : α}, l.find? f = some x →
    ∃ n, l.findIdx? f = some n ∧ l[n]? = some x
  | y :: l, x, h => by
    rw [List.find?_cons] at h
    rw [List.findIdx?_cons]
    cases hy : f y with
    | true =>
      rw [hy] at h
      cases h
      exact ⟨0, rfl, rfl⟩
    | false =>
      rw [hy] at h
      obtain ⟨n, hn, hx⟩ := find_index h
      exact ⟨n + 1, by simp [hn], by simpa using hx⟩

variable (P σ) in
/-- The places of reads have the outcomes of their analyses. -/
def AllMeet (rs : List Read) : Prop := ∀ r ∈ rs, Meets P σ r.site r.analysis.outcome

/-- The site of a field has the outcome of the field. -/
theorem field_meets {i : Instance} {label : Nat} {s : Site} {o : Outcome}
    (hs : P.fieldSite i label = some s) (h : Meets P σ s o) :
    ∃ D t, P.definitionOf i = some D ∧ D.field label = some t ∧ Evaluates P σ i.frame t o := by
  unfold Program.fieldSite at hs
  cases hD : P.definitionOf i with
  | none => rw [hD] at hs; cases hs
  | some D =>
    rw [hD] at hs
    simp only [Option.bind_eq_bind, Option.bind_some] at hs
    refine ⟨D, ?_⟩
    unfold Definition.field
    cases hx : D.parameters.findIdx? (·.label = label) with
    | some x =>
      rw [hx] at hs
      cases hs
      exact ⟨_, rfl, rfl, h _ rfl⟩
    | none =>
      rw [hx] at hs
      simp only [Option.map_eq_some_iff] at hs
      obtain ⟨q, hq, rfl⟩ := hs
      obtain ⟨r, hr⟩ := find_index hq
      exact ⟨.result r, rfl, by simp [hr.1], Evaluates.result rfl hD hr.2 h⟩

theorem AllMeet.head {s : Site} {a : Analysis} {w : Prop} {rs : List Read}
    (h : AllMeet P σ (⟨s, a, w⟩ :: rs)) : Meets P σ s a.outcome := h _ List.mem_cons_self

theorem AllMeet.tail {r : Read} {rs : List Read} (h : AllMeet P σ (r :: rs)) : AllMeet P σ rs :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem AllMeet.left {l₁ l₂ : List Read} (h : AllMeet P σ (l₁ ++ l₂)) : AllMeet P σ l₁ :=
  fun x hx => h x (List.mem_append_left _ hx)

theorem AllMeet.right {l₁ l₂ : List Read} (h : AllMeet P σ (l₁ ++ l₂)) : AllMeet P σ l₂ :=
  fun x hx => h x (List.mem_append_right _ hx)

/-- Outcomes up to the first hard veto. -/
inductive Cut : List Outcome → List Outcome → Prop
  | nil : Cut [] []
  | hard {r os} : r.Hard → Cut (.veto r :: os) [.veto r]
  | cons {o os os'} : (∀ r, o = .veto r → ¬ r.Hard) → Cut os os' → Cut (o :: os) (o :: os')

theorem Cut.all {os os' : List Outcome} (h : Cut os os') :
    (∀ o ∈ os, ∀ r, o = .veto r → ¬ r.Hard) → os' = os := by
  induction h with
  | nil => intro _; rfl
  | hard hr => intro hn; exact absurd hr (hn _ List.mem_cons_self _ rfl)
  | cons _ _ ih => intro hn; rw [ih fun o ho => hn o (List.mem_cons_of_mem _ ho)]

theorem Cut.stops {r : Reason} (hr : r.Hard) {after : List Outcome} : ∀ {before os : List Outcome},
    (∀ o ∈ before, ∀ r, o = .veto r → ¬ r.Hard) → Cut (before ++ .veto r :: after) os →
      os.getLast? = some (.veto r)
  | [], _, _, h => by
    cases h with
    | hard => rfl
    | cons hn _ => exact absurd hr (hn _ rfl)
  | _ :: _, _, hb, h => by
    cases h with
    | hard hr' => exact absurd hr' (hb _ List.mem_cons_self _ rfl)
    | cons _ h =>
      have ih := Cut.stops hr (fun o ho => hb o (List.mem_cons_of_mem _ ho)) h
      rw [List.getLast?_cons, ih]
      rfl

/-- 7.4, of the outcomes of analyses. -/
theorem StrictOut.strict {f : List Value → Option Outcome} {l : List Analysis} {o : Outcome}
    (h : StrictOut f l o) {os : List Outcome} (hc : Cut (l.map (·.outcome)) os) : Strict f os o := by
  have soft : ∀ {l : List Analysis}, (∀ a ∈ l, ¬ a.Hard) →
      ∀ o ∈ l.map (·.outcome), ∀ r, o = .veto r → ¬ r.Hard := by
    intro l hs o ho r e hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ho
    exact hs a ha ⟨r, e, hr⟩
  cases h with
  | stop hb ha hr =>
    rw [List.map_append, List.map_cons, ha] at hc
    exact .stop (hc.stops hr (soft hb)) hr
  | missing hs hn =>
    rw [hc.all (soft hs)]
    obtain ⟨a, ha, hn⟩ := hn
    have e : {k | ∃ a ∈ l, ∃ K, a.outcome = .veto (.missing K) ∧ k ∈ K} =
        {k | ∃ K, Outcome.veto (.missing K) ∈ l.map (·.outcome) ∧ k ∈ K} := by
      ext k
      constructor
      · rintro ⟨a, ha, K, hK, hk⟩
        exact ⟨K, hK ▸ List.mem_map_of_mem ha, hk⟩
      · rintro ⟨K, hK, hk⟩
        obtain ⟨a, ha, e⟩ := List.mem_map.mp hK
        exact ⟨a, ha, K, e, hk⟩
    rw [e]
    refine .missing (fun r hr => soft hs _ hr r rfl) ?_
    cases ho : a.outcome with
    | value v => exact absurd ⟨v, ho⟩ hn
    | veto r => exact ⟨r, ho ▸ List.mem_map_of_mem ha⟩
  | value hv hf =>
    rw [hc.all (soft fun a ha => (values hv a ha).soft), hv]
    exact .value hf

theorem Walk.walks {w : Prop} : ∀ {es : List (Frame × Term)} {rs : List Read},
    Walk Analysis.Definitive Analysis.Hard w (es.map fun e => .term e.1 e.2) rs → AllMeet P σ rs →
      ∃ os, Walks P σ es os ∧ Cut ((analyses rs).map (·.outcome)) os
  | [], _, h, _ => by cases h; exact ⟨[], .done, .nil⟩
  | (Φ, t) :: es, _, h, hm => by
    cases h with
    | stop hs =>
      obtain ⟨r, e, hr⟩ := hs.2
      have h := hm.head
      rw [e] at h
      refine ⟨[.veto r], .hard h hr, ?_⟩
      simp only [analyses, List.map_cons, e]
      exact .hard hr
    | @go _ _ _ a rs _ hw =>
      obtain ⟨os, hw, hc⟩ := Walk.walks hw hm.tail
      have h := hm.head
      cases e : a.outcome with
      | value v =>
        rw [e] at h
        refine ⟨_, .goes h hw, ?_⟩
        simp only [analyses, List.map_cons, e]
        exact .cons (fun r h => by cases h) hc
      | veto r =>
        rw [e] at h
        cases r with
        | missing K =>
          refine ⟨_, .lacks h hw, ?_⟩
          simp only [analyses, List.map_cons, e]
          exact .cons (fun r h => by cases h; exact id) hc
        | computation m =>
          refine ⟨_, .hard h trivial, ?_⟩
          simp only [analyses, List.map_cons, e]
          exact .hard trivial
        | invalidData k m =>
          refine ⟨_, .hard h trivial, ?_⟩
          simp only [analyses, List.map_cons, e]
          exact .hard trivial
        | user m =>
          refine ⟨_, .hard h trivial, ?_⟩
          simp only [analyses, List.map_cons, e]
          exact .hard trivial

theorem Strictly.walks {es : List (Frame × Term)} {ss : List Site}
    {f : List Value → Option Outcome} {a : Analysis} {rs : List Read} (h : Strictly ss f a rs)
    (hs : ss = es.map fun e => .term e.1 e.2) (hm : AllMeet P σ rs) :
    ∃ os, Walks P σ es os ∧ Strict f os a.outcome := by
  subst hs
  cases h with
  | mk hw ho =>
    obtain ⟨os, h, hc⟩ := hw.walks hm
    rw [strictOf, mk_outcome]
    exact ⟨os, h, ho.strict hc⟩

/-- Analyses are booleans or vetoes, up to the first that absorbs. -/
def Booleans (β : Bool) : List Analysis → Prop
  | [] => True
  | a :: l => a.Boolean ∧ (a.Absorbs β ∨ Booleans β l)

/-- Outcomes up to the first that absorbs. -/
inductive Until (β : Bool) : List Outcome → List Outcome → Prop
  | nil : Until β [] []
  | hit {os} : Until β (.value (.boolean β) :: os) [.value (.boolean β)]
  | cons {o os os'} : o ≠ .value (.boolean β) → Until β os os' → Until β (o :: os) (o :: os')

theorem Until.all {β : Bool} {os os' : List Outcome} (h : Until β os os') :
    (∀ o ∈ os, o ≠ .value (.boolean β)) → os' = os := by
  induction h with
  | nil => intro _; rfl
  | hit => intro hn; exact absurd rfl (hn _ List.mem_cons_self)
  | cons _ _ ih => intro hn; rw [ih fun o ho => hn o (List.mem_cons_of_mem _ ho)]

theorem Until.absorbs {β : Bool} {os os' : List Outcome} (h : Until β os os') :
    .value (.boolean β) ∈ os → .value (.boolean β) ∈ os' := by
  induction h with
  | nil => exact id
  | hit => intro _; exact List.mem_cons_self
  | cons hn _ ih =>
    intro hm
    rcases List.mem_cons.mp hm with e | hm
    · exact absurd e.symm hn
    · exact List.mem_cons_of_mem _ (ih hm)

/-- 7.5, of the outcomes of analyses. -/
theorem JunctionOut.junction {β : Bool} {l : List Analysis} {o : Outcome} (h : JunctionOut β l o)
    {os : List Outcome} (hu : Until β (l.map (·.outcome)) os) : Junction β os o := by
  cases h with
  | absorbed _ ha =>
    refine .absorbed (hu.absorbs ?_)
    rw [List.map_append, List.map_cons, ha]
    simp
  | @veto before a after r hn hb ha =>
    have hs : ∀ o ∈ (before ++ a :: after).map (·.outcome), o ≠ .value (.boolean β) := by
      intro o ho e
      obtain ⟨b, hm, rfl⟩ := List.mem_map.mp ho
      exact (hn b hm).2 e
    rw [hu.all hs]
    refine .veto (before := before.map (·.outcome)) (after := after.map (·.outcome))
      (fun h => hs _ h rfl) (by rw [List.map_append, List.map_cons, ha]) fun o ho => ?_
    obtain ⟨b, hm, rfl⟩ := List.mem_map.mp ho
    exact hb b hm
  | all hs =>
    have hs : ∀ o ∈ l.map (·.outcome), o = .value (.boolean !β) := by
      intro o ho
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ho
      exact hs a ha
    rw [hu.all fun o ho e => by rw [hs o ho] at e; cases β <;> cases e]
    exact .all hs

theorem JunctionOut.booleans {β : Bool} {l : List Analysis} {o : Outcome} (h : JunctionOut β l o) :
    Booleans β l := by
  have every : ∀ {l : List Analysis}, (∀ a ∈ l, a.Boolean) → Booleans β l := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons a l ih =>
      intro h
      exact ⟨h a List.mem_cons_self, .inr (ih fun b hb => h b (List.mem_cons_of_mem _ hb))⟩
  cases h with
  | @absorbed before a after hb ha =>
    induction before with
    | nil =>
      refine ⟨fun v hv => ?_, .inl ha⟩
      cases (show a.outcome = _ from ha).symm.trans hv
      exact ⟨β, rfl⟩
    | cons b before ih =>
      exact ⟨hb b List.mem_cons_self, .inr (ih fun c hc => hb c (List.mem_cons_of_mem _ hc))⟩
  | veto hn _ _ => exact every fun a ha => (hn a ha).1
  | all hs =>
    refine every fun a ha v hv => ?_
    cases (hs a ha).symm.trans hv
    exact ⟨!β, rfl⟩

theorem Walk.joins {β : Bool} {w : Prop} : ∀ {es : List (Frame × Term)} {rs : List Read},
    Walk (Analysis.Decides β) (Analysis.Absorbs β) w (es.map fun e => .term e.1 e.2) rs →
      AllMeet P σ rs → Booleans β (analyses rs) →
      ∃ os, Joins P σ β es os ∧ Until β ((analyses rs).map (·.outcome)) os
  | [], _, h, _, _ => by cases h; exact ⟨[], .ended, .nil⟩
  | (Φ, t) :: es, _, h, hm, hb => by
    have hit : ∀ {a : Analysis} {w : Prop} {rs : List Read}, a.Absorbs β →
        Meets P σ (.term Φ t) a.outcome → ∃ os, Joins P σ β ((Φ, t) :: es) os ∧
          Until β ((analyses (⟨.term Φ t, a, w⟩ :: rs)).map (·.outcome)) os := by
      intro a w rs ha h
      rw [show a.outcome = _ from ha] at h
      refine ⟨_, .absorbs h, ?_⟩
      simp only [analyses, List.map_cons, show a.outcome = _ from ha]
      exact .hit
    cases h with
    | stop hs => exact hit hs.2 hm.head
    | @go _ _ _ a rs _ hw =>
      by_cases ha : a.Absorbs β
      · exact hit ha hm.head
      obtain ⟨os, hj, hu⟩ := Walk.joins hw hm.tail (hb.2.resolve_left ha)
      have h := hm.head
      cases e : a.outcome with
      | value v =>
        obtain ⟨b, rfl⟩ := hb.1 v e
        have hn : b = !β := by
          cases b <;> cases β <;> first | rfl | exact absurd e ha
        subst hn
        rw [e] at h
        refine ⟨_, .passes h hj, ?_⟩
        simp only [analyses, List.map_cons, e]
        exact .cons (fun e => by cases β <;> cases e) hu
      | veto r =>
        rw [e] at h
        refine ⟨_, .vetoed h hj, ?_⟩
        simp only [analyses, List.map_cons, e]
        exact .cons (fun e => by cases e) hu

theorem JunctionOut.outcome {β : Bool} {l : List Analysis} {o : Outcome} (h : JunctionOut β l o) :
    (junctionOf β l o).outcome = o := by
  unfold junctionOf
  split
  · rename_i hd
    obtain ⟨a, ha, hd⟩ := hd
    cases h with
    | absorbed _ _ => rfl
    | veto hn _ _ => exact absurd hd.2 (hn a ha).2
    | all hs =>
      have := (show a.outcome = _ from hd.2).symm.trans (hs a ha)
      cases β <;> cases this
  · exact mk_outcome

theorem Joined.joins {β : Bool} {es : List (Frame × Term)} {ss : List Site} {a : Analysis}
    {rs : List Read} (h : Joined β ss a rs) (hs : ss = es.map fun e => .term e.1 e.2)
    (hm : AllMeet P σ rs) : ∃ os, Joins P σ β es os ∧ Junction β os a.outcome := by
  subst hs
  cases h with
  | @mk _ o hw ho =>
    obtain ⟨os, hj, hu⟩ := hw.joins hm ho.booleans
    rw [ho.outcome]
    exact ⟨os, hj, ho.junction hu⟩

theorem branchOf_outcome {c b d : Analysis} : (branchOf c b d).outcome = branchOut c b d := mk_outcome

/-- A condition that is not settled is true, false or a veto. -/
theorem branched {c b d : Analysis} (hc : c.Boolean) :
    (c.outcome = .value (.boolean true) ∧ branchOut c b d = b.outcome) ∨
      (c.outcome = .value (.boolean false) ∧ branchOut c b d = d.outcome) ∨
      ∃ r, c.outcome = .veto r ∧ branchOut c b d = .veto r := by
  unfold branchOut
  cases e : c.outcome with
  | value v =>
    obtain ⟨β, rfl⟩ := hc v e
    cases β
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inl ⟨rfl, rfl⟩
  | veto r => exact .inr (.inr ⟨r, rfl, rfl⟩)

theorem Chosen.chooses {Φ : Frame} {d : Term} : ∀ {bs : List (Term × Term)} {w : Prop} {a : Analysis}
    {rs : List Read}, Chosen (Follows (.term Φ d)) w (bs.map fun b => (.term Φ b.1, .term Φ b.2)) a rs →
      AllMeet P σ rs → Chooses P σ Φ bs d a.outcome
  | [], _, _, _, h, hm => by
    cases h with
    | last h => cases h; exact .otherwise hm.head
  | (c, b) :: bs, _, _, _, h, hm => by
    cases h with
    | yes _ e =>
      have h := hm.head
      rw [e] at h
      exact .yes h hm.tail.head
    | no _ e hr =>
      have h := hm.head
      rw [e] at h
      exact .no h (Chosen.chooses hr hm.tail)
    | fixed _ e =>
      have h := hm.head
      rw [e] at h
      exact .refused h
    | unsettled _ hb hr =>
      have h := hm.head
      rw [branchOf_outcome]
      rcases branched hb with ⟨e, o⟩ | ⟨e, o⟩ | ⟨r, e, o⟩
      · rw [e] at h
        rw [o]
        exact .yes h hm.tail.head
      · rw [e] at h
        rw [o]
        exact .no h (Chosen.chooses hr hm.tail.tail)
      · rw [e] at h
        rw [o]
        exact .refused h

/-- The read of the last variable forces it. -/
theorem forces_extend {Φ : Frame} {ℓ : Thunk} {o : Outcome}
    (h : Evaluates P σ (Φ.extend ℓ) (.binder Φ.bound.length) o) : Forces P σ ℓ o := by
  cases h with
  | binder hk hf =>
    cases Φ with
    | root => simp [Frame.extend, Frame.bound] at hk
    | mk i ρ =>
      simp [Frame.extend, Frame.bound] at hk
      exact hk ▸ hf
    | provider i ρ =>
      simp [Frame.extend, Frame.bound] at hk
      exact hk ▸ hf

theorem Chosen.finds {Φ : Frame} {b : Term} : ∀ {ls : List Thunk} {w : Prop} {a : Analysis}
    {rs : List Read}, Chosen (fun _ a rs => a = Meaning.fixed (.computation .noMatch) ∧ rs = []) w
        (ls.map fun ℓ => (.term (Φ.extend ℓ) b, .term (Φ.extend ℓ) (.binder Φ.bound.length))) a rs →
      AllMeet P σ rs → Finds P σ (ls.map fun ℓ => (Φ.extend ℓ, b, ℓ)) a.outcome
  | [], _, _, _, h, _ => by
    cases h with
    | last h => rw [h.1]; exact .nowhere
  | ℓ :: ls, _, _, _, h, hm => by
    cases h with
    | yes _ e =>
      have h := hm.head
      rw [e] at h
      exact .here h (forces_extend hm.tail.head)
    | no _ e hr =>
      have h := hm.head
      rw [e] at h
      exact .later h (Chosen.finds hr hm.tail)
    | fixed _ e =>
      have h := hm.head
      rw [e] at h
      exact .stops h
    | unsettled _ hb hr =>
      have h := hm.head
      rw [branchOf_outcome]
      rcases branched hb with ⟨e, o⟩ | ⟨e, o⟩ | ⟨r, e, o⟩
      · rw [e] at h
        rw [o]
        exact .here h (forces_extend hm.tail.head)
      · rw [e] at h
        rw [o]
        exact .later h (Chosen.finds hr hm.tail.tail)
      · rw [e] at h
        rw [o]
        exact .stops h

theorem Forced.forces {ℓ : Thunk} {a : Analysis} {rs : List Read} (h : Forced ℓ a rs)
    (hm : AllMeet P σ rs) : Forces P σ ℓ a.outcome := by
  cases h with
  | ready => exact .ready
  | term => exact .term hm.head

theorem Headed.cases {s : Site} {rest : Value → Analysis → List Read → Prop} {a : Analysis}
    {rs : List Read} (h : Headed s rest a rs) (hm : AllMeet P σ rs) :
    (∃ v b rs', Meets P σ s (.value v) ∧ rest v b rs' ∧ AllMeet P σ rs' ∧ a.outcome = b.outcome) ∨
      ∃ r, Meets P σ s (.veto r) ∧ a.outcome = .veto r := by
  cases h with
  | value e hr =>
    have h := hm.head
    rw [e] at h
    exact .inl ⟨_, _, _, h, hr, hm.tail, mk_outcome⟩
  | veto e =>
    have h := hm.head
    rw [e] at h
    exact .inr ⟨_, h, e⟩

theorem Owned.cases {Φ : Frame} {ω : Option Term} {rest : Option Instance → Analysis → List Read → Prop}
    {a : Analysis} {rs : List Read} (h : Owned Φ ω rest a rs) (hm : AllMeet P σ rs) :
    (∃ w b rs', Owns P σ Φ ω (.of w) ∧ rest w b rs' ∧ AllMeet P σ rs' ∧ a.outcome = b.outcome) ∨
      ∃ r, Owns P σ Φ ω (.veto r) ∧ a.outcome = .veto r := by
  cases h with
  | nobody hω hr =>
    subst hω
    exact .inl ⟨_, _, _, .nobody, hr, hm, rfl⟩
  | somebody hω hh =>
    subst hω
    rcases hh.cases hm with ⟨v, b, rs', h, ⟨w, rfl, hr⟩, hm, e⟩ | ⟨r, h, e⟩
    · exact .inl ⟨_, _, _, .somebody h, hr, hm, e⟩
    · exact .inr ⟨_, .unknown h, e⟩

theorem Sized.scaled {F : Nat} {us : List Nat} {f : (Nat → ℚ) → Option Outcome} {w : Option Instance}
    {a : Analysis} {rs : List Read} (h : Sized P F us f w a rs) (hm : AllMeet P σ rs) :
    Scaled P σ F w us f a.outcome := by
  cases h with
  | literals h => exact .literals h
  | scales h =>
    obtain ⟨os, hw, hs⟩ := h.walks rfl hm
    exact .scales hw hs

theorem Gives'.gives {i : Instance} {D : Definition} {x : Nat} {p : Parameter} {f : Nat → Reason}
    {a : Analysis} {rs : List Read} (h : Gives' σ i x p f a rs) (hD : P.definitionOf i = some D)
    (hp : D.parameters[x]? = some p) (hm : AllMeet P σ rs) : Gives P σ i x p f a.outcome := by
  cases h with
  | argument ha => exact .argument ha hm.head
  | request ha hg => exact (hm.head D p hD hp ha).1 _ hg
  | default ha hg hd => exact .default ha hg hd hm.head
  | nothing ha hg hd => exact (hm.head D p hD hp ha).2 hg hd

theorem Provides.gives {i : Instance} {x : Nat} {p : Parameter} {a : Analysis} {rs : List Read}
    (h : Provides P σ i p a rs) (hm : AllMeet P σ rs) (ha : i.argument x = none) :
    (∀ g, σ (i.path ++ [.label p.label]) = some g →
      Gives P σ i x p (ofData (i.path ++ [.label p.label])) a.outcome) ∧
    (σ (i.path ++ [.label p.label]) = none → p.default = none →
      Gives P σ i x p ofComputation a.outcome) := by
  cases h with
  | plain hg hp hu ho => exact ⟨fun _ _ => .request ha hg hp hu ho, fun e => by cases hg.symm.trans e⟩
  | measures hg hp hn hr =>
    refine ⟨fun _ _ => ?_, fun e => by cases hg.symm.trans e⟩
    rcases hr.cases hm with ⟨w, b, rs', h, hs, hm, e⟩ | ⟨r, h, e⟩
    · rw [e]
      exact .measures ha hg hp h (hs.scaled hm)
    · rw [e]
      exact .noMeasures ha hg hp h
  | rows hg hd hp => exact ⟨fun _ _ => .rows ha hg hd hp, fun e => by cases hg.symm.trans e⟩
  | noElements hg hl =>
    exact ⟨fun _ e => (by cases hg.symm.trans e), fun _ hd => .noElements ha hg hd hl⟩
  | nothing hg hl =>
    exact ⟨fun _ e => (by cases hg.symm.trans e), fun _ hd => .nothing ha hg hd hl⟩

theorem checked_outcome {f : Nat → Reason} {m : Nat} {a : Analysis} :
    (checked (f m) a).outcome = check f m a.outcome := by
  unfold checked check
  split
  · rename_i e
    simp only [e]
  · rename_i hn
    split
    · rename_i e
      exact absurd e hn
    · rfl

/-- Checks of predicates have the outcomes of their conditions, checked. -/
def Checked (P : Program) (σ : Request) (i : Instance) (f : Nat → Reason) (v : Value) :
    List Predicate → List Read → Prop
  | c :: cs, k :: ks => (∃ o, Evaluates P σ (.mk i [.ready v]) c.condition o ∧
      check f c.message o = k.analysis.outcome) ∧ Checked P σ i f v cs ks
  | _, _ => True

theorem Walk.checks {i : Instance} {f : Nat → Reason} {v : Value} {w : Prop} :
    ∀ {cs : List Predicate} {ks : List Read}, Walk Analysis.Definitive Analysis.Hard w
        (cs.map fun c => .term (.mk i [.ready v]) c.condition) ks → Checked P σ i f v cs ks →
      ∃ os, Checks P σ i f v cs os ∧ Cut ((analyses ks).map (·.outcome)) os
  | [], _, h, _ => by cases h; exact ⟨[], .all, .nil⟩
  | c :: cs, _, h, hc => by
    cases h with
    | stop hs =>
      obtain ⟨r, e, hr⟩ := hs.2
      obtain ⟨⟨o, ho, hk⟩, _⟩ := hc
      refine ⟨_, .fails ho (hk.trans e) hr, ?_⟩
      simp only [analyses, List.map_cons, e]
      exact .hard hr
    | @go _ _ _ a rs _ hw =>
      obtain ⟨⟨o, ho, hk⟩, hc⟩ := hc
      obtain ⟨os, hw, hcut⟩ := Walk.checks hw hc
      cases e : a.outcome with
      | value u =>
        refine ⟨_, .holds ho (hk.trans e) hw, ?_⟩
        simp only [analyses, List.map_cons, e]
        exact .cons (fun r h => by cases h) hcut
      | veto r =>
        by_cases hr : r.Hard
        · refine ⟨_, .fails ho (hk.trans e) hr, ?_⟩
          simp only [analyses, List.map_cons, e]
          exact .hard hr
        · cases r with
          | missing K =>
            refine ⟨_, .waits ho (hk.trans e) hw, ?_⟩
            simp only [analyses, List.map_cons, e]
            exact .cons (fun r h => by cases h; exact id) hcut
          | computation m => exact absurd trivial hr
          | invalidData k m => exact absurd trivial hr
          | user m => exact absurd trivial hr

theorem checked_of {i : Instance} {f : Nat → Reason} {v : Value} :
    ∀ {cs : List Predicate} {ks : List Read}, (∀ (n : Nat) (c : Predicate) (k : Read), cs[n]? = some c →
      ks[n]? = some k → ∃ o, Evaluates P σ (.mk i [.ready v]) c.condition o ∧
        check f c.message o = k.analysis.outcome) → Checked P σ i f v cs ks
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | _ :: _, _ :: _, h => ⟨h 0 _ _ rfl rfl, checked_of fun n c k hc hk =>
      h (n + 1) c k (by simpa using hc) (by simpa using hk)⟩

theorem Refined.refines {i : Instance} {f : Nat → Reason} {cs : List Predicate} {v : Value}
    {a : Analysis} {rs : List Read} (h : Refined i f cs v a rs) (hm : AllMeet P σ rs) :
    Refines P σ i f cs (.value v) a.outcome := by
  cases h with
  | mk h =>
    obtain ⟨ks, hl, hc, hs⟩ := h
    cases hs with
    | mk hw ho =>
      have : Checked P σ i f v cs ks := by
        refine checked_of fun n c k hn hk => ?_
        obtain ⟨c', r, hn', hr, es, er, e⟩ := refined_at hl hc hw n k hk
        cases hn.symm.trans hn'
        have h := hm r (List.mem_of_getElem? hr)
        rw [er] at h
        simp only [es] at h
        exact ⟨_, h, by rw [e, checked_outcome]⟩
      obtain ⟨os, hw, hcut⟩ := hw.checks this
      rw [strictOf, mk_outcome]
      exact .value hw (ho.strict hcut)

theorem Each'.evaluates {Φ : Frame} {e b : Term} {ls : List Thunk} {op : ListOperator} {a : Analysis}
    {rs : List Read} (h : Each' P Φ b ls op a rs) (hm : AllMeet P σ rs)
    (he : Evaluates P σ Φ e (.value (.list ls))) : Evaluates P σ Φ (.each op e b) a.outcome := by
  cases h with
  | map => exact .map he
  | collect ho hs =>
    obtain ⟨os, hw, hs⟩ := hs.walks (es := ls.map fun ℓ => (Φ.extend ℓ, b)) (by simp) hm
    exact .collect ho he hw hs
  | find hc => exact .find he (hc.finds hm)
  | quantifier hj =>
    obtain ⟨os, hj, ho⟩ := hj.joins (es := ls.map fun ℓ => (Φ.extend ℓ, b)) (by simp) hm
    exact .quantifier he hj ho

theorem Rule.meets {s : Site} {a : Analysis} {rs : List Read} (h : Rule P σ s a rs)
    (hm : AllMeet P σ rs) : Meets P σ s a.outcome := by
  cases h with
  | boolean => exact Evaluates.boolean
  | number => exact Evaluates.number
  | ratio => exact Evaluates.ratio
  | text => exact Evaluates.text
  | date => exact Evaluates.date
  | time => exact Evaluates.time
  | «instant» => exact Evaluates.instant
  | self hi => exact Evaluates.self hi
  | apply => exact Evaluates.apply
  | list => exact Evaluates.list
  | user => exact Evaluates.user
  | computation => exact Evaluates.computation
  | binder hk hf => exact Evaluates.binder hk (hf.forces hm)
  | read hi => exact hm.head _ hi
  | result hi hD hr => exact Evaluates.result hi hD hr hm.head
  | implicit hb => exact Evaluates.implicit hb hm.head
  | rootBinding hb ht => exact Evaluates.rootBinding hb ht hm.head
  | parameter hD hp hg hn =>
    intro Φ hi
    refine Evaluates.parameter hi hD hp (hg.gives hD hp hm) ?_
    cases e : a.outcome with
    | value v =>
      rw [hn.resolve_left (not_not_intro ⟨v, e⟩)]
      exact .value .all (.value (vs := []) rfl)
    | veto r => exact .veto
  | refined hD hp hg hv _ hr =>
    intro Φ hi
    refine Evaluates.parameter hi hD hp (hg.gives hD hp hm.left) ?_
    rw [hv, dependent, mk_outcome]
    exact hr.refines hm.right
  | «given» hD hp hr =>
    intro D' p' hD' hp' ha
    cases hD.symm.trans hD'
    cases hp.symm.trans hp'
    exact hr.gives hm ha
  | project hh =>
    rcases hh.cases hm with ⟨v, b, rs', h, ⟨i, s, rfl, hs, rfl⟩, hm, e⟩ | ⟨r, h, e⟩
    · rw [e]
      obtain ⟨D, t, hD, ht, he⟩ := field_meets hs hm.head
      exact Evaluates.project h hD ht he
    · rw [e]
      exact Evaluates.noInstance h
  | @primitive Φ op es _ _ hs =>
    obtain ⟨os, hw, hs⟩ := hs.walks (es := es.map fun e => (Φ, e)) (by simp) hm
    exact Evaluates.primitive hw hs
  | @junction Φ β es _ _ hj =>
    obtain ⟨os, hj, ho⟩ := hj.joins (es := es.map fun e => (Φ, e)) (by simp) hm
    exact Evaluates.junction hj ho
  | choose hc =>
    rw [← List.map_reverse] at hc
    exact Evaluates.choose (hc.chooses hm)
  | @probe Φ e a =>
    have h := hm.head
    unfold Meaning.probe
    cases e : a.outcome with
    | value v =>
      rw [e] at h
      exact Evaluates.isValue h
    | veto r =>
      rw [e] at h
      exact Evaluates.isVeto h
  | each hh =>
    rcases hh.cases hm with ⟨v, b, rs', h, ⟨ls, rfl, hr⟩, hm, e⟩ | ⟨r, h, e⟩
    · rw [e]
      exact hr.evaluates hm h
    · rw [e]
      exact Evaluates.noList h
  | @«end» Φ last t _ _ hh =>
    rcases hh.cases hm with ⟨v, b, rs', h, ⟨ls, rfl, hr⟩, hm, e⟩ | ⟨r, h, e⟩
    · rw [e]
      split at hr
      · rename_i hl
        exact Evaluates.end h hl (hr.forces hm)
      · rename_i hl
        have : ls = [] := by
          cases last
          · exact List.head?_eq_none_iff.mp hl
          · exact List.getLast?_eq_none_iff.mp hl
        subst this
        rw [hr.1]
        exact Evaluates.empty h
    · rw [e]
      exact Evaluates.noEnd h
  | quantity ho =>
    rcases ho.cases hm with ⟨w, b, rs', h, hs, hm, e⟩ | ⟨r, h, e⟩
    · rw [e]
      exact Evaluates.quantity h (hs.scaled hm)
    · rw [e]
      exact Evaluates.noQuantity h
  | magnitude hh =>
    rcases hh.cases hm with ⟨v, b, rs', h, ⟨q, F', w, rfl, hs⟩, hm, e⟩ | ⟨r, h, e⟩
    · rw [e]
      exact Evaluates.magnitude h (hs.scaled hm)
    · rw [e]
      exact Evaluates.noMagnitude h
  | @keep Φ op es _ _ _ hs =>
    obtain ⟨os, hw, hs⟩ := hs.walks (es := es.map fun e => (Φ, e)) (by simp) hm
    exact Evaluates.keep hw hs
  | @fresh Φ op es _ _ _ _ ho =>
    rcases ho.cases hm with ⟨w, b, rs', h, hs, hm, e⟩ | ⟨r, h, e⟩
    · rw [e]
      obtain ⟨os, hw, hs⟩ := hs.walks (es := es.map fun e => (Φ, e)) (by simp) hm
      exact Evaluates.fresh h hw hs
    · rw [e]
      exact Evaluates.noFresh h
  | @total Φ F ω t b _ _ hh =>
    rcases hh.cases hm with ⟨v, b', rs', h, ⟨ls, rfl, ho⟩, hm, e⟩ | ⟨r, h, e⟩
    · rw [e]
      rcases ho.cases hm with ⟨w, b'', rs'', hw, hs, hm, e⟩ | ⟨r, hw, e⟩
      · rw [e]
        obtain ⟨os, hk, hs⟩ := hs.walks (es := ls.map fun ℓ => (Φ.extend ℓ, b)) (by simp) hm
        exact Evaluates.total h hw hk hs
      · rw [e]
        exact Evaluates.noTotal h hw
    · rw [e]
      exact Evaluates.noAddends h

theorem Derives.meets {s : Site} {a : Analysis} (h : Derives P σ s a) : Meets P σ s a.outcome := by
  induction h with
  | mk hr _ ih => exact hr.meets ih

/-- The outcome of an analysis is the outcome of its term. -/
theorem Derives.evaluates {Φ : Frame} {t : Term} {a : Analysis} (h : Derives P σ (.term Φ t) a) :
    Evaluates P σ Φ t a.outcome :=
  h.meets

end Lemma.Meaning
