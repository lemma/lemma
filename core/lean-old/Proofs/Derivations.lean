import Specification.Analysis
import Proofs.Meaning

/-! The derivations of `Specification/Analysis.lean` (`CORE.md` 10). A site has at most one outcome, and
one reading; and the outcome of a term that is derived is the one it evaluates to. -/

namespace Lemma.Meaning

variable {P : Program} {σ : Request}

/-! ## A site has at most one outcome -/

/-- Reads of one site have one outcome. -/
def Agree (rs rs' : List Read) : Prop :=
  ∀ r ∈ rs, ∀ r' ∈ rs', r.site = r'.site → r.outcome = r'.outcome

theorem Agree.head {s : Site} {o o' : Outcome} {rs rs' : List Read}
    (h : Agree (⟨s, o⟩ :: rs) (⟨s, o'⟩ :: rs')) : o = o' :=
  h _ List.mem_cons_self _ List.mem_cons_self rfl

theorem Agree.tail {r r' : Read} {rs rs' : List Read} (h : Agree (r :: rs) (r' :: rs')) :
    Agree rs rs' :=
  fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)

theorem Agree.parts {l₁ l₂ l₁' l₂' : List Read} (h : Agree (l₁ ++ l₂) (l₁' ++ l₂')) :
    Agree l₁ l₁' ∧ Agree l₂ l₂' :=
  ⟨fun x hx y hy => h x (List.mem_append_left _ hx) y (List.mem_append_left _ hy),
    fun x hx y hy => h x (List.mem_append_right _ hx) y (List.mem_append_right _ hy)⟩

/-- Of reads that agree there is one, with one outcome. -/
def Determined (R : Outcome → List Read → Prop) : Prop :=
  ∀ {o o' : Outcome} {rs rs' : List Read}, R o rs → R o' rs' → Agree rs rs' → o = o' ∧ rs = rs'

theorem Walk.agree {stops : Outcome → Prop} {ss : List Site} {rs : List Read}
    (h : Walk stops ss rs) : ∀ {rs' : List Read}, Walk stops ss rs' → Agree rs rs' → rs = rs' := by
  induction h with
  | done => intro rs' h' _; cases h'; rfl
  | stop hs =>
    intro rs' h' ag
    cases h' with
    | stop _ => cases ag.head; rfl
    | go hs' _ => cases ag.head; exact absurd hs hs'
  | go hs _ ih =>
    intro rs' h' ag
    cases h' with
    | stop hs' => cases ag.head; exact absurd hs' hs
    | go _ hw => cases ag.head; rw [ih hw ag.tail]

theorem Strictly.determined {ss : List Site} {f : List Value → Option Outcome} :
    Determined (Strictly ss f) := by
  intro o o' rs rs' h h' ag
  cases h with
  | mk hw ho =>
    cases h' with
    | mk hw' ho' =>
      cases hw.agree hw' ag
      exact ⟨ho.unique ho', rfl⟩

theorem Joined.determined {β : Bool} {ss : List Site} : Determined (Joined β ss) := by
  intro o o' rs rs' h h' ag
  cases h with
  | mk hw _ ho =>
    cases h' with
    | mk hw' _ ho' =>
      cases hw.agree hw' ag
      exact ⟨ho.unique ho', rfl⟩

theorem Headed.determined {s : Site} {rest : Value → Outcome → List Read → Prop}
    (hd : ∀ v, Determined (rest v)) : Determined (Headed s rest) := by
  intro o o' rs rs' h h' ag
  cases h with
  | value hr =>
    cases h' with
    | value hr' =>
      cases ag.head
      obtain ⟨rfl, rfl⟩ := hd _ hr hr' ag.tail
      exact ⟨rfl, rfl⟩
    | without hn => cases ag.head; exact absurd rfl (hn _)
  | without hn =>
    cases h' with
    | value _ => cases ag.head; exact absurd rfl (hn _)
    | without _ => cases ag.head; exact ⟨rfl, rfl⟩

theorem Chosen.determined {last : Outcome → List Read → Prop} (hd : Determined last)
    {cs : List (Site × Site)} : Determined (Chosen last cs) := by
  intro o o' rs rs' h
  induction h generalizing o' rs' with
  | last hl => intro h' ag; cases h' with | last hl' => exact hd hl hl' ag
  | yes =>
    intro h' ag
    cases h' with
    | yes => cases ag.tail.head; exact ⟨rfl, rfl⟩
    | no _ => cases ag.head
    | stops hn => cases ag.head; exact absurd rfl (hn _)
  | no _ ih =>
    intro h' ag
    cases h' with
    | yes => cases ag.head
    | no hr =>
      obtain ⟨rfl, rfl⟩ := ih hr ag.tail
      exact ⟨rfl, rfl⟩
    | stops hn => cases ag.head; exact absurd rfl (hn _)
  | stops hn =>
    intro h' ag
    cases h' with
    | yes => cases ag.head; exact absurd rfl (hn _)
    | no _ => cases ag.head; exact absurd rfl (hn _)
    | stops _ => cases ag.head; exact ⟨rfl, rfl⟩

theorem Follows.determined {s : Site} : Determined (Follows s) := by
  intro o o' rs rs' h h' ag
  cases h
  cases h'
  cases ag.head
  exact ⟨rfl, rfl⟩

theorem Forced.determined {ℓ : Thunk} : Determined (Forced ℓ) := by
  intro o o' rs rs' h h' ag
  cases h with
  | ready => cases h'; exact ⟨rfl, rfl⟩
  | term => cases h'; cases ag.head; exact ⟨rfl, rfl⟩

theorem ForcedAll.determined {ℓs : List Thunk} {os : List Outcome} {rs : List Read}
    (h : ForcedAll ℓs os rs) : ∀ {os' : List Outcome} {rs' : List Read}, ForcedAll ℓs os' rs' →
      Agree rs rs' → os = os' ∧ rs = rs' := by
  induction h with
  | done => intro os' rs' h' _; cases h'; exact ⟨rfl, rfl⟩
  | stop hf =>
    intro os' rs' h' ag
    cases h' with
    | stop hf' =>
      obtain ⟨e, rfl⟩ := Forced.determined hf hf' ag
      cases e
      exact ⟨rfl, rfl⟩
    | go hn hf' _ =>
      obtain ⟨e, -⟩ :=
        Forced.determined hf hf' fun x hx y hy => ag x hx y (List.mem_append_left _ hy)
      exact absurd ⟨_, e.symm⟩ hn
  | go hn hf _ ih =>
    intro os' rs' h' ag
    cases h' with
    | stop hf' =>
      obtain ⟨e, -⟩ :=
        Forced.determined hf hf' fun x hx y hy => ag x (List.mem_append_left _ hx) y hy
      exact absurd ⟨_, e⟩ hn
    | go _ hf' ha =>
      obtain ⟨rfl, rfl⟩ := Forced.determined hf hf' ag.parts.1
      obtain ⟨rfl, rfl⟩ := ih ha ag.parts.2
      exact ⟨rfl, rfl⟩

theorem Sized.determined {F : Nat} {W : List (Nat × Thunk)} {us : List Nat}
    {f : (Nat → Except Cause ℚ) → Option Outcome} : Determined (Sized P F W us f) := by
  intro o o' rs rs' h h' ag
  cases h with
  | unowned hℓ hf hs =>
    cases h' with
    | unowned hℓ' hf' hs' =>
      cases hℓ.symm.trans hℓ'
      obtain ⟨rfl, rfl⟩ := hf.determined hf' ag
      exact ⟨hs.unique hs', rfl⟩
    | scales hℓ' hf' _ _ =>
      cases hℓ.symm.trans hℓ'
      obtain ⟨rfl, -⟩ :=
        hf.determined hf' fun x hx y hy => ag x hx y (List.mem_append_left _ hy)
      exact (no_values_unread hs).elim
  | scales hℓ hf ht hs =>
    cases h' with
    | unowned hℓ' hf' hs' =>
      cases hℓ.symm.trans hℓ'
      obtain ⟨rfl, -⟩ :=
        hf.determined hf' fun x hx y hy => ag x (List.mem_append_left _ hx) y hy
      exact (no_values_unread hs').elim
    | scales hℓ' hf' ht' hs' =>
      cases hℓ.symm.trans hℓ'
      obtain ⟨e, rfl⟩ := hf.determined hf' ag.parts.1
      obtain rfl := (List.map_inj_right fun a b hab =>
        Value.instance.inj (Outcome.value.inj hab)).mp e
      cases ht.symm.trans ht'
      obtain ⟨rfl, rfl⟩ := Strictly.determined hs hs' ag.parts.2
      exact ⟨rfl, rfl⟩

theorem Gives'.determined {i : Instance} {x : Nat} {p : Parameter} {f f' : Nat → Outcome}
    {o o' : Outcome} {rs rs' : List Read} (h : Gives' σ i x p f o rs) (h' : Gives' σ i x p f' o' rs')
    (ag : Agree rs rs') : f = f' ∧ o = o' ∧ rs = rs' := by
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
  intro o o' rs rs' h h' ag
  cases h with
  | plain hg hm _ ho =>
    cases h' with
    | plain hg' _ _ ho' =>
      cases hg.symm.trans hg'
      cases ho.symm.trans ho'
      exact ⟨rfl, rfl⟩
    | measures _ _ hm' => cases hm.symm.trans hm'
    | rows hg' => cases hg.symm.trans hg'; cases ho
    | invalid hg' => cases hg.symm.trans hg'; cases ho
    | noElements hg' => cases hg.symm.trans hg'
    | nothing hg' => cases hg.symm.trans hg'
  | measures hg hi hm hr =>
    cases h' with
    | plain _ hm' => cases hm.symm.trans hm'
    | measures hg' _ hm' hr' =>
      cases hg.symm.trans hg'
      cases hm.symm.trans hm'
      exact Sized.determined hr hr' ag
    | rows _ _ hm' => cases hm.symm.trans hm'
    | invalid hg' => cases hg.symm.trans hg'; cases hi
    | noElements hg' => cases hg.symm.trans hg'
    | nothing hg' => cases hg.symm.trans hg'
  | rows hg hd hm =>
    cases h' with
    | plain hg' _ _ ho' => cases hg.symm.trans hg'; cases ho'
    | measures _ _ hm' => cases hm.symm.trans hm'
    | rows hg' hd' _ => cases hg.symm.trans hg'; cases hd.symm.trans hd'; exact ⟨rfl, rfl⟩
    | invalid hg' => cases hg.symm.trans hg'
    | noElements hg' => cases hg.symm.trans hg'
    | nothing hg' => cases hg.symm.trans hg'
  | invalid hg =>
    cases h' with
    | plain hg' _ _ ho' => cases hg.symm.trans hg'; cases ho'
    | measures hg' hi' => cases hg.symm.trans hg'; cases hi'
    | rows hg' => cases hg.symm.trans hg'
    | invalid _ => exact ⟨rfl, rfl⟩
    | noElements hg' => cases hg.symm.trans hg'
    | nothing hg' => cases hg.symm.trans hg'
  | noElements hg hl =>
    cases h' with
    | plain hg' => cases hg.symm.trans hg'
    | measures hg' => cases hg.symm.trans hg'
    | rows hg' => cases hg.symm.trans hg'
    | invalid hg' => cases hg.symm.trans hg'
    | noElements _ _ => exact ⟨rfl, rfl⟩
    | nothing _ hl' => cases hl.symm.trans hl'
  | nothing hg hl =>
    cases h' with
    | plain hg' => cases hg.symm.trans hg'
    | measures hg' => cases hg.symm.trans hg'
    | rows hg' => cases hg.symm.trans hg'
    | invalid hg' => cases hg.symm.trans hg'
    | noElements _ hl' => cases hl.symm.trans hl'
    | nothing _ _ => exact ⟨rfl, rfl⟩

theorem Checked.determined {i : Instance} {f : Nat → Outcome} {v : Value} {cs : List Predicate}
    {os : List Outcome} {rs : List Read} (h : Checked i f v cs os rs) :
    ∀ {os' : List Outcome} {rs' : List Read}, Checked i f v cs os' rs' → Agree rs rs' →
      os = os' ∧ rs = rs' := by
  induction h with
  | done => intro os' rs' h' _; cases h'; exact ⟨rfl, rfl⟩
  | stop hs =>
    intro os' rs' h' ag
    cases h' with
    | stop _ => cases ag.head; exact ⟨rfl, rfl⟩
    | go hs' _ => cases ag.head; exact absurd hs hs'
  | go hs _ ih =>
    intro os' rs' h' ag
    cases h' with
    | stop hs' => cases ag.head; exact absurd hs' hs
    | go _ hc =>
      cases ag.head
      obtain ⟨rfl, rfl⟩ := ih hc ag.tail
      exact ⟨rfl, rfl⟩

theorem Refined.determined {i : Instance} {f : Nat → Outcome} {cs : List Predicate} {v : Value} :
    Determined (Refined i f cs v) := by
  intro o o' rs rs' h h' ag
  cases h with
  | mk hc hs =>
    cases h' with
    | mk hc' hs' =>
      obtain ⟨rfl, rfl⟩ := hc.determined hc' ag
      exact ⟨hs.unique hs', rfl⟩

theorem Each'.determined {Φ : Frame} {b : Term} {ls : List Thunk} {op : ListOperator} :
    Determined (Each' P Φ b ls op) := by
  intro o o' rs rs' h h' ag
  have none : Determined fun o rs => o = .veto .noMatch ∧ rs = ([] : List Read) := by
    rintro o o' rs rs' ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ _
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
  intro o o' rs rs' h h' ag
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
  | veto => cases h'; exact ⟨rfl, rfl⟩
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
    | refined hD' hp' hg' hn' _ =>
      cases hD.symm.trans hD'
      cases hp.symm.trans hp'
      obtain ⟨_, rfl, _⟩ := hg.determined hg' (fun x hx y hy => ag x hx y (List.mem_append_left _ hy))
      rcases hn with hn | hn
      · exact absurd rfl (hn _)
      · exact absurd hn hn'
  | refined hD hp hg hn hr =>
    cases h' with
    | parameter hD' hp' hg' hn' =>
      cases hD.symm.trans hD'
      cases hp.symm.trans hp'
      obtain ⟨_, rfl, _⟩ := hg.determined hg' (fun x hx y hy => ag x (List.mem_append_left _ hx) y hy)
      rcases hn' with hn' | hn'
      · exact absurd rfl (hn' _)
      · exact absurd hn' hn
    | refined hD' hp' hg' hn' hr' =>
      cases hD.symm.trans hD'
      cases hp.symm.trans hp'
      obtain ⟨rfl, e, rfl⟩ := hg.determined hg' ag.parts.1
      cases e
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
      rintro o o' rs rs' ⟨i, s, rfl, hs, rfl⟩ ⟨i', s', e, hs', rfl⟩ ag
      cases e
      cases hs.symm.trans hs'
      cases ag.head
      exact ⟨rfl, rfl⟩
  | primitive hs => cases h' with | primitive hs' => exact Strictly.determined hs hs' ag
  | junction hj => cases h' with | junction hj' => exact Joined.determined hj hj' ag
  | choose hc =>
    cases h' with | choose hc' => exact Chosen.determined Follows.determined hc hc' ag
  | probe => cases h' with | probe => cases ag.head; exact ⟨rfl, rfl⟩
  | each hh =>
    cases h' with
    | each hh' =>
      refine Headed.determined (fun v => ?_) hh hh' ag
      rintro o o' rs rs' ⟨ls, rfl, h⟩ ⟨ls', e, h'⟩ ag
      cases e
      exact Each'.determined h h' ag
  | «end» hh =>
    cases h' with
    | «end» hh' =>
      refine Headed.determined (fun v => ?_) hh hh' ag
      rintro o o' rs rs' ⟨ls, rfl, h⟩ ⟨ls', e, h'⟩ ag
      cases e
      split at h
      · rename_i e
        simp only [e] at h'
        exact Forced.determined h h' ag
      · rename_i e
        simp only [e] at h'
        exact ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩
  | quantity hs => cases h' with | quantity hs' => exact Sized.determined hs hs' ag
  | magnitude hh =>
    cases h' with
    | magnitude hh' =>
      refine Headed.determined (fun v => ?_) hh hh' ag
      rintro o o' rs rs' ⟨q, X, W, rfl, h⟩ ⟨q', X', W', e, h'⟩ ag
      cases e
      exact Sized.determined h h' ag
  | measured hs => cases h' with | measured hs' => exact Strictly.determined hs hs' ag
  | total hh =>
    cases h' with
    | total hh' =>
      refine Headed.determined (fun v => ?_) hh hh' ag
      rintro o o' rs rs' ⟨ls, rfl, h⟩ ⟨ls', e, h'⟩ ag
      cases e
      exact Strictly.determined h h' ag

/-- A site has at most one outcome. -/
theorem Derives.unique {s : Site} {o o' : Outcome} (h : Derives P σ s o) (h' : Derives P σ s o') :
    o = o' := by
  induction h generalizing o' with
  | mk hr _ ih =>
    cases h' with
    | mk hr' hd' =>
      refine (Rule.determined hr hr' fun r hm r' hm' e => ?_).1
      exact ih r hm (e ▸ hd' r' hm')

/-! ## The outcome of a derivation -/

variable (P σ) in
/-- The place of a site has an outcome. -/
def Meets : Site → Outcome → Prop
  | .term Φ t, o => Evaluates P σ Φ t o
  | .parameter i x, o => ∀ Φ : Frame, Φ.inst = some i → Evaluates P σ Φ (.parameter x) o
  | .given i x, o => ∀ D p, P.definitionOf i = some D → D.parameters[x]? = some p →
    i.argument x = none →
    (∀ g, σ (i.path ++ [.label p.label]) = some g →
      Gives P σ i x p (ofData (i.path ++ [.label p.label])) o) ∧
    (σ (i.path ++ [.label p.label]) = none → p.default = none → Gives P σ i x p ofProgram o)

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
/-- The places of reads have their outcomes. -/
def AllMeet (rs : List Read) : Prop := ∀ r ∈ rs, Meets P σ r.site r.outcome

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

theorem AllMeet.head {s : Site} {o : Outcome} {rs : List Read}
    (h : AllMeet P σ (⟨s, o⟩ :: rs)) : Meets P σ s o := h _ List.mem_cons_self

theorem AllMeet.tail {r : Read} {rs : List Read} (h : AllMeet P σ (r :: rs)) : AllMeet P σ rs :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem AllMeet.left {l₁ l₂ : List Read} (h : AllMeet P σ (l₁ ++ l₂)) : AllMeet P σ l₁ :=
  fun x hx => h x (List.mem_append_left _ hx)

theorem AllMeet.right {l₁ l₂ : List Read} (h : AllMeet P σ (l₁ ++ l₂)) : AllMeet P σ l₂ :=
  fun x hx => h x (List.mem_append_right _ hx)

theorem Walk.walks : ∀ {es : List (Frame × Term)} {rs : List Read},
    Walk Outcome.IsVeto (es.map fun e => .term e.1 e.2) rs → AllMeet P σ rs →
      Walks P σ es (outcomes rs)
  | [], _, h, _ => by cases h; exact .done
  | (Φ, t) :: es, _, h, hm => by
    cases h with
    | stop hs =>
      obtain ⟨m, rfl⟩ := hs
      exact .stops hm.head
    | @go _ _ o rs hs hw =>
      have hw := Walk.walks hw hm.tail
      cases o with
      | value v => exact .goes hm.head hw
      | veto m => exact absurd ⟨m, rfl⟩ hs
      | waits N => exact .waits hm.head hw

theorem Strictly.walks {es : List (Frame × Term)} {ss : List Site}
    {f : List Value → Option Outcome} {o : Outcome} {rs : List Read} (h : Strictly ss f o rs)
    (hs : ss = es.map fun e => .term e.1 e.2) (hm : AllMeet P σ rs) :
    ∃ os, Walks P σ es os ∧ Strict f os o := by
  subst hs
  cases h with
  | mk hw ho => exact ⟨_, hw.walks hm, ho⟩

theorem Walk.joins {β : Bool} : ∀ {es : List (Frame × Term)} {rs : List Read},
    Walk (· = .value (.boolean β)) (es.map fun e => .term e.1 e.2) rs → AllMeet P σ rs →
      (∀ r ∈ rs, r.outcome.Boolean) → Joins P σ β es (outcomes rs)
  | [], _, h, _, _ => by cases h; exact .ended
  | (Φ, t) :: es, _, h, hm, hb => by
    cases h with
    | stop hs =>
      subst hs
      exact .absorbs hm.head
    | @go _ _ o rs hs hw =>
      have hj := Walk.joins hw hm.tail fun r hr => hb r (List.mem_cons_of_mem _ hr)
      cases o with
      | value v =>
        obtain ⟨b, rfl⟩ := hb _ List.mem_cons_self v rfl
        have hn : b = !β := by
          cases b <;> cases β <;> first | rfl | exact absurd rfl hs
        subst hn
        exact .passes hm.head hj
      | veto m => exact .without hm.head (fun v e => by cases e) hj
      | waits N => exact .without hm.head (fun v e => by cases e) hj

theorem Joined.joins {β : Bool} {es : List (Frame × Term)} {ss : List Site} {o : Outcome}
    {rs : List Read} (h : Joined β ss o rs) (hs : ss = es.map fun e => .term e.1 e.2)
    (hm : AllMeet P σ rs) : ∃ os, Joins P σ β es os ∧ Junction β os o := by
  subst hs
  cases h with
  | mk hw hb ho => exact ⟨_, hw.joins hm hb, ho⟩

theorem Chosen.chooses {Φ : Frame} {d : Term} : ∀ {bs : List (Term × Term)} {o : Outcome}
    {rs : List Read}, Chosen (Follows (.term Φ d)) (bs.map fun b => (.term Φ b.1, .term Φ b.2)) o rs →
      AllMeet P σ rs → Chooses P σ Φ bs d o
  | [], _, _, h, hm => by
    cases h with
    | last h => cases h; exact .otherwise hm.head
  | (c, b) :: bs, _, _, h, hm => by
    cases h with
    | yes => exact .yes hm.head hm.tail.head
    | no hr => exact .no hm.head (Chosen.chooses hr hm.tail)
    | stops hn => exact .stops hm.head hn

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

theorem Chosen.finds {Φ : Frame} {b : Term} : ∀ {ls : List Thunk} {o : Outcome}
    {rs : List Read}, Chosen (fun o rs => o = .veto .noMatch ∧ rs = [])
        (ls.map fun ℓ => (.term (Φ.extend ℓ) b, .term (Φ.extend ℓ) (.binder Φ.bound.length))) o rs →
      AllMeet P σ rs → Finds P σ (ls.map fun ℓ => (Φ.extend ℓ, b, ℓ)) o
  | [], _, _, h, _ => by
    cases h with
    | last h => rw [h.1]; exact .nowhere
  | ℓ :: ls, _, _, h, hm => by
    cases h with
    | yes => exact .here hm.head (forces_extend hm.tail.head)
    | no hr => exact .later hm.head (Chosen.finds hr hm.tail)
    | stops hn => exact .stops hm.head hn

theorem Forced.forces {ℓ : Thunk} {o : Outcome} {rs : List Read} (h : Forced ℓ o rs)
    (hm : AllMeet P σ rs) : Forces P σ ℓ o := by
  cases h with
  | ready => exact .ready
  | term => exact .term hm.head

theorem Headed.cases {s : Site} {rest : Value → Outcome → List Read → Prop} {o : Outcome}
    {rs : List Read} (h : Headed s rest o rs) (hm : AllMeet P σ rs) :
    (∃ v rs', Meets P σ s (.value v) ∧ rest v o rs' ∧ AllMeet P σ rs') ∨
      (Meets P σ s o ∧ o.NoValue) := by
  cases h with
  | value hr => exact .inl ⟨_, _, hm.head, hr, hm.tail⟩
  | without hn => exact .inr ⟨hm.head, hn⟩

theorem ForcedAll.forcings {ℓs : List Thunk} {os : List Outcome} {rs : List Read}
    (h : ForcedAll ℓs os rs) (hm : AllMeet P σ rs) : Forcings P σ ℓs os := by
  induction h with
  | done => exact .done
  | stop hf => exact .stops (hf.forces hm)
  | @go ℓ ℓs o os rs rs' hn hf _ ih =>
    have hf := hf.forces hm.left
    have ih := ih hm.right
    cases o with
    | value v => exact .goes hf ih
    | veto m => exact absurd ⟨m, rfl⟩ hn
    | waits N => exact .waits hf ih

theorem Sized.scaled {F : Nat} {W : List (Nat × Thunk)} {us : List Nat}
    {f : (Nat → Except Cause ℚ) → Option Outcome} {o : Outcome} {rs : List Read}
    (h : Sized P F W us f o rs) (hm : AllMeet P σ rs) : Scaled P σ F W us f o := by
  cases h with
  | unowned hℓ hf hs => exact .unowned hℓ (hf.forcings hm) hs
  | @scales _ _ ts _ _ _ hℓ hf ht hs =>
    obtain ⟨os, hw, hs⟩ := hs.walks (es := ts) rfl hm.right
    exact .scales hℓ (hf.forcings hm.left) ht hw hs

theorem Gives'.gives {i : Instance} {D : Definition} {x : Nat} {p : Parameter} {f : Nat → Outcome}
    {o : Outcome} {rs : List Read} (h : Gives' σ i x p f o rs) (hD : P.definitionOf i = some D)
    (hp : D.parameters[x]? = some p) (hm : AllMeet P σ rs) : Gives P σ i x p f o := by
  cases h with
  | argument ha => exact .argument ha hm.head
  | request ha hg => exact (hm.head D p hD hp ha).1 _ hg
  | default ha hg hd => exact .default ha hg hd hm.head
  | nothing ha hg hd => exact (hm.head D p hD hp ha).2 hg hd

theorem Provides.gives {i : Instance} {x : Nat} {p : Parameter} {o : Outcome} {rs : List Read}
    (h : Provides P σ i p o rs) (hm : AllMeet P σ rs) (ha : i.argument x = none) :
    (∀ g, σ (i.path ++ [.label p.label]) = some g →
      Gives P σ i x p (ofData (i.path ++ [.label p.label])) o) ∧
    (σ (i.path ++ [.label p.label]) = none → p.default = none →
      Gives P σ i x p ofProgram o) := by
  cases h with
  | plain hg hp hu ho => exact ⟨fun _ _ => .request ha hg hp hu ho, fun e => by cases hg.symm.trans e⟩
  | measures hg hi hp hr =>
    exact ⟨fun _ _ => .measures ha hg hi hp (hr.scaled hm), fun e => by cases hg.symm.trans e⟩
  | rows hg hd hp => exact ⟨fun _ _ => .rows ha hg hd hp, fun e => by cases hg.symm.trans e⟩
  | invalid hg => exact ⟨fun _ _ => .invalid ha hg, fun e => by cases hg.symm.trans e⟩
  | noElements hg hl =>
    exact ⟨fun _ e => (by cases hg.symm.trans e), fun _ hd => .noElements ha hg hd hl⟩
  | nothing hg hl =>
    exact ⟨fun _ e => (by cases hg.symm.trans e), fun _ hd => .nothing ha hg hd hl⟩

theorem Checked.checks {i : Instance} {f : Nat → Outcome} {v : Value} {cs : List Predicate}
    {os : List Outcome} {rs : List Read} (h : Checked i f v cs os rs) (hm : AllMeet P σ rs) :
    Checks P σ i f v cs os := by
  induction h with
  | done => exact .all
  | stop hs =>
    obtain ⟨m, e⟩ := hs
    rw [e]
    exact .fails hm.head e
  | @go c cs o os rs hs _ ih =>
    have ih := ih hm.tail
    cases e : check f c.message o with
    | value w => exact .holds hm.head e ih
    | veto m => exact absurd ⟨m, e⟩ hs
    | waits N => exact .waits hm.head e ih

theorem Refined.refines {i : Instance} {f : Nat → Outcome} {cs : List Predicate} {v : Value}
    {o : Outcome} {rs : List Read} (h : Refined i f cs v o rs) (hm : AllMeet P σ rs) :
    Refines P σ i f cs (.value v) o := by
  cases h with
  | mk hc hs => exact .value (hc.checks hm) hs

theorem Each'.evaluates {Φ : Frame} {e b : Term} {ls : List Thunk} {op : ListOperator} {o : Outcome}
    {rs : List Read} (h : Each' P Φ b ls op o rs) (hm : AllMeet P σ rs)
    (he : Evaluates P σ Φ e (.value (.list ls))) : Evaluates P σ Φ (.each op e b) o := by
  cases h with
  | map => exact .map he
  | collect ho hs =>
    obtain ⟨os, hw, hs⟩ := hs.walks (es := ls.map fun ℓ => (Φ.extend ℓ, b)) (by simp) hm
    exact .collect ho he hw hs
  | find hc => exact .find he (hc.finds hm)
  | quantifier hj =>
    obtain ⟨os, hj, ho⟩ := hj.joins (es := ls.map fun ℓ => (Φ.extend ℓ, b)) (by simp) hm
    exact .quantifier he hj ho

theorem Rule.meets {s : Site} {o : Outcome} {rs : List Read} (h : Rule P σ s o rs)
    (hm : AllMeet P σ rs) : Meets P σ s o := by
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
  | veto => exact Evaluates.veto
  | binder hk hf => exact Evaluates.binder hk (hf.forces hm)
  | read hi => exact hm.head _ hi
  | result hi hD hr => exact Evaluates.result hi hD hr hm.head
  | implicit hb => exact Evaluates.implicit hb hm.head
  | rootBinding hb ht => exact Evaluates.rootBinding hb ht hm.head
  | parameter hD hp hg hn =>
    intro Φ hi
    refine Evaluates.parameter hi hD hp (hg.gives hD hp hm) ?_
    rcases hn with hn | hn
    · exact .without hn
    rw [hn]
    cases o with
    | value v => exact .value .all (.value (vs := []) rfl)
    | veto m => exact .without fun v e => by cases e
    | waits N => exact .without fun v e => by cases e
  | refined hD hp hg _ hr =>
    intro Φ hi
    exact Evaluates.parameter hi hD hp (hg.gives hD hp hm.left) (hr.refines hm.right)
  | «given» hD hp hr =>
    intro D' p' hD' hp' ha
    cases hD.symm.trans hD'
    cases hp.symm.trans hp'
    exact hr.gives hm ha
  | project hh =>
    rcases hh.cases hm with ⟨v, rs', h, ⟨i, s, rfl, hs, rfl⟩, hm⟩ | ⟨h, hn⟩
    · obtain ⟨D, t, hD, ht, he⟩ := field_meets hs hm.head
      exact Evaluates.project h hD ht he
    · exact Evaluates.noInstance h hn
  | @primitive Φ op es _ _ hs =>
    obtain ⟨os, hw, hs⟩ := hs.walks (es := es.map fun e => (Φ, e)) (by simp) hm
    exact Evaluates.primitive hw hs
  | @junction Φ β es _ _ hj =>
    obtain ⟨os, hj, ho⟩ := hj.joins (es := es.map fun e => (Φ, e)) (by simp) hm
    exact Evaluates.junction hj ho
  | choose hc =>
    rw [← List.map_reverse] at hc
    exact Evaluates.choose (hc.chooses hm)
  | @probe Φ e o =>
    cases o with
    | value v => exact Evaluates.isValue hm.head
    | veto m => exact Evaluates.isVeto hm.head
    | waits N => exact Evaluates.isWaits hm.head
  | each hh =>
    rcases hh.cases hm with ⟨v, rs', h, ⟨ls, rfl, hr⟩, hm⟩ | ⟨h, hn⟩
    · exact hr.evaluates hm h
    · exact Evaluates.noList h hn
  | @«end» Φ last t _ _ hh =>
    rcases hh.cases hm with ⟨v, rs', h, ⟨ls, rfl, hr⟩, hm⟩ | ⟨h, hn⟩
    · split at hr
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
    · exact Evaluates.noEnd h hn
  | quantity hs => exact Evaluates.quantity (hs.scaled hm)
  | magnitude hh =>
    rcases hh.cases hm with ⟨v, rs', h, ⟨q, X, W, rfl, hs⟩, hm⟩ | ⟨h, hn⟩
    · exact Evaluates.magnitude h (hs.scaled hm)
    · exact Evaluates.noMagnitude h hn
  | @measured Φ op es _ _ _ _ hs =>
    obtain ⟨os, hw, hs⟩ := hs.walks (es := es.map fun e => (Φ, e)) (by simp) hm
    exact Evaluates.measured hw hs
  | @total Φ F η t b _ _ hh =>
    rcases hh.cases hm with ⟨v, rs', h, ⟨ls, rfl, hs⟩, hm⟩ | ⟨h, hn⟩
    · obtain ⟨os, hk, hs⟩ := hs.walks (es := ls.map fun ℓ => (Φ.extend ℓ, b)) (by simp) hm
      exact Evaluates.total h hk hs
    · exact Evaluates.noAddends h hn

theorem Derives.meets {s : Site} {o : Outcome} (h : Derives P σ s o) : Meets P σ s o := by
  induction h with
  | mk hr _ ih => exact hr.meets ih

/-- The outcome that a term derives is the one it evaluates to. -/
theorem Derives.evaluates {Φ : Frame} {t : Term} {o : Outcome} (h : Derives P σ (.term Φ t) o) :
    Evaluates P σ Φ t o :=
  h.meets

end Lemma.Meaning
