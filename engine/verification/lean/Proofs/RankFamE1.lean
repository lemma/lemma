module
public import Proofs.RankFamE0
public import Proofs.RankFamD0
public import Proofs.RankReads
public import Proofs.TypeSound.F_Seek
public import Proofs.PrimitiveSound

/-! Tools of the rank preservation lemmas of the seeking, folding and keyed forms: every place a step
reads is in the memo, so framed and ranked; the values that a step gives are values of the places it
reads, of the thunks of its operand, or flat. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace RankFamE

/-- A flat value has no thunk and no instance. -/
theorem valRk_flat {c : Ctx} {A : Annotations} {S : Frame → Prop} {κ : Place} :
    ∀ v : Value, v.Flat → ValRk c A S κ v
  | .bool _, _ => .bool
  | .num _, _ => .num
  | .amt _ _, _ => .amt
  | .radical _ _, _ => .radical
  | .text _, _ => .text
  | .range lo hi, h => .range (valRk_flat lo h.1) (valRk_flat hi h.2)
  | .list _, h => absurd h (by simp [Value.Flat])
  | .inst _, h => absurd h (by simp [Value.Flat])
  | .keyed _, h => absurd h (by simp [Value.Flat])

/-- The places a step reads are framed and ranked, in a memo of framed and ranked places. -/
theorem reads_framed {c : Ctx} {A : Annotations} {M : Memo} {π : Place} {rs : List Place}
    {o : Outcome} (hM : MemoR c A M) (hstep : Step c M π rs o) : ∀ r ∈ rs, FramedR c A r := by
  intro r hr
  obtain ⟨o', ho'⟩ := step_inMemo hstep r hr
  exact (hM r o' ho').1

/-- The value of a place of the memo, as the value of a place above it. -/
theorem readVal {c : Ctx} {A : Annotations} {M : Memo} {π r : Place} {v : Value}
    (hM : MemoR c A M) (hr : M r = some (.val v)) (hl : c.Lower A r π) :
    ValRk c A (FrameRk c A) π v :=
  valRk_lower hl ((rankV_iff.mp (hM r _ hr).2.2) v rfl)

/-- The value of a place of the memo, for the place itself. -/
theorem memoVal {c : Ctx} {A : Annotations} {M : Memo} {r : Place} {v : Value}
    (hM : MemoR c A M) (hr : M r = some (.val v)) : ValRk c A (FrameRk c A) r v :=
  (rankV_iff.mp (hM r _ hr).2.2) v rfl

/-- The outcome of forcing a thunk of a place `κ` below `π`, when the places read are below `π`. -/
theorem forces_val {c : Ctx} {A : Annotations} {M : Memo} {t : Thunk} {rt : List Place}
    {o : Outcome} {κ π : Place} (hM : MemoR c A M) (hf : Forces M t rt o)
    (ht : ThunkRk c A (FrameRk c A) κ t) (hκ : c.Lower A κ π) (hrt : ∀ r ∈ rt, c.Lower A r π) :
    ∀ v, o = .val v → ValRk c A (FrameRk c A) π v := by
  intro v hv
  cases hf with
  | ready =>
    cases ht with
    | ready h =>
      simp only [Outcome.val.injEq] at hv
      subst hv
      exact valRk_lower hκ h
  | pending h => exact readVal hM (by rw [← hv]; exact h) (hrt _ (by simp))

theorem finds_val {c : Ctx} {A : Annotations} {M : Memo} {op : Expr} {κ π : Place}
    (hM : MemoR c A M) (hκ : c.Lower A κ π) :
    ∀ {Φ : Frame} {cond : Expr} {k : Nat} {ts : List Thunk} {rs : List Place} {o : Outcome},
      Finds c M op Φ cond k ts rs o → (∀ t ∈ ts, ThunkRk c A (FrameRk c A) κ t) →
      (∀ r ∈ rs, c.Lower A r π) → ∀ v, o = .val v → ValRk c A (FrameRk c A) π v
  | _, _, _, _, _, _, .nil, _, _, v, hv => by simp [Ctx.raise] at hv
  | _, _, _, _, _, _, .isTrue hc hf, hts, hrs, v, hv =>
    forces_val hM hf (hts _ List.mem_cons_self) hκ
      (fun r hr => hrs r (List.mem_cons_of_mem _ hr)) v hv
  | _, _, _, _, _, _, .isFalse hc hr, hts, hrs, v, hv =>
    finds_val hM hκ hr (fun t ht => hts t (List.mem_cons_of_mem _ ht))
      (fun r hr' => hrs r (List.mem_cons_of_mem _ hr')) v hv
  | _, _, _, _, _, _, .other hc hn, _, _, v, hv => (hn v hv).elim

theorem violationOf_noValue {S : List Source} {o : Outcome} (h : violationOf S = some o) :
    o.NoValue := by
  unfold violationOf at h
  split at h
  · cases h
  · cases h
    intro v hv
    cases hv

theorem junction_val {b : Bool} {os : List Outcome} {o : Outcome} (h : junction b os = some o) :
    ∀ v, o = .val v → ∃ x : Bool, v = .bool x := by
  intro v hv
  unfold junction at h
  split_ifs at h
  · cases h; simp only [Outcome.val.injEq] at hv; exact ⟨_, hv.symm⟩
  · cases h; simp only [Outcome.val.injEq] at hv; exact ⟨_, hv.symm⟩
  · unfold Outcome.combined at h
    exact absurd hv (violationOf_noValue h v)

theorem foldOut_val {c : Ctx} {Φ : Frame} {op : Op} :
    ∀ (vs : List Value) (acc v : Value), foldOut c Φ op acc vs = some (.val v) →
      v = acc ∨ v.Flat
  | [], acc, v, h => by
    simp only [foldOut, Option.some.injEq, Outcome.val.injEq] at h
    exact Or.inl h.symm
  | x :: vs, acc, v, h => by
    unfold foldOut at h
    split at h
    · rename_i r hres
      rcases foldOut_val vs r v h with rfl | hf
      · exact Or.inr (primitiveFlat_flat _ _ _ _ hres)
      · exact Or.inr hf
    · simp [Ctx.raise] at h
    · simp at h

theorem sumOut_val {c : Ctx} {Φ : Frame} {ty : Elem} {vs : List Value} {v : Value}
    (h : sumOut c Φ ty vs = some (.val v)) : v.Flat := by
  unfold sumOut at h
  rcases hz : zeroOf ty with _ | z
  · simp [hz] at h
  · rw [hz] at h
    simp only [Option.bind_some] at h
    have hzf : z.Flat := by
      cases ty with
      | number => simp only [zeroOf, Option.some.injEq] at hz; subst hz; trivial
      | measure m =>
        cases m <;> simp only [zeroOf, Option.some.injEq] at hz <;> subst hz <;> trivial
      | _ => simp [zeroOf] at hz
    rcases foldOut_val vs z v h with rfl | hf
    · exact hzf
    · exact hf

theorem productOut_val {c : Ctx} {Φ : Frame} {vs : List Value} {v : Value}
    (h : productOut c Φ vs = some (.val v)) : (∃ x ∈ vs, v = x) ∨ v.Flat := by
  cases vs with
  | nil => simp [productOut, Ctx.raise] at h
  | cons x xs =>
    simp only [productOut] at h
    rcases foldOut_val xs x v h with rfl | hf
    · exact Or.inl ⟨_, List.mem_cons_self, rfl⟩
    · exact Or.inr hf

theorem gets_mem {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    ∀ o ∈ os, ∃ r ∈ ps, M r = some o := by
  induction h with
  | nil => simp
  | cons hm _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact ⟨_, List.mem_cons_self, hm⟩
    · obtain ⟨r, hr, hr'⟩ := ih o ho
      exact ⟨r, List.mem_cons_of_mem _ hr, hr'⟩

theorem mapM_value_mem {os : List Outcome} {vs : List Value}
    (h : os.mapM Outcome.value? = some vs) : ∀ v ∈ vs, Outcome.val v ∈ os := by
  intro v hv
  obtain ⟨k, hk, hf⟩ := List.mapM_option_mem h hv
  cases k with
  | val x =>
    simp only [Outcome.value?, Option.some.injEq] at hf
    subst hf
    exact hk
  | violation => simp [Outcome.value?] at hf

/-- The values that a strict operator is applied to are values of the places it reads. -/
theorem strict_vals {c : Ctx} {A : Annotations} {M : Memo} {π : Place} {ps rs : List Place}
    {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome} (hM : MemoR c A M)
    (hg : Gets M ps os) (hps : ∀ r ∈ ps, r ∈ rs) (hlow : ∀ r ∈ rs, c.Lower A r π)
    (ho : strict os f = some o) :
    (∃ S hS, o = .violation S hS) ∨ ∃ vs, f vs = some o ∧
      ∀ x ∈ vs, ValRk c A (FrameRk c A) π x := by
  rcases FSeek.strict_cases ho with h | ⟨vs, hvs, hf⟩
  · exact Or.inl h
  · refine Or.inr ⟨vs, hf, fun x hx => ?_⟩
    obtain ⟨r, hr, hm⟩ := gets_mem hg _ (mapM_value_mem hvs x hx)
    exact readVal hM hm (hlow r (hps r hr))

end RankFamE

end Lemma.Ir
