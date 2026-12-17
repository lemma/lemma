module
public import Proofs.SourcesStated

/-! A violation that a rule raises has one source (`Ctx.raise`): the requirement that fails on
the values a rule read is one, for every expression but `unique`, `index` and a `given` that a request
supplies. -/

@[expose] public section

namespace Lemma.Ir

theorem vals_inj {vs vs' : List Value} (h : vs.map Outcome.val = vs'.map Outcome.val) : vs = vs' :=
  List.map_injective_iff.mpr (fun _ _ h => Outcome.val.inj h) h

theorem Gets.vals {M : Memo} {ps : List Place} {vs vs' : List Value}
    (h : Gets M ps (vs.map Outcome.val)) (h' : Gets M ps (vs'.map Outcome.val)) : vs = vs' :=
  vals_inj ((Gets.det (Memo.Agree.refl M) h h'))

theorem ScaleFailure.det {n vs count ks e e'} (h : ScaleFailure n vs count ks e)
    (h' : ScaleFailure n vs count ks e') : e = e' := by
  cases h <;> cases h' <;> grind

theorem FoldFails.det {δ : Precision} {op : Op} {a : Value} {vs : List Value} {r r' : Requirement}
    (h : FoldFails δ op a vs r) (h' : FoldFails δ op a vs r') : r = r' := by
  induction h generalizing r' with
  | stop h1 =>
    cases h' with
    | stop h2 => rw [h1] at h2; cases h2; rfl
    | next h2 _ => rw [h1] at h2; cases h2
  | next h1 _ ih =>
    cases h' with
    | stop h2 => rw [h1] at h2; cases h2
    | next h2 h3 => rw [h1] at h2; cases h2; exact ih h3

/-- The requirement that fails at a place is one, for every expression but `unique`, `index` and a
supplied `given`. -/
theorem Requirement.FailsOn.unique {c : Ctx} {M : Memo} {Φ : Frame} {ex : Expr} {rs : List Place}
    {r r' : Requirement} (hu : ∀ l, ex ≠ .unique l) (hi : ∀ l, ex ≠ .index l)
    (hg : ∀ l fb, ex = .given l fb → Φ.instance.argument l = none →
      c.req (Φ.instance.path ++ [.label l]) = none)
    (hc : ex.CanRaise r) (h : r.FailsOn c M ⟨Φ, ex⟩ rs) (h' : r'.FailsOn c M ⟨Φ, ex⟩ rs) :
    r = r' := by
  cases ex with
  | prim op es =>
    obtain ⟨vs, cause, -, hg1, hap, rfl⟩ := h
    obtain ⟨vs', cause', -, hg2, hap', rfl⟩ := h'
    have := hg1.vals hg2
    subst this
    rw [hap] at hap'
    cases hap'
    rfl
  | sum l body ty =>
    obtain ⟨v, ts, vs, z, -, hv, hts, hg1, hz, hf⟩ := h
    obtain ⟨v', ts', vs', z', -, hv', hts', hg2, hz', hf'⟩ := h'
    rw [hv] at hv'
    cases hv'
    rw [hts] at hts'
    cases hts'
    have := hg1.vals hg2
    subst this
    rw [hz] at hz'
    cases hz'
    exact hf.det hf'
  | product l body =>
    obtain ⟨v, ts, vs, -, hv, hts, hg1, hf⟩ := h
    obtain ⟨v', ts', vs', -, hv', hts', hg2, hf'⟩ := h'
    rw [hv] at hv'
    cases hv'
    rw [hts] at hts'
    cases hts'
    have := hg1.vals hg2
    subst this
    rcases hf with ⟨h1, h2⟩ | ⟨a, as, h1, h2⟩ <;> rcases hf' with ⟨h3, h4⟩ | ⟨a', as', h3, h4⟩
    · rw [h2, h4]
    · rw [h1] at h3; cases h3
    · rw [h1] at h3; cases h3
    · rw [h1] at h3
      cases h3
      exact h2.det h4
  | unit fs =>
    obtain ⟨os, osS, vs, e, hg1, hg2, -, hv, failure, rfl⟩ := h
    obtain ⟨os', osS', vs', e', hg1', hg2', -, hv', failure', rfl⟩ := h'
    cases Gets.det (Memo.Agree.refl M) hg1 hg1'
    cases Gets.det (Memo.Agree.refl M) hg2 hg2'
    cases vals_inj (hv.symm.trans hv')
    cases failure.det failure'
    rfl
  | sizeOf m u =>
    obtain ⟨e, v, hrs, hv, hq⟩ := h
    obtain ⟨e', v', hrs', hv', hq'⟩ := h'
    rw [hrs] at hrs'
    simp only [List.cons.injEq, and_true, Place.mk.injEq, true_and] at hrs'
    subst hrs'
    rw [hv] at hv'
    cases hv'
    exact Option.some.inj (hq.symm.trans hq')
  | first l =>
    obtain ⟨-, -, -, -, rfl⟩ := h
    obtain ⟨-, -, -, -, rfl⟩ := h'
    rfl
  | last l =>
    obtain ⟨-, -, -, -, rfl⟩ := h
    obtain ⟨-, -, -, -, rfl⟩ := h'
    rfl
  | top l n =>
    obtain ⟨v, ts, q, -, -, -, -, hn, -, -, rfl⟩ := h
    obtain ⟨v', ts', q', -, -, -, -, hn', -, -, rfl⟩ := h'
    rw [hn] at hn'
    cases hn'
    rfl
  | find l cond =>
    obtain ⟨v, ts, rs1, -, -, -, -, rfl⟩ := h
    obtain ⟨v', ts', rs2, -, -, -, -, rfl⟩ := h'
    rfl
  | lookup t ks =>
    obtain ⟨rows, vs, sc, -, hg1, -, -, rfl⟩ := h
    obtain ⟨rows', vs', sc', -, hg2, -, -, rfl⟩ := h'
    have h1 := Gets.det (Memo.Agree.refl M) hg1 hg2
    simp only [List.cons.injEq] at h1
    rw [vals_inj h1.2]
  | violate g es ty =>
    obtain ⟨vs, -, hg1, rfl⟩ := h
    obtain ⟨vs', -, hg2, rfl⟩ := h'
    rw [hg1.vals hg2]
  | given l fb =>
    rcases h with ⟨-, rfl, hb, hq⟩ | ⟨hb, rv, D, m, hq, -⟩
    · rcases h' with ⟨-, rfl, -, -⟩ | ⟨hb', rv', D', m', hq', -⟩
      · rfl
      · rw [hg l fb rfl hb'] at hq'; cases hq'
    · rw [hg l fb rfl hb] at hq; cases hq
  | unique l => exact absurd rfl (hu l)
  | index l => exact absurd rfl (hi l)
  | _ => exact hc.elim

/-- A violation that a rule raises has one source. -/
theorem raisedOnce (c : Ctx) {es : List Entry} (h : IsAnswer c es) : RaisedOnce c es := by
  intro i e hi M hnv hun hu hi' hg
  have hT := h.tidy i e hi
  have st := h.2 i e hi
  have hF : ∀ s ∈ e.outcome.sources, Fresh c M e.place e.reads s := fun s hs =>
    (st.sources hs).resolve_left fun ⟨r, hr, o, ho, hso⟩ => hun s hs r hr o ho hso
  obtain ⟨s0, hs0⟩ := List.exists_mem_of_ne_nil _ (Outcome.sources_nonempty_of_noValue hnv)
  have hall : ∀ s ∈ e.outcome.sources, s = s0 := by
    intro s hs
    obtain ⟨h1, h2, h3, -⟩ := hF s hs
    obtain ⟨h1', -, h3', -⟩ := hF s0 hs0
    have hr : s.requirement = s0.requirement := by
      exact Requirement.FailsOn.unique (Φ := e.place.frame) (ex := e.place.expr) (rs := e.reads)
        hu hi' hg h2 h3 h3'
    cases s; cases s0
    simp only [Source.mk.injEq] at *
    exact ⟨h1.trans h1'.symm, hr⟩
  unfold Outcome.Tidy at hT
  cases hl : e.outcome.sources with
  | nil => rw [hl] at hs0; simp at hs0
  | cons a t =>
    rw [hl] at hall hT
    have ha := hall a (List.mem_cons_self)
    have ht : t = [] := by
      cases t with
      | nil => rfl
      | cons b t' =>
        exfalso
        have hb := hall b (by simp)
        have := List.nodup_cons.mp hT
        exact this.1 (by rw [ha, ← hb]; simp)
    rw [ht]
    rfl

end Lemma.Ir
