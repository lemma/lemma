module
public import Proofs.PassedSupplied
public import Proofs.Determinism

/-! Theorem 4, provenance, supplied: the sources of the outcome of reading a supplied
value are exactly the sources that its parts contribute (`SuppliedSources`), each once, and those
are one list, given by the outcomes that `M` holds. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem strict_sources_nd {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (hT : o.Tidy) (ho : strict os f = some o) :
    o.sources = Sources.dedup (strictSources os f) := by
  rcases strict_split ho with ⟨hall, h⟩ | ⟨hall, vs, hvs, hf⟩
  · simpa [strictSources, hall] using h
  · have : strictSources os f = o.sources := by
      simp [strictSources, hall, hvs, hf]
    rw [this]
    exact (Sources.dedup_of_nodup hT).symm

mutual

/-- The sources of a supplied value that is read are exactly those it contributes, each once. -/
theorem ReadsSup.supplied {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty}
    {T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome}
    (h : ReadsSup c M Φ i l Tm T rv rs o) :
    ∃ L, SuppliedSources c M Φ i.definition l Tm T rv L ∧ o.sources = Sources.dedup L := by
  have hP := h.tidy
  cases h with
  | wrong hn =>
    exact ⟨_, SuppliedSources.wrong hn, by simp [Ctx.raise, Outcome.sources, Sources.dedup_of_nodup (List.nodup_singleton _)]⟩
  | bool => exact ⟨[], SuppliedSources.bool, by simp [Outcome.sources, Sources.dedup_nil]⟩
  | num hf => exact ⟨[], SuppliedSources.num hf, by simp [Outcome.sources, Sources.dedup_nil]⟩
  | text hs => exact ⟨[], SuppliedSources.text hs, by simp [Outcome.sources, Sources.dedup_nil]⟩
  | rowsInst hS =>
    subst hS
    exact ⟨[], SuppliedSources.rows Shape.rowsInst, by simp [Outcome.sources, Sources.dedup_nil]⟩
  | rowsRow =>
    exact ⟨[], SuppliedSources.rows Shape.rowsRow, by simp [Outcome.sources, Sources.dedup_nil]⟩
  | ratio hs ho =>
    refine ⟨_, SuppliedSources.ratio hs, ?_⟩
    obtain ⟨p, hp, hpo⟩ := Option.map_eq_some_iff.mp ho
    have hsrc : o.sources = p.sources := by
      rw [← hpo]
      rcases p with v | ⟨S, hS⟩
      · cases v <;> simp [Outcome.sources]
      · simp [Outcome.sources]
    rw [hp]
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [← hsrc]
    exact (Sources.dedup_of_nodup hP).symm
  | amount hs hj hg ho =>
    exact ⟨_, SuppliedSources.amount hs hj hg, strict_sources_nd hP ho⟩
  | range hs ha hb ho =>
    obtain ⟨La, hLa, hLa'⟩ := ha.supplied
    obtain ⟨Lb, hLb, hLb'⟩ := hb.supplied
    refine ⟨La ++ Lb, SuppliedSources.range hs hLa hLb, ?_⟩
    rcases strict_split ho with ⟨hall, hsrcs⟩ | ⟨hall, vs, hvs, hf⟩
    · rw [hsrcs]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hLa', hLb', Sources.dedup_append_left, Sources.dedup_append_right]
    · have hnil : o.sources = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro s hs'
        exact rangeOut_sources hf hs'
      have h0 := Outcome.all_val_sources hall
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_eq_nil_iff] at h0
      rw [h0.1] at hLa'
      rw [h0.2] at hLb'
      have ea := Sources.dedup_eq_nil (hLa'.symm)
      have eb := Sources.dedup_eq_nil hLb'.symm
      rw [ea, eb, hnil]
      exact Sources.dedup_nil.symm
  | list hs hi ho =>
    obtain ⟨L, hL, hL'⟩ := hi.supplied
    refine ⟨L, SuppliedSources.list hs hL, ?_⟩
    rcases strict_split ho with ⟨hall, hsrcs⟩ | ⟨hall, vs, hvs, hf⟩
    · rw [hsrcs, hL']
    · have hnil : o.sources = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro s hs'
        simp only [Option.some.injEq] at hf
        subst hf
        simp [Outcome.sources] at hs'
      rw [hnil]
      have h0 := Outcome.all_val_sources hall
      rw [h0, Sources.dedup_nil] at hL'
      rw [Sources.dedup_eq_nil hL'.symm]
      rfl

/-- The same for the items of a supplied list. -/
theorem ReadsItems.supplied {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ i l Tm e xs rs os) :
    ∃ L, SuppliedItems c M Φ i.definition l Tm e xs L ∧
      Sources.dedup (os.flatMap Outcome.sources) = Sources.dedup L := by
  cases h with
  | nil => exact ⟨[], SuppliedItems.nil, rfl⟩
  | cons hx hr =>
    obtain ⟨Lx, hLx, hLx'⟩ := hx.supplied
    obtain ⟨Lr, hLr, hLr'⟩ := hr.supplied
    refine ⟨Lx ++ Lr, SuppliedItems.cons hLx hLr, ?_⟩
    simp only [List.flatMap_cons]
    rw [hLx', Sources.dedup_append_left, ← Sources.dedup_append_right, hLr', Sources.dedup_append_right]

end

theorem Memo.Agree.refl (M : Memo) : M.Agree M := fun _ _ _ a b => Option.some.inj (a.symm.trans b)

mutual

/-- The sources that the parts of a supplied value contribute are one list: `M` is a function and the
cases of `Shape` and of the paths are exclusive. -/
theorem SuppliedSources.unique {c : Ctx} {M : Memo} {Φ : Frame} {d l : Nat} {Tm T : Ty}
    {rv : ReqVal} {L L' : List Source} (h : SuppliedSources c M Φ d l Tm T rv L)
    (h' : SuppliedSources c M Φ d l Tm T rv L') : L = L' := by
  cases h with
  | wrong hn =>
    cases h' with
    | wrong _ => rfl
    | bool => exact absurd Shape.boolean hn
    | num hf => exact absurd (Shape.number hf) hn
    | text hs => exact absurd hs hn
    | amount hs => exact absurd hs hn
    | ratio hs => exact absurd hs hn
    | range hs => exact absurd hs hn
    | list hs => exact absurd hs hn
    | rows hs => exact absurd hs hn
  | bool =>
    cases h' with
    | wrong hn => exact absurd Shape.boolean hn
    | bool => rfl
  | num hf =>
    cases h' with
    | wrong hn => exact absurd (Shape.number hf) hn
    | num _ => rfl
  | text hs =>
    cases h' with
    | wrong hn => exact absurd hs hn
    | text _ => rfl
  | amount hs hj hg =>
    cases h' with
    | wrong hn => exact absurd hs hn
    | amount hs' hj' hg' =>
      obtain ⟨a, b⟩ := PathsReadW.det (Memo.Agree.refl M) hj hj'
      subst a b
      have := Gets.det (Memo.Agree.refl M) hg hg'
      subst this
      rfl
  | ratio hs =>
    cases h' with
    | wrong hn => exact absurd hs hn
    | ratio _ => rfl
  | range hs ha hb =>
    cases h' with
    | wrong hn => exact absurd hs hn
    | range _ ha' hb' =>
      rw [SuppliedSources.unique ha ha', SuppliedSources.unique hb hb']
  | list hs hi =>
    cases h' with
    | wrong hn => exact absurd hs hn
    | list _ hi' => exact SuppliedItems.unique hi hi'
  | rows hs =>
    cases h' with
    | wrong hn => exact absurd hs hn
    | rows _ => rfl

theorem SuppliedItems.unique {c : Ctx} {M : Memo} {Φ : Frame} {d l : Nat} {Tm : Ty} {e : Elem}
    {xs : List ReqVal} {L L' : List Source} (h : SuppliedItems c M Φ d l Tm e xs L)
    (h' : SuppliedItems c M Φ d l Tm e xs L') : L = L' := by
  cases h with
  | nil =>
    cases h' with
    | nil => rfl
  | cons hx hr =>
    cases h' with
    | cons hx' hr' => rw [SuppliedSources.unique hx hx', SuppliedItems.unique hr hr']

end

end Lemma.Ir
