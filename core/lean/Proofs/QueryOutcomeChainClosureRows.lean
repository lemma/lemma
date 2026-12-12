module

public import Proofs.QueryOutcomeChainClosure

/-! Part OE of goal 5, run 20: **the rows of a closure, step (b) of `ChainClosure`**.

The rows `T` of a closure of the instances of a chain are at most `2 * N` of each definition, and
none unless a member open to the request is a list of them (`Closure.rows`), when every row of `T`
is a row that `MadeI` makes (`RowOf`) on the path of an instance of the chain (`closure_rows`):

- a row at a position other than `0` is a row that the request gives: at most the row counts of the
  request, `N` in all (`Ctx.Intake`);
- a row at the position `0` is a root on the path of an instance of the chain, so on the path of the
  last instance of the chain (`root_last`): a frame of the regions holds only keys below each root on
  its path (`RegionL`), and so does every frame of a place of a chain in it (`ownF_chain`, ownership
  carries down a chain). The roots of a path are at most its rows (`rootLens_card_le`), at most `N`
  on a good path. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeChain

open Ren Demand FramesSitedProof

variable {w : World} {A : Annotations}

/-! ## Ownership carries down a chain -/

section Own

variable {K : Key → Prop}

mutual

/-- **A thunk that holds only keys of `K` has only frames of `K` on its chains.** -/
theorem ownT_chain {t : Thunk} {cs : List Place} (h : ChainT t cs) :
    oT K t → ∀ ρ ∈ cs, oF K ρ.frame :=
  match h with
  | .ready h => fun ho => ownV_chain h ((oT_ready K _).1 ho)
  | .pending h => fun ho ρ hρ => by
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact (oT_pending K _ _).1 ho
    · exact ownF_chain h ((oT_pending K _ _).1 ho) ρ hρ
termination_by structural h

theorem ownV_chain {v : Value} {cs : List Place} (h : ChainV v cs) :
    oV K v → ∀ ρ ∈ cs, oF K ρ.frame :=
  match h with
  | .lo h => fun ho => ownV_chain h ((oV_range K _ _).1 ho).1
  | .hi h => fun ho => ownV_chain h ((oV_range K _ _).1 ho).2
  | .list ht h => fun ho => ownT_chain h ((oV_list K _).1 ho _ ht)
  | .inst h => fun ho => ownI_chain h ((oV_inst K _).1 ho)
  | .row hr h => fun ho => ownI_chain h (((oV_keyed K _).1 ho).1 _ hr).1
  | .key hr hx h => fun ho => ownV_chain h ((((oV_keyed K _).1 ho).1 _ hr).2 _ hx)
termination_by structural h

theorem ownI_chain {i : Instance} {cs : List Place} (h : ChainI i cs) :
    oI K i → ∀ ρ ∈ cs, oF K ρ.frame :=
  match h with
  | .arg ha h => fun ho => ownT_chain h (((oI_mk K _ _ _).1 ho).2 _ ha)
termination_by structural h

/-- **A frame that holds only keys of `K` has only frames of `K` on its chains.** -/
theorem ownF_chain {Φ : Frame} {cs : List Place} (h : ChainF Φ cs) :
    oF K Φ → ∀ ρ ∈ cs, oF K ρ.frame :=
  match h with
  | .nil => fun _ _ hρ => absurd hρ List.not_mem_nil
  | .inst h => fun ho => ownI_chain h (oF_instance K ho)
  | .bind hb _ h => fun ho => ownT_chain h (((oF_iff K _).1 ho).2 _ hb)
termination_by structural h

end

end Own

/-! ## The roots of a path are at most its rows -/

/-- The lengths of the roots of a key. -/
noncomputable def rootLens (k : Key) : Finset Nat :=
  (Finset.range (k.length + 1)).filter (RootAt k ·)

/-- A row at the position `0` is a root of its own length. -/
theorem rootAt_self (q : Key) (l : Nat) :
    RootAt (q ++ [Segment.label l, Segment.position 0]) (q ++ [Segment.label l, Segment.position 0]).length := by
  refine ⟨by simp, l, ?_, ?_⟩
  · simp
  · simp

/-- **The roots of a key are at most its rows.** -/
theorem rootLens_card_le (k : Key) : (rootLens k).card ≤ Key.rows k := by
  induction k using List.reverseRecOn with
  | nil =>
    have : rootLens [] = ∅ := by
      unfold rootLens
      rw [Finset.filter_eq_empty_iff]
      intro n _ hn
      exact no_root_nil hn
    rw [this]
    simp
  | append_singleton k s ih =>
    by_cases hr : RootAt (k ++ [s]) (k.length + 1)
    · have hsub : rootLens (k ++ [s]) ⊆ rootLens k ∪ {k.length + 1} := by
        intro n hn
        obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
        rw [Finset.mem_range, List.length_append, List.length_singleton] at hn1
        by_cases hle : n ≤ k.length
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), (rootAt_append hle).mp hn2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (by omega))
      obtain ⟨q, l, hq⟩ := hr.take
      have hfull : (k ++ [s]).take (k.length + 1) = k ++ [s] := by
        rw [List.take_of_length_le (by simp)]
      rw [hfull] at hq
      have hq' : k ++ [s] = (q ++ [.label l]) ++ [.position 0] := by rw [hq]; simp
      obtain ⟨rfl, -⟩ := List.append_inj' hq' rfl
      have hrows : Key.rows (q ++ [.label l] ++ [s]) = Key.rows (q ++ [.label l]) + 1 := by
        rw [hq, QueryFinitePattern.finP_rows_row, QueryFinitePattern.finP_rows_label]
      rw [hrows]
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by simp; omega))
    · have hsub : rootLens (k ++ [s]) ⊆ rootLens k := by
        intro n hn
        obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
        rw [Finset.mem_range, List.length_append, List.length_singleton] at hn1
        by_cases hle : n ≤ k.length
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (rootAt_append hle).mp hn2⟩
        · have : n = k.length + 1 := by omega
          subst this
          exact absurd hn2 hr
      exact (Finset.card_le_card hsub).trans (ih.trans (rows_le_prefix (List.prefix_append _ _)))

/-! ## The rows of a closure -/

/-- **A row that `MadeI` makes**: no argument, at the end of its path a label and a position, of a
definition whose rows a request may give; at a position other than `0`, a row that the request `rq`
gives. -/
def RowOf (w : World) (A : Annotations) (rq : Key → Option ReqVal) (j : Instance) : Prop :=
  ∃ d q l k, j = .mk d (q ++ [.label l, .position k]) [] ∧ w.ctx.prog.RequestRows A d ∧
    (k = 0 ∨ ∃ n, rq (q ++ [.label l]) = some (.rows n) ∧ 1 ≤ k ∧ k ≤ n)

/-- **The rows count**: rows that `MadeI` makes, those at the position `0` on the path `K` of at most
`N` rows, of a request that a plan with `N` rows accepts, are at most `2 * N` of each definition, and
none unless a member open to the request is a list of them. -/
theorem rows_card_le {c : Ctx} {N : Nat} (hI : c.Intake N) {T : Finset Instance} {K : Key}
    (hK : Key.rows K ≤ N) (hT : ∀ j ∈ T, RowOf w A c.req j)
    (h0 : ∀ j ∈ T, ∀ q l, j.path = q ++ [.label l, .position 0] → j.path <+: K) (d : Nat) :
    (T.filter (·.definition = d)).card ≤ if w.ctx.prog.RequestRows A d then 2 * N else 0 := by
  by_cases hr : w.ctx.prog.RequestRows A d
  · simp only [hr, ↓reduceIte]
    obtain ⟨ks, hks, hsum⟩ := hI.2.2
    let nk : Key → Nat := fun k => ((c.req k).map ReqVal.weight).getD 0
    let T0 : Finset Instance := (rootLens K).image fun n => Instance.mk d (K.take n) []
    let T1 : Finset Instance :=
      ks.biUnion fun k => (Finset.range (nk k)).image fun j0 => Instance.mk d (k ++ [.position (j0 + 1)]) []
    have hsub : T.filter (·.definition = d) ⊆ T0 ∪ T1 := by
      intro j hj
      obtain ⟨hjT, hjd⟩ := Finset.mem_filter.mp hj
      obtain ⟨d', q, l, k, rfl, -, hk⟩ := hT j hjT
      simp only [Instance.definition] at hjd
      subst hjd
      rcases hk with rfl | ⟨n, hn, hk1, hkn⟩
      · have hpre := h0 _ hjT q l rfl
        simp only [Instance.path] at hpre
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(q ++ [Segment.label l, Segment.position 0]).length,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩)
        · have := hpre.length_le
          omega
        · obtain ⟨x, hx⟩ := hpre
          rw [← hx]
          exact (rootAt_append le_rfl).mpr (rootAt_self q l)
        · rw [(List.prefix_iff_eq_take.mp hpre).symm]
      · have hmem : q ++ [.label l] ∈ ks := hks _ (by rw [hn]; simp)
        have hnk : nk (q ++ [.label l]) = n := by simp [nk, hn, ReqVal.weight]
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q ++ [.label l], hmem, ?_⟩)
        refine Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have : k - 1 + 1 = k := by omega
        rw [this]
        simp
    have h0c : T0.card ≤ N := Finset.card_image_le.trans ((rootLens_card_le K).trans hK)
    have h1c : T1.card ≤ N := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun k _ =>
        Finset.card_image_le.trans (le_of_eq (Finset.card_range _))).trans ?_
      exact hsum
    calc (T.filter (·.definition = d)).card ≤ (T0 ∪ T1).card := Finset.card_le_card hsub
      _ ≤ T0.card + T1.card := Finset.card_union_le _ _
      _ ≤ 2 * N := by omega
  · simp only [hr, ↓reduceIte]
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hjT hjd
    obtain ⟨d', q, l, k, rfl, hr', -⟩ := hT j hjT
    simp only [Instance.definition] at hjd
    subst hjd
    exact hr hr'

/-! ## The roots on a chain -/

/-- **A root on the path of the instance of a place of a chain is on the path of the last place of the
chain**, when the frames of the chain are of the regions. -/
theorem root_last {cs : List Place} (hcs : ChainTails cs)
    (hR : ∀ ρ ∈ cs, HoldF (RegionL w) ρ.frame) {σ : Place} (hlast : ∃ zs, cs = zs ++ [σ])
    {ρ : Place} (hρ : ρ ∈ cs) {n : Nat} (hn : RootAt ρ.frame.instance.path n) :
    ρ.frame.instance.path.take n <+: σ.frame.instance.path := by
  obtain ⟨xs, ys, hxy⟩ := List.append_of_mem hρ
  obtain ⟨zs, hzs⟩ := hlast
  rcases List.eq_nil_or_concat ys with rfl | ⟨ys', y, rfl⟩
  · rw [hxy] at hzs
    obtain ⟨-, he⟩ := List.append_inj' hzs rfl
    simp only [List.cons.injEq, and_true] at he
    subst he
    exact List.take_prefix _ _
  · rw [List.concat_eq_append] at hxy
    have hy : y = σ := by
      rw [hxy] at hzs
      have : xs ++ ρ :: ys' ++ [y] = zs ++ [σ] := by simpa using hzs
      have := (List.append_inj' this rfl).2
      simpa using this
    subst hy
    have hch : ChainF ρ.frame (ys' ++ [y]) := hcs xs ρ _ hxy
    have hO := regionL_frame (hR ρ hρ) hn
    have hσ := ownF_chain hch hO y (by simp)
    have hp := oI_path _ (oF_instance _ hσ)
    rcases hp with hp | hp <;> exact hp

/-- **`Closure.rows` for the rows of a chain**: rows that `MadeI` makes, each on the path of an
instance of a chain of frames of the regions whose last place has a path of at most `N` rows, of a
request that a plan with `N` rows accepts. -/
theorem closure_rows {c : Ctx} {N : Nat} (hI : c.Intake N) {cs : List Place} {σ : Place}
    (hlast : ∃ zs, cs = zs ++ [σ]) (hcs : ChainTails cs) (hR : ∀ ρ ∈ cs, HoldF (RegionL w) ρ.frame)
    (hN : Key.rows σ.frame.instance.path ≤ N) {T : Finset Instance}
    (hT : ∀ j ∈ T, RowOf w A c.req j) (hpre : ∀ j ∈ T, ∃ ρ ∈ cs, j.path <+: ρ.frame.instance.path)
    (d : Nat) :
    (T.filter (·.definition = d)).card ≤ if w.ctx.prog.RequestRows A d then 2 * N else 0 := by
  refine rows_card_le hI hN hT (fun j hj q l hjp => ?_) d
  obtain ⟨ρ, hρ, hpre⟩ := hpre j hj
  have hroot : RootAt ρ.frame.instance.path j.path.length := by
    obtain ⟨x, hx⟩ := hpre
    rw [← hx, hjp]
    exact (rootAt_append le_rfl).mpr (rootAt_self q l)
  have := root_last hcs hR hlast hρ hroot
  rwa [← List.prefix_iff_eq_take.mp hpre] at this

end OutcomeChain

end Lemma.Ir
