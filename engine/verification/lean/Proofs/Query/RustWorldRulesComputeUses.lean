module
public import Proofs.Query.RustWorldRulesComputeOk

/-! Part C9b of goal 5, run 16: **the records `compute` recalls are exact** (`Uses`, of
`Record.Hyp`) at the map of the world `compute` leaves, from the places its rules finish (`cFin`)
and the exact pending elements of a `Top` list of `unique`/`index` (`KeyExact`): a finished place
has an exact record (`finRec_of`). The places of the lists come first (`usesL_of`); with them the
reads of the record are complete (`reads_complete`), which gives the places that `elements` reads
(`uses_of`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

variable {nodes : List ir.program.Node} {w : World} {wid : Bool} {T : List Key}
  {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-- A finished place has an exact record in the map of the world. -/
theorem fin_exact (h : WorldRep nodes heap W w wid ps T) {σ : Place}
    (hf : ∃ a, FinRec nodes W heap ps σ a) : ARec.Rep w σ (recOf nodes W heap ps σ) := by
  obtain ⟨a, i, r, hi, hfi, -, -⟩ := hf
  exact (finRec_of h hi hfi).2

/-- **The records of the lists the rules recall are exact.** -/
theorem usesL_of (h : WorldRep nodes heap W w wid ps T) {π : Place} {rd : List Place}
    (hfin : ∀ σ ∈ cFin w (recOf nodes W heap ps) π rd, ∃ a, FinRec nodes W heap ps σ a)
    (hKx : KeyExact w (recOf nodes W heap ps) π) : UsesL w (recOf nodes W heap ps) π := by
  set R := recOf nodes W heap ps with hR
  have fx : ∀ σ, σ ∈ cFin w R π rd → ARec.Rep w σ (R σ) := fun σ hσ => fin_exact h (hfin σ hσ)
  refine ⟨fun lp hl => fx _ ?_, fun lp hl e Ψ hm => fx _ ?_, fun l hx => fx _ ?_,
    fun l hx hm e Ψ hp => fx _ ?_, fun l b hb => fx _ ?_, fun l b hx hm => fx _ ?_,
    fun l hk => fx _ ?_, fun l hk hm e Ψ hp => ?_⟩
  · simp [cFin, elemFin, hl]
  · simp only [cFin, elemFin, elemReads, hl, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Record.mem_pendingPlaces.mpr hm))))))
  · simp [cFin, pickFin, hx]
  · have hr : ARec.Rep w ⟨π.frame, l⟩ (R ⟨π.frame, l⟩) := fx _ (by simp [cFin, pickFin, hx])
    have ht := (Record.isTop_iff hr).mpr hm
    have hmem : (⟨Ψ, e⟩ : Place) ∈ pickReads R π := by
      simp only [pickReads, hx, ht, ↓reduceIte]; exact Record.mem_pendingPlaces.mpr hp
    have hmem' : (⟨Ψ, e⟩ : Place) ∈ pickFin R π := by
      simp only [pickFin, hx, List.mem_cons]; exact Or.inr hmem
    simp only [cFin, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hmem'))))
  · simp [cFin, bodyFin, hb]
  · have hb : π.expr.bodyOp? = some (l, b) := by rw [hx]; rfl
    have hr : ARec.Rep w ⟨π.frame, l⟩ (R ⟨π.frame, l⟩) := fx _ (by simp [cFin, bodyFin, hb])
    have ht := (Record.isTop_iff hr).mpr hm
    have hmem : bodyPlace π l b ∈ bodyFin R π := by
      unfold bodyFin; rw [hb]; simp only [List.mem_cons]
      have hc : ((R ⟨π.frame, l⟩).rep.isTop = true ∧ π.expr = .product l b) := ⟨ht, hx⟩
      simp only [hc, and_self, ↓reduceIte, List.mem_singleton, or_true]
    simp only [cFin, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr hmem)))
  · simp [cFin, keyFin, hk]
  · have hr : ARec.Rep w ⟨π.frame, l⟩ (R ⟨π.frame, l⟩) := fx _ (by simp [cFin, keyFin, hk])
    exact hKx l hk ((Record.isTop_iff hr).mpr hm) _ hp e Ψ rfl

/-- A place of `elemsFin` is one of `cFin`. -/
theorem cFin_of_elems {R : Place → ARec} {π σ : Place} {rd : List Place}
    (h : σ ∈ elemsFin w R π rd) : σ ∈ cFin w R π rd := by
  simp only [cFin, List.mem_append]; exact Or.inr h

/-- The conditions before the `k`-th of a list of `find` all may be `false` and are finished, so
the prefix that `conditions` looks at goes past `k`. -/
theorem find_prefix_gt {R : Place → ARec} {π : Place} {c : Expr} {ts : List Thunk}
    (hx : ∀ i (hi : i < ts.length), i < (findPrefix (condReps R π c ts)).length →
      ARec.Rep w (condPlace π c ts[i] i) (R (condPlace π c ts[i] i))) :
    ∀ k, k < ts.length →
      (∀ k' t', k' < k → ts[k']? = some t' → MayOut w (condPlace π c t' k') (.val (.bool false))) →
      k < (findPrefix (condReps R π c ts)).length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hf
    have hl : (condReps R π c ts).length = ts.length := by simp [condReps]
    refine findPrefix_length_gt _ k ?_ (by omega)
    rw [List.all_eq_true]
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    simp only [List.length_take] at hi
    have hik : i < k := by omega
    have hit : i < ts.length := by omega
    have hrep := hx i hit (ih i hik hit (fun k' t' hk' ht' => hf k' t' (by omega) ht'))
    simp only [List.getElem_take, condReps, List.getElem_mapIdx]
    exact (Decide.rep_mayBool hrep false).mpr (hf i ts[i] hik (List.getElem?_eq_getElem hit))

/-- **The records `compute` recalls are exact** (`Uses`): from the places its rules finish and the
exact pending elements of a `Top` list of `unique`/`index`, with the reads of the record complete
(`reads_complete`, in a world whose families are unobserved, `F`). -/
theorem uses_of {A : Annotations} {L : Limits} (F : FamWorld w A L)
    (h : WorldRep nodes heap W w wid ps T) {π : Place} {sr ur : List Place}
    (hsr : ∀ M rs o ρ, AStepOwn w M π rs o → Valid w M rs → ρ ∈ rs →
      ρ ∈ sr ∨ PickElemRead w π ρ ∨ KeyElemRead w π ρ)
    (hur : ∀ ρ, ρ ∈ ur ↔ SupRead w π ρ)
    (hfin : ∀ σ ∈ cFin w (recOf nodes W heap ps) π (readsOf w sr ur (recOf nodes W heap ps) π),
      ∃ a, FinRec nodes W heap ps σ a)
    (hKx : KeyExact w (recOf nodes W heap ps) π) : Uses w (recOf nodes W heap ps) π := by
  set R := recOf nodes W heap ps with hR
  set rd := readsOf w sr ur R π with hrd
  have fx : ∀ σ, σ ∈ cFin w R π rd → ARec.Rep w σ (R σ) := fun σ hσ => fin_exact h (hfin σ hσ)
  have hU : UsesL w R π := usesL_of h hfin hKx
  have rc : ∀ ρ, MayRead' w π ρ → ρ ∈ rd ∨ OpenRead w π ρ := fun ρ hρ =>
    reads_complete F hU hsr hur hρ
  -- the places of `find` over a list value `v` of the list place
  have hfind : ∀ l c v ts, π.expr = .find l c → v ∈ listsOf (R ⟨π.frame, l⟩).rep →
      v.asList? = some ts → ∀ σ ∈ condFin R π c ts, ARec.Rep w σ (R σ) := by
    intro l c v ts hx hv hts σ hσ
    have hk : findKind π.expr = some (l, c) := by rw [hx]; rfl
    refine fx _ (cFin_of_elems ?_)
    simp only [elemsFin, List.mem_append]
    refine Or.inr ?_
    unfold findFin; rw [hk]
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v, hv, ?_⟩)
    simpa [valEls, hts] using hσ
  have hpre : ∀ l c v ts, π.expr = .find l c → v ∈ listsOf (R ⟨π.frame, l⟩).rep →
      v.asList? = some ts → ∀ k (hk : k < ts.length),
      (∀ k' t', k' < k → ts[k']? = some t' → MayOut w (condPlace π c t' k') (.val (.bool false))) →
      k < (findPrefix (condReps R π c ts)).length ∧
        ARec.Rep w (condPlace π c ts[k] k) (R (condPlace π c ts[k] k)) := by
    intro l c v ts hx hv hts
    have hcx : ∀ i (hi : i < ts.length), i < (findPrefix (condReps R π c ts)).length →
        ARec.Rep w (condPlace π c ts[i] i) (R (condPlace π c ts[i] i)) := by
      intro i hi hip
      refine hfind l c v ts hx hv hts _ ?_
      rw [condFin_eq, mem_condFinP_take]
      exact ⟨i, hi, hip, Or.inl rfl⟩
    intro k hk hf
    have hkp := find_prefix_gt hcx k hk hf
    exact ⟨hkp, hcx k hk hkp⟩
  refine ⟨hU, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ hf
    rcases rc ρ hρ with hr | ⟨Φ, l, fb, D, m, rv, f, rs, rfl, hn, -⟩
    · refine fx _ (cFin_of_elems ?_)
      simp only [elemsFin, passSrc, List.mem_append, List.mem_filter, decide_eq_true_eq]
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hr, hf⟩)))
    · obtain ⟨e, Ψ, ha, -⟩ := hf
      simp only at ha
      rw [hn] at ha; cases ha
  · intro e l ds ty hx
    refine fx _ (cFin_of_elems ?_)
    simp only [elemsFin, memberFin, hx, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl trivial))))
  · intro e l ds ty j m hx hj hm hρ
    have hop : ARec.Rep w ⟨π.frame, e⟩ (R ⟨π.frame, e⟩) := by
      refine fx _ (cFin_of_elems ?_)
      simp only [elemsFin, memberFin, hx, List.mem_append, List.mem_cons]
      exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl trivial))))
    have hin : ⟨j.frame l, m.expr⟩ ∈ rd := by
      rcases rc _ hρ with hr | ⟨Φ, l', fb, D, m', rv, f, rs, hπx, -⟩
      · exact hr
      · rw [hπx] at hx; cases hx
    refine fx _ (cFin_of_elems ?_)
    simp only [elemsFin, memberFin, memberSrc, hx, List.mem_append, List.mem_cons,
      List.mem_filter, List.mem_filterMap, decide_eq_true_eq]
    refine Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨⟨j, (hop.insts j).mp hj, ?_⟩, hin⟩))))
    simp [memberPlace?, hm]
  · intro l e hx hn hq
    refine fx _ ?_
    simp only [cFin, fallbackFin, hx, hn, hq, and_self, ↓reduceIte, List.mem_append,
      List.mem_singleton]
    exact Or.inl (Or.inr trivial)
  · intro l first v ts e Ψ hx hm hv hts he
    have hk : endKind π.expr = some (l, first) := by
      rcases hx with ⟨hx, rfl⟩ | ⟨hx, rfl⟩ <;> rw [hx] <;> rfl
    have hmem : ∀ σ ∈ endFin R π, σ ∈ cFin w R π rd := fun σ hσ => by
      refine cFin_of_elems ?_
      simp only [elemsFin, List.mem_append]
      exact Or.inl (Or.inr hσ)
    have hl : ARec.Rep w ⟨π.frame, l⟩ (R ⟨π.frame, l⟩) := by
      refine fx _ (hmem _ ?_)
      unfold endFin; rw [hk]; exact List.mem_cons_self
    have hvl : v ∈ listsOf (R ⟨π.frame, l⟩).rep := (listsOf_rep hl).mpr ⟨hv, ⟨ts, hts⟩, hm⟩
    refine fx _ (hmem _ ?_)
    unfold endFin; rw [hk]
    refine List.mem_cons_of_mem _ ?_
    simp only [endPends, List.mem_filterMap]
    exact ⟨v, hvl, by simp [endPend, hts, he, pendingPlace]⟩
  · intro l c v ts k t hx hm hv hts ht hf
    have hk : findKind π.expr = some (l, c) := by rw [hx]; rfl
    have hl : ARec.Rep w ⟨π.frame, l⟩ (R ⟨π.frame, l⟩) := by
      refine fx _ (cFin_of_elems ?_)
      simp only [elemsFin, List.mem_append]
      refine Or.inr ?_
      unfold findFin; rw [hk]; exact List.mem_cons_self
    have hvl : v ∈ listsOf (R ⟨π.frame, l⟩).rep := (listsOf_rep hl).mpr ⟨hv, ⟨ts, hts⟩, hm⟩
    obtain ⟨hkl, rfl⟩ := List.getElem?_eq_some_iff.mp ht
    exact (hpre l c v ts hx hvl hts k hkl hf).2
  · intro l c v ts k e Ψ hx hm hv hts ht hf htrue
    have hk : findKind π.expr = some (l, c) := by rw [hx]; rfl
    have hl : ARec.Rep w ⟨π.frame, l⟩ (R ⟨π.frame, l⟩) := by
      refine fx _ (cFin_of_elems ?_)
      simp only [elemsFin, List.mem_append]
      refine Or.inr ?_
      unfold findFin; rw [hk]; exact List.mem_cons_self
    have hvl : v ∈ listsOf (R ⟨π.frame, l⟩).rep := (listsOf_rep hl).mpr ⟨hv, ⟨ts, hts⟩, hm⟩
    obtain ⟨hkl, hkt⟩ := List.getElem?_eq_some_iff.mp ht
    obtain ⟨hkp, hrep⟩ := hpre l c v ts hx hvl hts k hkl hf
    refine hfind l c v ts hx hvl hts _ ?_
    rw [condFin_eq, mem_condFinP_take]
    refine ⟨k, hkl, hkp, Or.inr ⟨?_, by rw [hkt]; rfl⟩⟩
    have hb : (R (condPlace π c ts[k] k)).rep.mayBool true = true := by
      rw [hkt]; exact (Decide.rep_mayBool (hkt ▸ hrep) true).mpr htrue
    have hpk : (findPrefix (condReps R π c ts))[k]? = some (R (condPlace π c ts[k] k)).rep := by
      rw [findPrefix_eq_take, List.getElem?_take]
      simp only [condReps] at hkp ⊢
      simp [hkp, List.getElem?_mapIdx, List.getElem?_eq_getElem hkl]
    rw [hpk]; exact hb

end Lemma.Link.QueryWorld
