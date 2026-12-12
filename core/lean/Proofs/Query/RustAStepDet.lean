module

public import Proofs.Query.RustAStepGrow

/-! sl-run-9: **the step is done** (`StepDone`). The error model of the rule at `π` (`AErr`) is the
same for any two sets of records exact for the places given (`aErr_records_iff`), so by
`stepDone_of_det` a run of `abstract_step` that ends `Ok` gives `StepDone w π gs` and one that ends
`Err` gives `¬ StepDone w π gs`, whatever the exact records of the run (`stepDone_of_astepDet`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.RecordJoin
open Lemma.Link.QuerySearch Lemma.Link.QueryLists
open Classical

section Inv

variable {w : World} {gs : List Place} {R R' : Place → ARec}

/-! ## What two exact records of one place agree on -/

/-- The observers of a rep that the error models read. -/
structure ObsEq (a a' : ARep) : Prop where
  empty : a.isEmptyB = a'.isEmptyB
  bool : ∀ b, a.mayBool b = a'.mayBool b
  viol : a.mayViolation = a'.mayViolation
  insts : ∀ j, j ∈ a.parts.insts ↔ j ∈ a'.parts.insts

theorem ObsEq.refl (a : ARep) : ObsEq a a := ⟨rfl, fun _ => rfl, rfl, fun _ => Iff.rfl⟩

theorem bool_eq_of_iff {b b' : Bool} {P : Prop} (h : b = true ↔ P) (h' : b' = true ↔ P) : b = b' :=
  Bool.eq_iff_iff.mpr (h.trans h'.symm)

theorem obsEq_of_rep {ρ : Place} {a a' : ARec} (h : ARec.Rep w ρ a) (h' : ARec.Rep w ρ a') :
    ObsEq a.rep a'.rep :=
  ⟨bool_eq_of_iff (Decide.rep_isEmpty h) (Decide.rep_isEmpty h'),
    fun b => bool_eq_of_iff (Decide.rep_mayBool h b) (Decide.rep_mayBool h' b),
    bool_eq_of_iff (Decide.rep_mayViolation h) (Decide.rep_mayViolation h'),
    fun j => (h.insts j).symm.trans (h'.insts j)⟩

/-- The lists of two exact records of one place are the same lists. -/
theorem repLists_mem_congr {ρ : Place} {a a' : ARec} (h : ARec.Rep w ρ a) (h' : ARec.Rep w ρ a')
    (v : Value) : v ∈ repLists a.rep ↔ v ∈ repLists a'.rep := by
  by_cases hm : MayBePresent w ρ
  · rw [repLists_top h hm, repLists_top h' hm]
  · rw [mem_repLists h hm, mem_repLists h' hm]

/-! ## The searches -/

theorem missedSK_iff (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hA' : ∀ ρ ∈ gs, ARec.Rep w ρ (R' ρ))
    (c : Ctx) (m : Mode) (π : Place) :
    (∀ q, ¬ Missed (SK c R gs m π) (fun fs => Reach (SK c R gs m π) fs ∧ (SK c R gs m π fs).IsLeaf) q) ↔
    (∀ q, ¬ Missed (SK c R' gs m π)
      (fun fs => Reach (SK c R' gs m π) fs ∧ (SK c R' gs m π fs).IsLeaf) q) :=
  forall_congr' fun q => not_congr (missed_records_iff (S := stepRes c π) (fixedL := []) hA hA' q)

theorem foldErr_iff (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hA' : ∀ ρ ∈ gs, ARec.Rep w ρ (R' ρ))
    (π : Place) : FoldErr w gs R π ↔ FoldErr w gs R' π := by
  unfold FoldErr
  refine exists_congr fun πs => and_congr_right fun _ => ?_
  rw [readPrefix_records hA hA' πs]

theorem jScanAll_iff (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hA' : ∀ ρ ∈ gs, ARec.Rep w ρ (R' ρ))
    (b : Bool) (πs : List Place) :
    (∀ ρ ∈ jScan b R πs, ρ ∈ gs) ↔ (∀ ρ ∈ jScan b R' πs, ρ ∈ gs) := by
  have h := jScanErr_records_iff (b := b) hA hA' πs
  constructor
  · intro h1 ρ hρ
    by_contra hn
    obtain ⟨σ, hσ, hσn⟩ := h.mpr ⟨ρ, hρ, hn⟩
    exact hσn (h1 σ hσ)
  · intro h1 ρ hρ
    by_contra hn
    obtain ⟨σ, hσ, hσn⟩ := h.mp ⟨ρ, hρ, hn⟩
    exact hσn (h1 σ hσ)

/-! ## `project` -/

theorem mem_memberPlaces_congr {P : Program} {lab : Nat} {a a' : ARep}
    (h : ∀ j, j ∈ a.parts.insts ↔ j ∈ a'.parts.insts) (ρ : Place) :
    ρ ∈ memberPlaces P lab a ↔ ρ ∈ memberPlaces P lab a' := by
  simp only [memberPlaces, List.mem_filterMap]
  exact exists_congr fun j => and_congr_left fun _ => h j

theorem projectDone_iff (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hA' : ∀ ρ ∈ gs, ARec.Rep w ρ (R' ρ))
    (Φ : Ir.Frame) (e : Expr) (lab : Nat) (π : Place) :
    ProjectDone w gs R Φ e lab π ↔ ProjectDone w gs R' Φ e lab π := by
  unfold ProjectDone
  rw [missedSK_iff hA hA' w.ctx .pass π]
  refine and_congr_right fun _ => ⟨fun ⟨he, hm⟩ => ⟨he, fun ρ hρ => hm ρ ?_⟩,
    fun ⟨he, hm⟩ => ⟨he, fun ρ hρ => hm ρ ?_⟩⟩
  · exact (mem_memberPlaces_congr (obsEq_of_rep (hA _ he) (hA' _ he)).insts ρ).mpr hρ
  · exact (mem_memberPlaces_congr (obsEq_of_rep (hA _ he) (hA' _ he)).insts ρ).mp hρ

/-! ## `first` and `last` -/

theorem ePend_all_iff (first : Bool) (vs : List Value) (ps : List Place) :
    (∀ j ρ, EPend first vs j ρ → ρ ∈ ps) ↔
      ∀ v ∈ vs, ∀ e Ψ, endT first v = some (.pending e Ψ) → (⟨Ψ, e⟩ : Place) ∈ ps := by
  constructor
  · intro h v hv e Ψ ht
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact h j _ ⟨_, e, Ψ, List.getElem?_eq_getElem hj, ht, rfl⟩
  · rintro h j ρ ⟨v, e, Ψ, hv, ht, rfl⟩
    exact h v (List.mem_of_getElem? hv) e Ψ ht

theorem endDone_iff (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hA' : ∀ ρ ∈ gs, ARec.Rep w ρ (R' ρ))
    (Φ : Ir.Frame) (l : Expr) (first : Bool) :
    EndDone w gs R Φ l first ↔ EndDone w gs R' Φ l first := by
  unfold EndDone
  rw [missedSK_iff hA hA' w.ctx .pass _]
  refine and_congr_right fun _ => ⟨fun ⟨hl, hp⟩ => ⟨hl, ?_⟩, fun ⟨hl, hp⟩ => ⟨hl, ?_⟩⟩
  · rw [ePend_all_iff] at hp ⊢
    exact fun v hv => hp v ((repLists_mem_congr (hA _ hl) (hA' _ hl) v).mpr hv)
  · rw [ePend_all_iff] at hp ⊢
    exact fun v hv => hp v ((repLists_mem_congr (hA _ hl) (hA' _ hl) v).mp hv)

/-! ## The body operators -/

theorem fScan_congr (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hA' : ∀ ρ ∈ gs, ARec.Rep w ρ (R' ρ)) :
    ∀ πs : List Place, (∀ ρ ∈ fScan R πs, ρ ∈ gs) → fScan R πs = fScan R' πs
  | [] => fun _ => rfl
  | ρ :: πs => fun h => by
    have hρ : ρ ∈ gs := h ρ (by simp [fScan])
    have hb := (obsEq_of_rep (hA ρ hρ) (hA' ρ hρ)).bool false
    simp only [fScan, ← hb]
    split
    · next hf =>
      have h' : ∀ σ ∈ fScan R πs, σ ∈ gs := fun σ hσ => h σ (by simp [fScan, hf, hσ])
      rw [fScan_congr hA hA' πs h']
    · rfl

theorem fScan_all_iff (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hA' : ∀ ρ ∈ gs, ARec.Rep w ρ (R' ρ))
    (πs : List Place) : (∀ ρ ∈ fScan R πs, ρ ∈ gs) ↔ (∀ ρ ∈ fScan R' πs, ρ ∈ gs) :=
  ⟨fun h => by rw [← fScan_congr hA hA' πs h]; exact h,
    fun h => by rw [← fScan_congr hA' hA πs h]; exact h⟩

theorem pendAt_congr (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hA' : ∀ ρ ∈ gs, ARec.Rep w ρ (R' ρ))
    {πs : List Place} (hs : ∀ ρ ∈ fScan R πs, ρ ∈ gs) (ts : List Thunk) (j : Nat) (ρ : Place) :
    PendAt (findPrefix (πs.map fun σ => (R σ).rep)) ts j ρ →
      PendAt (findPrefix (πs.map fun σ => (R' σ).rep)) ts j ρ := by
  rintro ⟨a, e, Ψ, ha, hb, ht, rfl⟩
  rw [← fScan_map, List.getElem?_map] at ha
  obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp ha
  have hσg : σ ∈ gs := hs σ (List.mem_of_getElem? hσ)
  refine ⟨(R' σ).rep, e, Ψ, ?_, ?_, ht, rfl⟩
  · rw [← fScan_map, List.getElem?_map, ← fScan_congr hA hA' πs hs, hσ]
    rfl
  · rw [← (obsEq_of_rep (hA σ hσg) (hA' σ hσg)).bool true]
    exact hb

theorem findDone_imp (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hA' : ∀ ρ ∈ gs, ARec.Rep w ρ (R' ρ))
    (πs : List Place) (ts : List Thunk) : FindDone gs R πs ts → FindDone gs R' πs ts := by
  rintro ⟨hs, hp⟩
  refine ⟨(fScan_all_iff hA hA' πs).mp hs, fun j ρ h => hp j ρ ?_⟩
  exact pendAt_congr hA' hA ((fScan_all_iff hA hA' πs).mp hs) ts j ρ h

theorem overDone_imp (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hA' : ∀ ρ ∈ gs, ARec.Rep w ρ (R' ρ))
    (Φ : Ir.Frame) (x l e : Expr) (ts : List Thunk) :
    OverDone gs R Φ x l e ts → OverDone gs R' Φ x l e ts := by
  rintro ⟨h1, h2, h3⟩
  refine ⟨fun hX => ?_, fun hf => findDone_imp hA hA' _ ts (h2 hf), fun b hb => ?_⟩
  · rw [← readPrefix_records hA hA']
    exact h1 hX
  · exact (jScanAll_iff hA hA' b _).mp (h3 b hb)

theorem bodyDone_imp (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hA' : ∀ ρ ∈ gs, ARec.Rep w ρ (R' ρ))
    (Φ : Ir.Frame) (x l e : Expr) : BodyDone w gs R Φ x l e → BodyDone w gs R' Φ x l e := by
  rintro ⟨hl, h⟩
  refine ⟨hl, fun hnt => ⟨fun hm => ?_, fun hX v hv ts hts => ?_⟩⟩
  · exact (missedSK_iff hA hA' w.ctx .pass _).mp ((h hnt).1 hm)
  · exact overDone_imp hA hA' Φ x l e ts
      ((h hnt).2 hX v ((repLists_mem_congr (hA _ hl) (hA' _ hl) v).mpr hv) ts hts)

/-! ## `unique` and `index` -/

theorem any_congr_mem {α : Type} {l l' : List α} {f f' : α → Bool} (hm : ∀ x, x ∈ l ↔ x ∈ l')
    (hf : ∀ x, f x = f' x) : l.any f = l'.any f' := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, (hm x).mp hx, by rw [← hf]; exact h⟩,
    fun ⟨x, hx, h⟩ => ⟨x, (hm x).mpr hx, by rw [hf]; exact h⟩⟩

variable {A A' : Place → ARec}

theorem keyChoice_true_congr (hO : ∀ ρ, ObsEq (A ρ).rep (A' ρ).rep) (P : Program) (j : Instance) :
    keyChoice P (repOf A) j (fun _ => true) = keyChoice P (repOf A') j (fun _ => true) := by
  unfold keyChoice
  split
  · next ps _ =>
    congr 1
    exact List.all_congr rfl fun p => by rw [(hO p).empty]
  · rfl

theorem keysEvery_congr (hO : ∀ ρ, ObsEq (A ρ).rep (A' ρ).rep) (P : Program) (ts : List Thunk) :
    keysEvery P (repOf A) ts = keysEvery P (repOf A') ts := by
  unfold keysEvery
  refine List.all_congr rfl fun t => ?_
  cases t with
  | ready u =>
    simp only [elemViolation, Bool.false_or]
    cases u <;> simp only [elemInsts, List.any_cons, List.any_nil, keyChoice_true_congr hO]
  | pending e Ψ =>
    simp only [elemViolation, elemInsts, repOf]
    rw [(hO _).viol]
    congr 1
    exact any_congr_mem (hO _).insts (keyChoice_true_congr hO P)

theorem keysLooked_imp (hO : ∀ ρ, ObsEq (A ρ).rep (A' ρ).rep) (gv ps : List Place) :
    KeysLooked gv A ps → KeysLooked gv A' ps := by
  rintro (h | ⟨d, σ, hd, he, hp⟩)
  · exact Or.inl h
  · exact Or.inr ⟨d, σ, hd, by rw [← (hO σ).empty]; exact he, hp⟩

theorem elemLooked_imp (hO : ∀ ρ, ObsEq (A ρ).rep (A' ρ).rep) (gv : List Place) (P : Program)
    (t : Thunk) : ElemLooked gv A P t → ElemLooked gv A' P t := by
  rintro ⟨hr, hk⟩
  refine ⟨hr, fun u hu j ps hj hps => keysLooked_imp hO gv ps (hk u ?_ j ps hj hps)⟩
  cases t with
  | ready u' => exact hu
  | pending e Ψ =>
    simp only [elemVals, List.mem_map] at hu ⊢
    obtain ⟨j', hj', rfl⟩ := hu
    exact ⟨j', ((hO _).insts j').mpr hj', rfl⟩

theorem keysDone_imp (hO : ∀ ρ, ObsEq (A ρ).rep (A' ρ).rep) (gv : List Place) (P : Program)
    (ts : List Thunk) : KeysDone gv A P ts → KeysDone gv A' P ts := by
  rintro ⟨k, hk, he, hl⟩
  refine ⟨k, hk, ?_, fun t ht => elemLooked_imp hO gv P t (hl t ht)⟩
  rcases he with he | he
  · exact Or.inl he
  · exact Or.inr (by rw [← keysEvery_congr hO]; exact he)

theorem hideR_obsEq (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hA' : ∀ ρ ∈ gs, ARec.Rep w ρ (R' ρ))
    (ρ : Place) : ObsEq (hideR gs R ρ).rep (hideR gs R' ρ).rep := by
  by_cases h : ρ ∈ gs
  · rw [hideR_of_mem h, hideR_of_mem h]
    exact obsEq_of_rep (hA ρ h) (hA' ρ h)
  · rw [hideR_hid h, hideR_hid h]
    exact ObsEq.refl _

theorem keyedDone_imp (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hA' : ∀ ρ ∈ gs, ARec.Rep w ρ (R' ρ))
    (Φ : Ir.Frame) (l : Expr) : KeyedDone w gs R Φ l → KeyedDone w gs R' Φ l := by
  rintro ⟨hl, h⟩
  exact ⟨hl, fun hnt v ts hv hts =>
    keysDone_imp (hideR_obsEq hA hA') gs w.ctx.prog ts (h hnt v ts hv hts)⟩

/-! ## `lookup` -/

theorem rioDone_imp (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hA' : ∀ ρ ∈ gs, ARec.Rep w ρ (R' ρ))
    (πs : List Place) : RIODone gs R πs → RIODone gs R' πs := by
  rintro ⟨m, hm, hin, hne, hlast⟩
  have hO : ∀ σ ∈ πs.take m, ObsEq (R σ).rep (R' σ).rep := fun σ hσ =>
    obsEq_of_rep (hA σ (hin σ hσ)) (hA' σ (hin σ hσ))
  refine ⟨m, hm, hin, fun j σ hj hjm => ?_, ?_⟩
  · have hσ : σ ∈ πs.take m := by
      rw [List.mem_iff_getElem?]
      exact ⟨j, by rw [List.getElem?_take]; simp [show j < m by omega, hj]⟩
    rw [← (hO σ hσ).empty]
    exact hne j σ hj hjm
  · rcases hlast with h | ⟨σ, hσ, hm0, he⟩
    · exact Or.inl h
    · have hσ' : σ ∈ πs.take m := by
        rw [List.mem_iff_getElem?]
        exact ⟨m - 1, by rw [List.getElem?_take]; simp [show m - 1 < m by omega, hσ]⟩
      exact Or.inr ⟨σ, hσ, hm0, by rw [← (hO σ hσ').empty]; exact he⟩

theorem lookupDone_imp (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hA' : ∀ ρ ∈ gs, ARec.Rep w ρ (R' ρ))
    (Φ : Ir.Frame) (t : Expr) (ks : List Expr) : LookupDone gs R Φ t ks → LookupDone gs R' Φ t ks := by
  rintro ⟨ht, h⟩
  refine ⟨ht, fun he => rioDone_imp hA hA' _ (h ?_)⟩
  rw [(obsEq_of_rep (hA _ ht) (hA' _ ht)).empty]
  exact he

/-! ## The error model -/

/-- **The error model of every rule is the same for any two sets of records exact for the places
given.** -/
theorem aErrRule_imp (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hA' : ∀ ρ ∈ gs, ARec.Rep w ρ (R' ρ))
    (Φ : Ir.Frame) (x : Expr) : AErrRule w gs R Φ x → AErrRule w gs R' Φ x := by
  cases x
  all_goals first
    | exact (searchErr_iff hA hA' w.ctx).mp
    | exact (foldErr_iff hA hA' _).mp
    | exact fun h hd => h ((projectDone_iff hA hA' _ _ _ _).mpr hd)
    | exact fun h hd => h (bodyDone_imp hA' hA _ _ _ _ hd)
    | exact fun h hd => h ((endDone_iff hA hA' _ _ _).mpr hd)
    | exact fun h hd => h (keyedDone_imp hA' hA _ _ hd)
    | exact fun h hd => h (lookupDone_imp hA' hA _ _ _ hd)
    | exact (jScanErr_records_iff hA hA' _).mp

theorem aErr_records_iff (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hA' : ∀ ρ ∈ gs, ARec.Rep w ρ (R' ρ))
    (π : Place) : AErr w gs R π ↔ AErr w gs R' π :=
  and_congr_right fun _ =>
    ⟨aErrRule_imp hA hA' π.frame π.expr, aErrRule_imp hA' hA π.frame π.expr⟩

end Inv

/-- **The step at `π` is done at the places `gs` given**: no set of records exact for `gs` has the
error of the rule at `π` (`AErr`). It does not depend on records. -/
def StepDone (w : World) (π : Place) (gs : List Place) : Prop :=
  StepDoneOf w gs fun R => AErr w gs R π

/-- **`Ok` gives `StepDone`, `Err` gives `¬ StepDone`**, from the determinism of one run at exact
records. -/
theorem stepDone_of_astepDet {w : World} {gs : List Place} {R : Place → ARec} {π : Place}
    (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ))
    {r : (core.result.Result eval.query.astep.AResult eval.outcome.Place) × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place}
    (hd : AStepDet (AErr w gs R π) r) :
    (∀ x, r.1 = .Ok x → StepDone w π gs) ∧ (∀ q, r.1 = .Err q → ¬ StepDone w π gs) := by
  have h := stepDone_of_det (E := fun R => AErr w gs R π)
    (fun R R' hR hR' => aErr_records_iff hR hR' π) hA hd
  exact ⟨h.2, h.1⟩

end Lemma.Link.QueryAStep
