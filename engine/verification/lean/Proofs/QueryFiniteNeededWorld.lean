module
public import Proofs.FramesSited
public import Proofs.Explains
public import Specification.Ir.QueryWorld

/-! The invariant behind `needed` (prefix `finN`), in a world: when `G` holds at the root,
is kept by a row at a position of `1` or more and by an application, and holds at the row at the
position `0` that a `given` whose value may still change may have (`Supplied.rows`), every outcome
that a place in a frame whose instances satisfy `G` may have, every element its lists may hold and
every place its rule may read keep `G`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryFiniteNeeded

open FramesSitedProof

/-! ## Instances whose paths satisfy `G`

`FramesSited` for the predicate that holds at a definition and a path when `G` holds at the path. -/

/-- Every instance in a value, through ranges, lists, keyed tables and the frames of pending
thunks, has a path that satisfies `G`. -/
abbrev FinNV (G : Key → Prop) : Value → Prop := AtV (fun _ p => G p)

abbrev FinNT (G : Key → Prop) : Thunk → Prop := AtT (fun _ p => G p)

/-- An instance whose path satisfies `G`, and whose arguments do. -/
abbrev FinNI (G : Key → Prop) : Instance → Prop := AtI (fun _ p => G p)

abbrev FinNF (G : Key → Prop) : Frame → Prop := AtF (fun _ p => G p)

/-- An outcome whose instances satisfy `G`: a violation, or such a value. -/
abbrev FinNO (G : Key → Prop) : Outcome → Prop := AtO (fun _ p => G p)

/-- A memo keeps `G`: a place in a frame whose instances satisfy `G` has an outcome whose instances
do. -/
abbrev SoundFinN (G : Key → Prop) (M : Memo) : Prop := SoundAt (fun _ p => G p) M

variable {G : Key → Prop}

/-- The rule of a place in a frame whose instances all satisfy `G`, read in a memo that keeps `G`,
gives an outcome whose instances satisfy `G` and reads places in such frames, when `G` holds at the
root and is kept by a row at a position of `1` or more and by an application. -/
theorem step_finN {c : Ctx} {M : Memo} (hroot : G [])
    (hGrow : ∀ p l j, G p → G (p ++ [.label l, .position (j + 1)]))
    (hGapp : ∀ p n (ps : List Nat), G p → G (p ++ [.application n] ++ ps.map .position))
    (hM : SoundFinN G M) {π : Place} {rs : List Place} {o : Outcome}
    (hF : FinNF G π.frame) (h : Step c M π rs o) :
    FinNO G o ∧ ∀ r ∈ rs, FinNF G r.frame :=
  step_at hroot (fun _ n _ _ => hGapp _ n _ hF.instance'.holds)
    (fun l _ _ _ _ _ _ j => hGrow _ l j hF.instance'.holds) hM hF h

theorem finN_rigid : ∀ {v : Value}, v.Rigid → FinNV G v
  | _, .scalar h => by
    rename_i v
    cases v <;> simp [view] at h <;> constructor
  | _, .range ha hb => .range (finN_rigid ha) (finN_rigid hb)

theorem finN_rigid_out {o : Outcome} (hv : ∀ v, o = .val v → v.Rigid) : FinNO G o := by
  cases o with
  | val v => exact finN_rigid (hv v rfl)
  | violation => trivial

theorem finN_thunk_frame {e : Expr} {Ψ : Frame} (h : FinNT G (.pending e Ψ)) : FinNF G Ψ := by
  cases h with
  | pending hf => exact hf

theorem finN_thunk_reads {t : Thunk} (h : FinNT G t) : ∀ r ∈ t.reads, FinNF G r.frame := by
  cases h with
  | ready => simp [Thunk.reads]
  | pending hf =>
    intro r hr
    simp only [Thunk.reads, List.mem_singleton] at hr
    subst hr
    exact hf

theorem finN_bound_frame {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} {op : Expr}
    (hF : FinNF G Φ) (hk : Φ.bound[k]? = some ((.pending l Ψ, 0), op)) : FinNF G Ψ :=
  finN_thunk_frame (hF.bound _ (List.mem_of_getElem? hk))

/-- Forcing a thunk whose instances satisfy `G`, reading places whose outcomes keep `G`. -/
theorem finN_forces {M : Memo} {t : Thunk} {rs : List Place} {o : Outcome}
    (h : Forces M t rs o) (ht : FinNT G t)
    (hM : ∀ r ∈ rs, ∀ o', M r = some o' → FinNF G r.frame → FinNO G o') :
    FinNO G o ∧ ∀ r ∈ rs, FinNF G r.frame := by
  cases h with
  | ready =>
    cases ht with
    | ready hv => exact ⟨hv, by simp⟩
  | pending hm =>
    have hf := finN_thunk_frame ht
    refine ⟨hM _ (by simp) _ hm hf, ?_⟩
    intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    exact hf

/-- The memo that keeps only the places read. -/
noncomputable def finNOn (M : Memo) (rs : List Place) : Memo :=
  fun r => if r ∈ rs then M r else none

theorem finN_on_eq (M : Memo) (rs : List Place) : M.EqOn (finNOn M rs) rs := by
  intro r hr
  simp [finNOn, hr]

theorem finN_on_sound {M : Memo} {rs : List Place}
    (hM : ∀ r ∈ rs, ∀ o', M r = some o' → FinNF G r.frame → FinNO G o') :
    SoundFinN G (finNOn M rs) := by
  intro π o h hF
  unfold finNOn at h
  split at h
  · exact hM π (by assumption) o h hF
  · cases h

/-- What a world needs for the invariant. -/
structure FinNHyp (G : Key → Prop) (w : World) : Prop where
  root : G []
  row : ∀ p l j, G p → G (p ++ [.label l, .position (j + 1)])
  app : ∀ p n (ps : List Nat), G p → G (p ++ [.application n] ++ ps.map .position)
  supplied : ∀ (Φ : Frame) (l : Nat) (T : Ty) (dd : Nat), w.Unsettled Φ l T →
    (T = .list (.inst {dd}) ∨ T = .list (.row dd)) → G Φ.instance.path →
    G (w.possibleRow Φ.instance l dd).path

variable {w : World}

theorem finN_supplied (H : FinNHyp G w) {Φ : Frame} {l : Nat} {T : Ty} {o : Outcome}
    (hF : FinNF G Φ) (hs : w.Unsettled Φ l T) (ho : Supplied w Φ l T o) :
    FinNO G o := by
  cases ho with
  | shape => trivial
  | @rows dd hT =>
    refine AtV.list fun t ht => ?_
    simp only [List.mem_singleton] at ht
    subst ht
    have hp := H.supplied Φ l T dd hs hT hF.instance'.holds
    unfold World.possibleRow at hp ⊢
    split at hp <;> rename_i hh
    · simp only [hh, ↓reduceIte]
      exact AtT.ready (AtV.inst (AtI.mk hp (by simp)))
    · simp only [hh, ↓reduceIte]
      refine AtT.ready (AtV.inst (AtI.mk hp ?_))
      intro a ha
      obtain ⟨_, y, _, _, _, eq⟩ := RecursiveRows.captured_origin ha
      rw [eq]
      exact AtT.pending (hF.instance'.frame y)

mutual

theorem finN_mayOut (H : FinNHyp G w) {π : Place} {o : Outcome} (h : MayOut w π o)
    (hF : FinNF G π.frame) : FinNO G o :=
  match h with
  | .step h hr =>
    (finN_aStep H h (fun r hr' o' hM hFr => finN_mayOut H (hr r hr' o' hM) hFr) hF).1
  | .free _ _ hv => finN_rigid_out hv
  | .split _ _ _ hv => finN_rigid_out hv
  | .opened _ _ _ _ hv => finN_rigid_out hv
  | .unknown _ hv => finN_rigid_out hv
  | .element hk ht ho =>
    finN_forceOut H ho (finN_elemFrom H ht (finN_bound_frame hF hk))
  | .pick _ _ _ ht ho => finN_forceOut H ho (finN_elemFrom H ht hF)
  | .pickFree _ _ _ hv => finN_rigid_out hv
  | .product _ _ ho => finN_mayOut H ho (hF.extend (AtT.pending hF) 0)
  | .changing _ _ hv => finN_rigid_out hv

theorem finN_elemFrom (H : FinNHyp G w) {π : Place} {t : Thunk} (h : ElemFrom w π t)
    (hF : FinNF G π.frame) : FinNT G t :=
  match h with
  | .list h hv ht => AtV.asList_inv (finN_mayOut H h hF) hv _ ht
  | .map _ _ => AtT.pending (hF.extend (AtT.pending hF) 0)
  | .pass hr _ ht => finN_elemFrom H ht (finN_mayRead H hr hF)
  | .member _ _ _ hr ht => finN_elemFrom H ht (finN_mayRead H hr hF)
  | .picked _ _ _ hl ht => finN_elemFrom H ht (finN_thunk_frame (finN_elemFrom H hl hF))
  | .head hl hv _ ht =>
    finN_elemFrom H ht (finN_thunk_frame (AtV.asList_inv (finN_mayOut H hl hF) hv _
      List.mem_cons_self))
  | .tail hl hv hlt _ ht =>
    finN_elemFrom H ht (finN_thunk_frame (AtV.asList_inv (finN_mayOut H hl hF) hv _
      (List.mem_of_getLast? hlt)))
  | .found hl hv hk _ _ _ _ ht =>
    finN_elemFrom H ht (finN_thunk_frame (AtV.asList_inv (finN_mayOut H hl hF) hv _
      (List.mem_of_getElem? hk)))
  | .fallback _ _ _ ht => finN_elemFrom H ht hF

theorem finN_forceOut (H : FinNHyp G w) {t : Thunk} {o : Outcome} (h : ForceOut w t o)
    (ht : FinNT G t) : FinNO G o :=
  match h with
  | .ready => by cases ht with | ready hv => exact hv
  | .pending h => finN_mayOut H h (finN_thunk_frame ht)

theorem finN_mayRead (H : FinNHyp G w) {π ρ : Place} (h : MayRead' w π ρ)
    (hF : FinNF G π.frame) : FinNF G ρ.frame :=
  match h with
  | .step h hr hρ =>
    (finN_aStep H h (fun r hr' o' hM hFr => finN_mayOut H (hr r hr' o' hM) hFr) hF).2 _ hρ
  | .listOf _ _ => hF
  | .body _ _ _ => hF.extend (AtT.pending hF) 0
  | .element hk ht => finN_thunk_frame (finN_elemFrom H ht (finN_bound_frame hF hk))
  | .pick _ _ _ ht => finN_thunk_frame (finN_elemFrom H ht hF)
  | .keyElem _ _ _ ht => finN_thunk_frame (finN_elemFrom H ht hF)
  | .keyPlace _ _ _ ht hj hk hρ =>
    keyPlaces_sit (finN_forceOut H hj (finN_elemFrom H ht hF)).inst_inv hk _ hρ
  | .supplied _ _ _ _ _ _ hu hρ => finN_unitReads H hu _ hρ

theorem finN_keysW (H : FinNHyp G w) {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : KeysW w ts rs os) (ht : ∀ t ∈ ts, FinNT G t) :
    (∀ r ∈ rs, FinNF G r.frame) ∧ ∀ o ∈ os, FinNO G o :=
  match h with
  | .nil => ⟨by simp, by simp⟩
  | .cons hj hp hl hk hr => by
    have ht0 := ht _ List.mem_cons_self
    have hjI : FinNI G _ := (finN_forceOut H hj ht0).inst_inv
    have hps := keyPlaces_sit hjI hp
    obtain ⟨ih1, ih2⟩ := finN_keysW H hr (fun t ht' => ht t (List.mem_cons_of_mem _ ht'))
    refine ⟨?_, ?_⟩
    · intro r hr'
      rcases List.mem_append.mp hr' with hr' | hr'
      · rcases List.mem_append.mp hr' with hr' | hr'
        · exact finN_thunk_reads ht0 r hr'
        · exact hps r hr'
      · exact ih1 r hr'
    · intro o ho
      rcases List.mem_cons.mp ho with he | ho
      · rw [he]
        exact AtV.inst hjI
      · rcases List.mem_append.mp ho with ho | ho
        · obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp ho
          have hm' := (List.getElem?_eq_some_iff.mp hm).1
          rw [hl] at hm'
          have hpm := List.getElem?_eq_getElem hm'
          exact finN_mayOut H (hk m _ o hpm hm) (hps _ (List.mem_of_getElem? hpm))
        · exact ih2 o ho
  | .none hf _ hr => by
    have ht0 := ht _ List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := finN_keysW H hr (fun t ht' => ht t (List.mem_cons_of_mem _ ht'))
    refine ⟨?_, ?_⟩
    · intro r hr'
      rcases List.mem_append.mp hr' with hr' | hr'
      · exact finN_thunk_reads ht0 r hr'
      · exact ih1 r hr'
    · intro o ho
      rcases List.mem_cons.mp ho with he | ho
      · rw [he]
        exact finN_forceOut H hf ht0
      · exact ih2 o ho

theorem finN_aInstanceAt (H : FinNHyp G w) {q : Key} {i : Instance} {rs : List Place}
    (h : AInstanceAt w q i rs) : FinNI G i ∧ ∀ r ∈ rs, FinNF G r.frame :=
  match h with
  | .root => ⟨AtI.mk H.root (by simp), by simp⟩
  | .app hi _ h _ => by
    obtain ⟨ihi, ihr⟩ := finN_aInstanceAt H hi
    refine ⟨(finN_mayOut H h (ihi.frameOf _)).inst_inv, ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ihr r hr
    · rw [List.mem_singleton] at hr
      subst hr
      exact ihi.frameOf _
  | .row hi _ _ _ ht h _ => by
    obtain ⟨ihi, ihr⟩ := finN_aInstanceAt H hi
    have htT := finN_elemFrom H ht (ihi.frame _)
    refine ⟨(finN_forceOut H h htT).inst_inv, ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact ihr r hr
      · rw [List.mem_singleton] at hr
        subst hr
        exact ihi.frame _
    · exact finN_thunk_reads htT r hr

theorem finN_unitReads (H : FinNHyp G w) {f : Key × Nat × Nat × Int} {rs : List Place}
    (h : UnitReads w f rs) : ∀ r ∈ rs, FinNF G r.frame :=
  match h with
  | .size _ hi => by
    obtain ⟨ihi, ihr⟩ := finN_aInstanceAt H hi
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ihr r hr
    · rw [List.mem_singleton] at hr
      subst hr
      exact ihi.sizeFrame
  | .list _ _ hi _ _ _ => by
    obtain ⟨ihi, ihr⟩ := finN_aInstanceAt H hi
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ihr r hr
    · rw [List.mem_singleton] at hr
      subst hr
      exact ihi.frame _

theorem finN_aStep (H : FinNHyp G w) {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : AStep w M π rs o)
    (hM : ∀ r ∈ rs, ∀ o', M r = some o' → FinNF G r.frame → FinNO G o')
    (hF : FinNF G π.frame) : FinNO G o ∧ ∀ r ∈ rs, FinNF G r.frame :=
  match h with
  | .step h _ _ =>
    step_finN H.root H.row H.app (finN_on_sound hM) hF (Step.congr h (finN_on_eq M rs))
  | .supplied _ _ _ hs ho => ⟨finN_supplied H hF hs ho, by simp⟩
  | .openReads _ _ _ _ _ _ hu => ⟨trivial, finN_unitReads H hu⟩
  | .member hj _ _ h => by
    have hjI : FinNI G _ := (finN_mayOut H hj hF).inst_inv
    refine ⟨hM _ (by simp) _ h (hjI.frame _), ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hF
    · exact hjI.frame _
  | .head hl hv h => by
    have hts := AtV.asList_inv (finN_mayOut H hl hF) hv
    obtain ⟨h1, h2⟩ := finN_forces h (hts _ List.mem_cons_self)
      (fun r hr o' h' => hM r (List.mem_cons_of_mem _ hr) o' h')
    refine ⟨h1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h2 r hr
  | .tail hl hv ht h => by
    have hts := AtV.asList_inv (finN_mayOut H hl hF) hv
    obtain ⟨h1, h2⟩ := finN_forces h (hts _ (List.mem_of_getLast? ht))
      (fun r hr o' h' => hM r (List.mem_cons_of_mem _ hr) o' h')
    refine ⟨h1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h2 r hr
  | .found hl hv ht _ _ h _ => by
    have hts := AtV.asList_inv (finN_mayOut H hl hF) hv
    obtain ⟨h1, h2⟩ := finN_forces h (hts _ (List.mem_of_getElem? ht))
      (fun r hr o' h' => hM r (List.mem_append_right _ hr) o' h')
    refine ⟨h1, ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hF
      · exact elementPlaces_sit hF (fun t ht' => hts t (List.mem_of_mem_take ht')) _ r hr
    · exact h2 r hr
  | .keys _ hl hv h ho => by
    have hts := AtV.asList_inv (finN_mayOut H hl hF) hv
    obtain ⟨h1, h2⟩ := finN_keysW H h hts
    refine ⟨strict_sit ho h2 (fun vs hvs hf => keyedOut_sit hvs hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h1 r hr

end

end QueryFiniteNeeded

end Lemma.Ir
