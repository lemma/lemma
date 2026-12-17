module
public import Proofs.TypeSound.P_TypedWF
public import Proofs.OccurrenceShape
public import Proofs.TypeSound.Infra

/-! The local soundness lemma of the folds: a sum and a product. The places that
they read are the list operand and then the body, in the frame extended by each element, strictly.
Each partial result of the fold has the type of the result. -/

@[expose] public section

namespace Lemma.Ir

variable {mode : LengthMode}

open Classical

namespace FFold

theorem violationOf_cases {S : List Source} {o : Outcome} (h : violationOf S = some o) :
    ∃ S' h', o = .violation S' h' := by
  unfold violationOf at h
  split at h
  · simp at h
  · cases h
    exact ⟨_, _, rfl⟩

theorem strict_cases {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (h : strict os f = some o) :
    (∃ S h', o = .violation S h') ∨
      ∃ vs, os.mapM Outcome.value? = some vs ∧ f vs = some o := by
  unfold strict at h
  by_cases hv : os.all Outcome.IsVal = true
  · simp only [hv, ite_true] at h
    cases hm : os.mapM Outcome.value? with
    | none => simp [hm] at h
    | some vs =>
      rw [hm] at h
      exact Or.inr ⟨vs, rfl, by simpa using h⟩
  · simp only [hv] at h
    exact Or.inl (violationOf_cases h)

/-- When the outcomes read are all values, every place read has its value. -/
theorem gets_values {M : Memo} {ps : List Place} {os : List Outcome}
    (h : Gets M ps os) {vs : List Value} (hm : os.mapM Outcome.value? = some vs) :
    List.Forall₂ (fun π v => M π = some (.val v)) ps vs := by
  induction h generalizing vs with
  | nil =>
    simp at hm
    subst hm
    exact List.Forall₂.nil
  | @cons π ps o os hmem _ ih =>
    cases o with
    | violation _ _ => simp [Outcome.value?] at hm
    | val v =>
      simp only [List.mapM_cons, Outcome.value?] at hm
      cases hm' : os.mapM Outcome.value? with
      | none => simp [hm'] at hm
      | some vs' =>
        simp [hm'] at hm
        subst hm
        exact List.Forall₂.cons hmem (ih hm')

theorem forall₂_right_mem {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp at hy
  | cons hr _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, by simp, hr⟩
    · obtain ⟨x, hx, hrx⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hrx⟩

/-! ## The folds keep the type -/

theorem opType_add {T : Elem} {P : Program}
    (hT : T = .number ∨ ∃ m, T = .measure m ∧ m.WF P) :
    opType .add [(T, none), (T, none)] = some T := by
  rcases hT with rfl | ⟨m, rfl, hm⟩
  · simp [opType, addType, Elem.kind?, Elem.ofDim]
  · cases m with
    | ratio => simp [opType, addType]
    | dimension d =>
      have hd : d ≠ 0 := hm.1
      simp [opType, addType, Elem.kind?, Elem.ofDim, hd]

theorem opType_mul {T : Elem} (hT : T = .number ∨ T = .measure .ratio) :
    opType .mul [(T, none), (T, none)] = some T := by
  rcases hT with rfl | rfl
  · simp [opType, mulType, Elem.kind?, Elem.ofDim]
  · simp [opType, mulType, Elem.kind?]

/-- An outcome of a fold: a value of the type, or a violation. -/
def Good (T : Elem) (o : Outcome) : Prop :=
  (∃ r, o = .val r ∧ r.OfElem T) ∨ ∃ S h, o = .violation S h

theorem foldOut_sound (c : Ctx) (Φ : Frame) (op : Op) (T : Elem)
    (hop : opType op [(T, none), (T, none)] = some T) :
    ∀ (vs : List Value) (acc : Value) (o : Outcome), acc.OfElem T → (∀ v ∈ vs, v.OfElem T) →
      foldOut c Φ op acc vs = some o → Good T o := by
  intro vs
  induction vs with
  | nil =>
    intro acc o hacc _ h
    simp only [foldOut, Option.some.injEq] at h
    subst h
    exact Or.inl ⟨acc, rfl, hacc⟩
  | cons v vs ih =>
    intro acc o hacc hvs h
    have hv : v.OfElem T := hvs v (by simp)
    have hops : Operands [acc, v] [T, T] [none, none] := by
      refine ⟨rfl, rfl, ?_, ?_⟩
      · intro p hp
        simp at hp
        rcases hp with rfl | rfl <;> assumption
      · intro p hp q hq
        simp at hp
        rcases hp with rfl | rfl <;> simp at hq
    obtain ⟨res, hres, hok⟩ := primitiveSound c.δ op [acc, v] [T, T] [none, none] T hops hop
    unfold foldOut at h
    rw [hres] at h
    cases res with
    | ok r' =>
      exact ih r' o (hok r' rfl) (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) h
    | error cause =>
      simp only [Option.some.injEq] at h
      subst h
      exact Or.inr ⟨_, _, rfl⟩

theorem zeroOf_ofElem {T : Elem} {z : Value} (h : zeroOf T = some z) : z.OfElem T := by
  have hf : Fits 0 := ⟨by simp,
    by simpa using Nat.one_lt_two_pow (show bits ≠ 0 by simp [bits])⟩
  cases T with
  | measure m =>
    cases m with
    | ratio => simp [zeroOf] at h; subst h; exact ⟨rfl, hf⟩
    | dimension d => simp [zeroOf] at h; subst h; exact ⟨rfl, hf⟩
  | number => simp [zeroOf] at h; subst h; exact hf
  | _ => simp [zeroOf] at h

theorem sumOut_sound (c : Ctx) (Φ : Frame) (T : Elem)
    (hT : T = .number ∨ ∃ m, T = .measure m ∧ m.WF c.prog) (vs : List Value)
    (hvs : ∀ v ∈ vs, v.OfElem T) (o : Outcome) (h : sumOut c Φ T vs = some o) :
    Good T o := by
  unfold sumOut at h
  cases hz : zeroOf T with
  | none => simp [hz] at h
  | some z =>
    simp only [hz, Option.bind_some] at h
    exact foldOut_sound c Φ .add T (opType_add hT) vs z o (zeroOf_ofElem hz) hvs h

theorem productOut_sound (c : Ctx) (Φ : Frame) (T : Elem)
    (hT : T = .number ∨ T = .measure .ratio) (vs : List Value)
    (hvs : ∀ v ∈ vs, v.OfElem T) (o : Outcome) (h : productOut c Φ vs = some o) :
    Good T o := by
  cases vs with
  | nil =>
    simp only [productOut, Option.some.injEq] at h
    subst h
    exact Or.inr ⟨_, _, rfl⟩
  | cons v vs =>
    exact foldOut_sound c Φ .mul T (opType_mul hT) vs v o (hvs v (by simp))
      (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) h

/-! ## The places read -/

theorem valTy_scalar {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {T : Elem} {n : Nat}
    (hT : T = .number ∨ ∃ m, T = .measure m) (h : ValTyFor mode P A Φ v (.elem T) n) : v.OfElem T := by
  rcases hT with rfl | ⟨m, rfl⟩ <;> cases h with
  | scalar h => exact h

/-- What a fold reads: its list operand is a list of thunks of the type of an element, and its body
is, in the frame extended by each, of the type of the result. -/
theorem fold_val (I : InfraFor mode) {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo} {Φ : Frame}
    {Γ : Scope} {ns : List Nat} {d : Nat} {e l b : Expr} {a al ab : Ann} {E T : Elem}
    (H : LocalHypFor mode c A L Mi Φ Γ ns) (hocc : Occ c.prog A d Γ ns e a)
    (hbo : e.bodyOp? = some (l, b)) (hp : a.parts = [al, ab])
    (hlT : Typed c.prog Γ l (.list E)) (hbT : Typed c.prog (Γ.push (.elem E)) b (.elem T))
    (hT : T = .number ∨ ∃ m, T = .measure m)
    {ts : List Thunk} {os : List Outcome} {o : Outcome}
    {f : List Value → Option Outcome} {v : Value}
    (hl : Mi ⟨Φ, l⟩ = some (.val v)) (hva : v.asList? = some ts)
    (h : Gets Mi (elementPlaces e Φ ts b) os)
    (ho : strict os f = some o)
    (hf : ∀ vs o, (∀ v ∈ vs, v.OfElem T) → f vs = some o → Good T o) :
    OutcomeTyFor mode c.prog A Φ (.elem T) a.length o := by
  have hbw : ∀ T' ∈ Γ.binders, T'.WF c.prog Γ.definition := by
    cases H.frame with
    | mk hw' _ _ _ _ _ => exact hw'
  have hwE : Ty.WF c.prog Γ.definition (.elem E) :=
    (LengthMode.structure_of_check H.setup).typed.expression_wf (T := .list E) hbw hlT
  have hoccl : Occ c.prog A d Γ ns l al := Occ.operand hocc hbo hp
  have hoccb : Occ c.prog A d (Γ.push (.elem E)) (0 :: ns) b ab := Occ.body hocc hbo hp hlT hbT
  have hv := H.sound _ _ hl d Γ al ns (.list E) H.frame hoccl hlT
  have hv' : ValTyFor mode c.prog A Φ v (.list E) al.length := hv
  have hth : ∀ t ∈ ts, ThunkTyFor mode c.prog A Φ t (.elem E) 0 := by
    obtain ⟨u, hu, -, h⟩ := hv'.asList
    rw [hva] at hu
    cases hu
    exact h
  have hplace : ∀ π ∈ elementPlaces e Φ ts b, ∀ o', Mi π = some o' →
      ∃ Φ', OutcomeTyFor mode c.prog A Φ' (.elem T) ab.length o' := by
    intro π hπ o' hm
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hπ
    have hfr := I.frameExtend c.prog A Φ Γ ns e ts[i] (.elem E) 0 (i + 1) H.frame
      (hth _ (List.getElem_mem hi)) hwE
    exact ⟨_, H.sound _ _ hm d _ ab _ (.elem T) hfr hoccb hbT⟩
  rcases strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, hm, hfo⟩
  · trivial
  · have hF := gets_values h hm
    have hall : ∀ v ∈ vs, v.OfElem T := by
      intro v hv
      obtain ⟨π, hπ, hm'⟩ := forall₂_right_mem hF hv
      obtain ⟨Φ', hty⟩ := hplace π hπ _ hm'
      exact valTy_scalar hT hty
    rcases hf vs o hall hfo with ⟨r, rfl, hr⟩ | ⟨S, h', rfl⟩
    · exact ValTy.scalar hr
    · trivial

/-- What a fold reads when its list operand has no value: a violation. -/
theorem fold_none {c : Ctx} {A : Annotations} {Φ : Frame} {T : Elem} {n : Nat} {o : Outcome}
    (hn : o.NoValue) : OutcomeTyFor mode c.prog A Φ (.elem T) n o := by
  cases o with
  | val v => exact absurd rfl (hn v)
  | violation _ _ => trivial

end FFold

theorem soundFam_fold (I : InfraFor mode) : SoundFamFor mode Fam.fold := by
  intro c A L Mi Φ Γ ns d e a T rs o hfam hyp hocc hP hstep
  have hl := hocc.arity (LengthMode.structure_of_check hyp.setup).shaped
  have hl2 : a.parts.length = 2 := by
    cases e <;> simp [Fam.fold, Expr.parts] at hfam hl ⊢ <;> omega
  obtain ⟨al, ab, hp⟩ : ∃ al ab, a.parts = [al, ab] := by
    match h : a.parts, hl2 with
    | [x, y], _ => exact ⟨x, y, rfl⟩
  cases hP with
  | sum hlT hbT hT hw =>
    cases hstep with
    | sum hlm hva h ho =>
      rename_i ts os
      refine FFold.fold_val I hyp hocc (by rfl) hp hlT hbT ?_ hlm hva h ho ?_
      · rcases hT with rfl | ⟨m, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨m, rfl⟩
      · intro vs o' hvs hf
        refine FFold.sumOut_sound c _ _ ?_ vs hvs o' hf
        rcases hT with rfl | ⟨m, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨m, rfl, hw⟩
    | sumNone hlm hn => exact FFold.fold_none hn
  | product hlT hbT hT =>
    cases hstep with
    | product hlm hva h ho =>
      rename_i ts os
      refine FFold.fold_val I hyp hocc (by rfl) hp hlT hbT ?_ hlm hva h ho ?_
      · rcases hT with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨_, rfl⟩
      · intro vs o' hvs hf
        exact FFold.productOut_sound c _ _ hT vs hvs o' hf
    | productNone hlm hn => exact FFold.fold_none hn
  | _ => exact hfam.elim

end Lemma.Ir
