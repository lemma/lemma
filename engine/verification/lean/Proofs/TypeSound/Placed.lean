module
public import Proofs.StructuralSetup
public import Proofs.OccurrenceShape
public import Proofs.TypeSound.Main4
public import Proofs.TypeSound.F_Iter
public import Proofs.TypeSound.P_OccTyped
public import Proofs.TypeSound.F_Logic
public import Proofs.TypeSound.P_OccA
public import Proofs.PlacedIn

/-! Type soundness of the places of a request: every place of `PlacedIn` is framed, its parts and the
bodies of its list operators included. -/

@[expose] public section

namespace Lemma.Ir

variable {mode : LengthMode}

open Classical

theorem typed_part {P : Program} {Γ : Scope} {e p : Expr} {T : Ty} (hT : Typed P Γ e T)
    (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) (hp : p ∈ e.parts) : ∃ T', Typed P Γ p T' := by
  obtain ⟨T', -, hP⟩ := Typed.principal hT
  exact parts_typed hP hn hg hp

theorem typed_given {P : Program} {Γ : Scope} {l : Nat} {fb : Option Expr} {f : Expr} {T : Ty}
    (hT : Typed P Γ (.given l fb) T) (hp : f ∈ fb.toList) : ∃ T', Typed P Γ f T' := by
  obtain ⟨T', -, hP⟩ := Typed.principal hT
  cases hP with
  | given hT1 hf =>
    have hf' : fb = some f := by cases fb <;> simp_all
    exact ⟨_, hf f hf'⟩

namespace PlacedFramed

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}

/-- The value of a place of `PlacedIn`: typed, or the number of a size. -/
def ValQFor (mode : LengthMode) (c : Ctx) (A : Annotations) (v : Value) : Prop :=
  (∃ (Φ : Frame) (T : Ty) (n : Nat), ValTyFor mode c.prog A Φ v T n) ∨ ∃ q, v.magnitude = some q

theorem ann_body {P : Program} (shape : Shaped P A) {d : Nat} {Γ : Scope} {ns : List Nat} {e l b : Expr}
    {a : Ann} (ho : Occ P A d Γ ns e a) (hb : e.bodyOp? = some (l, b)) :
    ∃ al ab, a.parts = [al, ab] := by
  have hl := ho.arity shape
  rw [Expr.parts_of_bodyOp hb] at hl
  obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp hl
  exact ⟨x, y, hxy⟩

theorem sizeOf_framedParts {Φ : Frame} {e p : Expr} {m u : Nat} {j : Instance}
    (hpl : (⟨Φ, e⟩ : Place) = ⟨j.sizeFrame, .sizeOf m u⟩) (hp : p ∈ e.framedParts) : False := by
  simp only [Place.mk.injEq] at hpl
  rw [hpl.2] at hp
  simp [Expr.framedParts, Expr.bodyOp?, Expr.parts] at hp

theorem sizeOf_bodyOp {Φ : Frame} {e l b : Expr} {m u : Nat} {j : Instance}
    (hpl : (⟨Φ, e⟩ : Place) = ⟨j.sizeFrame, .sizeOf m u⟩) (hb : e.bodyOp? = some (l, b)) : False := by
  simp only [Place.mk.injEq] at hpl
  rw [hpl.2] at hb
  simp [Expr.bodyOp?] at hb

theorem sizeOf_valQ (hA : IsAnswer c es) {π : Place} {v : Value} {m u : Nat} {j : Instance}
    (hpl : π = ⟨j.sizeFrame, .sizeOf m u⟩) (hv : Memo.ofEntries es π = some (.val v)) :
    ∃ q, v.magnitude = some q := by
  subst hpl
  exact sizeOf_value hA hv

/-- Framing is kept by every way that `PlacedIn` reaches a place. -/
theorem of_sound (I : InfraFor mode) (hS : StructuralSetup c A) (hA : IsAnswer c es)
    (hsnd : SoundInFor mode c A (Memo.ofEntries es))
    (reads : ∀ {i : Nat} {e : Entry}, es[i]? = some e → FramedGFor mode c A e.place →
      ∀ r ∈ e.reads, FramedGFor mode c A r) :
    PlacedInd c es (FramedGFor mode c A) (ValQFor mode c A) := by
  refine
    { root := fun π hr => FramedG.of_typed (framed_root I hS.typed hr)
      part := ?_
      element := ?_
      read := fun i e hi hP r hr => reads hi hP r hr
      list := ?_
      value := ?_
      ready := ?_
      row := ?_
      inst := ?_
      size := ?_ }
  · intro Φ e p _ hP hp
    rcases hP with ⟨d, Γ, a, ns, hF, hocc, T, ht⟩ | ⟨m, u, j, hpl, -⟩
    · obtain ⟨T1, -, hTP⟩ := Typed.principal ht
      unfold Expr.framedParts at hp
      rcases hb : e.bodyOp? with _ | ⟨l, bd⟩
      · rw [hb] at hp
        obtain ⟨pa, hpa⟩ := FLogic.exists_mem_zip (hocc.arity hS.shaped) hp
        by_cases hg : e.IsGiven
        · obtain ⟨gl, fb, rfl⟩ : ∃ gl fb, e = Expr.given gl fb := by
            cases e <;> first | exact ⟨_, _, rfl⟩ | exact absurd hg (by simp [Expr.IsGiven])
          have hp' : p ∈ fb.toList := by simpa [Expr.parts] using hp
          obtain ⟨T', hT'⟩ := typed_given ht hp'
          exact Or.inl ⟨d, Γ, pa, ns, hF, Occ.fallback hocc (by simpa [Expr.parts] using hpa), T', hT'⟩
        · obtain ⟨T', hT'⟩ := parts_typed hTP hb hg hp
          exact Or.inl ⟨d, Γ, pa, ns, hF, Occ.part hocc hpa hb hg, T', hT'⟩
      · rw [hb] at hp
        simp only [List.mem_singleton] at hp
        subst hp
        obtain ⟨al, ab, hap⟩ := ann_body hS.shaped hocc hb
        obtain ⟨E0, T0, hlT, -⟩ := bodyOp_typed hTP hb
        exact Or.inl ⟨d, Γ, al, ns, hF, Occ.operand hocc hb hap, _, hlT⟩
    · exact (sizeOf_framedParts hpl hp).elim
  · intro Φ e l b v ts t j _ hP hb hl hv ht
    rcases hP with ⟨d, Γ, a, ns, hF, hocc, T, hT⟩ | ⟨m, u, j', hpl, -⟩
    · obtain ⟨T1, -, hTP⟩ := Typed.principal hT
      obtain ⟨al, ab, hap⟩ := ann_body hS.shaped hocc hb
      obtain ⟨E0, T0, hlT, hbd⟩ := bodyOp_typed hTP hb
      have hV : ValTyFor mode c.prog A Φ v (.list E0) al.length :=
        hsnd ⟨Φ, l⟩ _ hl d Γ al ns _ hF (Occ.operand hocc hb hap) hlT
      have hFr := FIter.body_frame_of_typed I (op := e) hS.typed hF hlT hV hv t
        (List.mem_of_getElem? ht) (j + 1)
      exact Or.inl ⟨d, Γ.push (.elem E0), ab, 0 :: ns, hFr, Occ.body hocc hb hap hlT hbd, T0, hbd⟩
    · exact (sizeOf_bodyOp hpl hb).elim
  · intro π ts t e Φ hP hv ht he
    rcases hP with ⟨d, Γ, a, ns, hF, hocc, T0, ht0⟩ | ⟨m, u, j, hpl, -⟩
    · match hsnd _ _ hv d Γ a ns T0 hF hocc ht0 with
      | .list _ hth =>
        match he ▸ hth _ ht with
        | .pending hf ho ht' _ _ => exact Or.inl ⟨_, _, _, _, hf, ho, _, ht'⟩
    · obtain ⟨q, hq⟩ := sizeOf_valQ hA hpl hv
      simp [Value.magnitude, Value.countMagnitude] at hq
  · intro π v hP hv
    rcases hP with ⟨d, Γ, a, ns, hF, hocc, T0, ht0⟩ | ⟨m, u, j, hpl, -⟩
    · exact Or.inl ⟨_, T0, a.length, hsnd _ _ hv d Γ a ns T0 hF hocc ht0⟩
    · exact Or.inr (sizeOf_valQ hA hpl hv)
  · intro ts t v hQ ht hr
    rcases hQ with ⟨Φ, T, n, hV⟩ | ⟨q, hq⟩
    · match hV with
      | .scalar h' => exact absurd h' (by simp [Value.OfElem])
      | .list _ hth =>
        match hr ▸ hth _ ht with
        | .ready h' => exact Or.inl ⟨_, _, _, h'⟩
    · simp [Value.magnitude, Value.countMagnitude] at hq
  · intro rows j ks hQ hr
    rcases hQ with ⟨Φ, T, n, hV⟩ | ⟨q, hq⟩
    · match hV with
      | .scalar h' => exact absurd h' (by simp [Value.OfElem])
      | .keyed _ _ _ hi hs _ => exact Or.inl ⟨Φ, _, n, ValTy.inst (hi _ hr) (hs _ hr)⟩
      | .keyedList _ hi hs => exact Or.inl ⟨Φ, _, n, ValTy.inst (hi _ hr) (hs _ hr)⟩
    · simp [Value.magnitude, Value.countMagnitude] at hq
  · intro j D m hQ hD hm
    rcases hQ with ⟨Φ, T, n, hV⟩ | ⟨q, hq⟩
    · match hV with
      | .inst hi _ => exact FramedG.of_typed (framed_member_place I hS.typed hi hD hm)
      | .row hi _ _ => exact FramedG.of_typed (framed_member_place I hS.typed hi hD hm)
    · simp [Value.magnitude, Value.countMagnitude] at hq
  · intro j D t r hQ hD ht hr
    rcases hQ with ⟨Φ, T, n, hV⟩ | ⟨q, hq⟩
    · have hi : InstTyFor mode c.prog A j := by
        match hV with
        | .inst hi _ => exact hi
        | .row hi _ _ => exact hi
      exact Or.inr ⟨t.measure, r.name, j, rfl, hi, D, r.size, hD,
        Definition.size_of_mem (hS.typed.2.2 _ D hD).1 ht hr⟩
    · simp [Value.magnitude, Value.countMagnitude] at hq

theorem ind (I : InfraFor mode) (F : FamiliesFor mode) (R : FramedFamiliesFor mode) (hS : mode.check c A L) (hA : IsAnswer c es) :
    PlacedInd c es (FramedGFor mode c A) (ValQFor mode c A) := by
  have hsnd : SoundInFor mode c A (Memo.ofEntries es) := by
    have := soundIn_take I F hS hA es.length
    rwa [List.take_length] at this
  exact of_sound I (LengthMode.structure_of_check hS) hA hsnd (fun hi hP r hr => framed_reads I F R hS hA hi hP r hr)

end PlacedFramed

/-- Every place of `PlacedIn` is framed. -/
theorem placedIn_framed (I : InfraFor mode) (F : FamiliesFor mode) (R : FramedFamiliesFor mode) {c : Ctx} {A : Annotations}
    {L : Limits} (hS : mode.check c A L) {es : List Entry} (hA : IsAnswer c es) {π : Place}
    (h : PlacedIn c es π) : FramedGFor mode c A π :=
  (PlacedFramed.ind I F R hS hA).holds hA h

end Lemma.Ir
