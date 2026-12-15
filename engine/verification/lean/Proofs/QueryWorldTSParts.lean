module
public import Proofs.QueryWorldTSBase

/-! Part TS of the finite world (`sim_plan.md` section F): the places that a rule reads and that are
parts of its expression, members of instances, elements of lists and the places of thunks are well
typed, and what forcing a thunk gives. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace TS

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Occurrences of parts -/

theorem occ_part (H : Hyp w A L) {d : Nat} {Γ : Scope} {ns : List Nat} {e p : Expr} {a : Ann}
    (ho : Occ w.ctx.prog A d Γ ns e a) (hb : e.bodyOp? = none) (hg : ¬ e.IsGiven)
    (hp : p ∈ e.parts) : ∃ pa, Occ w.ctx.prog A d Γ ns p pa := by
  obtain ⟨pa, hpa⟩ := FLogic.exists_mem_zip (PlacedFramed.ann_parts infra H.setup ho) hp
  exact ⟨pa, Occ.part ho hpa hb hg⟩

theorem occ_operand (H : Hyp w A L) {d : Nat} {Γ : Scope} {ns : List Nat} {e l b : Expr} {a : Ann}
    (ho : Occ w.ctx.prog A d Γ ns e a) (hb : e.bodyOp? = some (l, b)) :
    ∃ al ab, a.parts = [al, ab] ∧ Occ w.ctx.prog A d Γ ns l al := by
  obtain ⟨al, ab, hp⟩ := PlacedFramed.ann_body infra H.setup ho hb
  exact ⟨al, ab, hp, Occ.operand ho hb hp⟩

theorem occ_fallback (H : Hyp w A L) {d : Nat} {Γ : Scope} {ns : List Nat} {l : Nat} {f : Expr}
    {a : Ann} (ho : Occ w.ctx.prog A d Γ ns (.given l (some f)) a) :
    ∃ pa, Occ w.ctx.prog A d Γ ns f pa := by
  obtain ⟨pa, hpa⟩ := FLogic.exists_mem_zip (PlacedFramed.ann_parts infra H.setup ho)
    (show f ∈ (Expr.given l (some f)).parts by simp [Expr.parts])
  exact ⟨pa, Occ.fallback ho (by simpa [Expr.parts] using hpa)⟩

/-- The lengths of an occurrence that the plan checked. -/
theorem occ_self (H : Hyp w A L) {d : Nat} {Γ : Scope} {ns : List Nat} {e : Expr} {a : Ann}
    (ho : Occ w.ctx.prog A d Γ ns e a) : e.LongSelf w.ctx.prog A L.rows d ns a := by
  obtain ⟨F, b, hlong⟩ := infra.occLong w.ctx A L d Γ ns e a H.setup ho
  cases hlong with
  | node _ hloc _ => exact hloc.2

/-- The scope of an occurrence is the scope of its definition, which is that of the instance of a
well-typed frame for it. -/
theorem place_def {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann} {π : Place}
    (hP : PlaceTyW w.ctx.prog A π d Γ ns a) :
    Γ.definition = d ∧ π.frame.instance.definition = Γ.definition :=
  ⟨infra.occDefinition _ _ _ _ _ _ _ hP.1, (frameW_inv hP.2).2.2.1⟩

/-- The binders of a well-typed frame are well formed. -/
theorem place_wf {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann} {π : Place}
    (hP : PlaceTyW w.ctx.prog A π d Γ ns a) : ∀ T ∈ Γ.binders, T.WF w.ctx.prog Γ.definition :=
  (frameW_inv hP.2).1

theorem typed_wf (H : Hyp w A L) {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann} {π : Place}
    (hP : PlaceTyW w.ctx.prog A π d Γ ns a) {e : Expr} {T : Ty} (hT : Typed w.ctx.prog Γ e T) :
    T.WF w.ctx.prog Γ.definition :=
  infra.typedWF w.ctx A L Γ e T H.setup (place_wf hP) hT

/-! ## Reads with a type of an element -/

/-- A read of a type of an element passes no element on. -/
theorem readConcl_elem {π ρ : Place} {Γ : Scope} {d' : Nat} {Γ' : Scope} {ns' : List Nat}
    {a' : Ann} {E : Elem} (hP : PlaceTyW w.ctx.prog A ρ d' Γ' ns' a')
    (hT : Typed w.ctx.prog Γ' ρ.expr (.elem E)) : ReadConcl w A π ρ Γ :=
  readConcl_typed hP hT (fun _ _ _ _ h => (elemTy_of_elem h).elim)

/-- A read that passes no element on. -/
theorem readConcl_noflow {π ρ : Place} {Γ : Scope} {d' : Nat} {Γ' : Scope} {ns' : List Nat}
    {a' : Ann} (hP : PlaceTyW w.ctx.prog A ρ d' Γ' ns' a') (hf : ¬ Place.Flows π ρ) :
    ReadConcl w A π ρ Γ :=
  ⟨fun _ => ⟨d', Γ', ns', a', hP⟩, fun h => (hf h).elim⟩

/-- A part of the expression of a place, in its frame, whose elements are those of the place. -/
theorem readConcl_same {Φ : Frame} {e p : Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {pa : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, p⟩ d Γ ns pa)
    (hf : Place.Flows ⟨Φ, e⟩ ⟨Φ, p⟩ → ∀ T0, TypedP w.ctx.prog Γ e T0 →
      ∃ T', Typed w.ctx.prog Γ p T' ∧
        ∀ t, ElemTy w.ctx.prog A Φ t T' → ElemTy w.ctx.prog A Φ t T0) :
    ReadConcl w A ⟨Φ, e⟩ ⟨Φ, p⟩ Γ := by
  refine ⟨fun _ => ⟨d, Γ, ns, pa, hP⟩, fun hfl T hT => ?_⟩
  obtain ⟨T0, hs, hP0⟩ := Typed.principal hT
  obtain ⟨T', hT', he⟩ := hf hfl T0 hP0
  exact ⟨d, Γ, ns, pa, T', hP, hT', fun t ht => elemTy_sub (he t ht) hs⟩

/-- A part of an expression that holds no binder, read in the frame of the place. -/
theorem readConcl_part (H : Hyp w A L) {Φ : Frame} {e p : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} (hP : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ ns a)
    (hb : e.bodyOp? = none) (hg : ¬ e.IsGiven) (hp : p ∈ e.parts)
    (hf : Place.Flows ⟨Φ, e⟩ ⟨Φ, p⟩ → ∀ T0, TypedP w.ctx.prog Γ e T0 →
      ∃ T', Typed w.ctx.prog Γ p T' ∧
        ∀ t, ElemTy w.ctx.prog A Φ t T' → ElemTy w.ctx.prog A Φ t T0) :
    ReadConcl w A ⟨Φ, e⟩ ⟨Φ, p⟩ Γ := by
  obtain ⟨pa, hpa⟩ := occ_part H hP.1 hb hg hp
  exact readConcl_same ⟨hpa, hP.2⟩ hf

/-- The list operand of an operator with a body, read in the frame of the place. -/
theorem readConcl_operand (H : Hyp w A L) {Φ : Frame} {e l b : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} (hP : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ ns a)
    (hb : e.bodyOp? = some (l, b))
    (hf : Place.Flows ⟨Φ, e⟩ ⟨Φ, l⟩ → ∀ T0, TypedP w.ctx.prog Γ e T0 →
      ∃ T', Typed w.ctx.prog Γ l T' ∧
        ∀ t, ElemTy w.ctx.prog A Φ t T' → ElemTy w.ctx.prog A Φ t T0) :
    ReadConcl w A ⟨Φ, e⟩ ⟨Φ, l⟩ Γ := by
  obtain ⟨al, ab, -, hal⟩ := occ_operand H hP.1 hb
  exact readConcl_same ⟨hal, hP.2⟩ hf

/-- The fallback of a `given` is well typed in the frame of the place, with a type whose elements
have the type of the elements of every type of the `given`. -/
theorem fallback_ty (H : Hyp w A L) {Φ : Frame} {l : Nat} {f : Expr} {d : Nat}
    {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, .given l (some f)⟩ d Γ ns a) (T : Ty)
    (hT : Typed w.ctx.prog Γ (.given l (some f)) T) :
    ∃ d' Γ' ns' a' T', PlaceTyW w.ctx.prog A ⟨Φ, f⟩ d' Γ' ns' a' ∧ Typed w.ctx.prog Γ' f T' ∧
      ∀ t, ElemTy w.ctx.prog A Φ t T' → ElemTy w.ctx.prog A Φ t T := by
  obtain ⟨pa, hpa⟩ := occ_fallback H hP.1
  obtain ⟨T0, hs, hP0⟩ := Typed.principal hT
  cases hP0 with
  | given _ hf => exact ⟨d, Γ, ns, pa, T0, ⟨hpa, hP.2⟩, hf f rfl, fun t ht => elemTy_sub ht hs⟩

/-- The fallback of a `given`, read in the frame of the place. -/
theorem readConcl_fallback (H : Hyp w A L) {Φ : Frame} {l : Nat} {f : Expr} {d : Nat}
    {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, .given l (some f)⟩ d Γ ns a) :
    ReadConcl w A ⟨Φ, .given l (some f)⟩ ⟨Φ, f⟩ Γ := by
  obtain ⟨pa, hpa⟩ := occ_fallback H hP.1
  refine readConcl_same ⟨hpa, hP.2⟩ (fun _ T0 hT0 => ?_)
  cases hT0 with
  | given hT hf => exact ⟨T0, hf f rfl, fun _ h => h⟩

/-! ## Members of instances -/

/-- The place of a member of a well-typed instance is well typed, with the type of the member. -/
theorem placed_member (H : Hyp w A L) {i : Instance} (hi : InstTyW w.ctx.prog A i) {D : Definition}
    {l : Nat} {m : MemberDecl} (hD : w.ctx.prog.definitions[i.definition]? = some D)
    (hm : D.member l = some m) :
    PlaceTyW w.ctx.prog A ⟨i.frame l, m.expr⟩ i.definition ⟨i.definition, []⟩ []
      (A.member i.definition l) ∧ Typed w.ctx.prog ⟨i.definition, []⟩ m.expr m.ty := by
  obtain ⟨hmem, hlab⟩ := member_mem_label hm
  have hT : Typed w.ctx.prog ⟨i.definition, []⟩ m.expr m.ty :=
    (H.setup.planned.haccepted.htyped.2.2 i.definition D hD).2.1 m hmem |>.2.2.2.1
  have ho := Occ.member (A := A) hD hmem
  rw [hlab] at ho
  exact ⟨⟨ho, frameW_member hi l⟩, hT⟩

/-! ## Elements of lists -/

/-- The well-formed type of the elements of a list operand. -/
theorem elem_wf (H : Hyp w A L) {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann} {π : Place}
    (hP : PlaceTyW w.ctx.prog A π d Γ ns a) {l : Expr} {E : Elem}
    (hl : Typed w.ctx.prog Γ l (.list E)) : (Ty.elem E).WF w.ctx.prog Γ.definition := by
  have h := typed_wf H hP hl
  exact h

/-- The body of an operator at an element of its list, at a position of `1` or more. -/
theorem placed_body (H : Hyp w A L) {Φ : Frame} {e l b : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} (hP : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ ns a)
    (hb : e.bodyOp? = some (l, b)) {E : Elem} {T0 : Ty} (hl : Typed w.ctx.prog Γ l (.list E))
    (hbT : Typed w.ctx.prog (Γ.push (.elem E)) b T0) {op : Expr} {t : Thunk} {j : Nat}
    (ht : ThunkTyW w.ctx.prog A Φ t (.elem E) 0) (hj : j ≠ 0) :
    ∃ ab, PlaceTyW w.ctx.prog A ⟨Φ.extend op t j, b⟩ d (Γ.push (.elem E)) (0 :: ns) ab := by
  obtain ⟨al, ab, hp, -⟩ := occ_operand H hP.1 hb
  exact ⟨ab, Occ.body hP.1 hb hp hl hbT, frameW_extend_pos hP.2 ht (elem_wf H hP hl) hj⟩

/-- The thunk of the list operand, of its list type within `longest`. -/
theorem operand_thunk (H : Hyp w A L) {Φ : Frame} {e l b : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} (hP : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ ns a)
    (hb : e.bodyOp? = some (l, b)) {E : Elem} (hl : Typed w.ctx.prog Γ l (.list E)) (Ψ : Frame)
    (hΨ : Φ.instance = Ψ.instance) :
    ThunkTyW w.ctx.prog A Ψ (.pending l Φ) (.list E) longest := by
  obtain ⟨al, ab, -, hal⟩ := occ_operand H hP.1 hb
  exact ThunkTyW.pending hP.2 hal hl (fun _ => occ_longest H.setup hal)
    (transports_same (Ty.Sub.refl _) hΨ)

/-- The body of an operator at the unknown element of its list, the position `0`. -/
theorem placed_body_zero (H : Hyp w A L) {Φ : Frame} {e l b : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} (hP : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ ns a)
    (hb : e.bodyOp? = some (l, b)) {E : Elem} {T0 : Ty} (hl : Typed w.ctx.prog Γ l (.list E))
    (hbT : Typed w.ctx.prog (Γ.push (.elem E)) b T0) (op : Expr) :
    ∃ ab, PlaceTyW w.ctx.prog A ⟨Φ.extend op (.pending l Φ) 0, b⟩ d (Γ.push (.elem E))
      (0 :: ns) ab := by
  obtain ⟨al, ab, hp, -⟩ := occ_operand H hP.1 hb
  exact ⟨ab, Occ.body hP.1 hb hp hl hbT,
    frameW_extend_zero 0 hP.2 (operand_thunk H hP hb hl _ rfl) (elem_wf H hP hl)⟩

/-- The places of the elements of a list, with the body of the operator. -/
theorem placed_elementPlaces (H : Hyp w A L) {Φ : Frame} {e l b : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} (hP : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ ns a)
    (hb : e.bodyOp? = some (l, b)) {E : Elem} {T0 : Ty} (hl : Typed w.ctx.prog Γ l (.list E))
    (hbT : Typed w.ctx.prog (Γ.push (.elem E)) b T0) {op : Expr} {ts : List Thunk}
    (hts : ∀ t ∈ ts, ThunkTyW w.ctx.prog A Φ t (.elem E) 0) {r : Place}
    (hr : r ∈ elementPlaces op Φ ts b) :
    ∃ ab, PlaceTyW w.ctx.prog A r d (Γ.push (.elem E)) (0 :: ns) ab := by
  unfold elementPlaces at hr
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hr
  exact placed_body H hP hb hl hbT (hts _ (List.getElem_mem hi)) (by omega)

/-! ## Forcing a thunk -/

/-- The place of a pending thunk of a type is well typed, and its type is transported to it. -/
theorem pending_inv {Φ Ψ : Frame} {e : Expr} {T : Ty} {n : Nat}
    (h : ThunkTyW w.ctx.prog A Φ (.pending e Ψ) T n) :
    ∃ d' Γ' ns' a' T', PlaceTyW w.ctx.prog A ⟨Ψ, e⟩ d' Γ' ns' a' ∧ Typed w.ctx.prog Γ' e T' ∧
      (T'.IsSeq → a'.length ≤ n) ∧ Transports Ψ Φ T' T := by
  cases h with
  | pending hf ho ht hl htr => exact ⟨_, _, _, _, _, ⟨ho, hf⟩, ht, hl, htr⟩

/-- A value of a place of a pending thunk, of the type of the thunk. -/
theorem pending_val {R : Value → Prop} {Φ Ψ : Frame} {e : Expr} {T : Ty} {n : Nat} {v : Value}
    (h : ThunkTyW w.ctx.prog A Φ (.pending e Ψ) T n) (ho : OutOKP R w A ⟨Ψ, e⟩ (.val v))
    (hr : R v) : ValTyW w.ctx.prog A Φ v T n := by
  obtain ⟨d', Γ', ns', a', T', hP, hT, hl, htr⟩ := pending_inv h
  have hv := ho v rfl hr d' Γ' ns' a' hP T' hT
  by_cases hs : T'.IsSeq
  · exact valTyW_transport (valTyW_mono hv (hl hs)) htr
  · exact valTyW_transport (valTyW_len n hv hs) htr

/-- The read of a pending thunk of a type, at the frame of the thunk. -/
theorem pending_read {Φ Ψ : Frame} {e : Expr} {T : Ty} {n : Nat}
    (h : ThunkTyW w.ctx.prog A Φ (.pending e Ψ) T n) :
    ∃ d' Γ' ns' a' T', PlaceTyW w.ctx.prog A ⟨Ψ, e⟩ d' Γ' ns' a' ∧ Typed w.ctx.prog Γ' e T' ∧
      ∀ t, ElemTy w.ctx.prog A Ψ t T' → ElemTy w.ctx.prog A Φ t T := by
  obtain ⟨d', Γ', ns', a', T', hP, hT, -, htr⟩ := pending_inv h
  exact ⟨d', Γ', ns', a', T', hP, hT, fun t ht => elemTy_transport ht htr⟩

/-- Forcing a thunk of a type: its reads are well typed, and a value that is not rigid has the
type. -/
theorem forces_ok {R : Value → Prop} {M : Memo} {t : Thunk} {rt : List Place} {o : Outcome}
    (h : Forces M t rt o) (hr : ∀ r ∈ rt, ∀ o', M r = some o' → OutOKP R w A r o') {Φ : Frame}
    {T : Ty} {n : Nat}
    (ht : ThunkTyW w.ctx.prog A Φ t T n) :
    (∀ r ∈ rt, ∃ d' Γ' ns' a' T', PlaceTyW w.ctx.prog A r d' Γ' ns' a' ∧
      Typed w.ctx.prog Γ' r.expr T' ∧
      ∀ t', ElemTy w.ctx.prog A r.frame t' T' → ElemTy w.ctx.prog A Φ t' T) ∧
    ∀ v, o = .val v → R v → ValTyW w.ctx.prog A Φ v T n := by
  cases h with
  | ready =>
    refine ⟨fun r hr' => by simp at hr', fun v hv _ => ?_⟩
    cases hv
    cases ht with
    | ready h => exact h
  | pending hM =>
    refine ⟨fun r hr' => ?_, fun v hv hrig => ?_⟩
    · simp only [List.mem_singleton] at hr'
      subst hr'
      exact pending_read ht
    · subst hv
      exact pending_val ht (hr _ (List.mem_singleton_self _) _ hM) hrig

/-- A read through a thunk whose type is of an element, as a read conclusion. -/
theorem readConcl_thunk {π ρ : Place} {Γ : Scope} {Φ : Frame} {T : Ty}
    (h : ∃ d' Γ' ns' a' T', PlaceTyW w.ctx.prog A ρ d' Γ' ns' a' ∧ Typed w.ctx.prog Γ' ρ.expr T' ∧
      ∀ t', ElemTy w.ctx.prog A ρ.frame t' T' → ElemTy w.ctx.prog A Φ t' T)
    (hT : ∀ t', ElemTy w.ctx.prog A Φ t' T → ∀ T', Typed w.ctx.prog Γ π.expr T' →
      ElemTy w.ctx.prog A π.frame t' T') : ReadConcl w A π ρ Γ := by
  obtain ⟨d', Γ', ns', a', T', hP, hT', he⟩ := h
  exact readConcl_typed hP hT' (fun _ T'' hT'' t ht => hT t (he t ht) T'' hT'')

end TS

end QueryDepthW

end Lemma.Ir
