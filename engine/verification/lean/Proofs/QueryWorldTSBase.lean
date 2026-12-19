module
public import Proofs.QueryWorldTSDefs
public import Proofs.TypeSound.Placed
public import Proofs.TypeSound.Assembly
public import Proofs.QueryStepFacts

/-! The basic lemmas: the types of the world
are kept by subsumption, by frames of one instance and by transport; frames of
instances and extended frames are well typed; what the elements of a type are (`ElemTy`); and the
fact about occurrences that the world needs (their binders are of element types). The properties that the induction over the world proves are defined here. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace TS

/-! ## Values of an element type are rigid -/

theorem ofElem_rigid : ∀ (v : Value) (E : Elem), v.OfElem E → v.Rigid
  | .bool _, _, _ => .scalar (by simp [view])
  | .num _, _, _ => .scalar (by simp [view])
  | .amt _ m, _, _ => by cases m <;> exact .scalar (by simp [view])
  | .radical _ _, _, _ => .scalar (by simp [view])
  | .text _, _, _ => .scalar (by simp [view])
  | .range a b, E, h => by
    cases E with
    | range r => exact .range (ofElem_rigid a _ h.1) (ofElem_rigid b _ h.2.1)
    | _ => exact h.elim
  | .list _, E, h => by cases E <;> exact h.elim
  | .inst _, E, h => by cases E <;> exact h.elim
  | .keyed _, E, h => by cases E <;> exact h.elim

theorem rigid_not_inst {v : Value} (h : v.Rigid) (j : Instance) : v ≠ .inst j :=
  Value.Rigid.ne_inst h j

/-! ## Subsumption, frames, transport -/

mutual

theorem valTyW_sub {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {T T' : Ty}
    (h : ValTyW P A Φ v T) (hs : Ty.Sub T T') : ValTyW P A Φ v T' := by
  cases h with
  | scalar ho =>
    cases hs with
    | refl => exact ValTyW.scalar ho
    | elem h1 =>
      cases h1 with
      | refl => exact ValTyW.scalar ho
      | inst => cases v <;> exact ho.elim
      | row => cases v <;> exact ho.elim
  | list ht =>
    cases hs with
    | refl => exact ValTyW.list ht
    | list h1 =>
      exact ValTyW.list (fun t hm => thunkTyW_sub (ht t hm) (Ty.Sub.elem h1))
  | keyedList hi hs' =>
    cases hs with
    | refl => exact ValTyW.keyedList hi hs'
    | list h1 =>
      obtain ⟨b, rfl, hb⟩ := Elem.Sub.inst_right h1
      exact ValTyW.keyedList hi (fun r hr => hb (hs' r hr))
  | keyed hd hi hs' hk =>
    cases hs with
    | refl => exact ValTyW.keyed hd hi hs' hk
    | keyed h1 => exact ValTyW.keyed hd hi (fun r hr => h1 (hs' r hr)) hk
    | keyedList h1 =>
      obtain ⟨b, rfl, hb⟩ := Elem.Sub.inst_right h1
      exact ValTyW.keyedList hi (fun r hr => hb (hs' r hr))
  | inst hi hmem =>
    cases hs with
    | refl => exact ValTyW.inst hi hmem
    | elem h1 =>
      cases h1 with
      | refl => exact ValTyW.inst hi hmem
      | inst h2 => exact ValTyW.inst hi (h2 hmem)
  | row hi hd hr =>
    cases hs with
    | refl => exact ValTyW.row hi hd hr
    | elem h1 =>
      cases h1 with
      | refl => exact ValTyW.row hi hd hr
      | row h2 => exact ValTyW.inst hi (hd ▸ h2)

theorem thunkTyW_sub {P : Program} {A : Annotations} {Φ : Frame} {t : Thunk} {T T' : Ty}
    (h : ThunkTyW P A Φ t T) (hs : Ty.Sub T T') : ThunkTyW P A Φ t T' := by
  cases h with
  | ready h => exact ThunkTyW.ready (valTyW_sub h hs)
  | pending hf ho ht htr => exact ThunkTyW.pending hf ho ht (Transports.sub htr hs)

end

mutual

theorem valTyW_frame {P : Program} {A : Annotations} {Φ Φ' : Frame} {v : Value} {T : Ty}
    (hc : Φ.instance = Φ'.instance ∨ ¬ ∃ D, T = .elem (.row D) ∨ T = .list (.row D))
    (h : ValTyW P A Φ v T) : ValTyW P A Φ' v T := by
  cases h with
  | scalar h => exact .scalar h
  | @list _ ts E h =>
    refine .list fun t ht => thunkTyW_frame ?_ (h t ht)
    rcases hc with hc | hc
    · exact Or.inl hc
    · refine Or.inr ?_
      rintro ⟨D, hD⟩
      apply hc
      refine ⟨D, Or.inr ?_⟩
      rcases hD with hD | hD <;> cases hD
      · rfl
  | keyed hd hi hs hk => exact .keyed hd hi hs hk
  | keyedList hi hs => exact .keyedList hi hs
  | inst hi hs => exact .inst hi hs
  | @row _ i D hi hd hr =>
    have he := frame_cond_row hc ⟨D, Or.inl rfl⟩
    rcases hr with ⟨D', m, j, h1, h2, h3, h4⟩ | h
    · exact .row hi hd (Or.inl ⟨D', m, j, he ▸ h1, h2, he ▸ h3, he ▸ h4⟩)
    · exact .row hi hd (Or.inr (he ▸ h))

theorem thunkTyW_frame {P : Program} {A : Annotations} {Φ Φ' : Frame} {t : Thunk} {T : Ty}
    (hc : Φ.instance = Φ'.instance ∨ ¬ ∃ D, T = .elem (.row D) ∨ T = .list (.row D))
    (h : ThunkTyW P A Φ t T) : ThunkTyW P A Φ' t T := by
  cases h with
  | ready h => exact .ready (valTyW_frame hc h)
  | pending hf ho ht htr =>
    exact .pending hf ho ht ⟨htr.1, fun hr => (htr.2 hr).trans (frame_cond_row hc hr)⟩

end

/-- The condition of a transport, for the frame lemma. -/
theorem transport_cond {Ψ Φ : Frame} {T' T : Ty} (htr : Transports Ψ Φ T' T) :
    Ψ.instance = Φ.instance ∨ ¬ ∃ D, T = .elem (.row D) ∨ T = .list (.row D) := by
  by_cases hr : ∃ D, T = .elem (.row D) ∨ T = .list (.row D)
  · exact Or.inl (htr.2 hr)
  · exact Or.inr hr

theorem valTyW_transport {P : Program} {A : Annotations} {Ψ Φ : Frame} {v : Value} {T' T : Ty}
    (h : ValTyW P A Ψ v T') (htr : Transports Ψ Φ T' T) : ValTyW P A Φ v T :=
  valTyW_frame (transport_cond htr) (valTyW_sub h htr.1)

/-- A transport within one instance. -/
theorem transports_same {Ψ Φ : Frame} {T' T : Ty} (hs : Ty.Sub T' T)
    (hi : Ψ.instance = Φ.instance) : Transports Ψ Φ T' T :=
  ⟨hs, fun _ => hi⟩

/-- Two transports in a row. -/
theorem Transports.trans {Φ₁ Φ₂ Φ₃ : Frame} {T₁ T₂ T₃ : Ty} (h₁ : Transports Φ₁ Φ₂ T₁ T₂)
    (h₂ : Transports Φ₂ Φ₃ T₂ T₃) : Transports Φ₁ Φ₃ T₁ T₃ := by
  refine ⟨h₁.1.trans h₂.1, fun hr => ?_⟩
  have h23 := h₂.2 hr
  obtain ⟨D, hD⟩ := hr
  refine (h₁.2 ⟨D, ?_⟩).trans h23
  rcases hD with rfl | rfl
  · cases h₂.1 with
    | refl => exact Or.inl rfl
    | elem h => cases h with
      | refl => exact Or.inl rfl
  · cases h₂.1 with
    | refl => exact Or.inr rfl
    | list h => cases h with
      | refl => exact Or.inr rfl
    | keyedList h => cases h

/-! ## The elements of a type -/

/-- The type of the elements of a type: of a list its elements, of a table with keys its rows; a
type of an element has none. -/
def ElemTy (P : Program) (A : Annotations) (Φ : Frame) (t : Thunk) : Ty → Prop
  | .elem _ => False
  | .list E => ThunkTyW P A Φ t (.elem E)
  | .keyed S _ => ThunkTyW P A Φ t (.elem (.inst S))

theorem elemTy_transport {P : Program} {A : Annotations} {Ψ Φ : Frame} {t : Thunk} {T' T : Ty}
    (h : ElemTy P A Ψ t T') (htr : Transports Ψ Φ T' T) : ElemTy P A Φ t T := by
  obtain ⟨hs, hi⟩ := htr
  cases hs with
  | refl =>
    cases T' with
    | elem => exact h.elim
    | list E =>
      refine thunkTyW_frame ?_ h
      by_cases hr : ∃ D, E = .row D
      · obtain ⟨D, rfl⟩ := hr
        exact Or.inl (hi ⟨D, Or.inr rfl⟩)
      · refine Or.inr ?_
        rintro ⟨D, hD | hD⟩
        · cases hD; exact hr ⟨D, rfl⟩
        · cases hD
    | keyed S ps =>
      exact thunkTyW_frame (Or.inr (by rintro ⟨D, hD | hD⟩ <;> cases hD)) h
  | elem => exact h.elim
  | list h1 =>
    rename_i E E'
    refine thunkTyW_frame ?_ (thunkTyW_sub h (Ty.Sub.elem h1))
    by_cases hr : ∃ D, E' = .row D
    · obtain ⟨D, rfl⟩ := hr
      exact Or.inl (hi ⟨D, Or.inr rfl⟩)
    · refine Or.inr ?_
      rintro ⟨D, hD | hD⟩
      · cases hD; exact hr ⟨D, rfl⟩
      · cases hD
  | keyed h1 =>
    exact thunkTyW_frame (Or.inr (by rintro ⟨D, hD | hD⟩ <;> cases hD))
      (thunkTyW_sub h (Ty.Sub.elem (Elem.Sub.inst h1)))
  | keyedList h1 =>
    obtain ⟨b, rfl, -⟩ := Elem.Sub.inst_right h1
    exact thunkTyW_frame (Or.inr (by rintro ⟨D, hD | hD⟩ <;> cases hD))
      (thunkTyW_sub h (Ty.Sub.elem h1))

theorem elemTy_sub {P : Program} {A : Annotations} {Φ : Frame} {t : Thunk} {T' T : Ty}
    (h : ElemTy P A Φ t T') (hs : Ty.Sub T' T) : ElemTy P A Φ t T :=
  elemTy_transport h (transports_same hs rfl)

/-- The elements of a list value of a type. -/
theorem valTyW_elems {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {T : Ty}
    {ts : List Thunk} (h : ValTyW P A Φ v T) (hv : v.asList? = some ts) :
    ∀ t ∈ ts, ElemTy P A Φ t T := by
  cases h with
  | scalar ho => cases v <;> first | exact ho.elim | simp [Value.asList?] at hv
  | list ht =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    exact ht
  | keyed hd hi hs hk =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact ThunkTyW.ready (ValTyW.inst (hi r hr) (hs r hr))
  | keyedList hi hs =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact ThunkTyW.ready (ValTyW.inst (hi r hr) (hs r hr))
  | inst => simp [Value.asList?] at hv
  | row => simp [Value.asList?] at hv

/-- An instance that a value of a type is is well typed. -/
theorem valTyW_inst {P : Program} {A : Annotations} {Φ : Frame} {j : Instance} {T : Ty}
    (h : ValTyW P A Φ (.inst j) T) : InstTyW P A j := by
  cases h with
  | scalar h => exact h.elim
  | inst hi _ => exact hi
  | row hi _ _ => exact hi

/-- A value of a type that is not rigid is of no type of a scalar. -/
theorem valTyW_elem_inst {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {E : Elem}
    (h : ValTyW P A Φ v (.elem E)) (hr : ¬ v.Rigid) :
    ∃ j, v = .inst j ∧ InstTyW P A j ∧ ∃ S, E.instDefs = some S ∧ j.definition ∈ S := by
  cases h with
  | scalar h => exact absurd (ofElem_rigid _ _ h) hr
  | inst hi hs => exact ⟨_, rfl, hi, _, rfl, hs⟩
  | row hi hd hr' => exact ⟨_, rfl, hi, _, rfl, by simp [hd]⟩

/-! ## Frames -/

theorem frameW_of {P : Program} {A : Annotations} {i : Instance} (hi : InstTyW P A i)
    (o : Option Nat) : FrameTyW P A (i.frameOf o) ⟨i.definition, []⟩ :=
  FrameTyW.mk (by simp) hi rfl rfl (by simp [Instance.frameOf, Frame.bound])
    (by simp [Instance.frameOf, Frame.bound])

theorem frameW_member {P : Program} {A : Annotations} {i : Instance} (hi : InstTyW P A i)
    (l : Nat) : FrameTyW P A (i.frame l) ⟨i.definition, []⟩ := frameW_of hi (some l)

theorem frameW_size {P : Program} {A : Annotations} {i : Instance} (hi : InstTyW P A i) :
    FrameTyW P A i.sizeFrame ⟨i.definition, []⟩ := frameW_of hi none

theorem frameW_inv {P : Program} {A : Annotations} {Φ : Frame} {Γ : Scope}
    (h : FrameTyW P A Φ Γ) :
    (∀ T ∈ Γ.binders, T.WF P Γ.definition) ∧ InstTyW P A Φ.instance ∧
      Φ.instance.definition = Γ.definition ∧ Φ.bound.length = Γ.binders.length := by
  cases h with
  | mk hw hi hd hl _ _ => exact ⟨hw, hi, hd, hl⟩

/-- A frame extended at a position of `1` or more by a thunk of the type of an element. -/
theorem frameW_extend_pos {P : Program} {A : Annotations} {Φ : Frame} {Γ : Scope}
    {op : Expr} {t : Thunk} {E : Elem} {j : Nat} (hΦ : FrameTyW P A Φ Γ)
    (ht : ThunkTyW P A Φ t (.elem E)) (hw : (Ty.elem E).WF P Γ.definition) (hj : j ≠ 0) :
    FrameTyW P A (Φ.extend op t j) (Γ.push (.elem E)) := by
  cases hΦ with
  | mk hw0 hi hd hl hb hz =>
    have hinst : (Φ.extend op t j).instance = Φ.instance := rfl
    refine FrameTyW.mk ?_ (hinst ▸ hi) (hinst ▸ hd) ?_ ?_ ?_
    · intro T' hT'
      simp only [Scope.push, List.mem_cons] at hT'
      rcases hT' with rfl | h
      · exact hw
      · exact hw0 T' h
    · show (((t, j), op) :: Φ.bound).length = (Ty.elem E :: Γ.binders).length
      simp [hl]
    · intro p hp hp0
      have hp' : p ∈ (((t, j), op) :: Φ.bound).zip (Ty.elem E :: Γ.binders) := hp
      rw [List.zip_cons_cons, List.mem_cons] at hp'
      rcases hp' with rfl | hp'
      · exact thunkTyW_frame (Or.inl hinst.symm) ht
      · exact thunkTyW_frame (Or.inl hinst.symm) (hb p hp' hp0)
    · intro p hp hp0 E' hE'
      have hp' : p ∈ (((t, j), op) :: Φ.bound).zip (Ty.elem E :: Γ.binders) := hp
      rw [List.zip_cons_cons, List.mem_cons] at hp'
      rcases hp' with rfl | hp'
      · exact (hj hp0).elim
      · exact thunkTyW_frame (Or.inl hinst.symm) (hz p hp' hp0 E' hE')

/-- A frame extended at the position `0` by its list. -/
theorem frameW_extend_zero {P : Program} {A : Annotations} {Φ : Frame} {Γ : Scope}
    {op : Expr} {t : Thunk} {E : Elem} (hΦ : FrameTyW P A Φ Γ)
    (ht : ThunkTyW P A Φ t (.list E)) (hw : (Ty.elem E).WF P Γ.definition) :
    FrameTyW P A (Φ.extend op t 0) (Γ.push (.elem E)) := by
  cases hΦ with
  | mk hw0 hi hd hl hb hz =>
    have hinst : (Φ.extend op t 0).instance = Φ.instance := rfl
    refine FrameTyW.mk ?_ (hinst ▸ hi) (hinst ▸ hd) ?_ ?_ ?_
    · intro T' hT'
      simp only [Scope.push, List.mem_cons] at hT'
      rcases hT' with rfl | h
      · exact hw
      · exact hw0 T' h
    · show (((t, 0), op) :: Φ.bound).length = (Ty.elem E :: Γ.binders).length
      simp [hl]
    · intro p hp hp0
      have hp' : p ∈ (((t, 0), op) :: Φ.bound).zip (Ty.elem E :: Γ.binders) := hp
      rw [List.zip_cons_cons, List.mem_cons] at hp'
      rcases hp' with rfl | hp'
      · exact (hp0 rfl).elim
      · exact thunkTyW_frame (Or.inl hinst.symm) (hb p hp' hp0)
    · intro p hp hp0 E' hE'
      have hp' : p ∈ (((t, 0), op) :: Φ.bound).zip (Ty.elem E :: Γ.binders) := hp
      rw [List.zip_cons_cons, List.mem_cons] at hp'
      rcases hp' with rfl | hp'
      · cases hE'
        exact thunkTyW_frame (Or.inl hinst.symm) ht
      · exact thunkTyW_frame (Or.inl hinst.symm) (hz p hp' hp0 E' hE')

/-- What a binder of a well-typed frame is bound to: at a position of `1` or more a thunk of its
type, at the position `0` its list. -/
theorem frameW_binder {P : Program} {A : Annotations} {Φ : Frame} {Γ : Scope}
    {k : Nat} {t : Thunk} {j : Nat} {op : Expr} {T : Ty} (hΦ : FrameTyW P A Φ Γ)
    (hk : Φ.bound[k]? = some ((t, j), op)) (hT : Γ.binders[k]? = some T) :
    (j ≠ 0 → ThunkTyW P A Φ t T) ∧
      (j = 0 → ∀ E, T = .elem E → ThunkTyW P A Φ t (.list E)) := by
  cases hΦ with
  | mk hw hi hd hl hb hz =>
    have hmem : (((t, j), op), T) ∈ Φ.bound.zip Γ.binders := by
      rw [List.mem_iff_getElem?]
      exact ⟨k, by simp [List.getElem?_zip_eq_some, hk, hT]⟩
    exact ⟨fun hj => hb _ hmem hj, fun hj E hE => hz _ hmem hj E hE⟩

/-! ## Occurrences -/

/-- The binders of the scope of an occurrence are of types of elements. -/
theorem occ_binders {P : Program} {A : Annotations} {d : Nat} {Γ : Scope}
    {e : Expr} {a : Ann} (h : Occ P A d Γ e a) : ∀ T ∈ Γ.binders, ∃ E, T = .elem E := by
  induction h with
  | member => simp
  | size => simp
  | sizeOf => simp
  | part _ _ _ _ ih => exact ih
  | operand _ _ _ ih => exact ih
  | body _ _ _ _ _ ih =>
    intro T hT
    simp only [Scope.push, List.mem_cons] at hT
    rcases hT with rfl | hT
    · exact ⟨_, rfl⟩
    · exact ih T hT
  | fallback _ _ ih => exact ih

/-! ## The request of the world that may accept -/

theorem setup_none {c : Ctx} {A : Annotations} (hS : Setup c A) :
    Setup { c with req := fun _ => none } A where
  planned := hS.planned
  ann := hS.ann
  intake := ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, by simp⟩

/-! ## What the induction proves -/

/-- The hypotheses about a world: its request is one of a plan. -/
structure Hyp (w : World) (A : Annotations) : Prop where
  setup : Setup w.ctx A

/-- A value of a well-typed place that satisfies `R` has every type of its expression. -/
def OutOKP (R : Value → Prop) (w : World) (A : Annotations) (π : Place) (o : Outcome) : Prop :=
  ∀ v, o = .val v → R v → ∀ (d : Nat) (Γ : Scope) (a : Ann),
    PlaceTyW w.ctx.prog A π d Γ a → ∀ T, Typed w.ctx.prog Γ π.expr T →
    ValTyW w.ctx.prog A π.frame v T

/-- A value that is not rigid of a well-typed place has every type of its expression. -/
abbrev OutOK (w : World) (A : Annotations) (π : Place) (o : Outcome) : Prop :=
  OutOKP (fun v => ¬ v.Rigid) w A π o

/-- An element of a well-typed place has the type of the elements of every type of its expression
(of a type of an element, there is none). -/
def ElOK (w : World) (A : Annotations) (π : Place) (t : Thunk) : Prop :=
  ∀ (d : Nat) (Γ : Scope) (a : Ann), PlaceTyW w.ctx.prog A π d Γ a →
    ∀ T, Typed w.ctx.prog Γ π.expr T → ElemTy w.ctx.prog A π.frame t T

/-- What a read of a well-typed place is: well typed when it is no place of a size; and when the
place passes the elements of the read on (`Place.Flows`), the read has a type whose elements have the
type of the elements of the place. -/
def ReadConcl (w : World) (A : Annotations) (π ρ : Place) (Γ : Scope) : Prop :=
  ((∀ m u, ρ.expr ≠ .sizeOf m u) → ∃ d' Γ' a', PlaceTyW w.ctx.prog A ρ d' Γ' a') ∧
  (Place.Flows π ρ → ∀ T, Typed w.ctx.prog Γ π.expr T →
    ∃ d' Γ' a' T', PlaceTyW w.ctx.prog A ρ d' Γ' a' ∧ Typed w.ctx.prog Γ' ρ.expr T' ∧
      ∀ t, ElemTy w.ctx.prog A ρ.frame t T' → ElemTy w.ctx.prog A π.frame t T)

/-- A read of a place, when the place is well typed. -/
def ReadOK (w : World) (A : Annotations) (π ρ : Place) : Prop :=
  ∀ (d : Nat) (Γ : Scope) (a : Ann), PlaceTyW w.ctx.prog A π d Γ a →
    ReadConcl w A π ρ Γ

/-- Forcing a thunk of a type gives a value of it, when not rigid. -/
def ForceOK (w : World) (A : Annotations) (t : Thunk) (o : Outcome) : Prop :=
  ∀ v, o = .val v → ¬ v.Rigid → ∀ (Φ : Frame) (T : Ty),
    ThunkTyW w.ctx.prog A Φ t T → ValTyW w.ctx.prog A Φ v T

/-- What the rule of a place reads and gives, when the values of its reads in `M` that satisfy `R`
are typed: the values it gives that satisfy `R` are typed. -/
def StepOKP (R : Value → Prop) (w : World) (A : Annotations) (M : Memo) (π : Place)
    (rs : List Place) (o : Outcome) : Prop :=
  (∀ r ∈ rs, ∀ o', M r = some o' → OutOKP R w A r o') →
    (∀ (d : Nat) (Γ : Scope) (a : Ann), PlaceTyW w.ctx.prog A π d Γ a →
      ∀ r ∈ rs, ReadConcl w A π r Γ) ∧ OutOKP R w A π o

/-- What the rule of a place reads and gives, when the outcomes of its reads in `M` are typed. -/
abbrev StepOK (w : World) (A : Annotations) (M : Memo) (π : Place) (rs : List Place)
    (o : Outcome) : Prop :=
  StepOKP (fun v => ¬ v.Rigid) w A M π rs o

/-- A read that is well typed when it is no place of a size. -/
def Placed (w : World) (A : Annotations) (ρ : Place) : Prop :=
  (∀ m u, ρ.expr ≠ .sizeOf m u) → ∃ d' Γ' a', PlaceTyW w.ctx.prog A ρ d' Γ' a'

/-- An instance found at a path is well typed, and so are the places read to find it. -/
def InstOK (w : World) (A : Annotations) (i : Instance) (rs : List Place) : Prop :=
  InstTyW w.ctx.prog A i ∧ ∀ r ∈ rs, Placed w A r

/-- What reading a unit reads is well typed. -/
def UnitOK (w : World) (A : Annotations) (rs : List Place) : Prop :=
  ∀ r ∈ rs, Placed w A r

/-! ## Using the properties -/

/-- `OutOKP` from the principal typings. -/
theorem outOKP_of {R : Value → Prop} {w : World} {A : Annotations} {π : Place} {o : Outcome}
    (h : ∀ v, o = .val v → R v → ∀ (d : Nat) (Γ : Scope) (a : Ann),
      PlaceTyW w.ctx.prog A π d Γ a → ∀ T, TypedP w.ctx.prog Γ π.expr T →
      ValTyW w.ctx.prog A π.frame v T) : OutOKP R w A π o := by
  intro v hv hr d Γ a hP T hT
  obtain ⟨T', hs, hP'⟩ := Typed.principal hT
  exact valTyW_sub (h v hv hr d Γ a hP T' hP') hs

/-- `OutOK` from the principal typings. -/
theorem outOK_of {w : World} {A : Annotations} {π : Place} {o : Outcome}
    (h : ∀ v, o = .val v → ¬ v.Rigid → ∀ (d : Nat) (Γ : Scope) (a : Ann),
      PlaceTyW w.ctx.prog A π d Γ a → ∀ T, TypedP w.ctx.prog Γ π.expr T →
      ValTyW w.ctx.prog A π.frame v T) : OutOK w A π o :=
  outOKP_of h

/-- `OutOKP` for a predicate that holds of fewer values. -/
theorem OutOKP.mono {R R' : Value → Prop} {w : World} {A : Annotations} {π : Place} {o : Outcome}
    (h : OutOKP R w A π o) (hR : ∀ v, R' v → R v) : OutOKP R' w A π o :=
  fun v hv hr => h v hv (hR v hr)

/-- An outcome with no value is typed. -/
theorem outOK_noValue {w : World} {A : Annotations} {π : Place} {o : Outcome}
    (h : o.NoValue) : OutOK w A π o := by
  intro v hv
  exact (h v hv).elim

/-- A violation is typed. -/
theorem outOK_violation {w : World} {A : Annotations} {π : Place} {S : List Source} {hS : S ≠ []} :
    OutOK w A π (.violation S hS) := by
  intro v hv
  cases hv

/-- An outcome whose values are rigid is typed. -/
theorem outOK_rigid {w : World} {A : Annotations} {π : Place} {o : Outcome}
    (h : ∀ v, o = .val v → v.Rigid) : OutOK w A π o := by
  intro v hv hr
  exact (hr (h v hv)).elim

/-- A place whose every type is a type of an element has a value that is not rigid only when it is
an instance. -/
theorem outOK_elem_val {w : World} {A : Annotations} {π : Place} {v : Value} {d : Nat} {Γ : Scope}
    {a : Ann} {E : Elem} (h : OutOK w A π (.val v)) (hr : ¬ v.Rigid)
    (hP : PlaceTyW w.ctx.prog A π d Γ a) (hT : Typed w.ctx.prog Γ π.expr (.elem E)) :
    ∃ j, v = .inst j ∧ InstTyW w.ctx.prog A j ∧ ∃ S, E.instDefs = some S ∧ j.definition ∈ S :=
  valTyW_elem_inst (h v rfl hr d Γ a hP _ hT) hr

/-- A read that is placed with a type whose elements flow into the elements of every type of the
place. -/
theorem readConcl_typed {w : World} {A : Annotations} {π ρ : Place} {Γ : Scope} {d' : Nat}
    {Γ' : Scope} {a' : Ann} {T' : Ty}
    (hP : PlaceTyW w.ctx.prog A ρ d' Γ' a') (hT : Typed w.ctx.prog Γ' ρ.expr T')
    (hf : Place.Flows π ρ → ∀ T, Typed w.ctx.prog Γ π.expr T →
      ∀ t, ElemTy w.ctx.prog A ρ.frame t T' → ElemTy w.ctx.prog A π.frame t T) :
    ReadConcl w A π ρ Γ :=
  ⟨fun _ => ⟨d', Γ', a', hP⟩, fun hfl T hTT => ⟨d', Γ', a', T', hP, hT, hf hfl T hTT⟩⟩

/-- The elements of a type of an element: there are none, so any read passes them on. -/
theorem elemTy_of_elem {P : Program} {A : Annotations} {Φ : Frame} {t : Thunk} {E : Elem}
    (h : ElemTy P A Φ t (.elem E)) : False := h

end TS

end QueryDepthW

end Lemma.Ir
