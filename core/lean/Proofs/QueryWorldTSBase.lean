module
public import Proofs.QueryWorldTSDefs
public import Proofs.TypeSound.Placed
public import Proofs.TypeSound.Assembly
public import Proofs.QueryStepFacts

/-! Part TS of the finite world (`sim_plan.md` section F), the basic lemmas: the types of the world
are kept by subsumption, by longer lengths, by frames of one instance and by transport; frames of
instances and extended frames are well typed; what the elements of a type are (`ElemTy`); and the
facts about occurrences that the world needs (their binders are of element types, their lengths are
within `longest`). The properties that the induction over the world proves are defined here. -/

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

/-! ## Subsumption, lengths, frames, transport -/

mutual

theorem valTyW_sub {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {T T' : Ty} {n : Nat}
    (h : ValTyW P A Φ v T n) (hs : Ty.Sub T T') : ValTyW P A Φ v T' n := by
  cases h with
  | scalar ho =>
    cases hs with
    | refl => exact ValTyW.scalar ho
    | elem h1 =>
      cases h1 with
      | refl => exact ValTyW.scalar ho
      | inst => cases v <;> exact ho.elim
      | row => cases v <;> exact ho.elim
  | list hl ht =>
    cases hs with
    | refl => exact ValTyW.list hl ht
    | list h1 =>
      exact ValTyW.list hl (fun t hm => thunkTyW_sub (ht t hm) (Ty.Sub.elem h1))
  | keyedList hl hi hs' =>
    cases hs with
    | refl => exact ValTyW.keyedList hl hi hs'
    | list h1 =>
      obtain ⟨b, rfl, hb⟩ := Elem.Sub.inst_right h1
      exact ValTyW.keyedList hl hi (fun r hr => hb (hs' r hr))
  | keyed hl hd hi hs' hk =>
    cases hs with
    | refl => exact ValTyW.keyed hl hd hi hs' hk
    | keyed h1 => exact ValTyW.keyed hl hd hi (fun r hr => h1 (hs' r hr)) hk
    | keyedList h1 =>
      obtain ⟨b, rfl, hb⟩ := Elem.Sub.inst_right h1
      exact ValTyW.keyedList hl hi (fun r hr => hb (hs' r hr))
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
    {n : Nat} (h : ThunkTyW P A Φ t T n) (hs : Ty.Sub T T') : ThunkTyW P A Φ t T' n := by
  cases h with
  | ready h => exact ThunkTyW.ready (valTyW_sub h hs)
  | pending hf ho ht hl htr => exact ThunkTyW.pending hf ho ht hl (Transports.sub htr hs)

end

theorem valTyW_mono {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {T : Ty} {n n' : Nat}
    (h : ValTyW P A Φ v T n) (hn : n ≤ n') : ValTyW P A Φ v T n' := by
  cases h with
  | scalar h => exact .scalar h
  | list hl h => exact .list (Nat.le_trans hl hn) h
  | keyed hl hd hi hs hk => exact .keyed (Nat.le_trans hl hn) hd hi hs hk
  | keyedList hl hi hs => exact .keyedList (Nat.le_trans hl hn) hi hs
  | inst hi hs => exact .inst hi hs
  | row hi hd hr => exact .row hi hd hr

/-- A value of a type that is no list nor table has it within every length. -/
theorem valTyW_len {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {T : Ty} {n : Nat}
    (n' : Nat) (h : ValTyW P A Φ v T n) (hT : ¬ T.IsSeq) : ValTyW P A Φ v T n' := by
  cases h with
  | scalar h => exact .scalar h
  | list => exact (hT trivial).elim
  | keyed => exact (hT trivial).elim
  | keyedList => exact (hT trivial).elim
  | inst hi hs => exact .inst hi hs
  | row hi hd hr => exact .row hi hd hr

mutual

theorem valTyW_frame {P : Program} {A : Annotations} {Φ Φ' : Frame} {v : Value} {T : Ty}
    {n : Nat} (hc : Φ.instance = Φ'.instance ∨ ¬ ∃ D, T = .elem (.row D) ∨ T = .list (.row D))
    (h : ValTyW P A Φ v T n) : ValTyW P A Φ' v T n := by
  cases h with
  | scalar h => exact .scalar h
  | @list _ ts E _ hl h =>
    refine .list hl fun t ht => thunkTyW_frame ?_ (h t ht)
    rcases hc with hc | hc
    · exact Or.inl hc
    · refine Or.inr ?_
      rintro ⟨D, hD⟩
      apply hc
      refine ⟨D, Or.inr ?_⟩
      rcases hD with hD | hD <;> cases hD
      · rfl
  | keyed hl hd hi hs hk => exact .keyed hl hd hi hs hk
  | keyedList hl hi hs => exact .keyedList hl hi hs
  | inst hi hs => exact .inst hi hs
  | @row _ i D _ hi hd hr =>
    have he := frame_cond_row hc ⟨D, Or.inl rfl⟩
    obtain ⟨D', m, j, h1, h2, h3, h4⟩ := hr
    exact .row hi hd ⟨D', m, j, he ▸ h1, h2, he ▸ h3, he ▸ h4⟩

theorem thunkTyW_frame {P : Program} {A : Annotations} {Φ Φ' : Frame} {t : Thunk} {T : Ty}
    {n : Nat} (hc : Φ.instance = Φ'.instance ∨ ¬ ∃ D, T = .elem (.row D) ∨ T = .list (.row D))
    (h : ThunkTyW P A Φ t T n) : ThunkTyW P A Φ' t T n := by
  cases h with
  | ready h => exact .ready (valTyW_frame hc h)
  | pending hf ho ht hl htr =>
    exact .pending hf ho ht hl ⟨htr.1, fun hr => (htr.2 hr).trans (frame_cond_row hc hr)⟩

end

/-- The condition of a transport, for the frame lemma. -/
theorem transport_cond {Ψ Φ : Frame} {T' T : Ty} (htr : Transports Ψ Φ T' T) :
    Ψ.instance = Φ.instance ∨ ¬ ∃ D, T = .elem (.row D) ∨ T = .list (.row D) := by
  by_cases hr : ∃ D, T = .elem (.row D) ∨ T = .list (.row D)
  · exact Or.inl (htr.2 hr)
  · exact Or.inr hr

theorem valTyW_transport {P : Program} {A : Annotations} {Ψ Φ : Frame} {v : Value} {T' T : Ty}
    {n : Nat} (h : ValTyW P A Ψ v T' n) (htr : Transports Ψ Φ T' T) : ValTyW P A Φ v T n :=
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
  | .list E => ThunkTyW P A Φ t (.elem E) 0
  | .keyed S _ => ThunkTyW P A Φ t (.elem (.inst S)) 0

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
theorem valTyW_elems {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {T : Ty} {n : Nat}
    {ts : List Thunk} (h : ValTyW P A Φ v T n) (hv : v.asList? = some ts) :
    ts.length ≤ n ∧ ∀ t ∈ ts, ElemTy P A Φ t T := by
  cases h with
  | scalar ho => cases v <;> first | exact ho.elim | simp [Value.asList?] at hv
  | list hl ht =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    exact ⟨hl, ht⟩
  | keyed hl hd hi hs hk =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    refine ⟨by simpa using hl, fun t ht => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact ThunkTyW.ready (ValTyW.inst (hi r hr) (hs r hr))
  | keyedList hl hi hs =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    refine ⟨by simpa using hl, fun t ht => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact ThunkTyW.ready (ValTyW.inst (hi r hr) (hs r hr))
  | inst => simp [Value.asList?] at hv
  | row => simp [Value.asList?] at hv

/-- An instance that a value of a type is is well typed. -/
theorem valTyW_inst {P : Program} {A : Annotations} {Φ : Frame} {j : Instance} {T : Ty} {n : Nat}
    (h : ValTyW P A Φ (.inst j) T n) : InstTyW P A j := by
  cases h with
  | scalar h => exact h.elim
  | inst hi _ => exact hi
  | row hi _ _ => exact hi

/-- A value of a type that is not rigid is of no type of a scalar. -/
theorem valTyW_elem_inst {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {E : Elem}
    {n : Nat} (h : ValTyW P A Φ v (.elem E) n) (hr : ¬ v.Rigid) :
    ∃ j, v = .inst j ∧ InstTyW P A j ∧ ∃ S, E.instDefs = some S ∧ j.definition ∈ S := by
  cases h with
  | scalar h => exact absurd (ofElem_rigid _ _ h) hr
  | inst hi hs => exact ⟨_, rfl, hi, _, rfl, hs⟩
  | row hi hd hr' => exact ⟨_, rfl, hi, _, rfl, by simp [hd]⟩

/-! ## Frames -/

theorem frameW_of {P : Program} {A : Annotations} {i : Instance} (hi : InstTyW P A i)
    (o : Option Nat) : FrameTyW P A (i.frameOf o) ⟨i.definition, []⟩ [] :=
  FrameTyW.mk (by simp) hi rfl rfl rfl (by simp [Instance.frameOf, Frame.bound])
    (by simp [Instance.frameOf, Frame.bound])

theorem frameW_member {P : Program} {A : Annotations} {i : Instance} (hi : InstTyW P A i)
    (l : Nat) : FrameTyW P A (i.frame l) ⟨i.definition, []⟩ [] := frameW_of hi (some l)

theorem frameW_size {P : Program} {A : Annotations} {i : Instance} (hi : InstTyW P A i) :
    FrameTyW P A i.sizeFrame ⟨i.definition, []⟩ [] := frameW_of hi none

theorem frameW_inv {P : Program} {A : Annotations} {Φ : Frame} {Γ : Scope} {ns : List Nat}
    (h : FrameTyW P A Φ Γ ns) :
    (∀ T ∈ Γ.binders, T.WF P Γ.definition) ∧ InstTyW P A Φ.instance ∧
      Φ.instance.definition = Γ.definition ∧ Φ.bound.length = Γ.binders.length ∧
      ns.length = Γ.binders.length := by
  cases h with
  | mk hw hi hd hl hn _ _ => exact ⟨hw, hi, hd, hl, hn⟩

/-- A frame extended at a position of `1` or more by a thunk of the type of an element. -/
theorem frameW_extend_pos {P : Program} {A : Annotations} {Φ : Frame} {Γ : Scope} {ns : List Nat}
    {op : Expr} {t : Thunk} {E : Elem} {n j : Nat} (hΦ : FrameTyW P A Φ Γ ns)
    (ht : ThunkTyW P A Φ t (.elem E) n) (hw : (Ty.elem E).WF P Γ.definition) (hj : j ≠ 0) :
    FrameTyW P A (Φ.extend op t j) (Γ.push (.elem E)) (n :: ns) := by
  cases hΦ with
  | mk hw0 hi hd hl hn hb hz =>
    have hinst : (Φ.extend op t j).instance = Φ.instance := rfl
    refine FrameTyW.mk ?_ (hinst ▸ hi) (hinst ▸ hd) ?_ ?_ ?_ ?_
    · intro T' hT'
      simp only [Scope.push, List.mem_cons] at hT'
      rcases hT' with rfl | h
      · exact hw
      · exact hw0 T' h
    · show (((t, j), op) :: Φ.bound).length = (Ty.elem E :: Γ.binders).length
      simp [hl]
    · simp [Scope.push, hn]
    · intro p hp hp0
      have hp' : p ∈ (((t, j), op) :: Φ.bound).zip ((Ty.elem E :: Γ.binders).zip (n :: ns)) := hp
      rw [List.zip_cons_cons, List.zip_cons_cons, List.mem_cons] at hp'
      rcases hp' with rfl | hp'
      · exact thunkTyW_frame (Or.inl hinst.symm) ht
      · exact thunkTyW_frame (Or.inl hinst.symm) (hb p hp' hp0)
    · intro p hp hp0 E' hE'
      have hp' : p ∈ (((t, j), op) :: Φ.bound).zip ((Ty.elem E :: Γ.binders).zip (n :: ns)) := hp
      rw [List.zip_cons_cons, List.zip_cons_cons, List.mem_cons] at hp'
      rcases hp' with rfl | hp'
      · exact (hj hp0).elim
      · exact thunkTyW_frame (Or.inl hinst.symm) (hz p hp' hp0 E' hE')

/-- A frame extended at the position `0` by its list. -/
theorem frameW_extend_zero {P : Program} {A : Annotations} {Φ : Frame} {Γ : Scope}
    {ns : List Nat} {op : Expr} {t : Thunk} {E : Elem} (n : Nat) (hΦ : FrameTyW P A Φ Γ ns)
    (ht : ThunkTyW P A Φ t (.list E) longest) (hw : (Ty.elem E).WF P Γ.definition) :
    FrameTyW P A (Φ.extend op t 0) (Γ.push (.elem E)) (n :: ns) := by
  cases hΦ with
  | mk hw0 hi hd hl hn hb hz =>
    have hinst : (Φ.extend op t 0).instance = Φ.instance := rfl
    refine FrameTyW.mk ?_ (hinst ▸ hi) (hinst ▸ hd) ?_ ?_ ?_ ?_
    · intro T' hT'
      simp only [Scope.push, List.mem_cons] at hT'
      rcases hT' with rfl | h
      · exact hw
      · exact hw0 T' h
    · show (((t, 0), op) :: Φ.bound).length = (Ty.elem E :: Γ.binders).length
      simp [hl]
    · simp [Scope.push, hn]
    · intro p hp hp0
      have hp' : p ∈ (((t, 0), op) :: Φ.bound).zip ((Ty.elem E :: Γ.binders).zip (n :: ns)) := hp
      rw [List.zip_cons_cons, List.zip_cons_cons, List.mem_cons] at hp'
      rcases hp' with rfl | hp'
      · exact (hp0 rfl).elim
      · exact thunkTyW_frame (Or.inl hinst.symm) (hb p hp' hp0)
    · intro p hp hp0 E' hE'
      have hp' : p ∈ (((t, 0), op) :: Φ.bound).zip ((Ty.elem E :: Γ.binders).zip (n :: ns)) := hp
      rw [List.zip_cons_cons, List.zip_cons_cons, List.mem_cons] at hp'
      rcases hp' with rfl | hp'
      · cases hE'
        exact thunkTyW_frame (Or.inl hinst.symm) ht
      · exact thunkTyW_frame (Or.inl hinst.symm) (hz p hp' hp0 E' hE')

theorem zip3_mem {α β γ : Type} {xs : List α} {ys : List β} {zs : List γ} {k : Nat}
    {x : α} {y : β} {z : γ} (hx : xs[k]? = some x) (hy : ys[k]? = some y)
    (hz : zs[k]? = some z) : (x, (y, z)) ∈ xs.zip (ys.zip zs) := by
  rw [List.mem_iff_getElem?]
  refine ⟨k, ?_⟩
  simp [List.getElem?_zip_eq_some, hx, hy, hz]

/-- What a binder of a well-typed frame is bound to: at a position of `1` or more a thunk of its
type, at the position `0` its list. -/
theorem frameW_binder {P : Program} {A : Annotations} {Φ : Frame} {Γ : Scope} {ns : List Nat}
    {k : Nat} {t : Thunk} {j : Nat} {op : Expr} {T : Ty} (hΦ : FrameTyW P A Φ Γ ns)
    (hk : Φ.bound[k]? = some ((t, j), op)) (hT : Γ.binders[k]? = some T) :
    (j ≠ 0 → ∃ n, ThunkTyW P A Φ t T n) ∧
      (j = 0 → ∀ E, T = .elem E → ThunkTyW P A Φ t (.list E) longest) := by
  cases hΦ with
  | mk hw hi hd hl hn hb hz =>
    have hlt : k < ns.length := by rw [hn]; exact (List.getElem?_eq_some_iff.mp hT).1
    have hnk : ns[k]? = some ns[k] := List.getElem?_eq_getElem hlt
    have hmem := zip3_mem hk hT hnk
    exact ⟨fun hj => ⟨_, hb _ hmem hj⟩, fun hj E hE => hz _ hmem hj E hE⟩

/-! ## Occurrences -/

/-- The binders of the scope of an occurrence are of types of elements. -/
theorem occ_binders {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {e : Expr} {a : Ann} (h : Occ P A d Γ ns e a) : ∀ T ∈ Γ.binders, ∃ E, T = .elem E := by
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

theorem within_inv {n : Nat} {a : Ann} (h : Ann.Within n a) :
    a.length ≤ n ∧ ∀ p ∈ a.parts, Ann.Within n p := by
  cases h with
  | node h hp => exact ⟨h, hp⟩

/-- The evidence of an occurrence is within `longest`, as every root of a plan is (`TooLarge`). -/
theorem occ_within {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {d : Nat}
    {Γ : Scope} {ns : List Nat} {e : Expr} {a : Ann} (h : Occ c.prog A d Γ ns e a) :
    Ann.Within longest a := by
  have hroot : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      ∀ r ∈ D.roots A d, Ann.Within longest r.2 := by
    intro d D hD r hr
    by_contra hn
    exact hS.planned.hsmall (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨d, D, hD, Or.inr (Or.inr (Or.inr ⟨r, hr, hn⟩))⟩))))
  induction h with
  | @member D m hD hm =>
    refine hroot d D hD (m.expr, A.member d m.label) ?_
    unfold Definition.roots Definition.rootsOf
    simp only [List.map_append, List.map_map, List.mem_append, List.mem_map]
    exact Or.inl ⟨m, hm, rfl⟩
  | @size D t r hD ht hr =>
    refine hroot d D hD (r.size, A.size d t.measure r.name) ?_
    unfold Definition.roots Definition.rootsOf
    rw [List.map_append, List.mem_append]
    refine Or.inr (List.mem_map.mpr ⟨(none, r.size, A.size d t.measure r.name), ?_, rfl⟩)
    exact List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨r, hr, rfl⟩⟩
  | sizeOf => exact Ann.Within.node (by simp [Ann.length]) (fun p hp => by simp [Ann.parts] at hp)
  | part _ hp _ _ ih => exact (within_inv ih).2 _ (List.of_mem_zip hp).2
  | operand _ _ hp ih => exact (within_inv ih).2 _ (by rw [hp]; simp)
  | body _ _ hp _ _ ih => exact (within_inv ih).2 _ (by rw [hp]; simp)
  | fallback _ hp ih => exact (within_inv ih).2 _ (List.of_mem_zip hp).2

theorem occ_longest {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {d : Nat}
    {Γ : Scope} {ns : List Nat} {e : Expr} {a : Ann} (h : Occ c.prog A d Γ ns e a) :
    a.length ≤ longest := (within_inv (occ_within hS h)).1

/-! ## The request of the world that may accept -/

theorem setup_none {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) :
    Setup { c with req := fun _ => none } A L where
  planned := hS.planned
  ann := hS.ann
  intake := ⟨fun _ h => (h rfl).elim, fun _ _ _ _ _ h => (h rfl).elim,
    ∅, fun _ h => (h rfl).elim, by simp⟩

/-! ## What the induction proves -/

/-- The hypotheses about a world: its request is one of a plan, and its paths pass through at most
the rows of the plan. -/
structure Hyp (w : World) (A : Annotations) (L : Limits) : Prop where
  setup : Setup w.ctx A L
  rows : w.rowLimit = L.rows

/-- A value of a well-typed place that satisfies `R` has every type of its expression. -/
def OutOKP (R : Value → Prop) (w : World) (A : Annotations) (π : Place) (o : Outcome) : Prop :=
  ∀ v, o = .val v → R v → ∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
    PlaceTyW w.ctx.prog A π d Γ ns a → ∀ T, Typed w.ctx.prog Γ π.expr T →
    ValTyW w.ctx.prog A π.frame v T a.length

/-- A value that is not rigid of a well-typed place has every type of its expression. -/
abbrev OutOK (w : World) (A : Annotations) (π : Place) (o : Outcome) : Prop :=
  OutOKP (fun v => ¬ v.Rigid) w A π o

/-- An element of a well-typed place has the type of the elements of every type of its expression
(of a type of an element, there is none). -/
def ElOK (w : World) (A : Annotations) (π : Place) (t : Thunk) : Prop :=
  ∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann), PlaceTyW w.ctx.prog A π d Γ ns a →
    ∀ T, Typed w.ctx.prog Γ π.expr T → ElemTy w.ctx.prog A π.frame t T

/-- What a read of a well-typed place is: well typed when it is no place of a size; and when the
place passes the elements of the read on (`Place.Flows`), the read has a type whose elements have the
type of the elements of the place. -/
def ReadConcl (w : World) (A : Annotations) (π ρ : Place) (Γ : Scope) : Prop :=
  ((∀ m u, ρ.expr ≠ .sizeOf m u) → ∃ d' Γ' ns' a', PlaceTyW w.ctx.prog A ρ d' Γ' ns' a') ∧
  (Place.Flows π ρ → ∀ T, Typed w.ctx.prog Γ π.expr T →
    ∃ d' Γ' ns' a' T', PlaceTyW w.ctx.prog A ρ d' Γ' ns' a' ∧ Typed w.ctx.prog Γ' ρ.expr T' ∧
      ∀ t, ElemTy w.ctx.prog A ρ.frame t T' → ElemTy w.ctx.prog A π.frame t T)

/-- A read of a place, when the place is well typed. -/
def ReadOK (w : World) (A : Annotations) (π ρ : Place) : Prop :=
  ∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann), PlaceTyW w.ctx.prog A π d Γ ns a →
    ReadConcl w A π ρ Γ

/-- Forcing a thunk of a type gives a value of it, when not rigid. -/
def ForceOK (w : World) (A : Annotations) (t : Thunk) (o : Outcome) : Prop :=
  ∀ v, o = .val v → ¬ v.Rigid → ∀ (Φ : Frame) (T : Ty) (n : Nat),
    ThunkTyW w.ctx.prog A Φ t T n → ValTyW w.ctx.prog A Φ v T n

/-- What the rule of a place reads and gives, when the values of its reads in `M` that satisfy `R`
are typed: the values it gives that satisfy `R` are typed. -/
def StepOKP (R : Value → Prop) (w : World) (A : Annotations) (M : Memo) (π : Place)
    (rs : List Place) (o : Outcome) : Prop :=
  (∀ r ∈ rs, ∀ o', M r = some o' → OutOKP R w A r o') →
    (∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann), PlaceTyW w.ctx.prog A π d Γ ns a →
      ∀ r ∈ rs, ReadConcl w A π r Γ) ∧ OutOKP R w A π o

/-- What the rule of a place reads and gives, when the outcomes of its reads in `M` are typed. -/
abbrev StepOK (w : World) (A : Annotations) (M : Memo) (π : Place) (rs : List Place)
    (o : Outcome) : Prop :=
  StepOKP (fun v => ¬ v.Rigid) w A M π rs o

/-- A read that is well typed when it is no place of a size. -/
def Placed (w : World) (A : Annotations) (ρ : Place) : Prop :=
  (∀ m u, ρ.expr ≠ .sizeOf m u) → ∃ d' Γ' ns' a', PlaceTyW w.ctx.prog A ρ d' Γ' ns' a'

/-- An instance found at a path is well typed, and so are the places read to find it. -/
def InstOK (w : World) (A : Annotations) (i : Instance) (rs : List Place) : Prop :=
  InstTyW w.ctx.prog A i ∧ ∀ r ∈ rs, Placed w A r

/-- What reading a unit reads is well typed. -/
def UnitOK (w : World) (A : Annotations) (rs : List Place) : Prop :=
  ∀ r ∈ rs, Placed w A r

/-! ## Using the properties -/

/-- `OutOKP` from the principal typings. -/
theorem outOKP_of {R : Value → Prop} {w : World} {A : Annotations} {π : Place} {o : Outcome}
    (h : ∀ v, o = .val v → R v → ∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
      PlaceTyW w.ctx.prog A π d Γ ns a → ∀ T, TypedP w.ctx.prog Γ π.expr T →
      ValTyW w.ctx.prog A π.frame v T a.length) : OutOKP R w A π o := by
  intro v hv hr d Γ ns a hP T hT
  obtain ⟨T', hs, hP'⟩ := Typed.principal hT
  exact valTyW_sub (h v hv hr d Γ ns a hP T' hP') hs

/-- `OutOK` from the principal typings. -/
theorem outOK_of {w : World} {A : Annotations} {π : Place} {o : Outcome}
    (h : ∀ v, o = .val v → ¬ v.Rigid → ∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
      PlaceTyW w.ctx.prog A π d Γ ns a → ∀ T, TypedP w.ctx.prog Γ π.expr T →
      ValTyW w.ctx.prog A π.frame v T a.length) : OutOK w A π o :=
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
    {ns : List Nat} {a : Ann} {E : Elem} (h : OutOK w A π (.val v)) (hr : ¬ v.Rigid)
    (hP : PlaceTyW w.ctx.prog A π d Γ ns a) (hT : Typed w.ctx.prog Γ π.expr (.elem E)) :
    ∃ j, v = .inst j ∧ InstTyW w.ctx.prog A j ∧ ∃ S, E.instDefs = some S ∧ j.definition ∈ S :=
  valTyW_elem_inst (h v rfl hr d Γ ns a hP _ hT) hr

/-- A read that is placed with a type whose elements flow into the elements of every type of the
place. -/
theorem readConcl_typed {w : World} {A : Annotations} {π ρ : Place} {Γ : Scope} {d' : Nat}
    {Γ' : Scope} {ns' : List Nat} {a' : Ann} {T' : Ty}
    (hP : PlaceTyW w.ctx.prog A ρ d' Γ' ns' a') (hT : Typed w.ctx.prog Γ' ρ.expr T')
    (hf : Place.Flows π ρ → ∀ T, Typed w.ctx.prog Γ π.expr T →
      ∀ t, ElemTy w.ctx.prog A ρ.frame t T' → ElemTy w.ctx.prog A π.frame t T) :
    ReadConcl w A π ρ Γ :=
  ⟨fun _ => ⟨d', Γ', ns', a', hP⟩, fun hfl T hTT => ⟨d', Γ', ns', a', T', hP, hT, hf hfl T hTT⟩⟩

/-- The elements of a type of an element: there are none, so any read passes them on. -/
theorem elemTy_of_elem {P : Program} {A : Annotations} {Φ : Frame} {t : Thunk} {E : Elem}
    (h : ElemTy P A Φ t (.elem E)) : False := h

end TS

end QueryDepthW

end Lemma.Ir
