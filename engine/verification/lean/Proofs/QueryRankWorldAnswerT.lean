module
public import Proofs.QueryRankWorldBase

/-! Good places of one world are good places of
another world with the same program and rows whose leaves differ at most at a `given` of a list
(`RKA.Twin`): the world of another `Ch`. The thunks
that a good place holds below another (`GoodT`) are of a type of an element, so a `given` they are
pending at is of a member of a type of an element, no leaf in either world. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {A : Annotations}

/-- Two worlds of one program, one evidence and one depth of rows, the second with the rows that a request may yet
give if the first has them, whose leaves differ at most at a `given` of a
member of a list type, a leaf of the first world only. -/
structure RKA.Twin (w w' : World) : Prop where
  prog : w'.ctx.prog = w.ctx.prog
  rows : w'.rowDepth = w.rowDepth
  gives : w.Rows → w'.Rows
  ev : w'.ctx.evidence = w.ctx.evidence
  leaf : ∀ π, LeafW w' π → LeafW w π
  leaf2 : ∀ π, LeafW w π → ¬ LeafW w' π → ∃ (l : Nat) (fb : Option Expr) (D : Definition)
    (m : MemberDecl) (E : Elem), π.expr = .given l fb ∧
    w.ctx.prog.definitions[π.frame.instance.definition]? = some D ∧ D.member l = some m ∧
    m.ty = .list E

variable {w w' : World}

theorem RKA.tied_eq (T : RKA.Twin w w') : TiedW w' A = TiedW w A := by
  funext π r l
  unfold TiedW
  rw [T.prog]

theorem RKA.rank_eq (T : RKA.Twin w w') (π : Place) : rankW w' A π = rankW w A π := by
  unfold rankW
  rw [RKA.tied_eq T]

theorem RKA.layer_eq (T : RKA.Twin w w') (π : Place) : layerW w' A π = layerW w A π := by
  unfold layerW
  rw [RKA.tied_eq T, RKA.rank_eq T]

theorem RKA.rowsAt_eq (T : RKA.Twin w w') : w'.rowsAt A = w.rowsAt A := by
  funext k d p
  have hh : w'.ctx.Descends A d k ↔ w.ctx.Descends A d k := by
    unfold Ctx.Descends
    rw [T.prog]
  by_cases h : w.ctx.Descends A d k <;> simp [World.rowsAt, hh, T.rows, h]

theorem RKA.mu_eq (T : RKA.Twin w w') {π : Place} (h : LeafW w' π ↔ LeafW w π) :
    μ w' A π = μ w A π := by
  unfold μ
  rw [RKA.rank_eq T, RKA.layer_eq T, RKA.rowsAt_eq T]
  by_cases hl : LeafW w π
  · have hl' : LeafW w' π := h.mpr hl
    simp [hl, hl']
  · have hl' : ¬ LeafW w' π := fun h' => hl (h.mp h')
    simp [hl, hl']

/-- The order of a place `ρ` whose leaf is one in both worlds below any place carries over. -/
theorem RKA.mu_le (T : RKA.Twin w w') {ρ κ : Place} (hρ : LeafW w' ρ ↔ LeafW w ρ)
    (h : μ w A ρ ≤ μ w A κ) : μ w' A ρ ≤ μ w' A κ := by
  by_cases hk : LeafW w' κ ↔ LeafW w κ
  · rwa [RKA.mu_eq T hρ, RKA.mu_eq T hk]
  · have hkw : LeafW w κ := by
      by_contra hc
      exact hk ⟨fun h' => absurd (T.leaf _ h') hc, fun h' => absurd h' hc⟩
    have hkw' : ¬ LeafW w' κ := fun h' => hk ⟨fun _ => hkw, fun _ => h'⟩
    have hρw : LeafW w ρ := by
      by_contra hc
      unfold μ at h
      simp [hc, hkw, Prod.Lex.toLex_le_toLex] at h
    have hρw' : LeafW w' ρ := hρ.mpr hρw
    unfold μ
    simp [hρw', hkw', Prod.Lex.toLex_le_toLex]

/-! ## Types of elements -/

/-- A `given` of a type of an element is of a member of a type of an element. -/
theorem RKA.typed_given_elem {P : Program} :
    ∀ {Γ : Scope} {e : Expr} {T : Ty}, Typed P Γ e T → ∀ (l : Nat) (fb : Option Expr),
      e = .given l fb → ∀ E : Elem, T = .elem E → ∃ E0, P.memberTy Γ.definition l = some (.elem E0) := by
  intro Γ e T h
  induction h with
  | sub h hs hw ih =>
    intro l fb he E hE
    subst hE
    cases hs with
    | refl => exact ih l fb he _ rfl
    | elem => exact ih l fb he _ rfl
  | given hT =>
    intro l fb he E hE
    cases he
    subst hE
    exact ⟨E, hT⟩
  | _ => intro l fb he; cases he

/-- The binders of the scope of a tied occurrence are of types of elements. -/
theorem RKA.occR_binders {P : Program} {d : Nat} {Γ : Scope}
    {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {e : Expr} {a : Ann}
    (h : OccR P A d Γ ops oe ow e a) : ∀ T ∈ Γ.binders, ∃ E, T = .elem E := by
  induction h with
  | member => simp
  | size => simp
  | sizeOf => simp
  | part _ _ _ _ ih => exact ih
  | operand _ _ _ ih => exact ih
  | body _ _ _ _ _ _ ih =>
    intro T hT
    simp only [Scope.push, List.mem_cons] at hT
    rcases hT with rfl | hT
    · exact ⟨_, rfl⟩
    · exact ih T hT
  | fallback _ _ ih => exact ih

/-- A place typed at a type of an element is a leaf of one world exactly when it is one of the
other. -/
theorem RKA.leaf_iff_of_typed (T : RKA.Twin w w') {Ψ : Frame} {e : Expr} {Γ : Scope}
    {E : Elem} (hf : FrameTyW w.ctx.prog A Ψ Γ)
    (ht : Typed w.ctx.prog Γ e (.elem E)) : LeafW w' ⟨Ψ, e⟩ ↔ LeafW w ⟨Ψ, e⟩ := by
  refine ⟨T.leaf _, fun h => ?_⟩
  by_contra hn
  obtain ⟨l, fb, D, m, E', he, hD, hm, hty⟩ := T.leaf2 _ h hn
  simp only at he hD
  subst he
  obtain ⟨E0, hE0⟩ := RKA.typed_given_elem ht l fb rfl E rfl
  have hd : Ψ.instance.definition = Γ.definition := by
    cases hf with
    | mk _ _ hd => exact hd
  rw [← hd] at hE0
  simp [Program.memberTy, hD, hm, hty] at hE0

theorem RKA.pending_leaf_iff (T : RKA.Twin w w') {Φ Ψ : Frame} {e : Expr} {E : Elem}
    (hty : ThunkTyW w.ctx.prog A Φ (.pending e Ψ) (.elem E)) :
    LeafW w' ⟨Ψ, e⟩ ↔ LeafW w ⟨Ψ, e⟩ := by
  cases hty with
  | pending hf _ ht htr =>
    rcases htr.1 with _ | ⟨hs⟩
    · exact RKA.leaf_iff_of_typed T hf ht
    · exact RKA.leaf_iff_of_typed T hf ht

theorem RKA.ready_inv {P : Program} {Φ : Frame} {v : Value} {Ty' : Ty}
    (h : ThunkTyW P A Φ (.ready v) Ty') : ValTyW P A Φ v Ty' := by
  cases h with
  | ready h => exact h

theorem RKA.range_ty {P : Program} {Φ : Frame} {a b : Value} {E : Elem}
    (h : ValTyW P A Φ (.range a b) (.elem E)) :
    ∃ E1 E2, ValTyW P A Φ a (.elem E1) ∧ ValTyW P A Φ b (.elem E2) := by
  cases h with
  | scalar ho =>
    cases E <;> simp only [Value.OfElem] at ho
    exact ⟨_, _, .scalar ho.1, .scalar ho.2.1⟩

theorem RKA.list_ty {P : Program} {Φ : Frame} {ts : List Thunk} {E : Elem}
    (h : ValTyW P A Φ (.list ts) (.elem E)) : False := by
  cases h with
  | scalar ho => cases E <;> simp [Value.OfElem] at ho

theorem RKA.keyed_ty {P : Program} {Φ : Frame} {rows : List (Instance × List Value)} {E : Elem}
    (h : ValTyW P A Φ (.keyed rows) (.elem E)) : False := by
  cases h with
  | scalar ho => cases E <;> simp [Value.OfElem] at ho

/-- A binder of a well-typed frame at a position other than `0`, in a scope of binders of types of
elements, is bound to a thunk of a type of an element. -/
theorem RKA.binder_ty {P : Program} {i : Instance} {bs : List ((Thunk × Nat) × Expr)}
    {ow : Option Nat} {Γ : Scope} (hF : FrameTyW P A (.mk i bs ow) Γ)
    (hΓ : ∀ T ∈ Γ.binders, ∃ E, T = .elem E) {k : Nat} {t : Thunk} {j : Nat} {op : Expr}
    (hk : bs[k]? = some ((t, j), op)) (hj : j ≠ 0) :
    ∃ E, ThunkTyW P A (.mk i bs ow) t (.elem E) := by
  cases hF with
  | mk _ _ _ hl hb _ =>
    have hl' : bs.length = Γ.binders.length := hl
    have hk' : k < bs.length := (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨T, hT⟩ : ∃ T, Γ.binders[k]? = some T :=
      ⟨Γ.binders[k]'(by omega), List.getElem?_eq_getElem _⟩
    have hmem : (((t, j), op), T) ∈ bs.zip Γ.binders := by
      apply List.mem_iff_getElem?.mpr
      exact ⟨k, by simp [List.getElem?_zip_eq_some, hk, hT]⟩
    obtain ⟨E, rfl⟩ := hΓ T (List.mem_of_getElem? hT)
    exact ⟨E, hb _ hmem hj⟩

/-! ## The transfer -/

mutual

theorem RKA.tP (T : RKA.Twin w w') {π : Place} (h : GoodP w A π) : GoodP w' A π :=
  match h with
  | .mk ht hf =>
    have key : ∃ (Γ : Scope), FrameTyW w.ctx.prog A π.frame Γ ∧
        ∀ T ∈ Γ.binders, ∃ E, T = .elem E := by
      obtain ⟨r, l, d, Γ, ops, a, -, ho, hF, -⟩ := ht
      exact ⟨Γ, hF, RKA.occR_binders ho⟩
    key.elim fun _ hk =>
      GoodP.mk (by rw [RKA.tied_eq T]; exact ht) (RKA.tF T hf hk.1 hk.2)
termination_by structural h

theorem RKA.tF (T : RKA.Twin w w') {Φ : Frame} {Γ : Scope} (h : GoodF w A Φ)
    (hF : FrameTyW w.ctx.prog A Φ Γ) (hΓ : ∀ T ∈ Γ.binders, ∃ E, T = .elem E) :
    GoodF w' A Φ :=
  match h, hF with
  | .mk hi hb, hF => GoodF.mk (RKA.tI T hi) fun k t j op hk =>
      RKA.tB T (hb k t j op hk) fun hj => RKA.binder_ty hF hΓ hk hj
termination_by structural h

theorem RKA.tB (T : RKA.Twin w w') {i : Instance} {bs : List ((Thunk × Nat) × Expr)}
    {ow : Option Nat} {k : Nat} {t : Thunk} {j : Nat} {op : Expr} (h : GoodB w A i bs ow k t j op)
    (hty : j ≠ 0 → ∃ E, ThunkTyW w.ctx.prog A (.mk i bs ow) t (.elem E)) :
    GoodB w' A i bs ow k t j op :=
  match h with
  | .zero hb hg => GoodB.zero hb (RKA.tP T hg)
  | .pos hb hj ht => (hty hj).elim fun _ hn => GoodB.pos hb hj (RKA.tT T ht hn)
termination_by structural h

theorem RKA.tI (T : RKA.Twin w w') {i : Instance} (h : GoodI w A i) : GoodI w' A i :=
  match h with
  | .mk hr hz hs ha => GoodI.mk (by rw [T.rows]; exact hr) (fun h => T.gives (hz h)) (by rw [T.ev]; exact hs)
    fun x hx => RKA.tA T (ha x hx)
termination_by structural h

theorem RKA.tA (T : RKA.Twin w w') {d : Nat} {p : Key} {x : Nat × Thunk} (h : GoodA w A d p x) : GoodA w' A d p x :=
  match h with
  | .mk hg hr => GoodA.mk (RKA.tP T hg) (by
    unfold World.argumentBelow
    rw [RKA.rank_eq T, RKA.rowsAt_eq T]
    exact hr)
termination_by structural h

theorem RKA.tT (T : RKA.Twin w w') {κ : Place} {t : Thunk} {Φ : Frame} {E : Elem}
    (h : GoodT w A κ t) (hty : ThunkTyW w.ctx.prog A Φ t (.elem E)) : GoodT w' A κ t :=
  match t, h, hty with
  | _, .ready hv, hty => GoodT.ready (RKA.tV T hv (RKA.ready_inv hty))
  | _, .pending hg hle, hty => GoodT.pending (RKA.tP T hg) (RKA.mu_le T (RKA.pending_leaf_iff T hty) hle)
termination_by structural h

theorem RKA.tV (T : RKA.Twin w w') {κ : Place} {v : Value} {Φ : Frame} {E : Elem}
    (h : GoodV w A κ v) (hty : ValTyW w.ctx.prog A Φ v (.elem E)) : GoodV w' A κ v :=
  match v, h, hty with
  | _, .bool, _ => GoodV.bool
  | _, .num, _ => GoodV.num
  | _, .amt, _ => GoodV.amt
  | _, .text, _ => GoodV.text
  | _, .range ha hb, hty => (RKA.range_ty hty).elim fun _ h1 => h1.elim fun _ h2 =>
      GoodV.range (RKA.tV T ha h2.1) (RKA.tV T hb h2.2)
  | _, .list _, hty => (RKA.list_ty hty).elim
  | _, .inst hi, _ => GoodV.inst (RKA.tI T hi)
  | _, .keyed _ _, hty => (RKA.keyed_ty hty).elim
termination_by structural h

end

end Rank

end QueryDepthW

end Lemma.Ir
