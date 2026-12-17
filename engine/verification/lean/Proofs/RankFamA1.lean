module
public import Proofs.RankInvSpec
public import Proofs.RankSpec
public import Proofs.AnswerFinal

/-! Facts that the preservation lemmas of the leaves, applications, units, primitives and sizes
use, and the preservation lemma of the places of the sizes of units (`RankFam Fam.size`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace RankA

/-! ## The invariant is monotone in the set of good frames -/

theorem placeRk_mono {c : Ctx} {A : Annotations} {S S' : Frame → Prop} (hS : ∀ Ψ, S Ψ → S' Ψ)
    {π : Place} (h : PlaceRk c A S π) : PlaceRk c A S' π :=
  ⟨h.1, h.2.1, hS _ h.2.2⟩

mutual

theorem valRk_mono {c : Ctx} {A : Annotations} {S S' : Frame → Prop} (hS : ∀ Ψ, S Ψ → S' Ψ)
    {κ : Place} {v : Value} : ValRk c A S κ v → ValRk c A S' κ v
  | .bool => .bool
  | .num => .num
  | .amt => .amt
  | .radical => .radical
  | .text => .text
  | .range h1 h2 => .range (valRk_mono hS h1) (valRk_mono hS h2)
  | .list h => .list fun t ht => thunkRk_mono hS (h t ht)
  | .inst h hr => .inst (hS _ h) hr
  | .keyed h1 h2 h3 =>
    .keyed (fun r hr => hS _ (h1 r hr)) h2 fun r hr v hv => valRk_mono hS (h3 r hr v hv)

theorem thunkRk_mono {c : Ctx} {A : Annotations} {S S' : Frame → Prop} (hS : ∀ Ψ, S Ψ → S' Ψ)
    {κ : Place} {t : Thunk} : ThunkRk c A S κ t → ThunkRk c A S' κ t
  | .ready h => .ready (valRk_mono hS h)
  | .pending h hl => .pending (placeRk_mono hS h) hl

end

theorem frameClosed_mono {c : Ctx} {A : Annotations} {S S' : Frame → Prop}
    (hS : ∀ Ψ, S Ψ → S' Ψ) {Ψ : Frame} (h : FrameClosed c A S Ψ) : FrameClosed c A S' Ψ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun k e' Φ' hk => ?_, fun l e' Φ' hk => ?_, fun k v hk => ?_, fun l fb v hk => ?_,
    h5, h6, h7, h8⟩
  · obtain ⟨a, b⟩ := h1 k e' Φ' hk
    exact ⟨placeRk_mono hS a, b⟩
  · obtain ⟨a, b⟩ := h2 l e' Φ' hk
    exact ⟨placeRk_mono hS a, b⟩
  · exact fun op l b h h' => valRk_mono hS (h3 k v hk op l b h h')
  · exact valRk_mono hS (h4 l fb v hk)

/-! ## What a good frame gives -/

theorem frameRk_tiedTy {c : Ctx} {A : Annotations} {Φ : Frame} (h : FrameRk c A Φ) (x : Expr) :
    TiedTy c A ⟨Φ, x⟩ := by
  obtain ⟨S, hS, hc⟩ := h
  exact fun x' d Γ ns ops a hd hocc => (hc Φ hS).2.2.2.2.2.2.2 x' d Γ ns ops a hd hocc

theorem frameRk_instReq {c : Ctx} {A : Annotations} {Φ : Frame} (h : FrameRk c A Φ) :
    InstReq c Φ.instance := by
  obtain ⟨S, hS, hc⟩ := h
  exact (hc Φ hS).2.2.2.2.1

theorem frameRk_instTy {c : Ctx} {A : Annotations} {Φ : Frame} (h : FrameRk c A Φ) :
    InstTyFor .structural c.prog A Φ.instance := by
  obtain ⟨S, hS, hc⟩ := h
  exact (hc Φ hS).2.2.2.2.2.1

theorem frameRk_site {c : Ctx} {A : Annotations} {Φ : Frame} (h : FrameRk c A Φ) :
    ∀ d, c.evidence.site Φ.instance.path = some d → d = Φ.instance.definition := by
  obtain ⟨S, hS, hc⟩ := h
  exact (hc Φ hS).2.2.2.2.2.2.1

/-! ## Scalars -/

/-- The value of an element type that is a scalar or a range is ranked in every set of frames. -/
theorem valRk_ofElem {c : Ctx} {A : Annotations} {S : Frame → Prop} {κ : Place} :
    ∀ (v : Value) (E : Elem), v.OfElem E → ValRk c A S κ v
  | .bool _, _, _ => .bool
  | .num _, _, _ => .num
  | .amt _ _, _, _ => .amt
  | .radical _ _, _, _ => .radical
  | .text _, _, _ => .text
  | .range lo hi, .range r, h => .range (valRk_ofElem lo r.elem h.1) (valRk_ofElem hi r.elem h.2.1)
  | .range _ _, .boolean, h => h.elim
  | .range _ _, .number, h => h.elim
  | .range _ _, .measure _, h => h.elim
  | .range _ _, .text, h => h.elim
  | .range _ _, .inst _, h => h.elim
  | .range _ _, .row _, h => h.elim
  | .list _, _, h => by cases ‹Elem› <;> exact h.elim
  | .inst _, _, h => by cases ‹Elem› <;> exact h.elim
  | .keyed _, _, h => by cases ‹Elem› <;> exact h.elim

theorem rankV_empty {c : Ctx} {A : Annotations} {π : Place} {o : Outcome}
    (h : ∀ v, o = .val v → ValRk c A (fun _ => False) π v) : RankV c A π o :=
  fun v hv => ⟨fun _ => False, fun _ h => h.elim, h v hv⟩

theorem rankV_violation {c : Ctx} {A : Annotations} {π : Place} {S : List Source} {h : S ≠ []} :
    RankV c A π (.violation S h) := by
  intro v hv; cases hv

/-! ## Frames of no binders -/

theorem occR_noBinders {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {e : Expr} {a : Ann}
    (h : OccR P A d Γ ns ops oe ow e a) : Γ.binders.length = oe.length := by
  induction h with
  | member => rfl
  | size => rfl
  | sizeOf => rfl
  | part _ _ _ _ ih => exact ih
  | operand _ _ _ ih => exact ih
  | body _ _ _ _ _ _ ih => simp [Scope.push, ih]
  | fallback _ _ ih => exact ih

/-- A frame of no binders of a well-typed instance is typed in the scope of every occurrence. -/
theorem frameTy_noBinders {c : Ctx} {A : Annotations} {Φ : Frame} (hb : Φ.bound = [])
    (hi : InstTyFor .structural c.prog A Φ.instance) :
    ∀ (x : Expr) (d : Nat) (Γ : Scope) (ns : List Nat) (ops : List (Nat × Nat)) (a : Ann),
      d = Φ.instance.definition →
      OccR c.prog A d Γ ns ops Φ.operators Φ.owner x a → FrameTyFor .structural c.prog A Φ Γ ns := by
  intro x d Γ ns ops a hd hocc
  have h1 := occR_noBinders hocc
  have h2 := hocc.lengths
  have hop : Φ.operators = [] := by simp [Frame.operators, hb]
  simp only [hop, List.length_nil] at h1 h2
  have hΓ : Γ.binders = [] := List.length_eq_zero_iff.mp h1
  have hns : ns = [] := List.length_eq_zero_iff.mp (by omega)
  subst hns
  refine FrameTy.mk (by simp [hΓ]) hi ?_ (by simp [Frame.binders, hb, hΓ]) (by simp [hΓ]) ?_
  · rw [← hd]
    exact hocc.definition.symm
  · simp [Frame.binders, hb]

/-- A frame of no binders, of an instance that is as a good frame has it, is closed once its
arguments are good. -/
theorem sizeFrame_closed {c : Ctx} {A : Annotations} {S : Frame → Prop} {j : Instance}
    (h2 : ∀ (l : Nat) (e' : Expr) (Φ' : Frame), j.argument l = some (.pending e' Φ') →
      PlaceRk c A S ⟨Φ', e'⟩ ∧ ∃ r' l'', c.Tied A ⟨Φ', e'⟩ r' l'' ∧
        r' < (A.member j.definition l).rank)
    (h4 : ∀ (l : Nat) (fb : Option Expr) (v : Value), j.argument l = some (.ready v) →
      ValRk c A S ⟨j.frame l, .given l fb⟩ v)
    (h5 : InstReq c j) (h6 : InstTyFor .structural c.prog A j)
    (h7 : ∀ d, c.evidence.site j.path = some d → d = j.definition) :
    FrameClosed c A S j.sizeFrame :=
  ⟨fun k e' Φ' hk => by simp [Frame.binders, Instance.sizeFrame, Frame.bound] at hk,
    h2, fun k v hk => by simp [Frame.binders, Instance.sizeFrame, Frame.bound] at hk, h4, h5, h6, h7,
    frameTy_noBinders rfl h6⟩

/-- The set of good frames can be extended by the frame of no binders of the instance of a good
frame. -/
theorem exists_closed_size {c : Ctx} {A : Annotations} {Φ : Frame} (h : FrameRk c A Φ) :
    ∃ S : Frame → Prop, (∀ Ψ, S Ψ → FrameClosed c A S Ψ) ∧ S Φ ∧ S Φ.instance.sizeFrame := by
  obtain ⟨S, hS, hc⟩ := h
  let S' : Frame → Prop := fun Ψ => S Ψ ∨ Ψ = Φ.instance.sizeFrame
  have hsub : ∀ Ψ, S Ψ → S' Ψ := fun Ψ h => Or.inl h
  refine ⟨S', ?_, Or.inl hS, Or.inr rfl⟩
  intro Ψ hΨ
  rcases hΨ with hΨ | rfl
  · exact frameClosed_mono hsub (hc Ψ hΨ)
  · obtain ⟨-, h2, -, h4, h5, h6, h7, -⟩ := frameClosed_mono hsub (hc Φ hS)
    exact sizeFrame_closed h2 h4 h5 h6 h7

end RankA

open RankA

theorem rankFam_size : RankFam Fam.size := by
  intro c A M Φ e rs o hS hF hπ hM hlow hstep
  cases e <;> simp only [Fam.size] at hF
  rename_i m u
  obtain ⟨hG, -, -, hR⟩ := hπ
  rcases hG with ⟨d, Γ, a, ns, -, -, T, hT⟩ | ⟨m', u', j, hp, hj, -⟩
  · exact absurd trivial (Typed.not_sizeOf hT)
  · obtain rfl : Φ = j.sizeFrame := (Place.mk.inj hp).1
    cases hstep with
    | sizeOf hΦ hD he h ho =>
      refine ⟨?_, ?_⟩
      · intro r hr
        simp only [List.mem_singleton] at hr
        subst hr
        refine ⟨Or.inl (sizeRow_framed (L := ⟨0,0⟩) (infraFor .structural) hS hj hD he), ?_, frameRk_tiedTy hR _, hR⟩
        obtain ⟨t, ht, row, hr, rfl, rfl, rfl⟩ := Definition.size_mem he
        have hocc : OccR c.prog A j.definition ⟨j.definition, []⟩ [] []
            j.sizeFrame.operators j.sizeFrame.owner row.size
            (A.size j.definition t.measure row.name) := OccR.size hD ht hr
        exact ⟨_, _, Ctx.tied_of_occ (c := c) (A := A) (π := ⟨j.sizeFrame, row.size⟩)
          (hS.size_not_sizeOf hD he) rfl hocc⟩
      · apply rankV_empty
        intro v hv
        subst hv
        obtain ⟨q, hq, -, -⟩ := sizeOut_val ho
        cases v <;> simp [Value.magnitude, Value.countMagnitude] at hq <;> constructor

end Lemma.Ir
