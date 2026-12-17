module
public import Proofs.RankInvSpec
public import Proofs.TypeSound.Main5

/-! The places of the members of an instance are ranked (`Ranked`): the invariants are
monotone in the set of good frames, the occurrences of a member in the frame of an instance are those
of a scope with no binder, and a set of good frames of an instance carries over to the frames of the
members of the instance. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- A place is ranked in a larger set of good frames. -/
theorem PlaceRk.mono {c : Ctx} {A : Annotations} {S S' : Frame → Prop} (hS : ∀ Ψ, S Ψ → S' Ψ)
    {π : Place} (h : PlaceRk c A S π) : PlaceRk c A S' π :=
  ⟨h.1, h.2.1, hS _ h.2.2⟩

/-- A value is ranked in a larger set of good frames. -/
theorem ValRk.mono {c : Ctx} {A : Annotations} {S S' : Frame → Prop} (hS : ∀ Ψ, S Ψ → S' Ψ)
    {κ : Place} {v : Value} (h : ValRk c A S κ v) : ValRk c A S' κ v :=
  ValRk.rec (motive_1 := fun v _ => ValRk c A S' κ v) (motive_2 := fun t _ => ThunkRk c A S' κ t)
    ValRk.bool ValRk.num ValRk.amt ValRk.radical ValRk.text
    (fun _ _ ih1 ih2 => ValRk.range ih1 ih2)
    (fun _ ih => ValRk.list ih)
    (fun h hr => ValRk.inst (hS _ h) hr)
    (fun h1 h2 _ ih3 => ValRk.keyed (fun r hr => hS _ (h1 r hr)) h2 ih3)
    (fun _ ih => ThunkRk.ready ih)
    (fun h hl => ThunkRk.pending (PlaceRk.mono hS h) hl)
    h

/-- A thunk is ranked in a larger set of good frames. -/
theorem ThunkRk.mono {c : Ctx} {A : Annotations} {S S' : Frame → Prop} (hS : ∀ Ψ, S Ψ → S' Ψ)
    {κ : Place} {t : Thunk} (h : ThunkRk c A S κ t) : ThunkRk c A S' κ t :=
  ThunkRk.rec (motive_1 := fun v _ => ValRk c A S' κ v) (motive_2 := fun t _ => ThunkRk c A S' κ t)
    ValRk.bool ValRk.num ValRk.amt ValRk.radical ValRk.text
    (fun _ _ ih1 ih2 => ValRk.range ih1 ih2)
    (fun _ ih => ValRk.list ih)
    (fun h hr => ValRk.inst (hS _ h) hr)
    (fun h1 h2 _ ih3 => ValRk.keyed (fun r hr => hS _ (h1 r hr)) h2 ih3)
    (fun _ ih => ThunkRk.ready ih)
    (fun h hl => ThunkRk.pending (PlaceRk.mono hS h) hl)
    h

/-- A frame is closed in a larger set of good frames. -/
theorem FrameClosed.mono {c : Ctx} {A : Annotations} {S S' : Frame → Prop}
    (hS : ∀ Ψ, S Ψ → S' Ψ) {Ψ : Frame} (h : FrameClosed c A S Ψ) : FrameClosed c A S' Ψ :=
  ⟨fun k e' Φ' hk => ⟨(h.1 k e' Φ' hk).1.mono hS, (h.1 k e' Φ' hk).2⟩,
   fun l e' Φ' hl => ⟨(h.2.1 l e' Φ' hl).1.mono hS, (h.2.1 l e' Φ' hl).2⟩,
   fun k v hk op l b ho hb => ValRk.mono hS (h.2.2.1 k v hk op l b ho hb),
   fun l fb v hl => ValRk.mono hS (h.2.2.2.1 l fb v hl),
   h.2.2.2.2⟩

/-- The scope of an occurrence has as many binders as the occurrence has layers. -/
theorem OccR.binders_length {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {e : Expr} {a : Ann}
    (h : OccR P A d Γ ns ops oe ow e a) : Γ.binders.length = ns.length := by
  induction h with
  | member => rfl
  | size => rfl
  | sizeOf => rfl
  | part _ _ _ _ ih => exact ih
  | operand _ _ _ ih => exact ih
  | body _ _ _ _ _ _ ih => simp [Scope.push, ih]
  | fallback _ _ ih => exact ih

/-- The occurrences of a place in a frame with no binder are those of the scope of its definition
with no binder. -/
theorem OccR.of_noBinders {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {e : Expr} {a : Ann}
    (h : OccR P A d Γ ns ops oe ow e a) (hoe : oe = []) : Γ = ⟨d, []⟩ ∧ ns = [] := by
  have hl := h.lengths
  have hb := h.binders_length
  have hd := h.toOcc
  have hns : ns = [] := by
    subst hoe
    have := hl.2
    simp only [List.length_nil] at this
    exact (List.length_eq_zero_iff.mp this.symm)
  subst hns
  refine ⟨?_, rfl⟩
  have := (infraFor .structural).occDefinition _ _ _ _ _ _ _ hd
  rcases Γ with ⟨dd, bs⟩
  simp only [List.length_nil, List.length_eq_zero_iff] at hb
  simp_all

/-- A place with an occurrence tied to its frame has a tied occurrence. -/
theorem Ctx.tiedP_of_occ {c : Ctx} {A : Annotations} {π : Place} {d : Nat} {Γ : Scope}
    {ns : List Nat} {ops : List (Nat × Nat)} {a : Ann} (hd : d = π.frame.instance.definition)
    (h : OccR c.prog A d Γ ns ops π.frame.operators π.frame.owner π.expr a) : TiedP c A π := by
  by_cases hs : ∀ m u, π.expr ≠ .sizeOf m u
  · exact ⟨_, _, Ctx.tied_of_occ hs hd h⟩
  · simp only [not_forall, not_not] at hs
    obtain ⟨m, u, hmu⟩ := hs
    exact ⟨_, _, d, Γ, ns, ops, a, hd, h, by rw [hmu]; exact ⟨rfl, rfl⟩⟩

/-- The place of a member of a well-typed instance has a tied occurrence, typed in each. -/
theorem memberPlace_tied {c : Ctx} {A : Annotations} {j : Instance} (hj : InstTyFor .structural c.prog A j)
    {D : Definition} {m : MemberDecl} (hD : c.prog.definitions[j.definition]? = some D)
    (hm : m ∈ D.members) : TiedP c A ⟨j.frame m.label, m.expr⟩ ∧
      TiedTy c A ⟨j.frame m.label, m.expr⟩ := by
  have hocc : OccR c.prog A j.definition ⟨j.definition, []⟩ [] [] [] (some m.label) m.expr
      (A.member j.definition m.label) := OccR.member hD hm
  refine ⟨Ctx.tiedP_of_occ rfl hocc, ?_⟩
  intro x d Γ ns ops a hd hocc'
  obtain ⟨hΓ, hns⟩ := hocc'.of_noBinders rfl
  subst hΓ hns
  subst hd
  exact ((infraFor .structural).frameOfInstance c.prog A j hj).1 m.label

/-- A set of good frames that has the frame of no binders of an instance has every frame of no binder of the instance. -/
theorem frameRk_of_sizeFrame {c : Ctx} {A : Annotations} {S : Frame → Prop}
    (hcl : ∀ Ψ, S Ψ → FrameClosed c A S Ψ) {j : Instance} (hj : S j.sizeFrame)
    (o : Option Nat) :
    FrameRk c A (Frame.mk j [] o) := by
  let S' : Frame → Prop := fun Ψ => S Ψ ∨ (Ψ.instance = j ∧ Ψ.bound = [])
  have hsub : ∀ Ψ, S Ψ → S' Ψ := fun Ψ h => Or.inl h
  refine ⟨S', Or.inr ⟨rfl, rfl⟩, ?_⟩
  intro Ψ hΨ
  rcases hΨ with hΨ | ⟨hi, hb⟩
  · exact (hcl Ψ hΨ).mono hsub
  · have hc := (hcl _ hj).mono hsub
    obtain ⟨hreq, hty, hsite, -⟩ := hc.2.2.2.2
    rcases Ψ with ⟨i, bs, o'⟩
    simp only [Frame.instance, Frame.bound] at hi hb
    subst hi hb
    have hbs : (Frame.mk i [] o').binders = [] := by simp [Frame.binders, Frame.bound]
    refine ⟨?_, ?_, ?_, ?_, hreq, hty, hsite, ?_⟩
    · intro k e' Φ' hk
      simp [hbs] at hk
    · intro l e' Φ' hl
      exact hc.2.1 l e' Φ' hl
    · intro k v hk
      simp [hbs] at hk
    · intro l fb v hl
      exact hc.2.2.2.1 l fb v hl
    · intro x d Γ ns ops a hd hocc
      obtain ⟨hΓ, hns⟩ := OccR.of_noBinders hocc rfl
      subst hΓ hns
      subst hd
      cases o' with
      | none => exact ((infraFor .structural).frameOfInstance c.prog A i hty).2
      | some l => exact ((infraFor .structural).frameOfInstance c.prog A i hty).1 l

end Lemma.Ir
