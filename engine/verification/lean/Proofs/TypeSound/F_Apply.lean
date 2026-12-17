module
public import Proofs.TypeSound.P_TypedWF
public import Proofs.OccurrenceShape
public import Proofs.TypeSound.Infra
public import Proofs.TypeSound.P_OccB
public import Proofs.Order

/-! The local soundness of an application: the instance it makes is well typed. -/

@[expose] public section

namespace Lemma.Ir

variable {mode : LengthMode}

open Classical

/-- The definition applied has a smaller number (`Program.dnum`) than the one the application occurs
in (Scoped): no definition applies itself. -/
theorem apply_lt {c : Ctx} {A : Annotations} (hS : StructuralSetup c A) {d : Nat}
    {Γ : Scope} {ns : List Nat} {f n : Nat} {args : List (Nat × Expr)} {a : Ann}
    (ho : Occ c.prog A d Γ ns (.apply f n args) a) : c.prog.dnum A f < c.prog.dnum A d := by
  obtain ⟨D, hD, r, hr, ⟨F, b, hm⟩, -⟩ := occ_reach ho (by simp [Expr.IsSizeOf])
  have hmem : (D, d) ∈ c.prog.definitions.zipIdx := by
    have hd : d < c.prog.definitions.length := (List.getElem?_eq_some_iff.mp hD).1
    have : (c.prog.definitions.zipIdx)[d]? = some (D, d) := by
      simp [List.getElem?_zipIdx, hD]
    exact List.mem_of_getElem? this
  have happ : (d, f, args, b, a) ∈ c.prog.applications A := by
    unfold Program.applications
    refine List.mem_flatMap.mpr ⟨(D, d), hmem, ?_⟩
    refine List.mem_filterMap.mpr ⟨(Expr.apply f n args, F, b, a), ?_, rfl⟩
    unfold Definition.occs
    exact List.mem_flatMap.mpr ⟨r, hr, hm⟩
  exact c.prog.dnum_lt_of_mem hS.scope happ

theorem exists_mem_zip {α β : Type} {xs : List α} {ys : List β} (h : ys.length = xs.length)
    {x : α} (hx : x ∈ xs) : ∃ y, (x, y) ∈ xs.zip ys := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact ⟨ys[i], List.mem_iff_getElem.mpr ⟨i, by simp [List.length_zip]; omega, by simp⟩⟩

theorem mem_zip_map {α β γ : Type} {xs : List α} {ys : List β} (g : α → γ) {x : α} {y : β}
    (h : (x, y) ∈ xs.zip ys) : (g x, y) ∈ (xs.map g).zip ys := by
  rw [List.zip_map_left]
  exact List.mem_map.mpr ⟨(x, y), h, rfl⟩

/-- The member of a definition that an argument binds, from the typing of the application. -/
theorem memberTy_decomp {P : Program} {f l : Nat} {T : Ty} (h : P.memberTy f l = some T) :
    ∃ (D : Definition) (m : MemberDecl), P.definitions[f]? = some D ∧ D.member l = some m ∧
      m.ty = T := by
  unfold Program.memberTy at h
  cases hD : P.definitions[f]? with
  | none => simp [hD] at h
  | some D =>
    cases hm : D.member l with
    | none => simp [hD, hm] at h
    | some m =>
      simp [hD, hm] at h
      exact ⟨D, m, rfl, hm, h⟩

/-- An application is applied to a member that is not an `elem` row. -/
theorem member_not_row {c : Ctx} {A : Annotations} (hS : StructuralSetup c A) {f : Nat}
    {D : Definition} {m : MemberDecl} (hD : c.prog.definitions[f]? = some D)
    (hmem : m ∈ D.members) :
    (∀ r, m.ty ≠ .elem (.row r)) ∧ (∀ r, m.ty = .list (.row r) → r = f) := by
  have hok := (hS.typed.2.2 _ D hD).2.1 m hmem
  exact ⟨hok.2.1, fun r hr => (hok.2.2.1.1 r hr).1⟩

/-- The local soundness of an application: the instance it makes is well typed. -/
theorem soundFam_apply (I : InfraFor mode) : SoundFamFor mode Fam.apply := by
  intro c A L Mi Φ Γ ns d e a T rs o hFam hL hOcc hTP hStep
  obtain ⟨f, n, args, rfl⟩ : ∃ f n args, e = .apply f n args := by
    cases e <;> first | exact ⟨_, _, _, rfl⟩ | exact absurd hFam (by simp [Fam.apply])
  have hS := LengthMode.structure_of_check hL.setup
  cases hTP with
  | apply ha hb hw =>
  cases hStep
  have hlen : a.parts.length = args.length := by simpa [Expr.parts] using hOcc.arity hS.shaped
  have hbw : ∀ T' ∈ Γ.binders, T'.WF c.prog Γ.definition := by
    cases hL.frame with
    | mk hw' _ _ _ _ _ => exact hw'
  refine ValTy.inst (InstTy.mk ?_ ?_) (Finset.mem_singleton.mpr rfl)
  · intro p hp
    obtain ⟨⟨l, e⟩, hmem, rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨T0, hT0⟩, hg⟩ := ha _ hmem
    obtain ⟨D, m, hD, hm, -⟩ := memberTy_decomp hT0
    refine ⟨D, m, hD, hm, ?_⟩
    simpa [hD, hm] using hg
  · intro p hp D m hD hm
    obtain ⟨⟨l, e⟩, hmem, rfl⟩ := List.mem_map.mp hp
    have hT : c.prog.memberTy f l = some m.ty := by simp [Program.memberTy, hD, hm]
    have hnr := member_not_row hS hD (List.mem_of_find?_eq_some hm)
    obtain ⟨pa, hpa⟩ := exists_mem_zip hlen hmem
    have hpart : (e, pa) ∈ (Expr.apply f n args).parts.zip a.parts :=
      mem_zip_map (fun x : Nat × Expr => x.2) hpa
    have hocc : Occ c.prog A d Γ ns e pa :=
      Occ.part hOcc hpart rfl (by simp [Expr.IsGiven])
    have hlist : ∀ D', m.ty = .list (.row D') → Ty.WF c.prog Γ.definition m.ty → False := by
      intro D' h hwf
      have h1 := hnr.2 D' h
      rw [h] at hwf
      have h2 : D' = Γ.definition := hwf.1
      have h3 := I.occDefinition c.prog A d Γ ns _ a hOcc
      have h4 := apply_lt hS hOcc
      have h5 : f = d := by omega
      subst h5
      exact Nat.lt_irrefl _ h4
    have hrow : (∃ D', m.ty = .elem (.row D') ∨ m.ty = .list (.row D')) →
        Ty.WF c.prog Γ.definition m.ty → False := by
      rintro ⟨D', h | h⟩ hwf
      · exact hnr.1 D' h
      · exact hlist D' h hwf
    have hty := hb _ hmem m.ty hT
    refine ThunkTy.pending hL.frame hocc hty (fun _ =>
      LengthMode.of_bound hL.setup fun bounded => I.self_bound bounded hOcc _ hpa) ⟨Ty.Sub.refl _, ?_⟩
    intro hr
    exact (hrow hr (hS.typed.expression_wf hbw hty)).elim

end Lemma.Ir
