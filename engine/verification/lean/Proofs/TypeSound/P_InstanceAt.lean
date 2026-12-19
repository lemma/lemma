module
public import Proofs.StructuralSetup
public import Proofs.TypeSound.P_OccB
public import Proofs.TypeSound.P_OccTyped

/-! An instance that the reads of earlier entries find is well typed. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- A value that is an instance, of any type, has a well-typed instance. -/
theorem ValTy.instTy {P : Program} {A : Annotations} {Φ : Frame} {j : Instance} {T : Ty}
    (h : ValTy P A Φ (.inst j) T) : InstTy P A j := by
  cases h with
  | scalar h => exact h.elim
  | inst hi _ => exact hi
  | row hi _ _ => exact hi

/-- A list value of a type has a list type with typed elements. -/
theorem ValTy.listTy {P : Program} {A : Annotations} {Φ : Frame} {ts : List Thunk} {T : Ty}
    (h : ValTy P A Φ (.list ts) T) :
    ∃ E, T = .list E ∧ ∀ t ∈ ts, ThunkTy P A Φ t (.elem E) := by
  cases h with
  | scalar h => exact h.elim
  | list h => exact ⟨_, rfl, h⟩

/-- The outcome of a member of an instance with a well-typed frame is typed by the member. -/
theorem memberOutcomeTy {c : Ctx} {A : Annotations} {Mi : Memo} {i : Instance}
    {D : Definition} {m : MemberDecl} {o : Outcome}
    (hS : WellTyped c.prog A) (hSo : SoundIn c A Mi) (hFo : FrameOfInstance) (hi : InstTy c.prog A i)
    (hD : c.prog.definitions[i.definition]? = some D) (hm : m ∈ D.members)
    (ho : Mi ⟨i.frame m.label, m.expr⟩ = some o) :
    OutcomeTy c.prog A (i.frame m.label) m.ty o := by
  have hty := (hS.2.2 _ D hD).2.1 m hm
  exact hSo _ o ho i.definition ⟨i.definition, []⟩ _ m.ty ((hFo c.prog A i hi).1 m.label)
    (Occ.member hD hm) hty.2.2.2.1

theorem StructuralSetup.instanceAt {c : Ctx} {A : Annotations} (hSu : StructuralSetup c A)
    (hFo : FrameOfInstance) (hFc : ForcesTyped) {Mi : Memo} {p : Key} {i : Instance}
    {rs : List Place} (hSo : SoundIn c A Mi) (hI : InstanceAt c Mi p i rs) :
    InstTy c.prog A i := by
  induction hI with
  | root hq => exact InstTy.mk (by simp) (by simp)
  | @app q p' i j n l e rs hi he h hp hq ih =>
    obtain ⟨D, hD', r, hr, rfl, o, ho, hflag, rfl, f', args', hfa⟩ := (hSu.agrees.2.2 _ _ _ _).1 he
    have hoccs : o ∈ D.occs A i.definition := by
      unfold Definition.occs Definition.roots
      exact List.mem_flatMap.mpr ⟨r.2, List.mem_map.mpr ⟨r, hr, rfl⟩, ho⟩
    have hocc := hSu.shaped.occOfOccs hD' hoccs hflag
    obtain ⟨T, hTy⟩ := hSu.typed.occ hocc (by rw [hfa]; simp [Expr.IsSizeOf])
    have hfr : FrameTy c.prog A (i.frameOf r.1) ⟨i.definition, []⟩ := by
      cases r.1 with
      | none => exact (hFo c.prog A i ih).2
      | some l => exact (hFo c.prog A i ih).1 l
    exact (hSo _ _ h i.definition ⟨i.definition, []⟩ _ T hfr hocc hTy).instTy
  | @row q p' i r l k D m ts t rs rt hi hD' hmm hm ht h hp hq ih =>
    have hmem : m ∈ D.members := List.mem_of_find?_eq_some hmm
    have hl : m.label = l := by simpa using List.find?_some hmm
    subst hl
    have hout := memberOutcomeTy hSu.typed hSo hFo ih hD' hmem hm
    simp only [OutcomeTy] at hout
    obtain ⟨E, -, hth⟩ := hout.listTy
    have htm : t ∈ ts := List.mem_of_getElem? ht
    exact (hFc c A Mi (i.frame m.label) t _ rt _ hSo h (hth t htm) : ValTy _ _ _ _ _).instTy

theorem instanceAtTyped (hFo : FrameOfInstance) (hFc : ForcesTyped) : InstanceAtTyped :=
  fun _ _ _ _ _ _ hS hs hi => hS.instanceAt hFo hFc hs hi

end Lemma.Ir
