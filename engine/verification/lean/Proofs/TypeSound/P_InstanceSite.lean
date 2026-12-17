module
public import Proofs.TypeSound.Infra
public import Proofs.TypeSound.P_InstanceAt
public import Proofs.TypeSound.F_Read
public import Proofs.SiteInv

/-! The instance that the walk to a path finds is of the definition of the site of the path. -/

@[expose] public section

namespace Lemma.Ir

variable {mode : LengthMode}

open Classical

theorem instanceAt_definition (I : InfraFor mode) {c : Ctx} {A : Annotations} {Mi : Memo}
    (hS : StructuralSetup c A) (hSnd : SoundInFor mode c A Mi) {q : Key} {j : Instance} {rs : List Place}
    (h : InstanceAt c Mi q j rs) : ∀ dd, c.evidence.site q = some dd → j.definition = dd := by
  induction h with
  | root hq =>
    intro dd hd
    subst hq
    exact (FramesSitedProof.site_nil (Ctx.sitesRight c) hd).symm
  | @app q p i j n l e rs hi he h hp hq ih =>
    intro dd hd
    have hiT := hS.instanceAt I.frameOfInstance I.forcesTyped hSnd hi
    subst hq
    obtain ⟨d0, l', args, hs0, ha⟩ := FramesSitedProof.site_app_inv (Ctx.sitesRight c) hd
    have hid := ih d0 hs0
    have he' := he
    rw [hid, ha] at he'
    simp only [Option.some.injEq, Prod.mk.injEq] at he'
    obtain ⟨-, heq⟩ := he'
    obtain ⟨D, hD', rr, hrr, rfl, o, ho, hflag, rfl, f', args', hfa⟩ := (hS.agrees.2.2 _ _ _ _).1 he
    have hfd : f' = dd := by
      have := heq.trans hfa
      exact (Expr.apply.inj this).1.symm
    have hoccs : o ∈ D.occs A i.definition 0 := by
      unfold Definition.occs Definition.roots
      exact List.mem_flatMap.mpr ⟨rr.2, List.mem_map.mpr ⟨rr, hrr, rfl⟩, ho⟩
    have hocc := hS.shaped.occOfOccs hD' hoccs hflag
    obtain ⟨T, hTy⟩ := hS.typed.occ hocc
      (by rw [hfa]; simp [Expr.IsSizeOf])
    have hfr : FrameTyFor mode c.prog A (i.frameOf rr.1) ⟨i.definition, []⟩ [] := by
      cases rr.1 with
      | none => exact (I.frameOfInstance c.prog A i hiT).2
      | some l => exact (I.frameOfInstance c.prog A i hiT).1 l
    obtain ⟨T', -, hP⟩ := Typed.principal hTy
    rw [hfa] at hP
    cases hP with
    | apply ha' hb hw =>
      have hty : Typed c.prog ⟨i.definition, []⟩ (.apply f' n args') (.elem (.inst {f'})) :=
        Typed.apply ha' hb hw
      have hv := hSnd _ _ h i.definition ⟨i.definition, []⟩ _ [] _ hfr hocc (hfa ▸ hty)
      have hv' : ValTyFor mode c.prog A (i.frameOf rr.1) (.inst j) (.elem (.inst {f'})) _ := hv
      cases hv' with
      | scalar h => exact h.elim
      | inst hij hs => simpa [hfd] using hs
  | @row q p i r l k D m ts t rs rt hi hD' hmm hm ht h hp hq ih =>
    intro dd hd
    have hiT := hS.instanceAt I.frameOfInstance I.forcesTyped hSnd hi
    subst hq
    obtain ⟨d0, D', m', hs0, hD0, hm0, hty⟩ := FramesSitedProof.site_row_inv (Ctx.sitesRight c) hd
    have hid := ih d0 hs0
    have hDi : c.prog.definitions[i.definition]? = some D' := by rw [hid]; exact hD0
    rw [hD'] at hDi
    cases hDi
    rw [hmm] at hm0
    cases hm0
    obtain ⟨hmem, hlab⟩ := member_mem_label hmm
    subst hlab
    have hout := memberOutcomeTy hS.typed hSnd I.frameOfInstance hiT hD' hmem hm
    simp only [OutcomeTyFor] at hout
    obtain ⟨E, hEE, hth⟩ := hout.listTy
    have htm : t ∈ ts := List.mem_of_getElem? ht
    have hv := (I.forcesTyped c A Mi (i.frame m.label) t _ 0 rt _ hSnd h (hth t htm) :
      ValTyFor mode _ _ _ _ _ _)
    rcases hty with hty | hty
    · have hE : E = .inst {dd} := by
        have := hEE.symm.trans hty
        exact Ty.list.inj this
      subst hE
      cases hv with
      | scalar h => exact h.elim
      | inst hij hs => simpa using hs
    · have hE : E = .row dd := by
        have := hEE.symm.trans hty
        exact Ty.list.inj this
      subst hE
      cases hv with
      | scalar h => exact h.elim
      | row hij hdef hr => exact hdef

section
variable {c : Ctx} {M : Memo}

theorem pathsReadW_inst {α : Type} {g : α → Key} {w : Outcome} (hw : ∃ S h', w = .violation S h')
    {ks : List α} {os : List Outcome} {rr : List Place}
    (h : PathsReadW c M w (ks.map g) os rr) :
    ∀ x j, (x, Outcome.val (.inst j)) ∈ ks.zip os → ∃ rs, InstanceAt c M (g x) j rs := by
  induction ks generalizing os rr with
  | nil => intro x j hx; simp at hx
  | cons k ks ih =>
    intro x j hx
    simp only [List.map_cons] at h
    cases h with
    | read hok hp hr =>
      rcases List.mem_cons.mp hx with hx | hx
      · simp only [Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        cases hp with
        | inst hi hm => exact ⟨_, hi⟩
      · exact ih hr x j hx
    | wrong hw' hr =>
      rcases List.mem_cons.mp hx with hx | hx
      · simp only [Prod.mk.injEq] at hx
        obtain ⟨-, hx⟩ := hx
        obtain ⟨S, h', rfl⟩ := hw
        simp at hx
      · exact ih hr x j hx

end

end Lemma.Ir
