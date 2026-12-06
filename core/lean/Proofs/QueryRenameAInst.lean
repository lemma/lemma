module
public import Proofs.QueryRenameInv

/-! `AInstanceAt` below a root (design A.7, revision 3): the way to a key below a root passes
through the root (`aInst_split`), and from there it is a way that starts at the instance of the
root (`ARel`), which the swap of two roots of one class renames (`aRel_ren`). The instance at a
root is the row with no arguments of the definition of the root (`root_inst`), so a way from one
root is a way from the other when the other is reached (`aInst_swap`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Ren

/-- The way from the instance `i0` at `p0` to an instance at a key below, as `AInstanceAt`. -/
inductive ARel (w : World) (p0 : Key) (i0 : Instance) : Key → Instance → List Place → Prop where
  | base : ARel w p0 i0 p0 i0 []
  | app {p : Key} {i j : Instance} {n : Nat} {l : Option Nat} {e : Expr} {rs : List Place}
      (hi : ARel w p0 i0 p i rs) (he : w.ctx.evidence.application i.definition n = some (l, e))
      (h : MayOut w ⟨i.frameOf l, e⟩ (.val (.inst j))) (hp : j.path = p ++ [.application n]) :
      ARel w p0 i0 (p ++ [.application n]) j (rs ++ [⟨i.frameOf l, e⟩])
  | row {p : Key} {i r : Instance} {l k : Nat} {D : Definition} {m : MemberDecl} {t : Thunk}
      {rs : List Place} (hi : ARel w p0 i0 p i rs)
      (hD : w.ctx.prog.definitions[i.definition]? = some D) (hmm : D.member l = some m)
      (hr : w.RowsRead i l m)
      (ht : ElemFrom w ⟨i.frame l, m.expr⟩ t) (h : ForceOut w t (.val (.inst r)))
      (hp : r.path = p ++ [.label l, .position k]) :
      ARel w p0 i0 (p ++ [.label l, .position k]) r (rs ++ [⟨i.frame l, m.expr⟩] ++ t.reads)

section Way

variable {w : World}

theorem ARel.path_eq {p0 : Key} {i0 : Instance} (h0 : i0.path = p0) {p : Key} {i : Instance}
    {rs : List Place} (h : ARel w p0 i0 p i rs) : i.path = p := by
  cases h with
  | base => exact h0
  | app _ _ _ hp => exact hp
  | row _ _ _ _ _ _ hp => exact hp

/-- A way to `p0` and a way from there. -/
theorem aInst_compose {p0 : Key} {i0 : Instance} {rs0 : List Place} (h0 : AInstanceAt w p0 i0 rs0) :
    ∀ {p : Key} {i : Instance} {rs : List Place}, ARel w p0 i0 p i rs →
      AInstanceAt w p i (rs0 ++ rs)
  | _, _, _, .base => by simpa using h0
  | _, _, _, .app hi he h hp => by
    rw [← List.append_assoc]
    exact .app (aInst_compose h0 hi) he h hp
  | _, _, _, .row hi hD hmm hr ht h hp => by
    rw [← List.append_assoc, ← List.append_assoc]
    exact .row (aInst_compose h0 hi) hD hmm hr ht h hp

/-- **The way to a key below a row passes through the row.** -/
theorem aInst_split {q : Key} {l0 k0 : Nat} :
    ∀ {p : Key} {i : Instance} {rs : List Place}, AInstanceAt w p i rs →
      q ++ [.label l0, .position k0] <+: p →
      ∃ i0 rs0 rs1, AInstanceAt w (q ++ [.label l0, .position k0]) i0 rs0 ∧
        ARel w (q ++ [.label l0, .position k0]) i0 p i rs1 ∧ rs = rs0 ++ rs1
  | _, _, _, .root, hR => by
    have := hR.length_le
    simp at this
  | _, _, _, @AInstanceAt.app _ p i j n l e rs hi he h hp, hR => by
    rcases List.prefix_concat_iff.mp hR with hR | hR
    · have := congrArg List.getLast? hR
      simp at this
    · obtain ⟨i0, rs0, rs1, h0, h1, rfl⟩ := aInst_split hi hR
      exact ⟨i0, rs0, rs1 ++ [⟨i.frameOf l, e⟩], h0, .app h1 he h hp, by simp⟩
  | _, _, _, @AInstanceAt.row _ p i r l k D m t rs hi hD hmm hr ht h hp, hR => by
    have hR' : q ++ [.label l0, .position k0] <+: (p ++ [.label l]) ++ [.position k] := by
      simpa using hR
    rcases List.prefix_concat_iff.mp hR' with hR | hR
    · refine ⟨r, rs ++ [⟨i.frame l, m.expr⟩] ++ t.reads, [], ?_, ?_, by simp⟩
      · rw [hR, List.append_assoc]
        exact .row hi hD hmm hr ht h hp
      · rw [hR, List.append_assoc]
        exact .base
    · rcases List.prefix_concat_iff.mp hR with hR | hR
      · have := congrArg List.getLast? hR
        simp at this
      · obtain ⟨i0, rs0, rs1, h0, h1, rfl⟩ := aInst_split hi hR
        exact ⟨i0, rs0, rs1 ++ [⟨i.frame l, m.expr⟩] ++ t.reads, h0, .row h1 hD hmm hr ht h hp,
          by simp⟩

end Way

/-! ## The way below a root, renamed -/

section Ren

variable {fk : Key → Key} {K : Key → Prop} {w : World}

/-- **A way from an instance of the regions is a way from the renamed instance.** -/
theorem aRel_ren (hW : WLaws w fk K) {p0 : Key} {i0 : Instance} (h0 : oI K i0)
    (hp0 : i0.path = p0) :
    ∀ {p : Key} {i : Instance} {rs : List Place}, ARel w p0 i0 p i rs →
      oI K i ∧ (∀ ρ ∈ rs, oP K ρ) ∧
        ARel w (fk p0) (rI fk i0) (fk p) (rI fk i) (rs.map (rP fk))
  | _, _, _, .base => ⟨h0, by simp, .base⟩
  | _, _, _, @ARel.app _ _ _ p i j n l e rs hi he h hp => by
    obtain ⟨hiK, hrs, hi'⟩ := aRel_ren hW h0 hp0 hi
    have hpK : K p := (ARel.path_eq hp0 hi) ▸ oI_path K hiK
    obtain ⟨ho, h'⟩ := mayOut_ren hW h (oI_frameOf K hiK l)
    have hj : oI K j := (oV_inst K j).1 ((oO_val K).1 ho)
    refine ⟨hj, ?_, ?_⟩
    · intro ρ hρ
      rcases List.mem_append.mp hρ with hρ | hρ
      · exact hrs ρ hρ
      · simp only [List.mem_singleton] at hρ
        subst hρ
        exact oI_frameOf K hiK l
    · rw [hW.laws.app p _ hpK, List.map_append]
      have h'' : MayOut w ⟨(rI fk i).frameOf l, e⟩ (.val (.inst (rI fk j))) := by
        simpa [rP, rO, rV] using h'
      have hp' : (rI fk j).path = fk p ++ [.application n] := by
        rw [rI_path, hp, hW.laws.app p _ hpK]
      have := ARel.app hi' (by rw [rI_definition]; exact he) h'' hp'
      simpa [rP] using this
  | _, _, _, @ARel.row _ _ _ p i r l k D m t rs hi hD hmm hr ht h hp => by
    obtain ⟨hiK, hrs, hi'⟩ := aRel_ren hW h0 hp0 hi
    have hpi := ARel.path_eq hp0 hi
    have hpK : K p := hpi ▸ oI_path K hiK
    obtain ⟨htK, ht'⟩ := elemFrom_ren hW ht (oI_frame K hiK l)
    obtain ⟨ho, h'⟩ := forceOut_ren hW h htK
    have hrK : oI K r := (oV_inst K r).1 ((oO_val K).1 ho)
    refine ⟨hrK, ?_, ?_⟩
    · intro ρ hρ
      rcases List.mem_append.mp hρ with hρ | hρ
      · rcases List.mem_append.mp hρ with hρ | hρ
        · exact hrs ρ hρ
        · simp only [List.mem_singleton] at hρ
          subst hρ
          exact oI_frame K hiK l
      · exact reads_own htK ρ hρ
    · rw [hW.laws.app p _ hpK, List.map_append, List.map_append, ← reads_rT]
      have hreq : w.ctx.req (i.path ++ [.label l]) = none := by
        rw [hpi]; exact hW.laws.req p _ hpK
      have hreq' : w.ctx.req ((rI fk i).path ++ [.label l]) = none := by
        rw [rI_path, hpi]; exact hW.laws.req _ _ (hW.laws.keep p hpK)
      have hr' : w.RowsRead (rI fk i) l m := by
        refine ⟨by rw [rI_argument, hr.1]; rfl, ?_⟩
        rcases hr.2 with ⟨n, hn⟩ | hg
        · rw [hreq] at hn; cases hn
        · exact Or.inr hg
      have ht'' : ElemFrom w ⟨(rI fk i).frame l, m.expr⟩ (rT fk t) := by simpa [rP] using ht'
      have h'' : ForceOut w (rT fk t) (.val (.inst (rI fk r))) := by simpa [rO, rV] using h'
      have hp' : (rI fk r).path = fk p ++ [.label l, .position k] := by
        rw [rI_path, hp, hW.laws.app p _ hpK]
      have := ARel.row hi' (by rw [rI_definition]; exact hD) hmm hr' ht'' h'' hp'
      simpa [rP] using this

end Ren

end Ren

end Lemma.Ir
