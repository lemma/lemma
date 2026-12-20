module
public import Proofs.QueryRankWorldPathInv

/-! The `given` and path group (prefix `RKP`): the rules `AInstanceAt` and `UnitReads` of the
world. The instance at a key that matches a site is good and of the definition of the site, and the
places read to find it are good leaves (`RKP.Inst`); what reading a unit at a site that has it reads
is good, a leaf or the size of the unit in an instance of the definition of the site (`RKP.Unit`).
Both are stated for keys that match a site: a key that matches none is read by no rule of a `given`
(`Shape.amount` names units at sites only). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations}

/-- An instance found at a key `p`: for every site that `p` matches, the instance is good and of the
definition of the site, and the places read to find it are good leaves. -/
def RKP.Inst (w : World) (A : Annotations) (p : Key) (i : Instance) (rs : List Place) : Prop :=
  ∀ q d, Key.Matches p q → w.ctx.evidence.site q = some d →
    GoodI w A i ∧ i.definition = d ∧ ∀ r ∈ rs, GoodP w A r ∧ LeafW w r

/-- What reading a unit at a site whose definition has it reads: good places, leaves or the size of
the unit in an instance of the definition of the site. -/
def RKP.Unit (w : World) (A : Annotations) (f : Key × Nat × Nat × Int) (rs : List Place) : Prop :=
  ∀ dd e, w.ctx.evidence.site f.1 = some dd →
    (w.ctx.prog.definitions[dd]?).bind (·.size f.2.1 f.2.2.1) = some e →
    ∀ r ∈ rs, GoodP w A r ∧
      (LeafW w r ∨ ∃ i : Instance, i.definition = dd ∧ r = ⟨i.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩)

/-- A member of a definition of the program that is a `given` is the `given` of its own label. -/
theorem RKP.member_given (H : TS.Hyp w A) {d l : Nat} {D : Definition} {m : MemberDecl}
    (hD : w.ctx.prog.definitions[d]? = some D) (hm : D.member l = some m) (hg : m.expr.IsGiven) :
    ∃ fb, m.expr = .given l fb := by
  obtain ⟨l', fb, hfb⟩ : ∃ l' fb, m.expr = .given l' fb := by
    cases hx : m.expr with
    | given l' fb => exact ⟨l', fb, rfl⟩
    | _ => rw [hx] at hg; exact hg.elim
  have hS' : Setup w.ctx w.ctx.ann := by rw [H.setup.ann]; exact H.setup
  have hl := gv_member_given_label hS' hD hm hfb
  subst hl
  exact ⟨fb, hfb⟩

theorem RKP.aInst_root : RKP.Inst w A [] (.mk w.ctx.prog.root [] []) [] := by
  intro q d hq hs
  cases hq
  refine ⟨GoodI.mk (by simp [Key.rows, Key.rowsRev]) (by simp) (Ren.ms_root w.ctx) (by simp), ?_, by simp⟩
  exact (FramesSitedProof.site_nil (Ctx.sitesRight w.ctx) hs).symm

theorem RKP.aInst_app (H : TS.Hyp w A) {p : Key} {i j : Instance} {n : Nat} {l : Option Nat}
    {e : Expr} {rs : List Place} (hi : AInstanceAt w p i rs) (hiR : RKP.Inst w A p i rs)
    (he : w.ctx.evidence.application i.definition n = some (l, e))
    (h : MayOut w ⟨i.frameOf l, e⟩ (.val (.inst j)))
    (hR : RKOut w A ⟨i.frameOf l, e⟩ (.val (.inst j))) :
    RKP.Inst w A (p ++ [.application n]) j (rs ++ [⟨i.frameOf l, e⟩]) := by
  intro q d' hq hs
  obtain ⟨q0, rfl, hq0⟩ := RKP.matches_app hq
  obtain ⟨d0, l', args, hs0, hap⟩ := FramesSitedProof.site_app_inv (Ctx.sitesRight w.ctx) hs
  obtain ⟨hgi, hdi, hrs⟩ := hiR q0 d0 hq0 hs0
  rw [← hdi, he] at hap
  simp only [Option.some.injEq, Prod.mk.injEq] at hap
  obtain ⟨rfl, rfl⟩ := hap
  have hiT := (TS.aInst_ok H hi).1
  obtain ⟨hgp, hleaf⟩ := RKP.app_good H hgi hiT he
  have hgj : GoodI w A j := by
    have hv := hR hgp (.inst j) rfl
    cases hv with
    | inst h0 => exact h0
  refine ⟨hgj, ?_, ?_⟩
  · rw [Lemma.Ir.QueryDepthW.QueryTwo.apply_invC h]
    rfl
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hrs r hr
    · simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨hgp, hleaf⟩

theorem RKP.aInst_row (H : TS.Hyp w A) {p : Key} {i r : Instance} {l k : Nat} {D : Definition}
    {m : MemberDecl} {t : Thunk} {rs : List Place} (hi : AInstanceAt w p i rs)
    (hiR : RKP.Inst w A p i rs) (hD : w.ctx.prog.definitions[i.definition]? = some D)
    (hmm : D.member l = some m) (hr : w.RowsRead i l m)
    (ht : ElemFrom w ⟨i.frame l, m.expr⟩ t) (htR : RKEl w A ⟨i.frame l, m.expr⟩ t)
    (h : ForceOut w t (.val (.inst r))) :
    RKP.Inst w A (p ++ [.label l, .position k]) r (rs ++ [⟨i.frame l, m.expr⟩] ++ t.reads) := by
  intro q d' hq hs
  obtain ⟨q0, j, rfl, hq0⟩ := RKP.matches_row hq
  obtain ⟨d0, D', m', hs0, hD', hm', hg, hty⟩ := Site.inv_row ((Ctx.sitesRight w.ctx _ _).mp hs)
  obtain ⟨hgi, hdi, hrs⟩ := hiR q0 d0 hq0 ((Ctx.sitesRight w.ctx _ _).mpr hs0)
  rw [← hdi, hD] at hD'
  cases hD'
  rw [hmm] at hm'
  cases hm'
  obtain ⟨fb, hfb⟩ := RKP.member_given H hD hmm hg
  have hiT := (TS.aInst_ok H hi).1
  have hgm := (member_good H hgi hiT hD hmm).1
  have hrq : (∃ n, w.ctx.req ((i.frame l).keyOf l) = some (.rows n)) ∨ fb = none := by
    rcases hr.2 with hn | hn
    · exact Or.inl hn
    · rw [hfb] at hn
      cases hn
      exact Or.inr rfl
  have hleaf : LeafW w ⟨i.frame l, m.expr⟩ := Or.inr ⟨l, fb, D, m, d', hfb, hr.1, hD, hmm, hty, hrq⟩
  rw [hfb] at ht htR
  obtain ⟨x, rfl, hx⟩ := RKP.given_elem (Φ := i.frame l) hD hmm hr.1 hrq hty ht
  cases h
  obtain ⟨-, hdr⟩ := hx r rfl
  have hgr : GoodI w A r := by
    have ht0 := htR (by rw [← hfb]; exact hgm)
    cases ht0 with
    | ready hv =>
      cases hv with
      | inst h0 => exact h0
  refine ⟨hgr, hdr, ?_⟩
  intro x hx'
  rcases List.mem_append.mp hx' with hx' | hx'
  · rcases List.mem_append.mp hx' with hx' | hx'
    · exact hrs x hx'
    · simp only [List.mem_singleton] at hx'
      subst hx'
      exact ⟨hgm, hleaf⟩
  · simp [Thunk.reads] at hx'

theorem RKP.unit_size (H : TS.Hyp w A) {f : Key × Nat × Nat × Int} {κ : Key} {i : Instance}
    {rs : List Place} (hκ : Key.Matches κ f.1) (hi : AInstanceAt w κ i rs)
    (hiR : RKP.Inst w A κ i rs) :
    RKP.Unit w A f (rs ++ [⟨i.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩]) := by
  intro dd e hs he r hr
  obtain ⟨hgi, hdi, hrs⟩ := hiR f.1 dd hκ hs
  rcases List.mem_append.mp hr with hr | hr
  · exact ⟨(hrs r hr).1, Or.inl (hrs r hr).2⟩
  · simp only [List.mem_singleton] at hr
    subst hr
    obtain ⟨D, hD, hsz⟩ := Option.bind_eq_some_iff.mp he
    rw [← hdi] at hD
    exact ⟨(RKP.size_good hgi (TS.aInst_ok H hi).1 hD hsz).1, Or.inr ⟨i, hdi, rfl⟩⟩

theorem RKP.unit_list (H : TS.Hyp w A) {f : Key × Nat × Nat × Int} {κ q rest : Key}
    {i : Instance} {rs : List Place} {l j : Nat} {D : Definition} {m : MemberDecl}
    (hq : f.1 = q ++ [.label l, .position j] ++ rest) (hκ : Key.Matches κ q)
    (hi : AInstanceAt w κ i rs) (hiR : RKP.Inst w A κ i rs)
    (hD : w.ctx.prog.definitions[i.definition]? = some D) (hm : D.member l = some m)
    (hr : w.RowsRead i l m) : RKP.Unit w A f (rs ++ [⟨i.frame l, m.expr⟩]) := by
  rintro dd - hs - r hr'
  obtain ⟨d0, d', D', m', hs0, hD', hm', hg, hty⟩ := RKP.site_row hq hs
  obtain ⟨hgi, hdi, hrs⟩ := hiR q d0 hκ hs0
  rw [← hdi, hD] at hD'
  cases hD'
  rw [hm] at hm'
  cases hm'
  rcases List.mem_append.mp hr' with hr' | hr'
  · exact ⟨(hrs r hr').1, Or.inl (hrs r hr').2⟩
  · simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨fb, hfb⟩ := RKP.member_given H hD hm hg
    refine ⟨(member_good H hgi (TS.aInst_ok H hi).1 hD hm).1,
      Or.inl (Or.inr ⟨l, fb, D, m, d', hfb, hr.1, hD, hm, hty, ?_⟩)⟩
    rcases hr.2 with hn | hn
    · exact Or.inl hn
    · rw [hfb] at hn
      cases hn
      exact Or.inr rfl

end Rank

end QueryDepthW

end Lemma.Ir
