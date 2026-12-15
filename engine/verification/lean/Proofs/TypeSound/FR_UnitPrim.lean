module
public import Proofs.TypeSound.Spec2
public import Proofs.TypeSound.Infra
public import Proofs.TypeSound.F_Unit
public import Proofs.TypeSound.F_Prim

/-! The framing lemma of the units and of the primitives, ranges, their ends and `member`: the places
that these forms read are the places of their parts in the frame of the place, and the places of
the sizes of the units in the instances that the factors name. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace FRUnitPrim

theorem gets_zip {M : Memo} {Φ : Frame} {fs : List (Expr × Nat × Nat × Int)} {os : List Outcome}
    (h : Gets M (fs.map fun f => (⟨Φ, f.1⟩ : Place)) os) :
    ∀ f o, (f, o) ∈ fs.zip os → f ∈ fs ∧ M ⟨Φ, f.1⟩ = some o := by
  induction fs generalizing os with
  | nil => intro f o h'; simp at h'
  | cons g fs ih =>
    cases h with
    | cons hm hr =>
      intro f o h'
      rcases List.mem_cons.mp h' with h' | h'
      · simp only [Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact ⟨by simp, hm⟩
      · obtain ⟨h1, h2⟩ := ih hr f o h'
        exact ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem zip_mem {α β : Type} {x : α} {l : List α} {l' : List β} (hx : x ∈ l)
    (hl : l.length = l'.length) : ∃ y, (x, y) ∈ l.zip l' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  refine ⟨l'[i]'(by omega), List.mem_iff_getElem.2 ⟨i, ?_, ?_⟩⟩
  · simp [List.length_zip]; omega
  · simp

theorem inst_mem : ∀ {os : List Outcome} {js : List Instance}, os.mapM Outcome.inst? = some js →
    ∀ j ∈ js, Outcome.val (.inst j) ∈ os := by
  intro os
  induction os with
  | nil =>
    intro js h j hj
    simp at h
    subst h
    simp at hj
  | cons o os ih =>
    intro js h j hj
    simp only [List.mapM_cons] at h
    cases ho : Outcome.inst? o with
    | none => simp [ho] at h
    | some j0 =>
      cases hm : os.mapM Outcome.inst? with
      | none => simp [ho, hm] at h
      | some js' =>
        simp [ho, hm] at h
        subst h
        rcases List.mem_cons.mp hj with rfl | hj
        · cases o with
          | val v =>
            cases v <;> simp [Outcome.inst?] at ho
            subst ho
            exact List.mem_cons_self
          | violation _ _ => simp [Outcome.inst?] at ho
        · exact List.mem_cons_of_mem _ (ih hm j hj)

theorem size_mem {D : Definition} {m u : Nat} {e : Expr} (h : D.size m u = some e) :
    ∃ t ∈ D.tables, ∃ rw ∈ t.rows, rw.size = e := by
  obtain ⟨t, ht, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rw, hrw, rfl⟩ := Option.map_eq_some_iff.mp h2
  exact ⟨t, List.mem_of_find?_eq_some ht, rw, List.mem_of_find?_eq_some hrw, rfl⟩

/-- A place of a part of a typed expression without a body is framed. -/
theorem part_framed {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo} {Φ : Frame} {Γ : Scope}
    {ns : List Nat} {d : Nat} {e : Expr} {a : Ann} (I : Infra)
    (hyp : LocalHyp c A L Mi Φ Γ ns) (hocc : Occ c.prog A d Γ ns e a)
    (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven)
    (hty : ∀ x ∈ e.parts, ∃ T', Typed c.prog Γ x T') :
    ∀ x ∈ e.parts, ∃ (d' : Nat) (Γ' : Scope) (a' : Ann) (ns' : List Nat),
      FrameTy c.prog A (⟨Φ, x⟩ : Place).frame Γ' ns' ∧ Occ c.prog A d' Γ' ns' (⟨Φ, x⟩ : Place).expr a' ∧
      ∃ T', Typed c.prog Γ' (⟨Φ, x⟩ : Place).expr T' := by
  intro x hx
  obtain ⟨F, b, hLg⟩ := I.occLong c A L d Γ ns e a hyp.setup hocc
  cases hLg with
  | node hlen _ _ =>
    obtain ⟨pa, hpa⟩ := zip_mem hx hlen.symm
    exact ⟨d, Γ, pa, ns, hyp.frame, Occ.part hocc hpa hn hg, hty x hx⟩

end FRUnitPrim

open FRUnitPrim in
theorem framedFam_prim (I : Infra) : FramedFam Fam.prim := by
  intro c A L Mi Φ Γ ns d e a T rs o hF hyp hocc hP hstep r hr
  cases e with
  | prim op es =>
    cases hP with
    | @prim _ _ ts E hlen hts hop hw =>
      cases hstep with
      | prim hG hstr =>
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
        refine part_framed I hyp hocc (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven]) ?_ x hx
        intro y hy
        obtain ⟨t, ht⟩ := zip_mem hy hlen
        exact ⟨_, hts _ ht⟩
  | range lo hi =>
    cases hP with
    | range hlo hhi =>
      cases hstep with
      | range hG hstr =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        have hpt : ∀ x ∈ (Expr.range lo hi).parts, ∃ T', Typed c.prog Γ x T' := by
          intro x hx
          simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨_, hlo⟩
          · exact ⟨_, hhi⟩
        rcases hr with rfl | rfl
        · exact part_framed I hyp hocc (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven]) hpt lo
            (by simp [Expr.parts])
        · exact part_framed I hyp hocc (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven]) hpt hi
            (by simp [Expr.parts])
  | lower e1 =>
    cases hP with
    | lower h1 =>
      cases hstep with
      | lower hG hstr =>
        simp only [List.mem_singleton] at hr
        subst hr
        refine part_framed I hyp hocc (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven]) ?_ e1
          (by simp [Expr.parts])
        intro x hx
        simp only [Expr.parts, List.mem_singleton] at hx
        subst hx
        exact ⟨_, h1⟩
  | upper e1 =>
    cases hP with
    | upper h1 =>
      cases hstep with
      | upper hG hstr =>
        simp only [List.mem_singleton] at hr
        subst hr
        refine part_framed I hyp hocc (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven]) ?_ e1
          (by simp [Expr.parts])
        intro x hx
        simp only [Expr.parts, List.mem_singleton] at hx
        subst hx
        exact ⟨_, h1⟩
  | member x1 r1 =>
    cases hP with
    | member hx he =>
      cases hstep with
      | member hG hstr =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        have hpt : ∀ x ∈ (Expr.member x1 r1).parts, ∃ T', Typed c.prog Γ x T' := by
          intro y hy
          simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact ⟨_, hx⟩
          · exact ⟨_, he⟩
        rcases hr with rfl | rfl
        · exact part_framed I hyp hocc (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven]) hpt x1
            (by simp [Expr.parts])
        · exact part_framed I hyp hocc (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven]) hpt r1
            (by simp [Expr.parts])
  | _ => exact hF.elim

open FRUnitPrim in
theorem framedFam_unit (I : Infra) : FramedFamG Fam.unit := by
  intro c A L Mi Φ Γ ns d e a T rs o hF hyp hocc hP hstep r hr
  cases e with
  | unit fs =>
    cases hP with
    | @unit fs ss hne hf hss hi ht hone hd hw =>
      have hfpl : ∀ x ∈ (Expr.unit fs).parts, ∃ T', Typed c.prog Γ x T' := by
        intro x hx
        obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hx
        obtain ⟨s, hs⟩ := zip_mem hf' hss.symm
        exact ⟨_, hi _ hs⟩
      have hfr : ∀ f ∈ fs, ∃ (d' : Nat) (Γ' : Scope) (a' : Ann) (ns' : List Nat),
          FrameTy c.prog A (⟨Φ, f.1⟩ : Place).frame Γ' ns' ∧
          Occ c.prog A d' Γ' ns' (⟨Φ, f.1⟩ : Place).expr a' ∧
          ∃ T', Typed c.prog Γ' (⟨Φ, f.1⟩ : Place).expr T' := by
        intro f hf'
        exact part_framed I hyp hocc (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven]) hfpl f.1
          (by simp only [Expr.parts, List.mem_map]; exact ⟨f, hf', rfl⟩)
      obtain ⟨F, b, hLg⟩ := I.occLong c A L d Γ ns _ a hyp.setup hocc
      cases hLg with
      | node hlen _ _ =>
        have hri : ∀ r ∈ fs.map (fun f => (⟨Φ, f.1⟩ : Place)),
            ∃ (d' : Nat) (Γ' : Scope) (a' : Ann) (ns' : List Nat),
              FrameTy c.prog A r.frame Γ' ns' ∧ Occ c.prog A d' Γ' ns' r.expr a' ∧
              ∃ T', Typed c.prog Γ' r.expr T' := by
          intro r hmem
          obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hmem
          exact hfr f hf'
        cases hstep with
        | @unit _ _ os osS _ hg hs ho =>
          rcases List.mem_append.mp hr with hr | hr
          · exact FramedG.of_typed (hri r hr)
          · obtain ⟨f, j, hzip, rfl⟩ := mem_sizePlaces_fs
              (g := fun f : Expr × Nat × Nat × Int => (f.2.1, f.2.2.1)) hr
            obtain ⟨hf', hjm⟩ := gets_zip hg f (.val (.inst j)) hzip
            obtain ⟨s, hs⟩ := zip_mem hf' hss.symm
            have hfp : f.1 ∈ (Expr.unit fs).parts := by
              simp only [Expr.parts, List.mem_map]
              exact ⟨f, hf', rfl⟩
            obtain ⟨pa, hpa⟩ := zip_mem hfp hlen.symm
            have hocc' := Occ.part hocc hpa (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
            have hv := hyp.sound _ _ hjm d Γ pa ns _ hyp.frame hocc' (hi _ hs)
            have hv' : ValTy c.prog A Φ (.inst j) (.elem (.inst s)) pa.length := hv
            cases hv' with
            | scalar h => exact h.elim
            | inst hit hjs =>
              obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (ht _ hs _ hjs)
              obtain ⟨D, hD, hsz⟩ := Option.bind_eq_some_iff.mp he
              exact Or.inr ⟨f.2.1, f.2.2.1, j, rfl, hit, D, e, hD, hsz⟩
  | _ => exact hF.elim

end Lemma.Ir
