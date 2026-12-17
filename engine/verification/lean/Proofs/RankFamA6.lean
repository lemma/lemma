module
public import Proofs.RankFamA3

/-! `RankFam Fam.unit`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

open RankA

namespace RankA

theorem gets_zip {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    ∀ p o, (p, o) ∈ ps.zip os → M p = some o := by
  induction h with
  | nil => intro p o h; simp at h
  | cons hm hr ih =>
    intro p o hp
    rcases List.mem_cons.mp hp with hp | hp
    · simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact hm
    · exact ih p o hp

/-- A place that holds an instance as an outcome has a good frame of no binders for the size. -/
theorem frameRk_of_inst {c : Ctx} {A : Annotations} {M : Memo} (hM : MemoR c A M) {π : Place}
    {j : Instance} (h : M π = some (.val (.inst j))) :
    FrameRk c A j.sizeFrame ∧ InstReq c j := by
  obtain ⟨-, -, hV⟩ := hM π _ h
  obtain ⟨S, hcl, hv⟩ := hV _ rfl
  cases hv with
  | inst hs hr => exact ⟨⟨S, hs, hcl⟩, hr⟩

/-- The place of the size of a unit in the size frame of an instance, of which a row is in a table
of its definition, has a tied occurrence. -/
theorem tied_sizeOf {c : Ctx} {A : Annotations} {j : Instance} {D : Definition} {m u : Nat}
    {e : Expr} (hD : c.prog.definitions[j.definition]? = some D) (he : D.size m u = some e) :
    TiedP c A ⟨j.sizeFrame, .sizeOf m u⟩ := by
  obtain ⟨t, ht, row, hr, rfl, rfl, rfl⟩ := Definition.size_mem he
  have hocc : OccR c.prog A j.definition ⟨j.definition, []⟩ [] []
      j.sizeFrame.operators j.sizeFrame.owner (.sizeOf t.measure row.name) (.node 0 0 0 0 []) :=
    OccR.sizeOf hD ht hr
  exact ⟨_, _, j.definition, _, _, _, _, rfl, hocc, ⟨rfl, rfl⟩⟩

end RankA

/-- A value of the unit form is of an element type. -/
theorem unit_val_ofElem {c : Ctx} {A : Annotations} {M : Memo} {Φ : Frame}
    {e : Expr} {rs : List Place} {o : Outcome} (hS : StructuralSetup c A) (hG : FramedGFor .structural c A ⟨Φ, e⟩)
    (hM : MemoR c A M) (hF : Fam.unit e) (hstep : Step c M ⟨Φ, e⟩ rs o) :
    ∀ v, o = .val v → ∃ E, v.OfElem E := by
  rcases hG with ⟨d, Γ, a, ns, hFr, hocc, T, ht⟩ | ⟨m, u, j, hp, -⟩
  · have hmo : ∀ π o, M π = some o → OkO c A π o := fun π o h => (hM π o h).2.1
    obtain ⟨T', -, hP⟩ := Typed.principal ht
    have hout := (familiesFor .structural).unit c A ⟨0,0⟩ M Φ Γ ns d e a T' rs o hF
      ⟨hS, hFr, OkO.sound hmo, OkO.lit hmo⟩ hocc hP hstep
    intro v hv
    subst hv
    have hv' : ValTyFor .structural c.prog A Φ v T' a.length := hout
    cases e <;> simp only [Fam.unit] at hF
    cases hP with
    | unit hne hf hss hi ht hone hd hw =>
      cases hv' with
      | scalar h => exact ⟨_, h⟩
  · simp only [Place.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    exact hF.elim

theorem rankFam_unit : RankFam Fam.unit := by
  intro c A M Φ e rs o hS hF hπ hM hlow hstep
  have hn : e.bodyOp? = none := by cases e <;> simp_all [Fam.unit, Expr.bodyOp?]
  have hg : ¬ e.IsGiven := by cases e <;> simp_all [Fam.unit, Expr.IsGiven]
  have hns : ∀ m u, e ≠ .sizeOf m u := by
    intro m u h
    subst h
    exact hF
  have hG' := framedG_reads hS hπ.1 hns hM hstep
  have hval := unit_val_ofElem hS hπ.1 hM hF hstep
  refine ⟨?_, ?_⟩
  · cases hstep with
    | @unit Φ fs os osS o' hg1 hs ho =>
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
        have hxp : x.1 ∈ (Expr.unit fs).parts := List.mem_map.mpr ⟨x, hx, rfl⟩
        exact ⟨hG' _ (List.mem_append_left _ hr), tiedP_part hS hπ.2.1 hxp hn hg,
          frameRk_tiedTy hπ.2.2.2 _, hπ.2.2.2⟩
      · obtain ⟨f, j, hmem, rfl⟩ := mem_sizePlaces_fs hr
        have hmem' : (⟨Φ, f.1⟩, Outcome.val (.inst j)) ∈
            (fs.map fun f => (⟨Φ, f.1⟩ : Place)).zip os := by
          rw [List.zip_map_left]
          exact List.mem_map.mpr ⟨(f, .val (.inst j)), hmem, rfl⟩
        have hMj := gets_zip hg1 _ _ hmem'
        obtain ⟨hFr, -⟩ := frameRk_of_inst hM hMj
        have hGr := hG' _ (List.mem_append_right _ hr)
        rcases hGr with ⟨d, Γ, a, ns, hF', hocc, T, ht⟩ | ⟨m', u', j', hp, hj', D, e', hD, he'⟩
        · exact absurd trivial (Typed.not_sizeOf ht)
        · have hp' := hp
          simp only [Place.mk.injEq, Expr.sizeOf.injEq] at hp'
          obtain ⟨hf, hm, hu⟩ := hp'
          have hjj : j = j' := by
            have := hf
            simp only [Instance.sizeFrame, Frame.mk.injEq] at this
            exact this.1
          subst hjj
          have he2 := he'
          rw [← hm, ← hu] at he2
          exact ⟨Or.inr ⟨_, _, j, hp, hj', D, e', hD, he'⟩, tied_sizeOf hD he2,
            frameRk_tiedTy hFr _, hFr⟩
    | _ => exact hF.elim
  · intro v hv
    obtain ⟨E, hE⟩ := hval v hv
    exact ⟨fun _ => False, fun _ h => h.elim, valRk_ofElem v E hE⟩

end Lemma.Ir
