module
public import Proofs.Bounds.ReadCount
public import Proofs.RecursiveRowDescent

/-! Only append can double the length of a list. A chain of reads strictly
decreases the existing ranked-world order. Each append on it therefore
uses a distinct level from a finite set built from the plan and request. -/

@[expose] public section

namespace Lemma.Machine

open Classical Lemma.Ir Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank

variable {c : Ctx} {A : Annotations} {π ρ : Place}

abbrev ReadLevel := Nat ×ₗ Nat ×ₗ Nat ×ₗ Nat ×ₗ Nat

/-- Only written append occurrences have a rank and layer in this set. -/
noncomputable def appendRanks (P : Program) (A : Annotations) : Finset (Nat × Nat) :=
  (P.definitions.zipIdx.flatMap fun p => (p.1.occs A p.2).filterMap fun x =>
    match x.1 with
    | .append .. => some (x.2.2.rank, x.2.2.layer)
    | _ => none).toFinset

/-- Charge a rank and layer at most once per row height and binder depth. -/
noncomputable def appendLevels (c : Ctx) (A : Annotations) : Finset ReadLevel :=
  (appendRanks c.prog A).biUnion fun pair =>
    (Finset.range ((RKA.w0 c).rowDepth + 1)).biUnion fun row =>
      (Finset.range (binderCount c.prog A + 1)).image fun depth =>
        toLex (1,toLex (pair.1,toLex (row,toLex (pair.2,depth))))

theorem append_mem {Φ : Frame} {x y : Expr}
    (good : GoodP (RKA.w0 c) A ⟨Φ,.append x y⟩) :
    μ (RKA.w0 c) A ⟨Φ,.append x y⟩ ∈ appendLevels c A := by
  obtain ⟨d,Γ,ops,a,hd,occ,frame,rank,layer⟩ :=
    tiedW_inv (by simp) (tiedW_least good.inv.1)
  have leaf : ¬ LeafW (RKA.w0 c) ⟨Φ,.append x y⟩ :=
    not_leaf (by simp) (by simp [Expr.IsGiven])
  have rows := RKR.goodI_rows (RKR.goodF_inst good.inv.2)
  have depth : Φ.bound.length ≤ binderCount c.prog A := by
    simpa [Frame.operators] using binders_le (P := c.prog) occ
  obtain ⟨D,r,hd,hr,_,b,mem⟩ := occ.reach (by simp [Expr.IsSizeOf])
  have pair : (a.rank,a.layer) ∈ appendRanks c.prog A := by
    refine List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨(D,d),List.mem_zipIdx_iff_getElem?.mpr hd,List.mem_filterMap.mpr
        ⟨(.append x y,b,a),?_,rfl⟩⟩)
    exact List.mem_flatMap.mpr ⟨r.2,List.mem_map.mpr ⟨r,hr,rfl⟩,mem⟩
  unfold μ
  rw [ite_eq_right leaf, ← rank, ← layer]
  refine Finset.mem_biUnion.mpr ⟨_,pair,Finset.mem_biUnion.mpr
    ⟨(RKA.w0 c).rowsAt A a.rank Φ.instance.definition Φ.instance.path,?_,
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le depth))⟩⟩
  rw [Finset.mem_range]
  unfold World.rowsAt
  split
  · exact Nat.lt_succ_of_le (Nat.sub_le _ _)
  · exact Nat.lt_succ_of_le rows

/-- The levels which can still double a list at or below a place. -/
noncomputable def levelsTo (c : Ctx) (A : Annotations) (π : Place) : Finset ReadLevel :=
  (appendLevels c A).filter (· ≤ μ (RKA.w0 c) A π)

theorem levels_below (h : μ (RKA.w0 c) A ρ < μ (RKA.w0 c) A π) :
    levelsTo c A ρ ⊆ levelsTo c A π :=
  fun _ mem => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mem).1, (Finset.mem_filter.mp mem).2.trans h.le⟩

theorem append_below {Φ : Frame} {x y : Expr}
    (good : GoodP (RKA.w0 c) A ⟨Φ,.append x y⟩)
    (h : μ (RKA.w0 c) A ρ < μ (RKA.w0 c) A ⟨Φ,.append x y⟩) :
    (levelsTo c A ρ).card < (levelsTo c A ⟨Φ,.append x y⟩).card := by
  refine Finset.card_lt_card ⟨levels_below h,fun sub => ?_⟩
  exact h.not_ge (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨append_mem good,le_rfl⟩))).2

theorem entry_read_below {es : List Entry} (setup : Setup c A) (law : TotalLaw c es)
    {i : Nat} {e : Entry} (he : es[i]? = some e) {ρ : Place} (read : ρ ∈ e.reads) :
    μ (RKA.w0 c) A ρ < μ (RKA.w0 c) A e.place := by
  have good := RKA.answer_good_w0 setup law (stepHyp setup) e (List.mem_of_getElem? he)
  have rk := stepHyp setup (law.1.2 i e he)
    (entry_not_element setup law.1 law.placedIn (List.mem_of_getElem? he))
  refine ((rk good ?_).1 ρ read).2
  intro r _ o got
  obtain ⟨k,a,_,ha,rfl,rfl⟩ := Memo.ofEntries_take got
  exact ⟨RKA.entries_mayOut setup law k a ha,(RKA.entries_rk setup law (stepHyp setup) k a ha).1⟩

end Lemma.Machine
