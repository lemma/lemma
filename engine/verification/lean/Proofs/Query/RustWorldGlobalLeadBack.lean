module
public import Proofs.Query.RustWorldGlobalNamed
public import Proofs.Query.RustWorldGlobalFacts
public import Proofs.Query.RustWorldGlobalLeadUnits

/-! Toward the completeness of `World::global_reads_of`: the pruning of the
walk by `leads_to_units` keeps every instance on a way to a unit that the shape of the member
names. A prefix of a site key that does not end in a label is a site, from which the site walk
leads where the longer one leads (`site_back`); so the definition of the site of a key on the way to
a named unit is marked by `leads_to_units` (`lead_of_named`, the converse of `named_of_lead`). -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryWorld

open Aeneas Aeneas.Std Lemma.Link Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Closure Lemma.Link.RoomUnit
  Lemma.Ir.Hnf

/-- A key that matches a key ending in a label ends in that label. -/
theorem matches_label_end {l' : Nat} :
    ∀ {q0 κ : Key}, Key.Matches κ (q0 ++ [.label l']) → ∃ κ0, κ = κ0 ++ [.label l']
  | [], κ, h => by
    cases h with
    | cons hs hr =>
      cases hr
      rename_i s
      refine ⟨[], ?_⟩
      rcases s with lab | n | j
      · simp only [Segment.Matches, Segment.label.injEq] at hs
        subst hs
        rfl
      · simp [Segment.Matches] at hs
      · cases j with
        | zero => simp [Segment.Matches] at hs
        | succ j => simp [Segment.Matches] at hs
  | a :: q0, κ, h => by
    cases h with
    | @cons s _ κ' _ hs hr =>
      obtain ⟨κ0, rfl⟩ := matches_label_end hr
      exact ⟨s :: κ0, rfl⟩

/-- **A prefix of a site key that does not end in a label is a site**, from which the site walk
leads to what it leads from the longer key. -/
theorem site_back {c : Ctx} {U : Nat → Prop} {K : Key} {dd : Nat}
    (hK : Site c.prog c.evidence K dd) :
    ∀ {q : Key}, q <+: K → (∀ q0 l', q ≠ q0 ++ [.label l']) →
      ∃ f, Site c.prog c.evidence q f ∧ (Leads c U dd → Leads c U f) := by
  induction hK with
  | root =>
    intro q hq _
    rw [List.prefix_nil.mp hq]
    exact ⟨_, .root, id⟩
  | @app p d n f args hp ha ih =>
    intro q hq hl
    rcases List.prefix_concat_iff.mp hq with rfl | hq
    · exact ⟨f, .app hp ha, id⟩
    · obtain ⟨f', hs, hL⟩ := ih hq hl
      obtain ⟨la, hla⟩ := ha
      exact ⟨f', hs, fun h => hL (.edge (s := .application n) (Or.inl ⟨n, la, args, rfl, hla⟩) h)⟩
  | @row p d l f j D m hp hD hm hg ht hj ih =>
    intro q hq hl
    have he : p ++ [Segment.label l, .position j] = (p ++ [.label l]) ++ [.position j] := by simp
    rw [he] at hq
    rcases List.prefix_concat_iff.mp hq with rfl | hq
    · refine ⟨f, ?_, id⟩
      rw [← he]
      exact .row hp hD hm hg ht hj
    · rcases List.prefix_concat_iff.mp hq with rfl | hq
      · exact absurd rfl (hl p l)
      · obtain ⟨f', hs, hL⟩ := ih hq hl
        exact ⟨f', hs, fun h => hL (.edge (s := .label l) (Or.inr ⟨l, D, m, rfl, hD, hm, hg, ht⟩) h)⟩

/-- **The definition of the site of a key on the way to a named unit is marked by
`leads_to_units`** (the converse of `named_of_lead`), when the key does not end in a label. -/
theorem lead_of_named {A : Annotations} {w : World} (E : Env w A) {d l : Nat}
    {edges : List (alloc.vec.Vec (eval.heap.Seg × Usize))}
    (hok : ∀ d v, edges[d]? = some v → ∀ x ∈ v.val, EdgeOk w.ctx.prog w.ctx.ann d x)
    (hall : ∀ d f, Hnf.SiteEdge w.ctx.prog w.ctx.ann d f →
      ∃ v, edges[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f)
    {units : List (Usize × Usize × Usize)}
    (hu : units.map vals3 =
      if NUGate w.ctx.prog w.ctx.ann d l then nameableUnits w.ctx.prog w.ctx.ann d l else [])
    {leads : List Bool}
    (hleads : ∀ x b, leads[x]? = some b → (b = true ↔ LeadsE edges (UnitDef units) x))
    (hlen : leads.length = w.ctx.prog.definitions.length)
    {κ q : Key} (hκ : ∀ κ0 l', κ ≠ κ0 ++ [.label l']) (hm : Key.Matches κ q) {f : Nat}
    (hs : w.ctx.evidence.site q = some f) {fu : Key × Nat × Nat × Int} (hn : NamedUnit w d l fu)
    (ht : ToUnit fu.1 κ) : leads[f]? = some true := by
  have hsr := Ctx.sitesRight w.ctx
  obtain ⟨hg, dd0, hs0, hmem⟩ := named_units hn
  simp only [hg, ↓reduceIte] at hu
  obtain ⟨q', hq', hmq'⟩ := ht
  have hnl : ∀ q0 l', q' ≠ q0 ++ [.label l'] := by
    rintro q0 l' rfl
    obtain ⟨κ0, rfl⟩ := matches_label_end hmq'
    exact hκ κ0 l' rfl
  have hU : OpenUnits w.ctx d l dd0 := (openUnits_iff w.ctx d l dd0).mpr ⟨_, hmem, rfl⟩
  obtain ⟨f', hs', hL⟩ := site_back (U := OpenUnits w.ctx d l) ((hsr _ _).mp hs0) hq' hnl
  have hz : w.ctx.evidence.site (zeroToOne κ) = some f :=
    (hsr _ _).mpr (site_zeroToOne ((hsr _ _).mp hs) κ hm)
  have hff : f' = f := site_matches_eq hmq' ((hsr _ _).mpr hs') hz
  subst hff
  have hLE : LeadsE edges (UnitDef units) f' := (leads_open w.ctx hok hall hu f').mpr (hL (.here hU))
  have hty : WellTyped w.ctx.prog w.ctx.ann := E.ann ▸ E.typed
  obtain ⟨D, hD⟩ := site_def_w E hty hs
  have hlt : f' < leads.length := hlen ▸ (List.getElem?_eq_some_iff.mp hD).1
  obtain ⟨b, hb⟩ : ∃ b, leads[f']? = some b := ⟨_, List.getElem?_eq_getElem hlt⟩
  rw [hb, (hleads f' b hb).mpr hLE]

end Lemma.Link.QueryWorld
