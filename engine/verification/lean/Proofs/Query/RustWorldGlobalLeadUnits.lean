module
public import Proofs.Query.RustWorldGlobalUnits
public import Proofs.Query.RustWorldGlobalLead

/-! The marks of `leads_to_units` on the units of `nameable_units` are `Closure.Leads` of
`Closure.OpenUnits` (`leads_open`), and a key at a site of a definition that they mark is on the way
to a unit that a value of the shape of the member names (`named_of_lead`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryWorld

open Lemma.Ir Lemma.Ir.Hnf Lemma.Link.RoomUnit Lemma.Link.QueryHnf

/-! ## The marks of `leads_to_units` are `Closure.Leads` -/

/-- **The edges of `site_edges` lead where the site edges lead**: from a definition, a definition
of `U` is reached along the edges exactly when it is reached along `Closure.SiteEdge`. -/
theorem leadsE_iff (c : Ctx) {edges : List (alloc.vec.Vec (eval.heap.Seg × Usize))}
    (hok : ∀ d v, edges[d]? = some v → ∀ x ∈ v.val, EdgeOk c.prog c.ann d x)
    (hall : ∀ d f, Hnf.SiteEdge c.prog c.ann d f →
      ∃ v, edges[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f)
    {U U' : Nat → Prop} (hU : ∀ d, U' d ↔ U d) (d : Nat) :
    LeadsE edges U' d ↔ Closure.Leads c U d := by
  constructor
  · intro h
    induction h with
    | here hu => exact .here ((hU _).mp hu)
    | edge he _ ih =>
      obtain ⟨v, hv, x, hx, rfl⟩ := he
      rcases hok _ v hv x hx with ⟨nm, h1, l, args, h2⟩ | ⟨lab, D, m, h1, hD, hm, hg, ht⟩
      · exact .edge (s := .application nm.val) (Or.inl ⟨nm.val, l, args, rfl, h2⟩) ih
      · exact .edge (s := .label lab.val) (Or.inr ⟨lab.val, D, m, rfl, hD, hm, hg, ht⟩) ih
  · intro h
    induction h with
    | here hu => exact .here ((hU _).mpr hu)
    | @edge d0 f0 s0 he _ ih =>
      refine .edge ?_ ih
      have hse : Hnf.SiteEdge c.prog c.ann d0 f0 := by
        rcases he with ⟨n, l, args, -, h⟩ | ⟨l, D, m, -, hD, hm, hg, ht⟩
        · exact Or.inl ⟨n, l, args, h⟩
        · exact Or.inr ⟨D, l, m, hD, hm, hg, ht⟩
      exact hall _ _ hse

/-- **The marks of `leads_to_units` on the units of `nameable_units` are `Closure.Leads` of
`Closure.OpenUnits`**, when the member has units. -/
theorem leads_open (c : Ctx) {d l : Nat} {edges : List (alloc.vec.Vec (eval.heap.Seg × Usize))}
    (hok : ∀ d v, edges[d]? = some v → ∀ x ∈ v.val, EdgeOk c.prog c.ann d x)
    (hall : ∀ d f, Hnf.SiteEdge c.prog c.ann d f →
      ∃ v, edges[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f)
    {units : List (Usize × Usize × Usize)}
    (hu : units.map vals3 = nameableUnits c.prog c.ann d l) (f : Nat) :
    LeadsE edges (UnitDef units) f ↔ Closure.Leads c (Closure.OpenUnits c d l) f := by
  refine leadsE_iff c hok hall (fun dd => ?_) f
  rw [openUnits_iff, ← hu]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨vals3 x, List.mem_map_of_mem hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨x, hx, rfl⟩

open Classical in
/-- **The premise `hnamed` of `canonical_child_spec` from the marks of the Rust**: with the units
of `nameable_units` not empty, a key at a site of a definition that `leads_to_units` marks is on
the way to a unit that a value of the shape of the member names. -/
theorem named_of_lead {w : World} {d l : Nat}
    {edges : List (alloc.vec.Vec (eval.heap.Seg × Usize))}
    (hok : ∀ d v, edges[d]? = some v → ∀ x ∈ v.val, EdgeOk w.ctx.prog w.ctx.ann d x)
    (hall : ∀ d f, Hnf.SiteEdge w.ctx.prog w.ctx.ann d f →
      ∃ v, edges[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f)
    {units : List (Usize × Usize × Usize)}
    (hu : units.map vals3 =
      if NUGate w.ctx.prog w.ctx.ann d l then nameableUnits w.ctx.prog w.ctx.ann d l else [])
    (hne : units ≠ []) {leads : List Bool}
    (hleads : ∀ x b, leads[x]? = some b → (b = true ↔ LeadsE edges (UnitDef units) x))
    {f : Nat} (hf : leads[f]? = some true) {κ q : Key} (hm : Key.Matches κ q)
    (hs : w.ctx.evidence.site q = some f) :
    ∃ fu, NamedUnit w d l fu ∧ Demand.ToUnit fu.1 κ := by
  by_cases hg : NUGate w.ctx.prog w.ctx.ann d l
  · simp only [hg, ↓reduceIte] at hu
    have hne' : nameableUnits w.ctx.prog w.ctx.ann d l ≠ [] := by
      rw [← hu]; simpa using hne
    have hL := (leads_open w.ctx hok hall hu f).mp ((hleads f true hf).mp rfl)
    exact named_of_leads (gate_of_units w.ctx d l hg hne') hm hs hL
  · simp only [hg, ↓reduceIte] at hu
    exact absurd (List.map_eq_nil_iff.mp hu) hne

end Lemma.Link.QueryWorld
