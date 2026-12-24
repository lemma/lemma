module
public import Specification.Ir.WidePaths
public import Proofs.Query.WidePass
public import Proofs.Query.SelectedClosure

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {A : Annotations} {π ρ : Place} {k : Key} {guards : Set Place}
  {es ts : List Entry} {e f : Entry}

theorem WideVisited.selected (c : Ctx) (π ρ : Place) :
    WideVisited c c.ann π ρ ↔ Link.CloseLoop.Visited c π ρ := Iff.rfl

theorem WideVisited.demand (setup : Setup c A) :
    WideDemand c A π k ↔ ∃ Φ l, WideVisited c A π ⟨Φ,.given l none⟩ ∧
      Φ.instance.argument l = none ∧ Key.Matches (Φ.keyOf l) k ∧ c.req k = none ∧
      c.RowsSited k := by
  rw [← setup.ann]
  exact Link.CloseLoop.selected_visited

theorem WideKey.paths (setup : Setup c A) (need : WideKey c A π guards k) :
    WidePaths c A π guards k := by
  obtain ⟨Φ,l,visit,free,hit,missing,sited⟩ := (WideVisited.demand setup).mp need.1
  exact ⟨Φ,l,visit,free,hit,missing,sited,
    need.2.map setup setup (QueryTheorems.extends_refl c) (fun _ src => ⟨k,hit,src⟩)⟩

theorem WidePaths.demand (setup : Setup c A) (need : WidePaths c A π guards k) :
    WideDemand c A π k := by
  obtain ⟨Φ,l,visit,free,hit,missing,sited,_⟩ := need
  exact (WideVisited.demand setup).mpr ⟨Φ,l,visit,free,hit,missing,sited⟩

theorem WidePaths.cover (setup : Setup c A) (semantic : SemanticNeeded c A π k) :
    WidePaths c A π guards k := WideKey.paths setup (WideKey.cover setup semantic)

/-- A top-level label cannot be a wildcard. Every decision retaining
that path must therefore retain the same key. -/
theorem WidePaths.concrete (setup : Setup c A) (need : WidePaths c A π guards k)
    (label : ∃ l, k = [.label l]) : WideKey c A π guards k := by
  refine ⟨need.demand setup,?_⟩
  obtain ⟨Φ,l,_,_,hit,_,_,pass⟩ := need
  obtain ⟨j,rfl⟩ := label
  apply pass.map setup setup (QueryTheorems.extends_refl c)
  rintro q ⟨other,matched,src⟩
  exact (hit.same_label matched) ▸ src

theorem WidePaths.irrelevance (setup : Setup c A) (valid : Setup t A)
    (law : TotalLaw c es) (total : TotalLaw t ts)
    (hp : t.prog = c.prog) (hd : t.δ = c.δ) (ha : t.ann = c.ann)
    (entry : e ∈ es) (other : f ∈ ts) (eq : e.place = f.place)
    (agree : ∀ j, WidePaths c A e.place guards j ∨ Known c A e.place j → t.req j = c.req j) :
    f.outcome.value? = e.outcome.value? :=
  WideKey.irrelevance (guards := guards) setup valid law total hp hd ha entry other eq
    (fun j h => agree j (h.imp_left (WideKey.paths setup)))

theorem WidePaths.done (setup : Setup c A) (law : TotalLaw c es) (entry : e ∈ es) :
    (¬ e.outcome.HasPresent → ∀ k, ¬ WidePaths c A e.place guards k) ∧
    ((∀ k, ¬ WidePaths c A e.place guards k) → ∀ k, ¬ SemanticNeeded c A e.place k) :=
  ⟨fun complete k h => (WideDemand.done setup law entry).1 complete k (h.demand setup),
    fun empty k h => empty k (cover setup h)⟩

end Lemma.Ir
