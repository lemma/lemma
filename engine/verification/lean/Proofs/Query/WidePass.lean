module
public import Specification.Ir.WidePass
public import Proofs.Query.WideSplitSound
public import Proofs.Query.WideReadExclusion
public import Proofs.Query.PathDemand

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {A : Annotations} {π g : Place} {k : Key}
  {guards : Set Place} {src dst : Place → Prop}
  {es ts : List Entry} {e f : Entry}

theorem WidePass.map (pass : WidePass t A π guards src)
    (setup : Setup c A) (valid : Setup t A) (ext : Extends c t)
    (move : ∀ q, src q → dst q) : WidePass c A π guards dst := by
  intro g active
  obtain ⟨b,keep⟩ := pass g active
  exact ⟨b,fun h => keep (h.pull ext.1 (fun _ => WideSplit.mono setup valid ext)
    (fun _ h => h) move)⟩

theorem WideKey.shrinks (setup : Setup c A) (valid : Setup t A) (ext : Extends c t)
    (later : WideKey t A π guards k) : WideKey c A π guards k :=
  ⟨WideDemand.shrinks setup valid ext later.1,
    later.2.map setup valid ext (fun q => QueryTheorems.needed_shrinks setup valid ext q k)⟩

/-- Absence or a violation at the guard can only remove options from a
successful run. A compatible Boolean decision is therefore sufficient. -/
theorem WideKey.cover (setup : Setup c A) (semantic : SemanticNeeded c A π k) :
    WideKey c A π guards k := by
  refine ⟨semantic.wide setup,?_⟩
  intro g _
  obtain ⟨w,ws,ext,valid,law,_,⟨y,hy,whereY,s,source,present,key⟩,q,later,
    ⟨accepted,_,_,_,qs,total,x,hx,whereX,v,value⟩,_⟩ := semantic
  have before := Memo.ofEntries_of_mem law.1.1 hy
  have after := Memo.ofEntries_of_mem total.1.1 hx
  change x.outcome = .val v at value
  rw [whereY] at before
  rw [whereX,value] at after
  obtain ⟨b,compat⟩ := (GuardResult.classify (Memo.ofEntries qs g)).compatible
  refine ⟨b,fun cut => ?_⟩
  have drop := cut.pull (t := c) (next := WideSplit c A g
    (GuardResult.classify (Memo.ofEntries qs g))) rfl (fun _ h => h.restrict compat)
    compat (fun _ h => h)
  refine drop.reject ?_ setup valid accepted law total ext later rfl present key _ _ before source after
  intro p h u found
  exact WideSplit.noValue setup accepted (ext.trans later) total rfl h _ found u rfl

theorem WideKey.rejected (setup : Setup c A) (valid : Setup t A) (ext : Extends c t)
    (total : TotalLaw t ts) (wide : WideDemand c A π k) (lost : ¬ WideKey c A π guards k) :
    RejectedAt c A ts π k := by
  classical
  have no : ¬ WidePass c A π guards (fun q => SourceDemand c A q k) := fun h => lost ⟨wide,h⟩
  unfold WidePass at no
  push Not at no
  obtain ⟨g,_,drop⟩ := no
  obtain ⟨b,compat⟩ := (GuardResult.classify (Memo.ofEntries ts g)).compatible
  refine ⟨g,(drop b).pull rfl ?_ compat (fun _ h => h)⟩
  intro q h v hit
  exact WideSplit.noValue setup valid ext total rfl (h.restrict compat) _ hit v rfl

theorem WideKey.irrelevance (setup : Setup c A) (valid : Setup t A)
    (law : TotalLaw c es) (total : TotalLaw t ts)
    (hp : t.prog = c.prog) (hd : t.δ = c.δ) (ha : t.ann = c.ann)
    (entry : e ∈ es) (other : f ∈ ts) (eq : e.place = f.place)
    (agree : ∀ j, WideKey c A e.place guards j ∨ Known c A e.place j → t.req j = c.req j) :
    f.outcome.value? = e.outcome.value? :=
  WideDemand.refined_irrelevance setup valid law total hp hd ha entry other eq
    (fun _ _ ok ext merged _ _ _ => WideKey.rejected setup ok ext merged) agree

end Lemma.Ir
