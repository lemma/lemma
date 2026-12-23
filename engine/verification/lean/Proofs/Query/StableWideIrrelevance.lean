module
public import Proofs.Query.StableWideMerge

public import Proofs.Query.StablePlaced
public import Proofs.TotalExists
/-! A widening viability failure excludes success also in a comparison
request agreeing on the known graph, via a path-compatible extension. -/

@[expose] public section
namespace Lemma.Ir

variable {c t : Ctx} {A : Annotations} {π : Place} {k : Key}
  {e f : Entry} {es ts : List Entry}

theorem WideCan.failure (setup : Setup c A) (valid : Setup t A)
    (total : TotalLaw t ts) (ext : Extends c t) (other : f ∈ ts)
    (loc : f.place = π) (impossible : ¬ WideCan c A π) : f.outcome.value? = none :=
  FKeyed.noValue_value? fun v value =>
    WideCan.no_completion setup impossible t ext
      ⟨valid,ext.1,ext.2.1,ext.2.2.1,ts,total,f,other,loc,v,value⟩

theorem WideMerge.failure (setup : Setup c A) (valid : Setup t A)
    (law : TotalLaw c es) (total : TotalLaw t ts)
    (hp : t.prog = c.prog) (hd : t.δ = c.δ) (ha : t.ann = c.ann)
    (entry : e ∈ es) (other : f ∈ ts) (eq : e.place = f.place)
    (known : ∀ j, Known c A e.place j → t.req j = c.req j)
    (impossible : ¬ WideCan c A e.place)
    (placed : ∀ rs, TotalLaw (merge c t) rs → HasEntry rs e.place) :
    f.outcome.value? = none := by
  have ok := admissible setup valid hp ha
  obtain ⟨rs,h⟩ := ok.structural.total
  obtain ⟨a,mem,loc⟩ := placed rs h
  have same := explanation_irrelevance (merge c t) t A rs ts ok valid h total hp hd ha
    a mem f other (loc.trans eq) (by
      rw [loc]
      exact fun _ => agrees setup valid law ⟨e,entry,rfl⟩ hp ha known)
  rw [same]
  exact WideCan.failure setup ok h (extends_left setup) mem loc impossible

theorem WideDemand.irrelevance_of_failure
    (setup : Setup c A) (valid : Setup t A) (law : TotalLaw c es) (total : TotalLaw t ts)
    (hp : t.prog = c.prog) (hd : t.δ = c.δ) (ha : t.ann = c.ann)
    (entry : e ∈ es) (other : f ∈ ts) (eq : e.place = f.place)
    (failure : ∀ y ∈ es, ∀ z ∈ ts, y.place = z.place →
      (y.place = e.place ∨ MayRead' (c.widening A) e.place y.place) →
      ¬ WideCan c A y.place → z.outcome.value? = none)
    (agree : ∀ k, WideDemand c A e.place k ∨ Known c A e.place k → t.req k = c.req k) :
    f.outcome.value? = e.outcome.value? := by
  refine irrelevance_of_selection (WideCan c A) (WideDemand c A e.place)
    setup valid law total hp hd ha entry other eq ?_ ?_ ?_ agree
  · intro j can src absent
    exact ⟨src,can,fun single => (absent single).elim⟩
  · intro Φ d test body ty x j loc can read src allowed demand
    refine ⟨demand,can,fun _ => ⟨_,read,?_,src⟩⟩
    rcases allowed with rfl | ⟨_,possible⟩
    · rw [loc] at can
      exact WideCan.guard can
    · exact possible
  · intro y hy z hz loc reach blocked
    rw [failure y hy z hz loc reach blocked,
      WideCan.failure setup setup law (QueryTheorems.extends_refl c) hy rfl blocked]

theorem WideDemand.done (setup : Setup c A) (law : TotalLaw c es) (entry : e ∈ es) :
    (¬ e.outcome.HasPresent → ∀ k, ¬ WideDemand c A e.place k) ∧
    ((∀ k, ¬ WideDemand c A e.place k) → ∀ k, ¬ SemanticNeeded c A e.place k) :=
  ⟨fun complete k h => (Lemma.Ir.done c A es setup law e entry).1 complete k h.1,
    fun empty k h => empty k (h.wide setup)⟩

theorem WideDemand.fixed (setup : Setup c A) (valid : Setup t A)
    (law : TotalLaw c es) (total : TotalLaw t ts) (ext : Extends c t)
    (entry : e ∈ es) (other : f ∈ ts) (eq : e.place = f.place)
    (empty : ∀ j, ¬ WideDemand c A e.place j) :
    f.outcome.value? = e.outcome.value? :=
  WideDemand.irrelevance_of_failure setup valid law total ext.1 ext.2.1 ext.2.2.1 entry other eq
    (fun _ _ _ mem loc _ => WideCan.failure setup valid total ext mem loc.symm)
    (fun key h => (h.resolve_left (empty key)).fixed ext)

theorem WideDemand.permanent_failure (setup : Setup c A)
    (law : TotalLaw c es) (entry : e ∈ es) (failed : e.outcome.NoValue)
    (empty : ∀ j, ¬ WideDemand c A e.place j) : NoCompletion c A e.place := by
  rintro w ext ⟨valid,_,_,_,after,total,x,hx,loc,v,value⟩
  have stable := WideDemand.fixed setup valid law total ext entry hx loc.symm empty
  change x.outcome = .val v at value
  rw [value,FKeyed.noValue_value? failed] at stable
  cases stable

/-- Comparison requests may differ on unrelated keys and row counts. -/
theorem WideDemand.irrelevance
    (setup : Setup c A) (valid : Setup t A) (law : TotalLaw c es) (total : TotalLaw t ts)
    (hp : t.prog = c.prog) (hd : t.δ = c.δ) (ha : t.ann = c.ann)
    (entry : e ∈ es) (other : f ∈ ts) (eq : e.place = f.place)
    (agree : ∀ k, WideDemand c A e.place k ∨ Known c A e.place k → t.req k = c.req k) :
    f.outcome.value? = e.outcome.value? := by
  refine WideDemand.irrelevance_of_failure setup valid law total hp hd ha entry other eq ?_ agree
  intro y hy z hz loc reach blocked
  refine WideMerge.failure setup valid law total hp hd ha hy hz loc ?_ blocked ?_
  · intro j known
    apply agree j
    right
    rcases reach with same | read
    · exact same ▸ known
    · exact known_read read known
  · intro rs merged
    exact HasEntry.extends setup (WideMerge.admissible setup valid hp ha) law merged
      (WideMerge.extends_left setup) ⟨y,hy,rfl⟩

end Lemma.Ir
