import Specification.Guarantees
import Proofs.Derivations

/-! Explanations (`CORE.md` 10.1, 12).

The outcome of a site, and what it reads, are determined by the outcomes of what it reads
(`explained`). So the demanded sites are an explanation: a request for which they have the same rules
gives the same outcome (`Derives.explained`). -/

namespace Lemma.Meaning

variable {P : Program} {σ : Request}

/-! ## The statement -/

theorem explained : Explained P σ := by
  intro β s o o' rs rs' h h' A A'
  refine Rule.determined h' h fun r hr r' hr' e => ?_
  rw [A' r hr, A r' hr', e]

/-! ## Demanded sites -/

/-- A site has one outcome, and reads the same in every derivation. -/
theorem Reads.unique {s : Site} {o o' : Outcome} {rs rs' : List Read} (h : Reads P σ s o rs)
    (h' : Reads P σ s o' rs') : o = o' ∧ rs = rs' :=
  Rule.determined h.1 h'.1 fun r hr r' hr' e => (h.2 r hr).unique (e ▸ h'.2 r' hr')

/-- The demanded sites of a site are the site and those of what it reads. -/
theorem Demanded.iff {s t : Site} {o : Outcome} {rs : List Read} (h : Reads P σ s o rs) :
    Demanded P σ s t ↔ t = s ∨ ∃ r ∈ rs, Demanded P σ r.site t := by
  constructor
  · intro d
    cases d with
    | self => exact .inl rfl
    | read h' hr k =>
      obtain ⟨_, rfl⟩ := h.unique h'
      exact .inr ⟨_, hr, k⟩
  · rintro (rfl | ⟨r, hr, k⟩)
    · exact .self
    · exact .read h hr k

theorem Demanded.trans {s t u : Site} (h : Demanded P σ s t) (h' : Demanded P σ t u) :
    Demanded P σ s u := by
  induction h with
  | self => exact h'
  | read h hr _ ih => exact .read h hr (ih h')

/-! ## The explanation determines the outcome -/

/-- Outcomes of the demanded sites that fit their rules are the outcomes. -/
theorem Derives.determined {β : Site → Outcome} {s : Site} {o : Outcome} (h : Derives P σ s o)
    (hβ : ∀ t, Demanded P σ s t → ∃ rs, Rule P σ t (β t) rs ∧ ∀ r ∈ rs, r.outcome = β r.site) :
    β s = o := by
  induction h with
  | @mk s o rs k kr ih =>
    obtain ⟨rs', k', A'⟩ := hβ s .self
    refine (explained β s _ _ _ _ k k' (fun r hr => ?_) A').1
    exact (ih r hr fun t ht => hβ t (.read ⟨k, kr⟩ hr ht)).symm

/-- A site has the same rules for both requests. -/
def SameRules (P : Program) (σ σ' : Request) (s : Site) : Prop :=
  ∀ o rs, Rule P σ s o rs ↔ Rule P σ' s o rs

/-- The demanded sites are the explanation: a request for which these have the same rules gives the
same outcome, and demands the same sites. -/
theorem Derives.explained {σ' : Request} {s : Site} {o o' : Outcome} (h : Derives P σ s o)
    (h' : Derives P σ' s o') (hr : ∀ t, Demanded P σ s t → SameRules P σ σ' t) :
    o' = o ∧ ∀ t, Demanded P σ' s t ↔ Demanded P σ s t := by
  induction h generalizing o' with
  | @mk s o rs k kr ih =>
    have reads : Reads P σ s o rs := ⟨k, kr⟩
    cases h' with
    | @mk _ _ rs' k' kr' =>
      have below := fun r (m : r ∈ rs) => fun t ht => hr t (.read reads m ht)
      obtain ⟨rfl, rfl⟩ := Rule.determined k ((hr s .self o' rs').mpr k') fun r m r' m' e =>
        (ih r m (e ▸ kr' r' m') (below r m)).1.symm
      refine ⟨rfl, fun t => ?_⟩
      rw [Demanded.iff reads, Demanded.iff ⟨k', kr'⟩]
      exact or_congr_right (exists_congr fun r => and_congr_right fun m =>
        (ih r m (kr' r m) (below r m)).2 t)

/-! ## What a rule takes from the request -/

/-- The key that the rule of a site looks up in the request. -/
inductive LooksUp (P : Program) : Site → Key → Prop
  | parameter {i x D p} : P.definitionOf i = some D → D.parameters[x]? = some p →
      i.argument x = none → LooksUp P (.parameter i x) (keyOf i p)
  | given {i x D p} : P.definitionOf i = some D → D.parameters[x]? = some p →
      LooksUp P (.given i x) (keyOf i p)

namespace Explanations

theorem gives_of {σ' : Request} {i : Instance} {x : Nat} {p : Parameter} {q : Nat → Outcome}
    {o : Outcome} {rs : List Read} (hk : i.argument x = none → σ' (keyOf i p) = σ (keyOf i p))
    (h : Gives' σ i x p q o rs) : Gives' σ' i x p q o rs := by
  cases h with
  | argument e => exact .argument e
  | request e k => exact .request e ((hk e).trans k)
  | default e k d => exact .default e ((hk e).trans k) d
  | nothing e k d => exact .nothing e ((hk e).trans k) d

theorem provides_of {σ' : Request} {i : Instance} {p : Parameter} {o : Outcome} {rs : List Read}
    (hi : σ'.instant = σ.instant) (hk : σ' (keyOf i p) = σ (keyOf i p)) (h : Provides P σ i p o rs) :
    Provides P σ' i p o rs := by
  cases h with
  | plain e k d r => exact .plain (hk.trans e) k d (hi ▸ r)
  | measures e k d r => exact .measures (hk.trans e) k d (hi ▸ r)
  | rows e k d => exact .rows (hk.trans e) k d
  | invalid e => exact .invalid (hk.trans e)
  | noElements e k => exact .noElements (hk.trans e) k
  | nothing e k => exact .nothing (hk.trans e) k

theorem rule_of {σ' : Request} {s : Site} {o : Outcome} {rs : List Read}
    (hi : σ'.instant = σ.instant) (hk : ∀ k, LooksUp P s k → σ' k = σ k) (h : Rule P σ s o rs) :
    Rule P σ' s o rs := by
  cases h with
  | boolean => exact .boolean
  | number => exact .number
  | ratio => exact .ratio
  | text => exact .text
  | date => rw [← hi]; exact .date
  | time => rw [← hi]; exact .time
  | instant => rw [← hi]; exact .instant
  | self e => exact .self e
  | apply => exact .apply
  | list => exact .list
  | veto => exact .veto
  | binder e k => exact .binder e k
  | read e => exact .read e
  | result g1 g2 g3 => exact .result g1 g2 g3
  | implicit e => exact .implicit e
  | rootBinding e k => exact .rootBinding e k
  | parameter g1 g2 g3 g4 =>
    exact .parameter g1 g2 (gives_of (fun e => hk _ (.parameter g1 g2 e)) g3) g4
  | refined g1 g2 g3 g4 g5 =>
    exact .refined g1 g2 (gives_of (fun e => hk _ (.parameter g1 g2 e)) g3) g4 g5
  | given g1 g2 g3 => exact .given g1 g2 (provides_of hi (hk _ (.given g1 g2)) g3)
  | project k => exact .project k
  | primitive k => exact .primitive k
  | junction k => exact .junction k
  | choose k => exact .choose k
  | probe => exact .probe
  | each k => exact .each k
  | «end» k => exact .end k
  | quantity k => exact .quantity k
  | magnitude k => exact .magnitude k
  | keep k => exact .keep k
  | fresh k => exact .fresh k
  | total k => exact .total k

end Explanations

open Explanations

/-- Requests with one instant have the same rules for a site, when they give the same at the keys its
rule looks up. -/
theorem SameRules.of {σ' : Request} {s : Site} (hi : σ'.instant = σ.instant)
    (hk : ∀ k, LooksUp P s k → σ' k = σ k) : SameRules P σ σ' s :=
  fun _ _ => ⟨rule_of hi hk, rule_of hi.symm fun k h => (hk k h).symm⟩

/-- A request with the same instant, that gives the same at the keys that the demanded sites look up,
gives the same outcome. -/
theorem Derives.same_outcome {σ' : Request} {s : Site} {o o' : Outcome} (h : Derives P σ s o)
    (h' : Derives P σ' s o') (hi : σ'.instant = σ.instant)
    (hk : ∀ t k, Demanded P σ s t → LooksUp P t k → σ' k = σ k) : o' = o :=
  (h.explained h' fun t ht => .of hi fun k => hk t k ht).1

end Lemma.Meaning
