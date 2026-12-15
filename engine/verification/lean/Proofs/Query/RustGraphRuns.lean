module
public import Specification.Link.QueryReps

/-! Part C5 of goal 5, the semantics of a key graph builder (`engine/src/core/eval/query/graph.rs`,
`GraphBuilder`): the keys that the graph of a builder spells from a node that is not of a suffix
are exactly those that what it has been given spells (`builderRep_from`, `builderRep_spells`). The
nodes of suffixes of chains each have exactly one edge out, to a lower node, and are no end
(`SuffixOK`); so from such a node the graph spells the parts of its suffix path and then a key from
its last node (`suffixPath_from`), and from any other node it spells the keys of its runs
(`from_runs`). The runs of the graph are those given (`BuilderRep.runs`), so both spell the same keys
(`runs_from`). Facts that runs and suffix paths are kept when edges are added follow. -/

@[expose] public section

namespace Lemma.Link.QueryGraph

open Lemma.Ir Lemma.Link

/-! ## Nodes of suffixes -/

/-- The nodes of `S` each have exactly one edge out, to a lower node, and are no end. -/
structure SuffixOK (g : KeyGraph) (S : Nat → Prop) : Prop where
  not_end : ∀ y, S y → y ∉ g.ends
  out : ∀ y, S y → ∃ p y', (y, p, y') ∈ g.edges ∧ y' < y ∧
    ∀ q y'', (y, q, y'') ∈ g.edges → q = p ∧ y'' = y'

section Suffix

variable {g : KeyGraph} {S : Nat → Prop}

theorem suffixPath_last {y z : Nat} {ps : List SegPat} (h : SuffixPath g S y ps z) : ¬ S z := by
  induction h with
  | stop hz => exact hz
  | step _ _ _ ih => exact ih

/-- From a node with a suffix path: its parts, then a key from its last node. -/
theorem suffixPath_from (hS : SuffixOK g S) {y z : Nat} {ps : List SegPat}
    (h : SuffixPath g S y ps z) (k : Key) :
    g.From y k ↔ ∃ a b, k = a ++ b ∧ List.Forall₂ SegPat.Spells ps a ∧ g.From z b := by
  induction h generalizing k with
  | stop _ =>
    constructor
    · intro hk
      exact ⟨[], k, rfl, .nil, hk⟩
    · rintro ⟨a, b, rfl, ha, hb⟩
      cases ha
      exact hb
  | @step y y' z p ps hs he _ ih =>
    obtain ⟨p0, y0, -, -, huniq⟩ := hS.out y hs
    constructor
    · intro hk
      cases hk with
      | stop hn => exact absurd hn (hS.not_end y hs)
      | @edge _ m q s k' he' hsp hk' =>
        have h1 := huniq q m he'
        have h2 := huniq p y' he
        have hq : q = p := h1.1.trans h2.1.symm
        have hm : m = y' := h1.2.trans h2.2.symm
        subst hq hm
        obtain ⟨a, b, rfl, ha, hb⟩ := (ih k').mp hk'
        exact ⟨s :: a, b, rfl, .cons hsp ha, hb⟩
    · rintro ⟨a, b, rfl, ha, hb⟩
      cases ha with
      | cons hsp ha' => exact .edge he hsp ((ih _).mpr ⟨_, b, rfl, ha', hb⟩)

/-- Every node has a suffix path. -/
theorem suffixPath_exists (hS : SuffixOK g S) (y : Nat) : ∃ ps z, SuffixPath g S y ps z := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    by_cases hy : S y
    · obtain ⟨p, y', he, hlt, -⟩ := hS.out y hy
      obtain ⟨ps, z, hz⟩ := ih y' hlt
      exact ⟨p :: ps, z, .step hy he hz⟩
    · exact ⟨[], y, .stop hy⟩

/-- A node has one suffix path. -/
theorem suffixPath_unique (hS : SuffixOK g S) {y z z' : Nat} {ps ps' : List SegPat}
    (h : SuffixPath g S y ps z) (h' : SuffixPath g S y ps' z') : ps = ps' ∧ z = z' := by
  induction h generalizing ps' z' with
  | stop hz =>
    cases h' with
    | stop _ => exact ⟨rfl, rfl⟩
    | step hs _ _ => exact absurd hs hz
  | @step y y1 z p ps hs he _ ih =>
    cases h' with
    | stop hz => exact absurd hs hz
    | @step _ y2 _ q qs _ he' hr' =>
      obtain ⟨p0, y0, -, -, huniq⟩ := hS.out y hs
      have h1 := huniq p y1 he
      have h2 := huniq q y2 he'
      have hq : q = p := h2.1.trans h1.1.symm
      have hy : y2 = y1 := h2.2.trans h1.2.symm
      subst hq hy
      obtain ⟨rfl, rfl⟩ := ih hr'
      exact ⟨rfl, rfl⟩

/-- A suffix path and a run spell parts of the key one for one: a run has a part. -/
theorem run_ne_nil {x z : Nat} {ps : List SegPat} (h : Run g S x ps z) : ps ≠ [] := by
  obtain ⟨p, y, ps', -, -, rfl⟩ := h
  simp

/-- From a node not of `S`: an end, or the parts of a run from it and a key from its last node. -/
theorem from_runs (hS : SuffixOK g S) {x : Nat} (k : Key) :
    g.From x k ↔ (x ∈ g.ends ∧ k = []) ∨
      ∃ ps z a b, Run g S x ps z ∧ k = a ++ b ∧ List.Forall₂ SegPat.Spells ps a ∧ g.From z b := by
  constructor
  · intro h
    cases h with
    | stop hn => exact Or.inl ⟨hn, rfl⟩
    | @edge _ y p s k' he hs hk =>
      obtain ⟨ps, z, hz⟩ := suffixPath_exists hS y
      obtain ⟨a, b, rfl, ha, hb⟩ := (suffixPath_from hS hz k').mp hk
      exact Or.inr ⟨p :: ps, z, s :: a, b, ⟨p, y, ps, he, hz, rfl⟩, rfl, .cons hs ha, hb⟩
  · rintro (⟨hn, rfl⟩ | ⟨ps, z, a, b, ⟨p, y, ps', he, hz, rfl⟩, rfl, ha, hb⟩)
    · exact .stop hn
    · cases ha with
      | cons hs ha' => exact .edge he hs ((suffixPath_from hS hz _).mpr ⟨_, b, rfl, ha', hb⟩)

/-- **The keys of the runs**: when the ends are those given and the runs from the nodes not of `S`
are exactly those given, the graph and what it has been given
spell the same keys from every node not of `S`. -/
theorem runs_from (hS : SuffixOK g S) {A : Built} (hE : ∀ n, n ∈ g.ends ↔ n ∈ A.ends)
    (hR : ∀ x, ¬ S x → ∀ ps z, Run g S x ps z ↔ (x, ps, z) ∈ A.runs) : ∀ x, ¬ S x → ∀ k, g.From x k ↔ A.From x k := by
  have back : ∀ x k, A.From x k → ¬ S x → g.From x k := by
    intro x k h
    induction h with
    | stop hn =>
      intro _
      exact .stop ((hE _).mpr hn)
    | @run n m ps a k hr ha _ ih =>
      intro hn
      have hrun := (hR n hn ps m).mpr hr
      obtain ⟨p, y, ps', he, hz, rfl⟩ := hrun
      exact (from_runs hS _).mpr (Or.inr ⟨_, m, a, k, ⟨p, y, ps', he, hz, rfl⟩, rfl, ha,
        ih (suffixPath_last hz)⟩)
  intro x hx k
  refine ⟨fun h => ?_, fun h => back x k h hx⟩
  suffices H : ∀ N x k, k.length ≤ N → ¬ S x → g.From x k → A.From x k from
    H k.length x k (le_refl _) hx h
  intro N
  induction N with
  | zero =>
    intro x k hk hx h
    rcases (from_runs hS k).mp h with ⟨hn, rfl⟩ | ⟨ps, z, a, b, hr, rfl, ha, _⟩
    · exact .stop ((hE _).mp hn)
    · have hne := run_ne_nil hr
      have := ha.length_eq
      have : a.length ≠ 0 := by
        rw [← this]; exact fun h0 => hne (List.length_eq_zero_iff.mp h0)
      simp only [List.length_append] at hk; omega
  | succ N ih =>
    intro x k hk hx h
    rcases (from_runs hS k).mp h with ⟨hn, rfl⟩ | ⟨ps, z, a, b, hr, rfl, ha, hb⟩
    · exact .stop ((hE _).mp hn)
    · have hne := run_ne_nil hr
      have hl := ha.length_eq
      have : a.length ≠ 0 := by
        rw [← hl]; exact fun h0 => hne (List.length_eq_zero_iff.mp h0)
      have hz : ¬ S z := by
        obtain ⟨p, y, ps', -, hzp, -⟩ := hr
        exact suffixPath_last hzp
      have hbl : b.length ≤ N := by simp only [List.length_append] at hk; omega
      exact .run ((hR x hx ps z).mp hr) ha (ih z b hbl hz hb)

/-! ## Keeping suffix paths and runs -/

/-- A suffix path from a node of `P` is kept in a graph and a set `S'` that agree on the nodes of
`P`, when the edges out of the nodes of `S` among them are kept and lead to nodes of `P`. -/
theorem suffixPath_transfer {g' : KeyGraph} {S' : Nat → Prop} {P : Nat → Prop}
    (hS : ∀ y, P y → (S y ↔ S' y))
    (hE : ∀ y q w, P y → S y → (y, q, w) ∈ g.edges → (y, q, w) ∈ g'.edges ∧ P w)
    {y z : Nat} {ps : List SegPat} (h : SuffixPath g S y ps z) (hy : P y) :
    SuffixPath g' S' y ps z := by
  induction h with
  | stop hz => exact .stop (fun h' => hz ((hS _ hy).mpr h'))
  | step hs he _ ih =>
    obtain ⟨he', hw⟩ := hE _ _ _ hy hs he
    exact .step ((hS _ hy).mp hs) he' (ih hw)

end Suffix

/-! ## Builders -/

section Builder

variable {b : eval.query.graph.GraphBuilder} {A : Built}

theorem mem_builderGraph_edges {x y : Nat} {q : SegPat} :
    (x, q, y) ∈ (builderGraph b).edges ↔ ∃ e ∈ b.edges.val, ∃ p, b.pats.val[e.2.1.val]? = some p ∧
      x = e.1.val ∧ q = decodeSegPat p ∧ y = e.2.2.val := by
  simp only [builderGraph, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨e, he, p, hp, rfl, rfl, rfl⟩
    exact ⟨e, he, p, hp, rfl, rfl, rfl⟩
  · rintro ⟨e, he, p, hp, rfl, rfl, rfl⟩
    exact ⟨e, he, p, hp, rfl, rfl, rfl⟩

theorem builderGraph_ends (h : BuilderRep b A) (n : Nat) :
    n ∈ (builderGraph b).ends ↔ n ∈ A.ends := by
  simp only [builderGraph]
  rw [h.ends.1]

/-- The nodes of suffixes of a builder are as `SuffixOK` says. -/
theorem builderRep_suffixOK (h : BuilderRep b A) : SuffixOK (builderGraph b) (IsSuffix b) where
  not_end y hy := by
    obtain ⟨a, c, hk⟩ := hy
    rw [builderGraph_ends h]
    exact (h.suffix a c y hk).2.1
  out y hy := by
    obtain ⟨a, c, hk⟩ := hy
    obtain ⟨hlt, -, p, -, hout⟩ := h.suffix a c y hk
    refine ⟨decodeSegPat p, a, (hout _ _).mpr ⟨rfl, rfl⟩, hlt, fun q y'' he => (hout q y'').mp he⟩

/-- **The keys of a builder**: from a node not of a suffix, its graph spells exactly the keys that
what it has been given spells. -/
theorem builderRep_from (h : BuilderRep b A) {x : Nat} (hx : ¬ IsSuffix b x) (k : Key) :
    (builderGraph b).From x k ↔ A.From x k :=
  runs_from (builderRep_suffixOK h) (builderGraph_ends h) h.runs x hx k

/-- **The keys of a builder**: from the start. -/
theorem builderRep_spells (h : BuilderRep b A) (k : Key) :
    (builderGraph b).Spells k ↔ A.Spells k :=
  builderRep_from h h.start.2 k

end Builder

end Lemma.Link.QueryGraph
