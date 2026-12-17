module
public import Proofs.QueryClosureGraph
public import Proofs.QueryClosureWalk
public import Proofs.QueryGraphsCex

/-! A finite graph for the row keys consulted by an open amount.
Each definition has one node regardless of how many rows led to it. -/

@[expose] public section

namespace Lemma.Ir.Closure.RecursiveSites

open Classical QueryFinitePattern

variable {c : Ctx} {U : Nat → Prop} {sel : Nat → Nat → Prop}
  {d f : Nat} {s : Segment} {q : Key}

def node (c : Ctx) (d : Nat) : Nat := if d = c.prog.root then 0 else d + 1

def last (c : Ctx) := c.prog.definitions.length + 1

private theorem node_inj : Function.Injective (node c) := by
  intro i j
  unfold node
  split <;> split <;> omega

private theorem node_lt (hd : d < c.prog.definitions.length) : node c d < last c := by
  unfold node last
  split <;> omega

private theorem edge_lt (sh : Shaped c.prog c.ann) (h : SiteEdge c d s f) :
    d < c.prog.definitions.length := by
  rcases h with ⟨n,l,args,rfl,ha⟩ | ⟨l,D,m,rfl,hd,_⟩
  · obtain ⟨D,hd,_⟩ := Program.application_at sh ha
    exact List.getElem?_eq_some_iff.mp hd |>.choose
  · exact List.getElem?_eq_some_iff.mp hd |>.choose

inductive Arc (c : Ctx) (U : Nat → Prop) (sel : Nat → Nat → Prop) :
    Nat × Key × Nat → Prop where
  | app {d n f : Nat} {l args}
      (ha : c.evidence.application d n = some (l,.apply f n args))
      (hf : f < c.prog.definitions.length) :
      Arc c U sel (node c d, [.application n], node c f)
  | row {d l f : Nat} (he : SiteEdge c d (.label l) f)
      (hf : f < c.prog.definitions.length) :
      Arc c U sel (node c d, [.label l, .position 0], node c f)
  | finish {d l f : Nat} (he : SiteEdge c d (.label l) f) (lead : Leads c U f)
      (hs : sel d l) : Arc c U sel (node c d, [.label l], last c)

theorem arcs_finite (sh : Shaped c.prog c.ann) :
    {a | Arc c U sel a}.Finite := by
  let parts : List Key :=
    (finPNames c.prog c.ann).map (fun n => [.application n]) ++
    (finPLabels c.prog).flatMap (fun l => [[.label l], [.label l, .position 0]])
  have bound : ∀ a, Arc c U sel a → a.1 < last c ∧ a.2.1 ∈ parts ∧ a.2.2 ≤ last c := by
    intro a ha
    cases ha with
    | app ha hf =>
      have lt := edge_lt sh (s := .application _) (.inl ⟨_,_,_,rfl,ha⟩)
      exact ⟨node_lt lt, List.mem_append_left _ (List.mem_map_of_mem (finP_applies sh ha).2),
        (node_lt hf).le⟩
    | row he hf =>
      obtain ⟨D,m,hd,hm,_⟩ := siteEdge_label he
      exact ⟨node_lt (edge_lt sh he), List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨_,finP_label_mem hd hm,by simp⟩), (node_lt hf).le⟩
    | finish he _ _ =>
      obtain ⟨D,m,hd,hm,_⟩ := siteEdge_label he
      exact ⟨node_lt (edge_lt sh he), List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨_,finP_label_mem hd hm,by simp⟩), le_rfl⟩
  exact ((Set.finite_Iio (last c)).prod (parts.finite_toSet.prod (Set.finite_Iic (last c)))).subset
    (fun a ha => bound a ha)

variable {cs : List (Nat × Key × Nat)}

def Enumerates (c : Ctx) (U : Nat → Prop) (sel : Nat → Nat → Prop)
    (cs : List (Nat × Key × Nat)) : Prop := ∀ a, a ∈ cs ↔ Arc c U sel a

theorem chains_ok (sh : Shaped c.prog c.ann) (arcs : Enumerates c U sel cs) :
    ChainsOK (last c) cs := by
  intro ch hm
  cases (arcs _).mp hm with
  | app ha hf =>
    exact ⟨node_lt (edge_lt sh (s := .application _) (.inl ⟨_,_,_,rfl,ha⟩)),
      (node_lt hf).le, by simp⟩
  | row he hf => exact ⟨node_lt (edge_lt sh he), (node_lt hf).le, by simp⟩
  | finish he _ _ => exact ⟨node_lt (edge_lt sh he), le_rfl, by simp⟩

private theorem prepend_site (sh : Shaped c.prog c.ann) (arcs : Enumerates c U sel cs)
    (hq : Site c.prog c.evidence q d) (hd : d < c.prog.definitions.length)
    {k : Key} (hk : HubFrom (last c) cs (node c d) k) : HubFrom (last c) cs 0 (q ++ k) := by
  induction hq generalizing k with
  | root => simpa [node] using hk
  | @app p d n f args _ ha ih =>
    obtain ⟨l,app⟩ := ha
    rw [List.append_assoc]
    exact ih (edge_lt sh (s := .application n) (.inl ⟨n,l,args,rfl,app⟩))
      (.chain ((arcs _).mpr (.app app hd)) (.cons rfl .nil) hk)
  | @row p d l f j D m _ hD hm hg ht hj ih =>
    have he : SiteEdge c d (.label l) f := .inr ⟨l,D,m,rfl,hD,hm,hg,ht⟩
    rw [List.append_assoc]
    exact ih (edge_lt sh he) (.chain ((arcs _).mpr (.row he hd))
      (.cons rfl (.cons ⟨j,rfl,hj⟩ .nil)) hk)

theorem of_walk (sh : Shaped c.prog c.ann) (arcs : Enumerates c U sel cs) {L : Limits}
    {k : Key} (hw : WalkSpells c L U sel k) : HubFrom (last c) cs 0 k := by
  obtain ⟨q,d,r,l,f,path,he,lead,chosen,rfl⟩ := hw
  exact prepend_site sh arcs (walkTo_site path).1 (edge_lt sh he)
    (.chain (a := [.label l]) (b := []) ((arcs _).mpr (.finish he lead chosen))
      (.cons rfl .nil) .stop)

private theorem nil_of_match {k : Key} (h : Key.Matches [] k) : k = [] := by
  cases h
  rfl

private theorem to_walk (sh : Shaped c.prog c.ann) (arcs : Enumerates c U sel cs)
    {n : Nat} {k : Key} (h : HubFrom (last c) cs n k)
    (hq : Site c.prog c.evidence q d) (eq : n = node c d) (lt : n < last c) :
    ∃ L, WalkSpells c L U sel (q ++ k) := by
  induction h generalizing q d with
  | stop => exact (lt_irrefl _ lt).elim
  | @chain ch a b hm ha hb ih =>
    cases (arcs _).mp hm with
    | @app d' n f l args app hf =>
      obtain rfl := node_inj eq
      obtain ⟨s,t,rfl,hs,ht⟩ := matches_cons.mp ha
      obtain rfl := nil_of_match ht
      obtain rfl : Segment.application n = s := hs
      rw [← List.append_assoc]
      exact ih (.app hq ⟨l,app⟩) rfl (node_lt hf)
    | @row d' l f he hf =>
      obtain rfl := node_inj eq
      obtain ⟨s,t,rfl,hs,ht⟩ := matches_cons.mp ha
      obtain rfl : Segment.label l = s := hs
      obtain ⟨z,u,rfl,hz,hu⟩ := matches_cons.mp ht
      obtain rfl := nil_of_match hu
      obtain ⟨j,rfl,hj⟩ : ∃ j, z = .position j ∧ 1 ≤ j := hz
      obtain ⟨D,m,hD,hm,hg,ht⟩ := siteEdge_label he
      rw [← List.append_assoc]
      exact ih (.row hq hD hm hg ht hj) rfl (node_lt hf)
    | @finish d' l f he lead chosen =>
      obtain rfl := node_inj eq
      obtain ⟨s,t,rfl,hs,ht⟩ := matches_cons.mp ha
      obtain rfl : Segment.label l = s := hs
      obtain rfl := nil_of_match ht
      obtain rfl := hubFrom_end (chains_ok sh arcs) hb
      exact ⟨⟨0,Key.rows q⟩,q,_,_,l,f,walkTo_of_site hq (.edge he lead) le_rfl,
        he,lead,chosen,rfl⟩

def graph (c : Ctx) (cs : List (Nat × Key × Nat)) : KeyGraph where
  nodes := (graphEdges (last c) cs).foldr (fun e a => max a (max e.1 e.2.2 + 1)) (last c + 1)
  edges := graphEdges (last c) cs
  ends := [last c]

theorem spells (sh : Shaped c.prog c.ann) (arcs : Enumerates c U sel cs) (k : Key) :
    (graph c cs).Spells k ↔ ∃ L, WalkSpells c L U sel k := by
  unfold KeyGraph.Spells
  rw [from_hubFrom (chains_ok sh arcs) (g := graph c cs) rfl rfl k.length k le_rfl 0 (Nat.zero_le _)]
  constructor
  · intro h
    simpa using to_walk sh arcs h (q := []) .root (by simp [node]) (by simp [last])
  · rintro ⟨L,hw⟩
    exact of_walk sh arcs hw

theorem valid (c : Ctx) (cs : List (Nat × Key × Nat)) :
    0 < (graph c cs).nodes ∧
    (∀ e ∈ (graph c cs).edges, e.1 < (graph c cs).nodes ∧ e.2.2 < (graph c cs).nodes) ∧
    ∀ x ∈ (graph c cs).ends, x < (graph c cs).nodes := by
  simp only [graph,List.mem_singleton]
  generalize graphEdges (last c) cs = edges
  induction edges with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldr_cons,List.mem_cons]
    refine ⟨lt_of_lt_of_le ih.1 (le_max_left ..),?_,?_⟩
    · rintro a (rfl | mem)
      · omega
      obtain ⟨h₁,h₂⟩ := ih.2.1 a mem
      exact ⟨lt_of_lt_of_le h₁ (le_max_left ..),lt_of_lt_of_le h₂ (le_max_left ..)⟩
    · rintro x rfl
      exact lt_of_lt_of_le (ih.2.2 _ rfl) (le_max_left ..)

/-- The graph is fixed by the program, the units and the selected list labels.
There is no bound on the number of row edges a key may use. -/
noncomputable def siteGraph (sh : Shaped c.prog c.ann) (U : Nat → Prop)
    (sel : Nat → Nat → Prop) : KeyGraph :=
  graph c (arcs_finite (U := U) (sel := sel) sh).toFinset.toList

theorem siteGraph_spells (sh : Shaped c.prog c.ann) (U : Nat → Prop)
    (sel : Nat → Nat → Prop) (k : Key) :
    (siteGraph sh U sel).Spells k ↔ ∃ L, WalkSpells c L U sel k := by
  apply spells sh _ k
  intro a
  simp

/-- At an open amount, the known keys contributed by fallback lists are
exactly those crossed by a factor of a possible supplied value. -/
theorem fallback_keys (sh : Shaped c.prog c.ann) {l : Nat} {D : Definition} {m : MemberDecl}
    (hd : c.prog.definitions[d]? = some D) (hm : D.member l = some m) (k : Key) :
    (siteGraph sh (OpenUnits c d l)
      (fun f r => Gate c d l ∧ HasFallback c.prog f r)).Spells k ↔
      (∃ rv, Shape c d l m.ty rv ∧ rv.RowKey k) ∧ c.evidence.KeyOfFallback c.prog k := by
  rw [siteGraph_spells]
  constructor
  · rintro ⟨L,q,f,r,a,b,path,edge,lead,⟨gate,chosen⟩,eq⟩
    have walk : WalkSpells c L (OpenUnits c d l) (HasFallback c.prog) k :=
      ⟨q,f,r,a,b,path,edge,lead,chosen,eq⟩
    obtain ⟨hw,fb⟩ := (walkSpells_fallback k).mp walk
    obtain ⟨rv,shape,row,_⟩ := (openWalk_iff (L := L) hd hm k).mp ⟨gate,hw⟩
    exact ⟨⟨rv,shape,row⟩,fb⟩
  · rintro ⟨⟨rv,shape,row⟩,fb⟩
    obtain ⟨gate,hw⟩ := (openWalk_iff (L := ⟨0,Key.rows k⟩) hd hm k).mpr
      ⟨rv,shape,row,le_rfl⟩
    obtain ⟨q,f,r,a,b,path,edge,lead,chosen,eq⟩ := (walkSpells_fallback k).mpr ⟨hw,fb⟩
    exact ⟨_,q,f,r,a,b,path,edge,lead,⟨gate,chosen⟩,eq⟩

end Lemma.Ir.Closure.RecursiveSites

namespace Lemma.Ir.SparseRows

open Closure Closure.RecursiveSites

/-- A single graph accepts a recursive list key below every finite sequence of
positive row positions. The factor crosses one more row at the final label. -/
theorem recursive_keys {c : Ctx} (h : Layout c) (sh : Shaped c.prog c.ann) :
    ∃ g : KeyGraph, (∀ k, g.Spells k ↔
      (∃ rv, Shape c c.prog.root 0 h.amount.ty rv ∧ rv.RowKey k) ∧
        c.evidence.KeyOfFallback c.prog k) ∧
      ∀ js : List Nat, (∀ j ∈ js, 1 ≤ j) →
        g.Spells (js.flatMap (fun j => [.label 1, .position j]) ++ [.label 1]) := by
  refine ⟨_,fallback_keys sh h.defn h.first,?_⟩
  intro js pos
  let q : Key := js.flatMap fun j => [.label 1, .position j]
  have extend (p : Key) (j : Nat) (site : Site c.prog c.evidence p c.prog.root) (hj : 1 ≤ j) :
      Site c.prog c.evidence (p ++ [.label 1, .position j]) c.prog.root :=
    .row site h.defn h.second (by rw [h.list]; trivial) (.inr h.recursive) hj
  have site : Site c.prog c.evidence q c.prog.root := by
    unfold q
    induction js using List.reverseRecOn with
    | nil => exact .root
    | append_singleton xs j ih =>
      rw [List.flatMap_append,List.flatMap_singleton]
      exact extend _ _ (ih fun n hn => pos n (List.mem_append_left _ hn)) (pos j (by simp))
  apply (fallback_keys sh h.defn h.first _).mpr
  refine ⟨⟨.amount 1 [(q ++ [.label 1, .position 1],0,0,1)],?_,
    .amount (f := (q ++ [.label 1,.position 1],0,0,1)) (j := 1) (rest := [])
      (by simp) (by simp [q])⟩,(fallback_iff_site site).mpr
        ⟨h.root,h.rows,h.fallback,h.defn,h.second,h.list⟩⟩
  rw [h.measure]
  refine .amount Hnf.fits_one (by simp) ?_ (by simp [Program.factorsDim])
  intro f hf
  obtain rfl := List.mem_singleton.mp hf
  refine ⟨c.prog.root,h.size,(Ctx.sitesRight c _ _).mpr (extend _ 1 site le_rfl),?_,h.lower⟩
  rw [h.defn]
  exact h.unit

end Lemma.Ir.SparseRows
