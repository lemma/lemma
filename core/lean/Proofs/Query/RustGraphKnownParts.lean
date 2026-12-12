module
public import Proofs.Query.RustGraphKnownWalkSpells

/-! Part C6b of goal 5: what the builder of `reach_graph` and `known_graph` has been given, in parts
(`Parts`): the runs of the closure (the chains of its edges and of the selected `given`s to the end
node `E`, as `needed_graph` gives them), runs from the start straight to `E` (the chains of the row
keys and of the request), and site walks from the start, each with nodes of its own. The keys that
the builder spells are those of one part (`parts_spells`): the closure spells what `closedGraph`
spells (`built_spells`), a direct run its parts, a walk what it spells from `(root, 0)`
(`walk_from`). -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Lemma.Link.QueryGraphKnown

open Classical
open Lemma.Ir Lemma.Ir.Closure Lemma.Link Lemma.Link.QueryGraph

/-- A site walk given to a builder: its edges, its ends, its nodes of `(d, r)` and after labels,
its runs, and the numbers its nodes but the start lie between. -/
structure WPart where
  Ed : Nat → eval.heap.Seg → Nat → Prop
  sel : Nat → Nat → Prop
  Mk : Nat → Nat → Nat → Prop
  Nk : Nat → Nat → Nat → Prop
  runs : List BRun
  lo : Nat
  hi : Nat

/-- What a walk keeps in what the builder has been given: its runs are those of the walk to the
ends of the builder, its nodes apart and closed, the start the node of `(root, 0)`, its other nodes
between its numbers, and no run goes back to the start. -/
structure WPartOk (root Lr : Nat) (A : Built) (w : WPart) : Prop where
  runs : ∀ q, q ∈ w.runs ↔ WRun w.Ed Lr w.sel w.Mk w.Nk (· ∈ A.ends) q
  apart : WApart w.Mk w.Nk (· ∈ A.ends) A.ends
  closed : WClosed w.Ed Lr w.sel w.Mk w.Nk (· ∈ A.ends)
  root : w.Mk root 0 0
  mkn : ∀ d r x, w.Mk d r x → x = 0 ∨ (w.lo ≤ x ∧ x < w.hi)
  nk : ∀ x l a, w.Nk x l a → w.lo ≤ a ∧ a < w.hi
  ret : ∀ q ∈ w.runs, q.2.2 ≠ 0

/-- **What the builder has been given, in parts.** -/
structure Parts (a : AClosed) (gsel : List AGiven) (E : Nat) (direct : List BRun)
    (walks : List WPart) (root Lr : Nat) (A : Built) : Prop where
  runs : ∀ r, r ∈ A.runs ↔ r ∈ edgeRuns a ∨ r ∈ givenRuns E gsel ∨ r ∈ direct ∨
    ∃ w ∈ walks, r ∈ w.runs
  ok : a.GraphOK
  edge0 : ∀ e ∈ a.edges, e.2.2 ≠ 0
  ends : ∀ n ∈ A.ends, n = E
  hE : a.nodes ≤ E
  dir : ∀ r ∈ direct, r.1 = 0 ∧ r.2.2 = E
  dirEnd : direct ≠ [] → E ∈ A.ends
  gmem : ∀ g ∈ gsel, g ∈ a.givens
  gEnd : gsel ≠ [] → E ∈ A.ends
  wok : ∀ w ∈ walks, WPartOk root Lr A w
  wlo : ∀ w ∈ walks, a.nodes ≤ w.lo
  wE : ∀ w ∈ walks, (∀ d r x, w.Mk d r x → x ≠ E) ∧ ∀ x l n, w.Nk x l n → n ≠ E
  wdisj : walks.Pairwise fun w w' => w.hi ≤ w'.lo ∨ w'.hi ≤ w.lo

/-- The parts. -/
inductive PartIx
  | cl
  | dir
  | wk (j : Nat)

section Parts

variable {a : AClosed} {gsel : List AGiven} {sel : AGiven → Bool} {E : Nat} {direct : List BRun} {walks : List WPart}
  {root Lr : Nat} {A : Built}

/-- The walk whose numbers a node lies between. -/
def InWalk (walks : List WPart) (n j : Nat) : Prop :=
  ∃ w, walks[j]? = some w ∧ w.lo ≤ n ∧ n < w.hi

/-- The part of a node. -/
noncomputable def partOf (a : AClosed) (E : Nat) (walks : List WPart) (n : Nat) : Option PartIx :=
  if n = 0 then none else if n = E then none else if n < a.nodes then some .cl else
    if h : ∃ j, InWalk walks n j then some (.wk (Nat.find h)) else none

/-- What each part has been given. -/
def partBuilt (a : AClosed) (gsel : List AGiven) (E : Nat) (direct : List BRun)
    (walks : List WPart) (A : Built) : PartIx → Built
  | .cl => ⟨edgeRuns a ++ givenRuns E gsel, A.ends⟩
  | .dir => ⟨direct, A.ends⟩
  | .wk j => ⟨(walks[j]?.map (·.runs)).getD [], A.ends⟩

theorem inWalk_unique (h : Parts a gsel E direct walks root Lr A) {n j j' : Nat}
    (h1 : InWalk walks n j) (h2 : InWalk walks n j') : j = j' := by
  obtain ⟨w, hw, h1a, h1b⟩ := h1
  obtain ⟨w', hw', h2a, h2b⟩ := h2
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := List.pairwise_iff_getElem.mp h.wdisj j j' (List.getElem?_eq_some_iff.mp hw).1
      (List.getElem?_eq_some_iff.mp hw').1 hlt
    obtain ⟨_, e1⟩ := List.getElem_of_getElem? hw
    obtain ⟨_, e2⟩ := List.getElem_of_getElem? hw'
    simp only [e1, e2] at this
    omega
  · have := List.pairwise_iff_getElem.mp h.wdisj j' j (List.getElem?_eq_some_iff.mp hw').1
      (List.getElem?_eq_some_iff.mp hw).1 hlt
    obtain ⟨_, e1⟩ := List.getElem_of_getElem? hw
    obtain ⟨_, e2⟩ := List.getElem_of_getElem? hw'
    simp only [e1, e2] at this
    omega

theorem partOf_walk (h : Parts a gsel E direct walks root Lr A) {n j : Nat} (hn : InWalk walks n j)
    (hnE : n ≠ E) : partOf a E walks n = some (.wk j) := by
  obtain ⟨w, hw, h1, h2⟩ := hn
  have hm := List.mem_of_getElem? hw
  have hlo := h.wlo w hm
  have hn0 : n ≠ 0 := by have := h.ok.1; omega
  have hex : ∃ j, InWalk walks n j := ⟨j, w, hw, h1, h2⟩
  simp only [partOf, hn0, hnE, show ¬ n < a.nodes by omega, hex, ↓reduceIte, ↓reduceDIte,
    Option.some.injEq, PartIx.wk.injEq]
  exact inWalk_unique h (Nat.find_spec hex) ⟨w, hw, h1, h2⟩

theorem partOf_cl (h : Parts a gsel E direct walks root Lr A) {n : Nat} (h0 : n ≠ 0)
    (hn : n < a.nodes) : partOf a E walks n = some .cl := by
  have hnE : n ≠ E := by have := h.hE; omega
  unfold partOf; simp [h0, hn, hnE]

theorem partOf_E : partOf a E walks E = none := by
  unfold partOf; simp

/-- The source of a run of a walk is the start or one of its nodes, its target one of its nodes or
an end. -/
theorem wrun_nodes {w : WPart} (hw : WPartOk root Lr A w)
    (hwE : (∀ d r x, w.Mk d r x → x ≠ E) ∧ ∀ x l n, w.Nk x l n → n ≠ E) {q : BRun}
    (hq : q ∈ w.runs) :
    (q.1 = 0 ∨ (w.lo ≤ q.1 ∧ q.1 < w.hi ∧ q.1 ≠ E)) ∧
      (q.2.2 ∈ A.ends ∨ (w.lo ≤ q.2.2 ∧ q.2.2 < w.hi ∧ q.2.2 ≠ E) ∨ q.2.2 = 0) := by
  have hmk : ∀ d r x, w.Mk d r x → x = 0 ∨ (w.lo ≤ x ∧ x < w.hi ∧ x ≠ E) := by
    intro d r x hx
    rcases hw.mkn d r x hx with h0 | ⟨h1, h2⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, h2, hwE.1 d r x hx⟩
  have hnk : ∀ x l n, w.Nk x l n → w.lo ≤ n ∧ n < w.hi ∧ n ≠ E := fun x l n hn =>
    ⟨(hw.nk x l n hn).1, (hw.nk x l n hn).2, hwE.2 x l n hn⟩
  have hr := (hw.runs q).mp hq
  cases hr with
  | app hx _ hy => exact ⟨hmk _ _ _ hx, (hmk _ _ _ hy).elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)⟩
  | fin hx _ _ he => exact ⟨hmk _ _ _ hx, Or.inl he⟩
  | lab hx _ _ ha => exact ⟨hmk _ _ _ hx, Or.inr (Or.inl (hnk _ _ _ ha))⟩
  | pos _ _ _ ha hy =>
    exact ⟨Or.inr (hnk _ _ _ ha), (hmk _ _ _ hy).elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)⟩

theorem walk_get {j : Nat} {w : WPart} (hw : walks[j]? = some w) :
    partBuilt a gsel E direct walks A (.wk j) = ⟨w.runs, A.ends⟩ := by
  simp [partBuilt, hw]

/-- **The parts split what the builder has been given.** -/
theorem parts_split (h : Parts a gsel E direct walks root Lr A) :
    Split A (partBuilt a gsel E direct walks A) (partOf a E walks) := by
  have hE0 : E ≠ 0 := by have := h.ok.1; have := h.hE; omega
  have hEn : ∀ n ∈ A.ends, partOf a E walks n = none ∧ n ≠ 0 := by
    intro n hn
    rw [h.ends n hn]
    exact ⟨partOf_E, hE0⟩
  have hwk : ∀ j w, walks[j]? = some w → ∀ n, w.lo ≤ n → n < w.hi → n ≠ E →
      partOf a E walks n = some (.wk j) := fun j w hw n h1 h2 h3 =>
    partOf_walk h ⟨w, hw, h1, h2⟩ h3
  have hcl : ∀ n, n < a.nodes → n = 0 ∨ partOf a E walks n = some .cl := by
    intro n hn
    by_cases h0 : n = 0
    · exact Or.inl h0
    · exact Or.inr (partOf_cl h h0 hn)
  have hmemE : ∀ r ∈ edgeRuns a, ∃ e ∈ a.edges, r = chainRun e := by
    intro r hr; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr; exact ⟨e, he, rfl⟩
  have hmemG : ∀ r ∈ givenRuns E gsel, ∃ g ∈ a.givens, r.1 = g.node ∧ r.2.2 = E := by
    intro r hr
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
    exact ⟨g, h.gmem g hg, rfl, rfl⟩
  refine ⟨by simp [partOf], fun h0 => hE0 (h.ends 0 h0).symm, fun i => by cases i <;> rfl,
    fun i r hr => ?_, fun r hr => ?_, fun r hr i hi => ?_, fun i r hr => ?_, fun i r hr => ?_⟩
  · -- sub
    rw [h.runs]
    cases i with
    | cl =>
      rcases List.mem_append.mp hr with hr | hr
      · exact Or.inl hr
      · exact Or.inr (Or.inl hr)
    | dir => exact Or.inr (Or.inr (Or.inl hr))
    | wk j =>
      cases hw : walks[j]? with
      | none => simp [partBuilt, hw] at hr
      | some w =>
        rw [walk_get hw] at hr
        exact Or.inr (Or.inr (Or.inr ⟨w, List.mem_of_getElem? hw, hr⟩))
  · -- cover
    rcases (h.runs r).mp hr with hr | hr | hr | ⟨w, hw, hr⟩
    · exact ⟨.cl, List.mem_append_left _ hr⟩
    · exact ⟨.cl, List.mem_append_right _ hr⟩
    · exact ⟨.dir, hr⟩
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hw
      exact ⟨.wk j, by rw [walk_get hj]; exact hr⟩
  · -- own
    rcases (h.runs r).mp hr with hr' | hr' | hr' | ⟨w, hw, hr'⟩
    · obtain ⟨e, he, rfl⟩ := hmemE r hr'
      have := (h.ok.2.1 e he).1
      rcases hcl e.1 this with h0 | h1
      · simp only [chainRun] at hi; rw [h0] at hi; simp [partOf] at hi
      · simp only [chainRun] at hi; rw [h1] at hi; cases hi
        exact List.mem_append_left _ hr'
    · obtain ⟨g, hg, h1, -⟩ := hmemG r hr'
      rcases hcl g.node (h.ok.2.2 g hg) with h0 | h2
      · rw [h1, h0] at hi; simp [partOf] at hi
      · rw [h1, h2] at hi; cases hi
        exact List.mem_append_right _ hr'
    · rw [(h.dir r hr').1] at hi; simp [partOf] at hi
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hw
      rcases (wrun_nodes (h.wok w hw) (h.wE w hw) hr').1 with h0 | ⟨h1, h2, h3⟩
      · rw [h0] at hi; simp [partOf] at hi
      · rw [hwk j w hj _ h1 h2 h3] at hi; cases hi
        rw [walk_get hj]; exact hr'
  · -- src
    cases i with
    | cl =>
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨e, he, rfl⟩ := hmemE r hr
        exact hcl _ (h.ok.2.1 e he).1
      · obtain ⟨g, hg, h1, -⟩ := hmemG r hr
        rw [h1]; exact hcl _ (h.ok.2.2 g hg)
    | dir => exact Or.inl (h.dir r hr).1
    | wk j =>
      cases hw : walks[j]? with
      | none => simp [partBuilt, hw] at hr
      | some w =>
        rw [walk_get hw] at hr
        have hm := List.mem_of_getElem? hw
        rcases (wrun_nodes (h.wok w hm) (h.wE w hm) hr).1 with h0 | ⟨h1, h2, h3⟩
        · exact Or.inl h0
        · exact Or.inr (hwk j w hw _ h1 h2 h3)
  · -- dst
    cases i with
    | cl =>
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨e, he, rfl⟩ := hmemE r hr
        refine ⟨h.edge0 e he, ?_⟩
        rcases hcl _ (h.ok.2.1 e he).2.1 with h0 | h1
        · exact absurd h0 (h.edge0 e he)
        · exact Or.inr h1
      · obtain ⟨g, -, -, h2⟩ := hmemG r hr
        rw [h2]; exact ⟨hE0, Or.inl partOf_E⟩
    | dir => rw [(h.dir r hr).2]; exact ⟨hE0, Or.inl partOf_E⟩
    | wk j =>
      cases hw : walks[j]? with
      | none => simp [partBuilt, hw] at hr
      | some w =>
        rw [walk_get hw] at hr
        have hm := List.mem_of_getElem? hw
        have hok := h.wok w hm
        refine ⟨hok.ret r hr, ?_⟩
        rcases (wrun_nodes hok (h.wE w hm) hr).2 with h1 | ⟨h1, h2, h3⟩ | h1
        · exact Or.inl (hEn _ h1).1
        · exact Or.inr (hwk j w hw _ h1 h2 h3)
        · exact absurd h1 (hok.ret r hr)

/-- **The keys of the parts**: what the closure spells, the parts of a direct run, or what a walk
spells from `(root, 0)`. -/
theorem parts_spells (h : Parts a gsel E direct walks root Lr A)
    (hg : gsel = a.givens.filter sel) (k : Key) :
    A.Spells k ↔ (closedGraph a sel).Spells k ∨
      (∃ r ∈ direct, List.Forall₂ SegPat.Spells r.2.1 k) ∨
      ∃ w ∈ walks, WSem w.Ed Lr w.sel root 0 k := by
  rw [built_split (parts_split h)]
  subst hg
  have hgE : (∃ g ∈ a.givens, sel g = true) → E ∈ A.ends := fun ⟨g, hg, hs⟩ =>
    h.gEnd (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hg, hs⟩))
  have hE0 : E ≠ 0 := by have := h.ok.1; have := h.hE; omega
  have h0e : 0 ∉ A.ends := fun h0 => hE0 (h.ends 0 h0).symm
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | cl =>
      exact Or.inl ((built_spells (A := ⟨edgeRuns a ++ givenRuns E (a.givens.filter sel), A.ends⟩) h.ok h.hE rfl
        h.ends hgE k).mp hi)
    | dir =>
      refine Or.inr (Or.inl ((direct_spells (A := ⟨direct, A.ends⟩) ?_ h0e k).mp hi))
      intro r hr
      obtain ⟨h1, h2⟩ := h.dir r hr
      refine ⟨h1, by rw [h2]; exact hE0, by rw [h2]; exact h.dirEnd (List.ne_nil_of_mem hr),
        fun r' hr' => ?_⟩
      rw [(h.dir r' hr').1, h2]; exact hE0.symm
    | wk j =>
      cases hw : walks[j]? with
      | none =>
        simp only [partBuilt, hw, Option.map_none, Option.getD_none] at hi
        cases hi with
        | stop he => exact absurd he h0e
        | run hr => cases hr
      | some w =>
        rw [walk_get hw] at hi
        have hok := h.wok w (List.mem_of_getElem? hw)
        exact Or.inr (Or.inr ⟨w, List.mem_of_getElem? hw,
          (walk_from (B := ⟨w.runs, A.ends⟩) hok.runs hok.apart hok.closed hok.root k).mp hi⟩)
  · rintro (hk | hk | ⟨w, hw, hk⟩)
    · exact ⟨.cl, (built_spells (A := ⟨edgeRuns a ++ givenRuns E (a.givens.filter sel), A.ends⟩) h.ok h.hE rfl
        h.ends hgE k).mpr hk⟩
    · refine ⟨.dir, (direct_spells (A := ⟨direct, A.ends⟩) ?_ h0e k).mpr hk⟩
      intro r hr
      obtain ⟨h1, h2⟩ := h.dir r hr
      refine ⟨h1, by rw [h2]; exact hE0, by rw [h2]; exact h.dirEnd (List.ne_nil_of_mem hr),
        fun r' hr' => ?_⟩
      rw [(h.dir r' hr').1, h2]; exact hE0.symm
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hw
      have hok := h.wok w hw
      refine ⟨.wk j, ?_⟩
      rw [walk_get hj]
      exact (walk_from (B := ⟨w.runs, A.ends⟩) hok.runs hok.apart hok.closed hok.root k).mpr hk

end Parts

end Lemma.Link.QueryGraphKnown
