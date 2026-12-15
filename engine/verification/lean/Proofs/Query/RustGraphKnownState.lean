module
public import Proofs.Query.RustGraphKnownSiteOpen

/-! Part C6b of goal 5: the state of the builder of `reach_graph` and `known_graph` between two
steps (`PState`): what it stands for, in parts (`Parts`), with the end node `E` (the node of the
key `(NODE_END, 0, 0)`, or the next node while there is none), the walks below its nodes and the
nodes of the contexts no suffix. A walk part keeps what it is when the ends change from none to an
end node that is none of its nodes (`wPartOk_ends`): with no end, no label of the walk is taken
(`WClosed.fin`). The steps: the end node (`end_step`), a chain to it (`chain_step`), and a site
walk from node 0 (`walk_step`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraphKnown

open Lemma.Ir Lemma.Ir.Closure Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec
  Lemma.Link.QueryTable Lemma.Link.QueryGraph

/-! ## A walk part when the ends change -/

section Transport

variable {Ed : Nat → eval.heap.Seg → Nat → Prop} {Lr : Nat} {sel : Nat → Nat → Prop}
  {Mk Nk : Nat → Nat → Nat → Prop}

/-- With no label taken, the runs of a walk do not depend on the ends. -/
theorem wrun_ends_iff {en en' : Nat → Prop}
    (hnf : ∀ d r x (l : Usize) f, Mk d r x → Ed d (.Label l) f → sel d l.val → False)
    (q : BRun) : WRun Ed Lr sel Mk Nk en q ↔ WRun Ed Lr sel Mk Nk en' q := by
  constructor
  · intro h
    cases h with
    | app hx he hy => exact .app hx he hy
    | fin hx he hs _ => exact (hnf _ _ _ _ _ hx he hs).elim
    | lab hx he hr ha => exact .lab hx he hr ha
    | pos hx he hr ha hy => exact .pos hx he hr ha hy
  · intro h
    cases h with
    | app hx he hy => exact .app hx he hy
    | fin hx he hs _ => exact (hnf _ _ _ _ _ hx he hs).elim
    | lab hx he hr ha => exact .lab hx he hr ha
    | pos hx he hr ha hy => exact .pos hx he hr ha hy

/-- **A walk part keeps what it is** when the ends are the same, or when there was no end and the
new ends are none of its nodes. -/
theorem wPartOk_ends {root : Nat} {A A' : Built} {w : WPart} (h : WPartOk root Lr A w)
    (hE : (∀ e, e ∈ A'.ends ↔ e ∈ A.ends) ∨
      (A.ends = [] ∧ ∀ e ∈ A'.ends, (∀ d r, ¬ w.Mk d r e) ∧ ∀ x l, ¬ w.Nk x l e)) :
    WPartOk root Lr A' w := by
  rcases hE with hE | ⟨h0, hE⟩
  · have hf : (· ∈ A'.ends) = (· ∈ A.ends) := funext fun e => propext (hE e)
    obtain ⟨hr, ha, hc, h1, h2, h3, h4⟩ := h
    refine ⟨?_, ?_, ?_, h1, h2, h3, h4⟩
    · rw [hf]; exact hr
    · rw [hf]
      exact ⟨ha.mk_fun, ha.mk_inj, ha.nk_fun, ha.nk_inj, ha.nk_mk, ha.en_mk, ha.en_nk,
        fun e he => (hE e).mpr (ha.en_end e he), fun d r x hx hin => ha.mk_end d r x hx ((hE x).mp hin),
        fun x l a hx hin => ha.nk_end x l a hx ((hE a).mp hin)⟩
    · rw [hf]; exact hc
  · have hnf : ∀ d r x (l : Usize) f, w.Mk d r x → w.Ed d (.Label l) f → w.sel d l.val → False := by
      intro d r x l f hx he hs
      obtain ⟨e, he'⟩ := h.closed.fin d r x l f hx he hs
      have : e ∈ A.ends := he'
      rw [h0] at this
      cases this
    refine ⟨fun q => (h.runs q).trans (wrun_ends_iff hnf q),
      ⟨h.apart.mk_fun, h.apart.mk_inj, h.apart.nk_fun, h.apart.nk_inj, h.apart.nk_mk,
        fun e d r he => (hE e he).1 d r, fun e x l he => (hE e he).2 x l, fun e he => he,
        fun d r x hx hin => (hE x hin).1 d r hx, fun x l a hx hin => (hE a hin).2 x l hx⟩,
      ⟨h.closed.app, h.closed.row, fun d r x l f hx he hs => (hnf d r x l f hx he hs).elim⟩,
      h.root, h.mkn, h.nk, h.ret⟩

end Transport

/-! ## The state -/

/-- **The state of the builder of `reach_graph` and `known_graph`**: it stands for `A`, which is
in parts with the end node `E`; the walks are below its nodes; `E` is the end node and the one end,
or there is no end node, no end and `E` is the next node; the nodes of the contexts are nodes and
no suffix. -/
structure PState (a : AClosed) (gsel : List AGiven) (direct : List BRun) (walks : List WPart)
    (root Lr : Nat) (b : eval.query.graph.GraphBuilder) (A : Built) (E : Nat) : Prop where
  rep : BuilderRep b A
  parts : Parts a gsel E direct walks root Lr A
  whi : ∀ w ∈ walks, w.hi ≤ b.nodes.val
  endc : (EN b E ∧ A.ends = [E]) ∨ (keyGet b.keys 1 0 0 = none ∧ A.ends = [] ∧ E = b.nodes.val)
  ctx : ∀ k < a.nodes, k < b.nodes.val ∧ ¬ IsSuffix b k

/-- The sizes of a builder, with one more node and key while it has no end node. -/
structure Sz (b : eval.query.graph.GraphBuilder) (N : Nat) : Prop where
  nodes : b.nodes.val + ne b ≤ N
  keys : b.keys.entries.val.length + ne b ≤ N
  pats : b.pats.val.length ≤ N
  edges : b.edges.val.length ≤ N

theorem Sz.mono {b : eval.query.graph.GraphBuilder} {N N' : Nat} (h : Sz b N) (hN : N ≤ N') :
    Sz b N' :=
  ⟨by have := h.nodes; omega, by have := h.keys; omega, by have := h.pats; omega,
    by have := h.edges; omega⟩

section State

variable {a : AClosed} {gsel : List AGiven} {direct : List BRun} {walks : List WPart}
  {root Lr : Nat} {b : eval.query.graph.GraphBuilder} {A : Built} {E : Nat}

theorem PState.ends_le (I : PState a gsel direct walks root Lr b A E) : A.ends.length ≤ 1 := by
  rcases I.endc with ⟨-, h⟩ | ⟨-, h, -⟩ <;> rw [h] <;> simp

theorem PState.E_ne0 (I : PState a gsel direct walks root Lr b A E) : E ≠ 0 := by
  have := I.parts.ok.1; have := I.parts.hE; omega

theorem PState.zero (I : PState a gsel direct walks root Lr b A E) :
    0 < b.nodes.val ∧ ¬ IsSuffix b 0 := I.ctx 0 I.parts.ok.1

theorem PState.E_le (I : PState a gsel direct walks root Lr b A E) : E ≤ b.nodes.val := by
  rcases I.endc with ⟨h, -⟩ | ⟨-, -, h⟩
  · exact le_of_lt (I.rep.keys_lt 1 0 0 E h)
  · omega

/-- **The state of the builder after `contexts`.** -/
theorem pstate_init (hok : a.GraphOK) (h0 : ∀ e ∈ a.edges, e.2.2 ≠ 0)
    (hb : CtxBuilt a a.edges b) :
    PState a [] [] [] root Lr b ⟨edgeRuns a, []⟩ b.nodes.val := by
  have hab : a.nodes ≤ b.nodes.val := by
    have := (hb.ctx (a.nodes - 1) (by have := hok.1; omega)).1; omega
  refine ⟨hb.rep, ⟨fun r => ?_, hok, h0, fun n hn => (by cases hn), hab, fun r hr => (by cases hr),
    fun h => absurd rfl h, fun g hg => (by cases hg), fun h => absurd rfl h, fun w hw => (by cases hw),
    fun w hw => (by cases hw), fun w hw => (by cases hw), List.Pairwise.nil⟩,
    fun w hw => (by cases hw), Or.inr ⟨hb.noEnd 0 0, rfl, rfl⟩, hb.ctx⟩
  simp [givenRuns]

/-- **The end node**: `E`, now the end node and the one end. -/
theorem end_step (I : PState a gsel direct walks root Lr b A E)
    (hroom : b.nodes.val + 1 ≤ Usize.max ∧ b.keys.entries.val.length + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.end_node b ⦃ r =>
      r.1.val = E ∧ PState a gsel direct walks root Lr r.2 ⟨A.runs, [E]⟩ E ∧ EN r.2 E ∧
      r.2.nodes.val + ne r.2 = b.nodes.val + ne b ∧
      r.2.keys.entries.val.length + ne r.2 = b.keys.entries.val.length + ne b ∧
      r.2.pats = b.pats ∧ r.2.edges = b.edges ∧
      (∀ x c d, ¬ (1 = x ∧ 0 = c ∧ 0 = d) → keyGet r.2.keys x c d = keyGet b.keys x c d) ⦄ := by
  have hel := I.ends_le
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  have hspec := end_node_spec I.rep hroom.1 hroom.2 (by omega)
  have hwh := end_node_which I.rep hroom.1 hroom.2 (by omega)
  have hcnt := end_node_count I.rep hroom.1 hroom.2 (by omega)
  obtain ⟨r, hr, hrep, hlt, hns, hkn, hko, hS, hn1, hn2, hkl, hp, he⟩ := spec_imp_exists hspec
  rw [hr, spec_ok] at hwh hcnt
  rw [hr, spec_ok]
  have hrE : r.1.val = E := by
    rcases I.endc with ⟨hE, -⟩ | ⟨hE, -, rfl⟩
    · exact hwh.1 E hE
    · exact hwh.2 hE
  have hends : (if r.1.val ∈ A.ends then A.ends else A.ends ++ [r.1.val]) = [E] := by
    rcases I.endc with ⟨-, h⟩ | ⟨-, h, -⟩ <;> rw [h, hrE] <;> simp
  rw [hends] at hrep
  have hEN : EN r.2 E := by unfold EN; rw [hkn, hrE]
  have P := I.parts
  have hEw : ∀ w ∈ walks, ∀ e ∈ [E], (∀ d r, ¬ w.Mk d r e) ∧ ∀ x l, ¬ w.Nk x l e := by
    intro w hw e he
    simp only [List.mem_singleton] at he
    subst he
    exact ⟨fun d r hx => (P.wE w hw).1 d r _ hx rfl, fun x l hx => (P.wE w hw).2 x l _ hx rfl⟩
  have hwok : ∀ w ∈ walks, WPartOk root Lr ⟨A.runs, [E]⟩ w := by
    intro w hw
    refine wPartOk_ends (P.wok w hw) ?_
    rcases I.endc with ⟨-, h⟩ | ⟨-, h, -⟩
    · exact Or.inl (fun e => by rw [h])
    · exact Or.inr ⟨h, hEw w hw⟩
  refine ⟨hrE, ⟨hrep, ⟨P.runs, P.ok, P.edge0, fun n hn => by simpa using hn, P.hE, P.dir,
    fun _ => by simp, P.gmem, fun _ => by simp, hwok, P.wlo, P.wE, P.wdisj⟩,
    fun w hw => le_trans (I.whi w hw) hn1, Or.inl ⟨hEN, rfl⟩, fun k hk => ?_⟩, hEN, hcnt.1,
    hcnt.2, hp, he, hko⟩
  obtain ⟨h1, h2⟩ := I.ctx k hk
  exact ⟨by omega, (hS k h1).not.mpr h2⟩

/-- **A chain to the end node**: the builder stands for one more run, of the parts of `κ` from
`fr` to `E`, in the parts `hP` says. -/
theorem chain_step_budget (I : PState a gsel direct walks root Lr b A E) (hEN : EN b E)
    {gsel' : List AGiven} {direct' : List BRun} {fr dst : Usize} (hdst : dst.val = E)
    (segs : Slice eval.heap.Seg) {κ : Key} (hκ : List.Forall₂ SegRep segs.val κ) (hne : κ ≠ [])
    (hfr : fr.val < a.nodes)
    (hP : Parts a gsel' E direct' walks root Lr ⟨A.runs ++ [(fr.val, κ.map SegPat.ofSegment, E)],
      A.ends⟩)
    (n : Nat) (credit : suffixGrowth A κ E 0 + 1 ≤ n)
    (hroom : b.nodes.val + n ≤ Usize.max ∧
      b.keys.entries.val.length + n + 2 ≤ Usize.max ∧
      b.pats.val.length + n + 2 ≤ Usize.max ∧ b.edges.val.length + n + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.chain_to b fr segs dst ⦃ b' =>
      PState a gsel' direct' walks root Lr b'
        ⟨A.runs ++ [(fr.val, κ.map SegPat.ofSegment, E)], A.ends⟩ E ∧ EN b' E ∧
      b.nodes.val ≤ b'.nodes.val ∧ b'.nodes.val ≤ b.nodes.val + n ∧
      b'.keys.entries.val.length ≤ b.keys.entries.val.length + n ∧
      b'.pats.val.length ≤ b.pats.val.length + n ∧
      b'.edges.val.length ≤ b.edges.val.length + n ∧
      (∀ x c d, x ≠ 0 → keyGet b'.keys x c d = keyGet b.keys x c d) ⦄ := by
  have hEl : E < b.nodes.val := I.rep.keys_lt 1 0 0 E hEN
  have hEs : ¬ IsSuffix b E := I.rep.keys_apart 1 0 0 E hEN (by omega)
  obtain ⟨hf1, hf2⟩ := I.ctx fr.val hfr
  have paid : suffixGrowth A κ dst.val 0 + 1 ≤ n := hdst ▸ credit
  obtain ⟨rn, rk, rp, re⟩ := hroom
  refine spec_mono (chain_to_charged_spec I.rep segs hκ hne hf1 hf2 (by omega)
    (by rw [hdst]; exact hEs) ⟨by omega, by omega, by omega, by omega⟩) ?_
  rintro b' ⟨hrep, hS, hk, hn1, hn2, hkl, hp, he⟩
  rw [hdst] at hrep
  have hEN' : EN b' E := by unfold EN; rw [hk 1 0 0 (by omega)]; exact hEN
  refine ⟨⟨hrep, hP, fun w hw => le_trans (I.whi w hw) hn1, Or.inl ⟨hEN', ?_⟩, fun k hk' => ?_⟩,
    hEN', hn1, by omega, by omega, by omega, by omega, hk⟩
  · rcases I.endc with ⟨-, h⟩ | ⟨h, -, -⟩
    · exact h
    · unfold EN at hEN; rw [h] at hEN; cases hEN
  · obtain ⟨h1, h2⟩ := I.ctx k hk'
    exact ⟨by omega, (hS k h1).not.mpr h2⟩

theorem chain_step (I : PState a gsel direct walks root Lr b A E) (hEN : EN b E)
    {gsel' : List AGiven} {direct' : List BRun} {fr dst : Usize} (hdst : dst.val = E)
    (segs : Slice eval.heap.Seg) {κ : Key} (hκ : List.Forall₂ SegRep segs.val κ) (hne : κ ≠ [])
    (hfr : fr.val < a.nodes)
    (hP : Parts a gsel' E direct' walks root Lr ⟨A.runs ++ [(fr.val, κ.map SegPat.ofSegment, E)],
      A.ends⟩)
    (hroom : b.nodes.val + κ.length ≤ Usize.max ∧
      b.keys.entries.val.length + κ.length + 2 ≤ Usize.max ∧
      b.pats.val.length + κ.length + 2 ≤ Usize.max ∧ b.edges.val.length + κ.length + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.chain_to b fr segs dst ⦃ b' =>
      PState a gsel' direct' walks root Lr b'
        ⟨A.runs ++ [(fr.val, κ.map SegPat.ofSegment, E)], A.ends⟩ E ∧ EN b' E ∧
      b.nodes.val ≤ b'.nodes.val ∧ b'.nodes.val ≤ b.nodes.val + κ.length ∧
      b'.keys.entries.val.length ≤ b.keys.entries.val.length + κ.length ∧
      b'.pats.val.length ≤ b.pats.val.length + κ.length ∧
      b'.edges.val.length ≤ b.edges.val.length + κ.length ∧
      (∀ x c d, x ≠ 0 → keyGet b'.keys x c d = keyGet b.keys x c d) ⦄ := by
  have len := suffixGrowth_length A κ E
  have pos := List.length_pos_iff.mpr hne
  exact chain_step_budget I hEN hdst segs hκ hne hfr hP κ.length (by omega) hroom

/-- The parts with the run of one more `given` to the end node. -/
theorem parts_add_given (h : Parts a gsel E direct walks root Lr A) {g : AGiven}
    (hg : g ∈ a.givens) (hEe : E ∈ A.ends) :
    Parts a (gsel ++ [g]) E direct walks root Lr
      ⟨A.runs ++ [(g.node, (ownKey g).map SegPat.ofSegment, E)], A.ends⟩ := by
  refine ⟨fun r => ?_, h.ok, h.edge0, h.ends, h.hE, h.dir, h.dirEnd, fun g' hg' => ?_,
    fun _ => hEe, fun w hw => wPartOk_ends (h.wok w hw) (Or.inl fun _ => Iff.rfl), h.wlo, h.wE,
    h.wdisj⟩
  · have hg : givenRuns E (gsel ++ [g]) =
        givenRuns E gsel ++ [(g.node, (ownKey g).map SegPat.ofSegment, E)] := by
      simp [givenRuns, chainRun]
    rw [hg]
    simp only [List.mem_append, List.mem_singleton]
    rw [h.runs]
    generalize (∃ w ∈ walks, _ ∈ w.runs) = X
    tauto
  · rcases List.mem_append.mp hg' with hg' | hg'
    · exact h.gmem g' hg'
    · rw [List.mem_singleton.mp hg']; exact hg

/-- The parts with one more run from the start to the end node. -/
theorem parts_add_direct (h : Parts a gsel E direct walks root Lr A) {r : BRun}
    (h0 : r.1 = 0) (hE : r.2.2 = E) (hEe : E ∈ A.ends) :
    Parts a gsel E (direct ++ [r]) walks root Lr ⟨A.runs ++ [r], A.ends⟩ := by
  refine ⟨fun r' => ?_, h.ok, h.edge0, h.ends, h.hE, fun r' hr' => ?_, fun _ => hEe, h.gmem,
    h.gEnd, fun w hw => wPartOk_ends (h.wok w hw) (Or.inl fun _ => Iff.rfl), h.wlo, h.wE, h.wdisj⟩
  · simp only [List.mem_append, List.mem_singleton]
    rw [h.runs]
    generalize (∃ w ∈ walks, _ ∈ w.runs) = X
    tauto
  · rcases List.mem_append.mp hr' with hr' | hr'
    · exact h.dir r' hr'
    · rw [List.mem_singleton.mp hr']; exact ⟨h0, hE⟩

/-- What the start of a walk from node 0 needs of the state. -/
theorem PState.wstart (I : PState a gsel direct walks root Lr b A E) : WStart b A 0 := by
  have hE0 := I.E_ne0
  refine ⟨I.rep, I.zero.1, I.zero.2, fun h0 => ?_, fun e he => ?_⟩
  · rcases I.endc with ⟨-, h⟩ | ⟨-, h, -⟩ <;> rw [h] at h0
    · simp only [List.mem_singleton] at h0; exact hE0 h0.symm
    · cases h0
  · rcases I.endc with ⟨hE, h⟩ | ⟨h, -, -⟩
    · have := en_fun' he hE
      subst this
      exact ⟨by rw [h]; simp, hE0⟩
    · unfold EN at he; rw [h] at he; cases he

/-- **A site walk from node 0**: one more walk part, its nodes the new ones. -/
theorem walk_step (I : PState a gsel direct walks root Lr b A E)
    {Ew : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))} {lv : alloc.vec.Vec Bool}
    {sel : Nat → Nat → Prop} {dn : Nat → Nat}
    (hdn : ∀ d n f, Ed Ew lv d (.Application n) f → dn f < dn d) {b' : eval.query.graph.GraphBuilder}
    {maxRows : Nat} (hW : WalkOut b A 0 root Ew lv Lr maxRows sel b') :
    ∃ w Es E', PState a gsel direct (walks ++ [w]) root Lr b' ⟨A.runs ++ w.runs, Es⟩ E' ∧
      w.Ed = Ed Ew lv ∧ w.sel = sel ∧ (EN b E → E' = E) ∧
      b.nodes.val ≤ b'.nodes.val ∧
      b'.nodes.val + ne b' ≤ b.nodes.val + ne b + 2 * wsum Ew (box Ew maxRows) ∧
      b'.keys.entries.val.length + ne b' ≤ b.keys.entries.val.length + ne b ∧
      b'.edges.val.length ≤ b.edges.val.length + 3 * wsum Ew (box Ew maxRows) ∧
      b'.pats.val.length ≤ b.pats.val.length + 3 * wsum Ew (box Ew maxRows) := by
  have P := I.parts
  have hE0 := I.E_ne0
  have hA0 : ∀ e ∈ A.ends, EN b e := by
    intro e he
    rcases I.endc with ⟨hE, h⟩ | ⟨-, h, -⟩ <;> rw [h] at he
    · simp only [List.mem_singleton] at he; rw [he]; exact hE
    · cases he
  obtain ⟨w, Es, hrep, hok, hEd, hsel, hlo, hhi, hle, hEs, hEsm, hkeys, hen0, henl, hs1, hs2, hs3,
    hs4⟩ := walk_part hdn hA0 hW
  have hS : ∀ k, IsSuffix b' k ↔ IsSuffix b k := by
    intro k
    unfold IsSuffix
    constructor
    · rintro ⟨x, c, h1⟩; exact ⟨x, c, by rw [← hkeys 0 x c (by omega)]; exact h1⟩
    · rintro ⟨x, c, h1⟩; exact ⟨x, c, by rw [hkeys 0 x c (by omega)]; exact h1⟩
  have hctx : ∀ k < a.nodes, k < b'.nodes.val ∧ ¬ IsSuffix b' k := fun k hk =>
    ⟨by have := (I.ctx k hk).1; omega, (hS k).not.mpr (I.ctx k hk).2⟩
  have hwhi : ∀ w' ∈ walks ++ [w], w'.hi ≤ b'.nodes.val := by
    intro w' hw'
    rcases List.mem_append.mp hw' with hw' | hw'
    · exact le_trans (I.whi w' hw') hle
    · rw [List.mem_singleton.mp hw', hhi]
  have hruns : ∀ r, r ∈ A.runs ++ w.runs ↔ r ∈ edgeRuns a ∨ r ∈ givenRuns E gsel ∨ r ∈ direct ∨
      ∃ w' ∈ walks ++ [w], r ∈ w'.runs := by
    intro r
    rw [List.mem_append, P.runs]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ((h | h | h | ⟨w', hw', h⟩) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨w', Or.inl hw', h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨w, Or.inr rfl, h⟩))
    · rintro (h | h | h | ⟨w', hw' | hw', h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨w', hw', h⟩)))
      · subst hw'; exact Or.inr h
  have hdisj : (walks ++ [w]).Pairwise fun w w' => w.hi ≤ w'.lo ∨ w'.hi ≤ w.lo := by
    refine List.pairwise_append.mpr ⟨P.wdisj, List.pairwise_singleton _ _, fun w1 h1 w2 h2 => ?_⟩
    rw [List.mem_singleton.mp h2, hlo]
    exact Or.inl (I.whi w1 h1)
  -- the old walks' nodes are below the nodes before
  have hold : ∀ w' ∈ walks, ∀ e, b.nodes.val ≤ e → (∀ d r, ¬ w'.Mk d r e) ∧ ∀ x l, ¬ w'.Nk x l e := by
    intro w' hw' e he
    have hok' := P.wok w' hw'
    have hhi' := I.whi w' hw'
    refine ⟨fun d r hx => ?_, fun x l hx => ?_⟩
    · rcases hok'.mkn d r e hx with h | ⟨-, h⟩
      · have := I.zero.1; omega
      · omega
    · have := (hok'.nk x l e hx).2; omega
  -- the new walk's nodes are at least the nodes before, or node 0
  have hnew : ∀ e, e ≠ 0 → e < b.nodes.val → (∀ d r, ¬ w.Mk d r e) ∧ ∀ x l, ¬ w.Nk x l e := by
    intro e h0 he
    refine ⟨fun d r hx => ?_, fun x l hx => ?_⟩
    · rcases hok.mkn d r e hx with h | ⟨h, -⟩
      · exact h0 h
      · omega
    · have := (hok.nk x l e hx).1; omega
  rcases I.endc with ⟨hEN, hAe⟩ | ⟨hnone, hAe, hEb⟩
  · -- the end node was there: it stays the one end
    have hEs' : Es = [E] := by
      rcases hEs with h | ⟨e, he1, he2, -⟩
      · rw [h, hAe]
      · exact absurd (by rw [en_fun' he1 (hen0 E hEN), hAe]; simp) he2
    have hEl : E < b.nodes.val := I.rep.keys_lt 1 0 0 E hEN
    refine ⟨w, Es, E, ⟨hrep, ⟨hruns, P.ok, P.edge0, fun n hn => by rw [hEs'] at hn; simpa using hn,
      P.hE, P.dir, fun _ => by rw [hEs']; simp, P.gmem, fun _ => by rw [hEs']; simp,
      fun w' hw' => ?_, fun w' hw' => ?_, fun w' hw' => ?_, hdisj⟩, hwhi,
      Or.inl ⟨hen0 E hEN, hEs'⟩, hctx⟩, hEd, hsel, fun _ => rfl, hle, hs1, hs2, hs3, hs4⟩
    · rcases List.mem_append.mp hw' with hw' | hw'
      · exact wPartOk_ends (P.wok w' hw') (Or.inl fun e => by rw [hEs', hAe])
      · rw [List.mem_singleton.mp hw']; exact hok
    · rcases List.mem_append.mp hw' with hw' | hw'
      · exact P.wlo w' hw'
      · rw [List.mem_singleton.mp hw', hlo]; have := P.hE; omega
    · rcases List.mem_append.mp hw' with hw' | hw'
      · exact P.wE w' hw'
      · rw [List.mem_singleton.mp hw']
        obtain ⟨h1, h2⟩ := hnew E hE0 hEl
        exact ⟨fun d r x hx hxE => h1 d r (hxE ▸ hx), fun x l n hn hnE => h2 x l (hnE ▸ hn)⟩
  · -- no end node before: no direct run and no `given` selected
    have hdir : direct = [] := by
      by_contra h; have := P.dirEnd h; rw [hAe] at this; cases this
    have hgs : gsel = [] := by
      by_contra h; have := P.gEnd h; rw [hAe] at this; cases this
    subst hdir hgs
    have hruns' : ∀ E', ∀ r, r ∈ A.runs ++ w.runs ↔ r ∈ edgeRuns a ∨ r ∈ givenRuns E' [] ∨ r ∈ [] ∨
        ∃ w' ∈ walks ++ [w], r ∈ w'.runs := by
      intro E' r; rw [hruns r]; simp [givenRuns]
    have hnoEN : ∀ e, ¬ EN b e := fun e he => by unfold EN at he; rw [hnone] at he; cases he
    rcases hEs with hEs | ⟨e, he1, -, hEs⟩
    · -- still no end
      rw [hAe] at hEs
      have hnone' : keyGet b'.keys 1 0 0 = none := by
        cases h : keyGet b'.keys 1 0 0 with
        | none => rfl
        | some e => exact absurd ((hEsm e).mpr h) (by rw [hEs]; simp)
      refine ⟨w, Es, b'.nodes.val, ⟨hrep, ⟨hruns' _, P.ok, P.edge0, fun n hn => (by rw [hEs] at hn; cases hn),
        by have := P.hE; omega, fun r hr => (by cases hr), fun h => absurd rfl h, fun g hg => (by cases hg),
        fun h => absurd rfl h, fun w' hw' => ?_, fun w' hw' => ?_, fun w' hw' => ?_, hdisj⟩, hwhi,
        Or.inr ⟨hnone', hEs, rfl⟩, hctx⟩, hEd, hsel, fun h => absurd h (hnoEN E), hle, hs1, hs2, hs3,
        hs4⟩
      · rcases List.mem_append.mp hw' with hw' | hw'
        · exact wPartOk_ends (P.wok w' hw') (Or.inl fun e => by rw [hEs, hAe])
        · rw [List.mem_singleton.mp hw']; exact hok
      · rcases List.mem_append.mp hw' with hw' | hw'
        · exact P.wlo w' hw'
        · rw [List.mem_singleton.mp hw', hlo]; have := P.hE; omega
      · rcases List.mem_append.mp hw' with hw' | hw'
        · obtain ⟨h1, h2⟩ := hold w' hw' b'.nodes.val hle
          exact ⟨fun d r x hx hxE => h1 d r (hxE ▸ hx), fun x l n hn hnE => h2 x l (hnE ▸ hn)⟩
        · rw [List.mem_singleton.mp hw']
          refine ⟨fun d r x hx hxE => ?_, fun x l n hn hnE => ?_⟩
          · rcases hok.mkn d r x hx with h | ⟨-, h⟩
            · have := hctx 0 P.ok.1; omega
            · rw [hhi] at h; omega
          · have := (hok.nk x l n hn).2; rw [hhi] at this; omega
    · -- the walk made the end node `e`
      rw [hAe] at hEs
      simp only [List.nil_append] at hEs
      have he2 : b.nodes.val ≤ e := (henl e he1).resolve_left (hnoEN e)
      have heEs : e ∈ Es := by rw [hEs]; simp
      refine ⟨w, Es, e, ⟨hrep, ⟨hruns' _, P.ok, P.edge0, fun n hn => by rw [hEs] at hn; simpa using hn,
        by have := P.hE; omega, fun r hr => (by cases hr), fun h => absurd rfl h, fun g hg => (by cases hg),
        fun h => absurd rfl h, fun w' hw' => ?_, fun w' hw' => ?_, fun w' hw' => ?_, hdisj⟩, hwhi,
        Or.inl ⟨he1, hEs⟩, hctx⟩, hEd, hsel, fun h => absurd h (hnoEN E), hle, hs1, hs2, hs3, hs4⟩
      · rcases List.mem_append.mp hw' with hw' | hw'
        · refine wPartOk_ends (P.wok w' hw') (Or.inr ⟨hAe, fun e' he' => ?_⟩)
          rw [hEs, List.mem_singleton] at he'
          subst he'
          exact hold w' hw' _ he2
        · rw [List.mem_singleton.mp hw']; exact hok
      · rcases List.mem_append.mp hw' with hw' | hw'
        · exact P.wlo w' hw'
        · rw [List.mem_singleton.mp hw', hlo]; have := P.hE; omega
      · rcases List.mem_append.mp hw' with hw' | hw'
        · obtain ⟨h1, h2⟩ := hold w' hw' e he2
          exact ⟨fun d r x hx hxE => h1 d r (hxE ▸ hx), fun x l n hn hnE => h2 x l (hnE ▸ hn)⟩
        · rw [List.mem_singleton.mp hw']
          exact ⟨fun d r x hx hxE => hok.apart.en_mk e d r heEs (hxE ▸ hx),
            fun x l n hn hnE => hok.apart.en_nk e x l heEs (hnE ▸ hn)⟩

theorem ne_of_EN {e : Nat} (h : EN b e) : ne b = 0 := by unfold ne; unfold EN at h; rw [h]; simp

/-- The sizes after the end node. -/
theorem Sz.end {b' : eval.query.graph.GraphBuilder} {N : Nat} (h : Sz b N)
    (h1 : b'.nodes.val + ne b' = b.nodes.val + ne b)
    (h2 : b'.keys.entries.val.length + ne b' = b.keys.entries.val.length + ne b)
    (h3 : b'.pats = b.pats) (h4 : b'.edges = b.edges) : Sz b' N :=
  ⟨by have := h.nodes; omega, by have := h.keys; omega, by rw [h3]; exact h.pats,
    by rw [h4]; exact h.edges⟩

/-- The sizes after a chain of `κ`. -/
theorem Sz.chain {b' : eval.query.graph.GraphBuilder} {N n : Nat} (h : Sz b N) {e : Nat}
    (hEN : EN b' e) (h1 : b'.nodes.val ≤ b.nodes.val + n)
    (h2 : b'.keys.entries.val.length ≤ b.keys.entries.val.length + n)
    (h3 : b'.pats.val.length ≤ b.pats.val.length + n)
    (h4 : b'.edges.val.length ≤ b.edges.val.length + n) : Sz b' (N + n) := by
  have := ne_of_EN hEN
  exact ⟨by have := h.nodes; omega, by have := h.keys; omega, by have := h.pats; omega,
    by have := h.edges; omega⟩

/-- **A direct run**: the end node, then the chain of `κ` from the start to it. -/
theorem direct_step (I : PState a gsel direct walks root Lr b A E) {N : Nat} (hSz : Sz b N)
    (segs : Slice eval.heap.Seg) {κ : Key} (hκ : List.Forall₂ SegRep segs.val κ) (hne : κ ≠ [])
    (hroom : N + κ.length + 3 ≤ Usize.max) :
    (do
      let r ← eval.query.graph.GraphBuilder.end_node b
      eval.query.graph.GraphBuilder.chain_to r.2 0#usize segs r.1) ⦃ b' =>
      PState a gsel (direct ++ [(0, κ.map SegPat.ofSegment, E)]) walks root Lr b'
        ⟨A.runs ++ [(0, κ.map SegPat.ofSegment, E)], [E]⟩ E ∧ Sz b' (N + κ.length) ⦄ := by
  have hn := hSz.nodes
  have hk := hSz.keys
  have hp := hSz.pats
  have he := hSz.edges
  refine spec_bind (end_step I ⟨by omega, by omega⟩) ?_
  rintro ⟨e, b1⟩ ⟨hE, I1, hEN, h1, h2, h3, h4, -⟩
  dsimp only at hE I1 hEN h1 h2 h3 h4 ⊢
  have hS1 : Sz b1 N := hSz.end h1 h2 h3 h4
  have hP := parts_add_direct I1.parts (r := (0, κ.map SegPat.ofSegment, E)) rfl rfl (by simp)
  have hne1 := ne_of_EN hEN
  have := hS1.nodes; have := hS1.keys; have := hS1.pats; have := hS1.edges
  refine spec_mono (chain_step I1 hEN (fr := 0#usize) hE segs hκ hne I1.parts.ok.1 hP
    ⟨by omega, by omega, by omega, by omega⟩) ?_
  rintro b' ⟨I2, hEN2, -, h5, h6, h7, h8, -⟩
  exact ⟨I2, hS1.chain hEN2 h5 h6 h7 h8⟩

/-- `direct_step` followed by more. -/
theorem direct_step_k (I : PState a gsel direct walks root Lr b A E) {N : Nat} (hSz : Sz b N)
    (segs : Slice eval.heap.Seg) {κ : Key} (hκ : List.Forall₂ SegRep segs.val κ) (hne : κ ≠ [])
    (hroom : N + κ.length + 3 ≤ Usize.max) {β : Type} {k : eval.query.graph.GraphBuilder → Result β}
    {Q : β → Prop}
    (hk : ∀ b', PState a gsel (direct ++ [(0, κ.map SegPat.ofSegment, E)]) walks root Lr b'
        ⟨A.runs ++ [(0, κ.map SegPat.ofSegment, E)], [E]⟩ E ∧ Sz b' (N + κ.length) → k b' ⦃ Q ⦄) :
    (do
      let r ← eval.query.graph.GraphBuilder.end_node b
      let b' ← eval.query.graph.GraphBuilder.chain_to r.2 0#usize segs r.1
      k b') ⦃ Q ⦄ := by
  have hn := hSz.nodes
  have hkk := hSz.keys
  have hp := hSz.pats
  have he := hSz.edges
  refine spec_bind (end_step I ⟨by omega, by omega⟩) ?_
  rintro ⟨e, b1⟩ ⟨hE, I1, hEN, h1, h2, h3, h4, -⟩
  dsimp only at hE I1 hEN h1 h2 h3 h4 ⊢
  have hS1 : Sz b1 N := hSz.end h1 h2 h3 h4
  have hP := parts_add_direct I1.parts (r := (0, κ.map SegPat.ofSegment, E)) rfl rfl (by simp)
  have := hS1.nodes; have := hS1.keys; have := hS1.pats; have := hS1.edges
  refine spec_bind (chain_step I1 hEN (fr := 0#usize) hE segs hκ hne I1.parts.ok.1 hP
    ⟨by omega, by omega, by omega, by omega⟩) ?_
  rintro b' ⟨I2, hEN2, -, h5, h6, h7, h8, -⟩
  exact hk b' ⟨I2, hS1.chain hEN2 h5 h6 h7 h8⟩

end State

end Lemma.Link.QueryGraphKnown
