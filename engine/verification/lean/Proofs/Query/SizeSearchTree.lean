module

public import Proofs.Query.SizeSearch
public import Mathlib.Data.Set.Finite.List

/-! The loop of the search visits each node of its tree at most once: what it adds is at most what a
round adds (`search_body`), for each node (`LoopEnv.nodesN`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Link.QuerySearch Lemma.Ir Classical

/-! ## The nodes of the tree -/

/-- The lists of at most `n` members of a finite set. -/
theorem lists_finite {α : Type} {s : Set α} (hs : s.Finite) (n : Nat) :
    {l : List α | l.length ≤ n ∧ ∀ x ∈ l, x ∈ s}.Finite := by
  have : Finite s := hs
  refine ((List.finite_length_le s n).image (List.map Subtype.val)).subset ?_
  rintro l ⟨hl, hm⟩
  exact ⟨l.attach.map fun x => ⟨x.1, hm x.1 x.2⟩, by simpa using hl, by simp [Function.comp_def]⟩

/-- The nodes of the tree of a search. -/
def nodes (L : LoopEnv) : Set (List LFrame) := {gs | Reach L.K gs ∧ gs.length ≤ L.D}

/-- The number of them. -/
noncomputable def nodeCount (L : LoopEnv) : Nat := (nodes L).ncard

theorem nodes_finite (L : LoopEnv) : (nodes L).Finite := by
  have hf : (⋃ p ∈ {p | p ∈ L.ps}, (fun t => (⟨p, AbsStep.witnesses L.c p (L.R p).rep L.m, t⟩ : LFrame)) ''
      {t | t < (AbsStep.witnesses L.c p (L.R p).rep L.m).length}).Finite :=
    (List.finite_toSet L.ps).biUnion fun p _ => (Set.finite_lt_nat _).image _
  refine (lists_finite hf L.D).subset ?_
  rintro gs ⟨hr, hl⟩
  refine ⟨hl, fun f hf => ?_⟩
  obtain ⟨h1, h2, h3⟩ := reachFrom_frames hr f hf
  simp only [Set.mem_iUnion]
  exact ⟨f.p, h1, f.t, by rw [← h2]; exact h3, by rw [← h2]⟩

/-- The children of the branches on the way to a node are nodes, each once. -/
theorem children_nodes {L : LoopEnv} : ∀ lfs : List LFrame, Reach L.K lfs → lfs.length ≤ L.D →
    ∃ T : Finset (List LFrame), ↑T ⊆ nodes L ∧ T.card = (lfs.map fun f => f.ws.length).sum ∧
      ∀ g ∈ T, g.length ≤ lfs.length := by
  intro lfs
  induction lfs using List.reverseRecOn with
  | nil => exact fun _ _ => ⟨∅, by simp, by simp, by simp⟩
  | append_singleton pre f ih =>
    intro hr hl
    obtain ⟨hp, hk, -⟩ := reachFrom_snoc_inv hr
    simp only [List.length_append, List.length_singleton] at hl
    obtain ⟨T, h1, h2, h3⟩ := ih hp (by omega)
    let g : Nat → List LFrame := fun i => pre ++ [⟨f.p, f.ws, i⟩]
    have hg : Function.Injective g := by
      intro a b h
      simpa [g] using h
    refine ⟨T ∪ (Finset.range f.ws.length).image g, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
        Finset.mem_range] at hx
      rcases hx with hx | ⟨i, hi, rfl⟩
      · exact h1 hx
      · exact ⟨reachFrom_snoc hp hk hi, by simp [g]; omega⟩
    · rw [Finset.card_union_of_disjoint, h2, Finset.card_image_of_injective _ hg]
      · simp
      · rw [Finset.disjoint_left]
        rintro x hx hy
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
        have := h3 _ hx
        simp [g] at this
    · intro x hx
      simp only [Finset.mem_union, Finset.mem_image] at hx
      rcases hx with hx | ⟨i, -, rfl⟩
      · exact (h3 x hx).trans (by simp)
      · simp [g]

theorem frames_le {L : LoopEnv} {lfs : List LFrame} (hr : Reach L.K lfs) (hl : lfs.length ≤ L.D) :
    (lfs.map fun f => f.ws.length).sum ≤ nodeCount L ∧ lfs.length ≤ nodeCount L := by
  obtain ⟨T, h1, h2, -⟩ := children_nodes lfs hr hl
  have h : (lfs.map fun f => f.ws.length).sum ≤ nodeCount L := by
    rw [← h2, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard h1 (nodes_finite L)
  refine ⟨h, le_trans ?_ h⟩
  have hp : ∀ f ∈ lfs, 1 ≤ f.ws.length := fun f hf => by
    have := (reachFrom_frames hr f hf).2.2
    omega
  clear h h1 h2 T hr hl
  induction lfs with
  | nil => simp
  | cons f fs ih =>
    have := ih fun g hg => hp g (List.mem_cons_of_mem _ hg)
    have := hp f List.mem_cons_self
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-! ## The nodes visited -/

/-- The position of a node of the tree. -/
def place? (L : LoopEnv) (gs : List LFrame) : Nat :=
  rankAux L.B L.D (gs.map fun g => ⟨⟨0#usize, 0#usize⟩, [], g.t⟩)

/-- The nodes before a position. -/
def past (L : LoopEnv) (r : Nat) : Set (List LFrame) := {gs | gs ∈ nodes L ∧ place? L gs < r}

theorem past_finite (L : LoopEnv) (r : Nat) : (past L r).Finite := (nodes_finite L).subset fun _ h => h.1

/-- What the nodes of a set add in a search whose step at the node `gs` adds `κ gs`. -/
noncomputable def costOf (κ : List LFrame → Nat) {s : Set (List LFrame)} (hs : s.Finite) : Nat :=
  ∑ gs ∈ hs.toFinset, (κ gs + 5)

/-- What the nodes of the tree add. -/
noncomputable def treeCost (L : LoopEnv) (κ : List LFrame → Nat) : Nat := costOf κ (nodes_finite L)

/-- What the nodes before a position add. -/
noncomputable def pastCost (L : LoopEnv) (κ : List LFrame → Nat) (r : Nat) : Nat := costOf κ (past_finite L r)

theorem costOf_insert (κ : List LFrame → Nat) {s t : Set (List LFrame)} (hs : s.Finite) (ht : t.Finite)
    {gs : List LFrame} (hn : gs ∉ s) (hg : gs ∈ t) (h : s ⊆ t) :
    costOf κ hs + (κ gs + 5) ≤ costOf κ ht := by
  unfold costOf
  rw [Nat.add_comm, ← Finset.sum_insert (f := fun gs => κ gs + 5) (by simpa using hn)]
  refine Finset.sum_le_sum_of_subset fun x hx => ?_
  rcases Finset.mem_insert.mp hx with rfl | hx
  · simpa using hg
  · simpa using h (by simpa using hx)

theorem nodeCount_le (L : LoopEnv) (κ : List LFrame → Nat) : 5 * nodeCount L ≤ treeCost L κ := by
  unfold nodeCount treeCost costOf
  rw [Set.ncard_eq_toFinset_card _ (nodes_finite L), Nat.mul_comm, ← smul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ fun _ _ => Nat.le_add_left _ _

theorem past_next {L : LoopEnv} (κ : List LFrame → Nat) {lfs : List LFrame} (h : lfs ∈ nodes L) :
    pastCost L κ (place? L lfs) + (κ lfs + 5) ≤ treeCost L κ ∧
      ∀ r, place? L lfs < r →
        pastCost L κ (place? L lfs) + (κ lfs + 5) ≤ pastCost L κ r :=
  have hn : lfs ∉ past L (place? L lfs) := fun h => Nat.lt_irrefl _ h.2
  ⟨costOf_insert κ _ _ hn h fun _ h => h.1,
    fun _ hr => costOf_insert κ _ _ hn ⟨h, hr⟩ fun _ h => ⟨h.1, h.2.trans hr⟩⟩

theorem frames_t {ns : List ir.program.Node} {h : eval.heap.Heap} :
    ∀ {fs : List QuerySearch.Frame} {gs : List LFrame}, FramesRep ns h fs gs →
      fs.map (·.t) = gs.map (·.t) ∧
        (fs.map fun f => f.ws.length) = gs.map fun f => f.ws.length
  | _, _, .nil => ⟨rfl, rfl⟩
  | _, _, .cons h hs => by
    have := frames_t hs
    simp only [List.map_cons, this.1, this.2, h.2.1.length_eq, h.2.2, and_self]

theorem live_place {L : LoopEnv} {h : eval.heap.Heap} {m : eval.outcome.Memo}
    {c : eval.query.astep.Choices} {fs : List QuerySearch.Frame} {lfs : List LFrame}
    (hl : Live L h m c fs lfs) : rankC L.B L.D c = place? L lfs := by
  rw [rankC_eq hl.1]
  refine rankAux_ts _ _ ?_
  rw [(frames_t hl.2.2.1).1]
  simp [Function.comp_def]

/-- What the frames hold is at most the nodes. -/
theorem live_len {L : LoopEnv} {h : eval.heap.Heap} {m : eval.outcome.Memo}
    {c : eval.query.astep.Choices} {fs : List QuerySearch.Frame} {lfs : List LFrame}
    (hl : Live L h m c fs lfs) (hn : lfs ∈ nodes L) :
    c.pool.val.length ≤ nodeCount L ∧
      m.entries.val.length ≤ L.fixedR.length + nodeCount L := by
  obtain ⟨h1, h2⟩ := frames_le hn.1 hn.2
  obtain ⟨hc, ⟨-, -, es, he, hes⟩, hf, -⟩ := hl
  refine ⟨?_, ?_⟩
  · rw [hc.2.1, List.length_flatten, List.map_map]
    have := (frames_t hf).2
    simp only [Function.comp_def] at this ⊢
    rw [this]
    exact h1
  · rw [he, List.length_append, ← hes.length_eq, hf.length_eq]
    omega

/-! ## The loop -/

/-- The step of the rule over the memo of the node `fs` is of the size `κ fs`. -/
def NodeGrow (L : LoopEnv) (look : eval.query.astep.Look) (place : eval.outcome.Place)
    (κ : List LFrame → Nat) : Prop :=
  ∀ (fs : List LFrame) (heap : eval.heap.Heap) (memo : eval.outcome.Memo),
    Reach L.K fs → Kept L.nodes L.heap0 heap →
    MemoEntriesRep L.nodes heap memo (nodeEntries L.fixedL fs) →
    ((nodeEntries L.fixedL fs).map (·.place)).Nodup →
    Post (eval.query.astep.concrete_step look heap memo place 0#usize) (StepSize heap memo (κ fs))

/-- What a search gives whose nodes add `T`. -/
def SearchSize (h : eval.heap.Heap) (fixed more T : Nat)
    (x : core.result.Result eval.query.astep.Gathered eval.query.table.Halt × eval.heap.Heap ×
      alloc.vec.Vec eval.outcome.Place) : Prop :=
  Grew h T x.2.1 ∧ OnStop x.1 (Full (h.cells.val.length + fixed + 3 * T)) ∧
    (OnOk x.1 fun g => g.reads.val.length ≤ T) ∧ x.2.2.val.length ≤ more + T

/-- What the loop has added at a state: the sizes of the rounds of the nodes visited. -/
def LoopSize (L : LoopEnv) (κ : List LFrame → Nat) : LState → Prop
  | (h, _, c, g, ms, _, b, _) => ∃ d, Grew L.heap0 d h ∧ g.reads.val.length ≤ d ∧
      5 * ms.val.length ≤ d ∧ d ≤ treeCost L κ ∧
      (b = true → d ≤ pastCost L κ (rankC L.B L.D c))

theorem search_loop {L : LoopEnv} {p : ir.program.Program}
    {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request}
    {place : eval.outcome.Place} {mode : eval.query.astep.Mode} {reps : eval.query.astep.ReadReps}
    (H : LoopHyp L p a t r place mode reps) {κ : List LFrame → Nat}
    (hG : NodeGrow L ⟨⟨p, a, t, r⟩, reps⟩ place κ)
    {more : alloc.vec.Vec eval.outcome.Place} (hmore : more.val.length ≤ Usize.max / 8)
    (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (choices : eval.query.astep.Choices) (g : eval.query.astep.Gathered)
    (missing : alloc.vec.Vec eval.outcome.Place) (seen : eval.table.KeyTable) (searching : Bool)
    (cursor : Usize)
    (hx : LoopInv L ⟨⟨p, a, t, r⟩, reps⟩ place (heap, memo, choices, g, missing, seen, searching, cursor))
    (hs : LoopSize L κ (heap, memo, choices, g, missing, seen, searching, cursor)) :
    Post (eval.query.astep.search_loop1 heap p a t r reps place mode more p a t r reps memo choices g
      missing seen searching cursor)
      (SearchSize L.heap0 L.fixedR.length more.val.length (treeCost L κ)) := by
  unfold eval.query.astep.search_loop1
  refine post_loop (fun x => LoopInv L ⟨⟨p, a, t, r⟩, reps⟩ place x ∧ LoopSize L κ x) ⟨hx, hs⟩ ?_
  clear hx hs heap memo choices g missing seen searching cursor
  have hcount := nodeCount_le L κ
  rintro ⟨h, m, c, g, ms, seen, b, cur⟩ ⟨hI, d, hh, hg, hm, hd, hb⟩
  dsimp only
  have hnode : b = true → ∃ fs lfs, Live L h m c fs lfs ∧ lfs ∈ nodes L ∧
      rankC L.B L.D c < L.TB ∧ Came L ⟨⟨p, a, t, r⟩, reps⟩ place h m cur := by
    intro e
    obtain ⟨fs, lfs, hl, -, hcame⟩ := hI.2.1 e
    have := (live_facts H.wit hl).2.2.2.2.1
    exact ⟨fs, lfs, hl, ⟨hl.2.2.2.1, this.2⟩, by rw [rankC_eq hl.1]; exact this.1, hcame⟩
  -- the node at which the loop is
  obtain ⟨k, hk⟩ : ∃ k, b = true → ∃ fs lfs, Live L h m c fs lfs ∧ lfs ∈ nodes L ∧ κ lfs = k := by
    by_cases e : b = true
    · obtain ⟨fs, lfs, h1, h2, -⟩ := hnode e
      exact ⟨κ lfs, fun _ => ⟨fs, lfs, h1, h2, rfl⟩⟩
    · exact ⟨0, fun h => absurd h e⟩
  refine post_mono (post_and (post_spec (search_loop1_body_spec H hmore h m c g ms seen b cur hI))
    (search_body p a t r reps place mode more h m c g ms seen b cur k fun e => ?_)) ?_
  · obtain ⟨-, -, -, -, -, hcame⟩ := hnode e
    obtain ⟨fs, lfs, hl, -, rfl⟩ := hk e
    have := live_facts H.wit hl
    rw [H.cursor ⟨hl.2.2.2.1, hI.1, this.2.2.1, this.2.2.2.1⟩ hcame]
    exact hG lfs h m hl.2.2.2.1 hI.1 this.2.2.1 this.2.2.2.1
  · rintro (⟨h', m', c', g', ms', seen', b', cur'⟩ | ⟨res, h', more'⟩) ⟨hP, hS⟩
    · obtain ⟨hS1, hS2, hS3, rfl⟩ := hS
      obtain ⟨fs, lfs, hl, hn, rfl⟩ := hk rfl
      have hlt : rankC L.B L.D c < L.TB := by
        obtain ⟨-, -, -, -, h, -⟩ := hnode rfl
        exact h
      have hb := hb rfl
      rw [live_place hl] at hb hlt
      obtain ⟨n1, n2⟩ := past_next κ hn
      have hP2 := hP.2
      refine ⟨hP.1, d + (κ lfs + 5), hh.trans hS1, by omega, by omega, by omega, ?_⟩
      rintro rfl
      simp only [loopMeasure, ↓reduceIte, live_place hl] at hP2
      have := n2 (rankC L.B L.D c') (by omega)
      omega
    · obtain ⟨hS1, hS2, hS3, hS4, hS5⟩ := hS
      cases b with
      | false =>
        obtain ⟨rfl, hF⟩ := hS2 rfl
        refine ⟨hh.mono hd, ?_, ?_, by dsimp only; omega⟩
        · cases res with
          | Ok _ => trivial
          | Err e => exact StopOf.mono hF fun h => h.elim
        · cases res with
          | Ok g' => cases hS4; exact hg.trans hd
          | Err e => trivial
      | true =>
        obtain ⟨fs, lfs, hl, hn, rfl⟩ := hk rfl
        have hb := hb rfl
        rw [live_place hl] at hb
        obtain ⟨n1, -⟩ := past_next κ hn
        obtain ⟨l1, l2⟩ := live_len hl hn
        refine ⟨(hh.trans hS1).mono (by omega), ?_, ?_, by dsimp only; omega⟩
        · cases res with
          | Ok _ => trivial
          | Err e => exact StopOf.mono hS3 fun h => h.mono (by have := hh.2; omega)
        · cases res with
          | Ok g' => cases hS4; exact hg.trans hd
          | Err e => trivial

end Lemma.Size
