module
public import Proofs.Query.DirectOperators

public import Proofs.Query.RustSearchLoopAcc
public import Proofs.Query.RustSearchRankR
public import Proofs.Query.RustSearchLoopBase
public import Proofs.CommonRust

/-! The main loop of `search` (`search_loop` of `astep.rs`).

The loop walks the tree of `LoopEnv.K` (`kindOf`) in preorder: the frames of the choices are a node
(`Live`), and what it has gathered and missed is what the leaves before that node give (`AccAt` of
`Before`). When it stops without a stop for the indices, it has visited every leaf (`Leaves`).

The rule of the place over the memo of a node is a premise (`NodeOk`): it gives, as the Lean, what
`S` says, and a place it needs is not in the memo, or it stops for the indices. It is discharged
from `StepAt` by the caller.

The measure is the position of the node in the preorder of the full tree of branching `B` and height
`D = |ps|` (`RustSearchRank.lean`). The rooms are those that the loop checks at each round. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.MemoSpec Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Ir
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.WorldMono (repRep_mono)
open Lemma.Link.WorldEnsure (Fit table_room_spec)
open Lemma.Link.WorldEnsure (from_halt)
open Classical

theorem gathered_start {g : eval.query.astep.Gathered}
    (h : Lemma.Link.QueryLists.directNew = ok g) :
    eval.query.astep.Gathered.try_new
      plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer () = ok (.Ok g,()) := by
  unfold Lemma.Link.QueryLists.directNew at h
  cases eq : eval.query.astep.Gathered.try_new
      plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer () with
  | ret pair =>
    obtain ⟨r,⟨⟩⟩ := pair
    cases r <;> simp [eq,uncurry,plan.types.copied] at h ⊢
    exact h
  | _ => simp [eq] at h

theorem witness_buffer {c : eval.context.Ctx} {h h' : eval.heap.Heap} {p : eval.outcome.Place}
    {rep : eval.query.table.Rep} {mode : eval.query.astep.Mode}
    {ws : alloc.vec.Vec eval.outcome.Outcome}
    (call : Lemma.Link.QueryLists.directWitnesses c h p rep mode = ok (ws,h')) :
    eval.query.astep.try_witnesses
      plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepWitnessBuffer c h p rep mode () =
        ok (.Ok ws,h',()) := by
  unfold Lemma.Link.QueryLists.directWitnesses at call
  cases eq : eval.query.astep.try_witnesses
      plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepWitnessBuffer c h p rep mode () with
  | ret pair =>
    obtain ⟨r,out,⟨⟩⟩ := pair
    cases r <;> simp [eq,uncurry,plan.types.copied] at call ⊢
    exact call
  | _ => simp [eq] at call

/-- What the loop of a search is about: the heap it starts from, the tree (`c`, `R`, `ps`, `m`,
`S`, the fixed entries in the Rust and in the Lean), and a bound `B` on the witnesses of a place. -/
structure LoopEnv where
  nodes : List ir.program.Node
  heap0 : eval.heap.Heap
  c : Ctx
  R : Place → ARec
  ps : List Place
  m : Mode
  S : List Entry → SRes
  fixedR : List eval.outcome.Entry
  fixedL : List Entry
  B : Nat

namespace LoopEnv

noncomputable def K (L : LoopEnv) : List LFrame → TNode Place Outcome Lbl :=
  kindOf L.c L.R L.ps L.m L.S L.fixedL

def D (L : LoopEnv) : Nat := L.ps.length

/-- The full tree of branching `B` and height `D`: the measure of the loop. -/
def TB (L : LoopEnv) : Nat := treeSize L.B L.D

/-- The leaves of the tree searched. -/
def Leaves (L : LoopEnv) (gs : List LFrame) : Prop := Reach L.K gs ∧ (L.K gs).IsLeaf

end LoopEnv

/-- The state of the loop. -/
abbrev LState := eval.heap.Heap × Unit × eval.outcome.Memo × eval.query.astep.Choices ×
  eval.query.astep.Gathered × alloc.vec.Vec eval.outcome.Place × eval.table.KeyTable × Bool × Usize

/-- The Rust choices and memo are at the node `lfs` of the tree. -/
def Live (L : LoopEnv) (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (choices : eval.query.astep.Choices) (fsR : List Frame) (lfs : List LFrame) : Prop :=
  ChoicesRep choices fsR ∧ MemoAt memo L.fixedR fsR ∧ FramesRep L.nodes heap fsR lfs ∧
    Reach L.K lfs ∧ (L.fixedL.map (·.place) ++ lfs.map (·.p)).Nodup ∧
    List.Forall₂ (EntryRep L.nodes heap) L.fixedR L.fixedL

/-- When the loop has visited every leaf. -/
def Final (L : LoopEnv) (heap : eval.heap.Heap) (g : eval.query.astep.Gathered)
    (missing : alloc.vec.Vec eval.outcome.Place) (seen : eval.table.KeyTable) : Prop :=
  AccAt L.nodes heap L.K L.Leaves g missing seen ∧ Fit heap 5 ∧
    missing.val.length ≤ heapRoom + 1

/-- The memo `memo` in the heap `heap` is that of the node `fs`. -/
structure NodeAt (L : LoopEnv) (fs : List LFrame) (heap : eval.heap.Heap) (memo : eval.outcome.Memo) :
    Prop where
  reach : Reach L.K fs
  kept : Kept L.nodes L.heap0 heap
  memo : MemoEntriesRep L.nodes heap memo (nodeEntries L.fixedL fs)
  nodup : ((nodeEntries L.fixedL fs).map (·.place)).Nodup

/-- The rule of the place may go on from the cursor `k`: it is the start, or the rule at a node, of
which the memo only grew, gave `k` with the place that it needed. -/
def Came (L : LoopEnv) (look : eval.query.astep.Look) (place : eval.outcome.Place)
    (heap : eval.heap.Heap) (memo : eval.outcome.Memo) (k : Usize) : Prop :=
  k = 0#usize ∨ ∃ fs0 heap0 heap1 memo0 q, NodeAt L fs0 heap0 memo0 ∧
    eval.query.astep.concrete_step look heap0 memo0 place 0#usize = .ok (.Ok (.Need q k), heap1) ∧
    HeapExtends heap1 heap ∧ memo0.entries.val <+: memo.entries.val

/-- The invariant of the loop. -/
def LoopInv (L : LoopEnv) (look : eval.query.astep.Look) (place : eval.outcome.Place) : LState → Prop
  | (heap, (), memo, choices, g, missing, seen, searching, cursor) =>
    Kept L.nodes L.heap0 heap ∧
    (searching = true → ∃ fsR lfs, Live L heap memo choices fsR lfs ∧
      AccAt L.nodes heap L.K (Before L.K lfs) g missing seen ∧ Came L look place heap memo cursor) ∧
    (searching = false → Final L heap g missing seen)

/-- The measure of the loop: what is left of the preorder. -/
noncomputable def loopMeasure (L : LoopEnv) : LState → Nat
  | (_, _, _, choices, _, _, _, searching, _) =>
    if searching then L.TB + 1 - rankC L.B L.D choices else 0

/-- What `concrete_step` gives at a node: what `S` says, within the room, or a stop for the
indices. -/
def NodeResult (L : LoopEnv) (look : eval.query.astep.Look) (place : eval.outcome.Place)
    (fs : List LFrame) (heap : eval.heap.Heap) (memo : eval.outcome.Memo) : Prop :=
    ∃ r heap', eval.query.astep.concrete_step look heap memo place 0#usize = .ok (r, heap') ∧
      Kept L.nodes heap heap' ∧
      match r with
      | .Err h => h = .Stop .Index
      | .Ok (.Done rs o) => Fit heap' 0 ∧ ∃ rs' o', DoneRep L.nodes heap' rs o rs' o' ∧
          L.S (nodeEntries L.fixedL fs) = .done rs' o' ∧ rs'.dedup.length ≤ stepRoom
      | .Ok (.Need q _) => Fit heap' 0 ∧ ∃ πq, PlaceRep L.nodes heap' q πq ∧
          L.S (nodeEntries L.fixedL fs) = .need πq ∧
          Memo.ofEntries (nodeEntries L.fixedL fs) πq = none

/-- The rule of the place over the memo of a node, as the Lean (`S`), in a heap that extends the
first one. -/
def NodeOk (L : LoopEnv) (look : eval.query.astep.Look) (place : eval.outcome.Place) : Prop :=
  ∀ (fs : List LFrame) (heap : eval.heap.Heap) (memo : eval.outcome.Memo),
    Reach L.K fs → Kept L.nodes L.heap0 heap →
    MemoEntriesRep L.nodes heap memo (nodeEntries L.fixedL fs) →
    ((nodeEntries L.fixedL fs).map (·.place)).Nodup →
    NodeResult L look place fs heap memo

/-! ## What a node holds -/

/-- The entries of the frames stand for the entries of the Lean frames. -/
theorem chosen_rep {nodes : List ir.program.Node} {heap : eval.heap.Heap} :
    ∀ {fsR : List Frame} {es : List eval.outcome.Entry} {lfs : List LFrame},
      List.Forall₂ Chosen fsR es → FramesRep nodes heap fsR lfs →
      List.Forall₂ (EntryRep nodes heap) es (lfs.filterMap chosenE)
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons hc hcs, .cons hf hfs => by
    rename_i f e fsR es g lfs
    obtain ⟨o, ho, hro⟩ := Lemma.Link.forall₂_getElem?' (List.Forall₂.flip hf.2.1) (i := f.t)
      (b := e.outcome) hc.2
    have hce : chosenE g = some ⟨g.p, o, []⟩ := by
      simp only [chosenE, ← hf.2.2, ho, Option.map_some]
    simp only [List.filterMap_cons, hce]
    exact .cons ⟨hc.1 ▸ hf.1, hro⟩ (chosen_rep hcs hfs)

/-- The witnesses of every branch of the tree are at most `B`. -/
def WitBound (L : LoopEnv) : Prop :=
  ∀ fs q ws, Reach L.K fs → L.K fs = .branch q ws → ws.length ≤ L.B

/-- `WitBound` from a bound on the witnesses of every place with a set. -/
theorem wit_of_ps {L : LoopEnv} (h : ∀ ρ ∈ L.ps, (witnesses L.c ρ (L.R ρ).rep L.m).length ≤ L.B) :
    WitBound L := by
  intro fs q ws _ hK
  obtain ⟨-, hq, rfl, -⟩ := kindOf_branch hK
  exact h q hq

/-- Every frame of a node is a branch of a node. -/
theorem reachFrom_branch {K : List LFrame → TNode Place Outcome Lbl} {pre fs : List LFrame}
    (h : ReachFrom K pre fs) (hp : Reach K pre) :
    ∀ f ∈ fs, ∃ q, Reach K q ∧ K q = .branch f.p f.ws := by
  induction h with
  | nil => simp
  | @cons pre f fs h1 h2 _ ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨pre, hp, h1⟩
    · exact ih (reach_snoc hp h1 h2) g hg

/-- **What a node holds**: the frames are in the tree of branching `B` and height `D`, their memo
stands for the memo of the node, with each place once. -/
theorem live_facts {L : LoopEnv} (hB : WitBound L)
    {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {choices : eval.query.astep.Choices}
    {fsR : List Frame} {lfs : List LFrame} (h : Live L heap memo choices fsR lfs) :
    InTree L.B L.D fsR ∧ (∀ f ∈ fsR, f.t < f.ws.length ∧ f.ws.length ≤ L.B) ∧
      MemoEntriesRep L.nodes heap memo (nodeEntries L.fixedL lfs) ∧
      ((nodeEntries L.fixedL lfs).map (·.place)).Nodup ∧
      (rankAux L.B L.D fsR < L.TB ∧ lfs.length ≤ L.D) ∧
      (∀ f ∈ lfs, f.p ∈ L.ps ∧ f.ws = witnesses L.c f.p (L.R f.p).rep L.m ∧ f.t < f.ws.length) := by
  obtain ⟨hc, hm, hfr, hre, hnd, hfx⟩ := h
  have hl := reachFrom_frames hre
  have hfR : ∀ f ∈ fsR, f.t < f.ws.length ∧ f.ws.length ≤ L.B := by
    intro f hf
    obtain ⟨g, hg, hfg⟩ := forall₂_mem_left hfr hf
    obtain ⟨-, -, ht⟩ := hl g hg
    have hlen : f.ws.length = g.ws.length := hfg.2.1.length_eq
    refine ⟨by rw [hfg.2.2, hlen]; exact ht, ?_⟩
    rw [hlen]
    obtain ⟨q, hq, hKq⟩ := reachFrom_branch hre (.nil []) g hg
    exact hB q _ _ hq hKq
  have hlen : fsR.length ≤ L.D := by
    rw [hfr.length_eq]
    have hnd' : (lfs.map (·.p)).Nodup := (List.nodup_append.mp hnd).2.1
    have := (hnd'.subperm (fun x hx => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      exact (hl g hg).1)).length_le
    simpa [LoopEnv.D] using this
  have hin : InTree L.B L.D fsR :=
    ⟨hlen, fun f hf => lt_of_lt_of_le (hfR f hf).1 (hfR f hf).2⟩
  obtain ⟨hord, -, es, hes, hch⟩ := hm
  have hplaces : (nodeEntries L.fixedL lfs).map (·.place) =
      L.fixedL.map (·.place) ++ lfs.map (·.p) := by
    simp only [nodeEntries, List.map_append, filterMap_chosenE fun f hf => (hl f hf).2.2]
  have hlenL : lfs.length ≤ L.D := by rw [← hfr.length_eq]; exact hlen
  refine ⟨hin, hfR, ⟨?_, hord.1⟩, by rw [hplaces]; exact hnd,
    ⟨rankAux_lt _ _ _ hin, hlenL⟩, hl⟩
  rw [hes]
  exact List.rel_append hfx (chosen_rep hch hfr)

theorem live_mono {L : LoopEnv} {heap heap' : eval.heap.Heap} (hx : HeapExtends heap heap')
    {memo : eval.outcome.Memo} {choices : eval.query.astep.Choices} {fsR : List Frame}
    {lfs : List LFrame} (h : Live L heap memo choices fsR lfs) : Live L heap' memo choices fsR lfs :=
  ⟨h.1, h.2.1, framesRep_mono hx h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.imp fun _ _ he => ⟨Lemma.Link.HeapSpec.heapExtends_place hx he.1, Lemma.Link.HeapSpec.heapExtends_outcome hx he.2⟩⟩

/-- The places of the next branch are a prefix of those of the frames. -/
theorem tnext_places {P X : Type} : ∀ {fs fs' : List (TFrame P X)}, tnext fs = some fs' →
    fs'.map (·.p) <+: fs.map (·.p)
  | [], _, h => by simp [tnext] at h
  | f :: fs, fs', h => by
    simp only [tnext] at h
    cases hfs : tnext fs with
    | some g =>
      rw [hfs] at h
      cases h
      obtain ⟨t, ht⟩ := tnext_places hfs
      exact ⟨t, by simp [← ht]⟩
    | none =>
      rw [hfs] at h
      by_cases hm : f.t + 1 < f.ws.length
      · simp only [hm, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨fs.map (·.p), by simp [TFrame.next]⟩
      · simp [hm] at h

/-! ## Going on from a leaf -/

/-- **After a leaf**: `Choices::advance` goes to the next node, or stops with every leaf visited. -/
theorem after_leaf {L : LoopEnv} (hB : WitBound L)
    (hF : L.fixedR.length + L.D + 2 ≤ Usize.max)
    {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {choices : eval.query.astep.Choices} {g : eval.query.astep.Gathered}
    {missing : alloc.vec.Vec eval.outcome.Place} {seen : eval.table.KeyTable}
    {fsR : List Frame} {lfs : List LFrame} {look : eval.query.astep.Look} {place : eval.outcome.Place}
    (hx : Kept L.nodes L.heap0 heap) (hlive : Live L heap memo choices fsR lfs)
    (hfit : Fit heap 5) (hml : missing.val.length ≤ heapRoom + 1)
    (hleaf : (L.K lfs).IsLeaf)
    (hacc : AccAt L.nodes heap L.K (fun gs => Before L.K lfs gs ∨ gs = lfs) g missing seen) :
    eval.query.astep.Choices.advance choices memo ⦃ r =>
      LoopInv L look place (heap, (), r.2.2, r.2.1, g, missing, seen, r.1, 0#usize) ∧
      loopMeasure L (heap, (), r.2.2, r.2.1, g, missing, seen, r.1, 0#usize) <
        L.TB + 1 - rankAux L.B L.D fsR ⦄ := by
  obtain ⟨hin, hfR, -, -, ⟨hltB, hlenL⟩, -⟩ := live_facts hB hlive
  obtain ⟨hc, hm, hfr, hre, hnd, hfx⟩ := hlive
  have hroom : L.fixedR.length + fsR.length + 1 ≤ Usize.max := by have := hin.1; omega
  refine spec_mono (advance_spec choices memo L.fixedR fsR hc hm hroom) ?_
  rintro ⟨moved, c', m'⟩ hpost
  rcases hpost with ⟨hmv, fs', hn, hc', hm'⟩ | ⟨hmv, hn, hc', hm'⟩
  · dsimp only at hmv hc' hm'
    subst hmv
    obtain ⟨-, hnx⟩ := nextF_rep hfr
    obtain ⟨lfs', hln, hfr'⟩ := hnx fs' hn
    have hre' : Reach L.K lfs' := reach_next hre hln
    have hnd' : (L.fixedL.map (·.place) ++ lfs'.map (·.p)).Nodup :=
      hnd.sublist (List.Sublist.append_left (tnext_places hln).sublist _)
    have hlive' : Live L heap m' c' fs' lfs' := ⟨hc', hm', hfr', hre', hnd', hfx⟩
    have hgt : rankAux L.B L.D fsR < rankAux L.B L.D fs' :=
      rankAux_next L.B L.D hin (fun f hf => (hfR f hf).1) (fun f hf => (hfR f hf).2) hn
    obtain ⟨-, -, -, -, ⟨hltB', -⟩, -⟩ := live_facts hB hlive'
    refine ⟨⟨hx, fun _ => ⟨fs', lfs', hlive', ?_, .inl rfl⟩, fun h => absurd h (by simp)⟩, ?_⟩
    · exact accAt_congr (fun gs => before_next hre hleaf hln gs) hacc
    · simp only [loopMeasure, ↓reduceIte, rankC_eq hc']
      omega
  · dsimp only at hmv hc' hm'
    subst hmv
    obtain ⟨hnone, -⟩ := nextF_rep hfr
    have hln : tnext lfs = none := hnone.mp hn
    refine ⟨⟨hx, fun h => absurd h (by simp), fun _ => ⟨?_, hfit, hml⟩⟩, ?_⟩
    · exact accAt_congr (fun gs => before_last hre hleaf hln gs) hacc
    · simp only [loopMeasure, Bool.false_eq_true, ↓reduceIte]
      omega

/-! ## Opening a branch -/

/-- The first child has a fresh place, nonempty witnesses and room in both buffers. -/
theorem opening {L : LoopEnv} (hB : WitBound L)
    (hF : L.fixedR.length + L.D + 2 ≤ Usize.max) (hBr : L.B ≤ Usize.max / 2)
    {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {choices : eval.query.astep.Choices} {g : eval.query.astep.Gathered}
    {missing : alloc.vec.Vec eval.outcome.Place} {seen : eval.table.KeyTable}
    {fsR : List Frame} {lfs : List LFrame}
    (hx : Kept L.nodes L.heap0 heap) (hlive : Live L heap memo choices fsR lfs)
    (hpl : choices.pool.val.length ≤ heapRoom)
    {πq : Place} {wsL : List Outcome} (hK : L.K lfs = .branch πq wsL)
    (hfresh : Memo.ofEntries (nodeEntries L.fixedL lfs) πq = none)
    {p1 : eval.outcome.Place} (hp1 : PlaceRep L.nodes heap p1 πq)
    {ws : alloc.vec.Vec eval.outcome.Outcome}
    (hws : List.Forall₂ (OutcomeRep L.nodes heap) ws.val wsL)
    (hacc : AccAt L.nodes heap L.K (Before L.K lfs) g missing seen)
    {look : eval.query.astep.Look} {place : eval.outcome.Place} {k : Usize}
    (hcame : ∀ memo', memo.entries.val <+: memo'.entries.val → Came L look place heap memo' k) :
    ws.deref.val ≠ [] ∧
    (∀ (k : Nat) (x : eval.outcome.Entry), memo.entries.val[k]? = some x → x.place ≠ p1) ∧
    choices.pool.val.length + ws.deref.val.length ≤ Usize.max ∧
    L.fixedR.length + fsR.length + 2 ≤ Usize.max ∧
    (eval.query.astep.Choices.open choices memo p1 (alloc.vec.Vec.deref ws) ⦃ r =>
      LoopInv L look place (heap, (), r.2, r.1, g, missing, seen, true, k) ∧
      loopMeasure L (heap, (), r.2, r.1, g, missing, seen, true, k) <
        L.TB + 1 - rankAux L.B L.D fsR ⦄) := by
  obtain ⟨hin, hfR, hME, hnd, ⟨hltB, hlenL⟩, hl⟩ := live_facts hB hlive
  obtain ⟨hc, hm, hfr, hre, hnd0, hfx⟩ := hlive
  obtain ⟨hsq, hqps, -, hne⟩ := kindOf_branch hK
  have hlenw : ws.val.length = wsL.length := hws.length_eq
  have hder : (alloc.vec.Vec.deref ws).val = ws.val := by simp [alloc.vec.Vec.deref]
  have hwsne : (alloc.vec.Vec.deref ws).val ≠ [] := by
    rw [hder]
    intro h
    rw [h] at hlenw
    exact hne (List.eq_nil_of_length_eq_zero hlenw.symm)
  -- the place is new: no entry of the memo has it
  have hnotin : ∀ e ∈ nodeEntries L.fixedL lfs, e.place ≠ πq := by
    intro e he hep
    unfold Memo.ofEntries at hfresh
    rw [Option.map_eq_none_iff, List.find?_eq_none] at hfresh
    exact hfresh e he (by simp [hep])
  have hnew : ∀ (k : Nat) (x : eval.outcome.Entry), memo.entries.val[k]? = some x → x.place ≠ p1 := by
    intro k x hk hxp
    obtain ⟨y, hy, hxy⟩ := Lemma.Ir.forall₂_getElem? hME.1 hk
    have := Lemma.Link.Lists.placeFun (hxp ▸ hxy.1) hp1
    exact hnotin y (List.mem_of_getElem? hy) this
  have hqlfs : πq ∉ lfs.map (·.p) := by
    intro hq
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
    have hpl : f.p ∈ (nodeEntries L.fixedL lfs).map (·.place) := by
      simp only [nodeEntries, List.map_append, filterMap_chosenE fun f hf => (hl f hf).2.2]
      exact List.mem_append_right _ (List.mem_map_of_mem hf)
    obtain ⟨e, he, hep⟩ := List.mem_map.mp hpl
    exact hnotin e he hep
  have hqfix : πq ∉ L.fixedL.map (·.place) := by
    intro hq
    obtain ⟨e, he, hep⟩ := List.mem_map.mp hq
    exact hnotin e (List.mem_append_left _ he) hep
  have hnd' : (L.fixedL.map (·.place) ++ (lfs ++ [(⟨πq, wsL, 0⟩ : LFrame)]).map (·.p)).Nodup := by
    rw [List.map_append, ← List.append_assoc]
    refine List.nodup_append.mpr ⟨hnd0, by simp, ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton]
    rintro x hx y rfl rfl
    rcases List.mem_append.mp hx with hx | hx
    · exact hqfix hx
    · exact hqlfs hx
  have hlenD : fsR.length < L.D := by
    have hnd2 : ((lfs ++ [(⟨πq, wsL, 0⟩ : LFrame)]).map (·.p)).Nodup := (List.nodup_append.mp hnd').2.1
    have := (hnd2.subperm (fun x hx => by
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton] at hx
      rcases hx with hx | rfl
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact (hl g hg).1
      · exact hqps)).length_le
    simp only [List.length_map, List.length_append, List.length_singleton] at this
    rw [hfr.length_eq]
    simpa [LoopEnv.D] using this
  have hpool : choices.pool.val.length + (alloc.vec.Vec.deref ws).val.length ≤ Usize.max := by
    have h2 : (alloc.vec.Vec.deref ws).val.length = wsL.length := by
      rw [hder, hlenw]
    have h3 := hB lfs πq wsL hre hK
    omega
  refine ⟨hwsne,hnew,hpool,by omega,?_⟩
  refine spec_mono (open_spec choices memo L.fixedR fsR hc hm p1 (alloc.vec.Vec.deref ws) hwsne hnew
    hpool (by omega)) ?_
  rintro ⟨c', m'⟩ ⟨hc', hm', hpre⟩
  dsimp only at hc' hm' hpre
  have hfr' : FramesRep L.nodes heap (fsR ++ [{ place := p1, ws := (alloc.vec.Vec.deref ws).val, t := 0 }])
      (lfs ++ [(⟨πq, wsL, 0⟩ : LFrame)]) :=
    List.rel_append hfr (.cons ⟨hp1, by rw [hder]; exact hws, rfl⟩ .nil)
  have hre' : Reach L.K (lfs ++ [(⟨πq, wsL, 0⟩ : LFrame)]) :=
    reach_snoc hre hK (by
      rcases wsL with _ | ⟨w, ws'⟩
      · exact absurd rfl hne
      · simp)
  have hlive' : Live L heap m' c' _ _ := ⟨hc', hm', hfr', hre', hnd', hfx⟩
  have hrk : rankAux L.B L.D (fsR ++ [{ place := p1, ws := (alloc.vec.Vec.deref ws).val, t := 0 }]) =
      rankAux L.B L.D fsR + 1 := rankAux_open L.B L.D fsR _ hlenD rfl
  refine ⟨⟨hx, fun _ => ⟨_, _, hlive', ?_, hcame m' hpre⟩, fun h => absurd h (by simp)⟩, ?_⟩
  · exact accAt_congr (fun gs => before_open lfs (⟨πq, wsL, 0⟩ : LFrame) rfl gs) hacc
  · simp only [loopMeasure, ↓reduceIte, rankC_eq hc', hrk]
    omega

/-- **After a branch**: `Choices::open` goes to its first child. -/
theorem after_open {L : LoopEnv} (hB : WitBound L)
    (hF : L.fixedR.length + L.D + 2 ≤ Usize.max) (hBr : L.B ≤ Usize.max / 2)
    {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {choices : eval.query.astep.Choices} {g : eval.query.astep.Gathered}
    {missing : alloc.vec.Vec eval.outcome.Place} {seen : eval.table.KeyTable}
    {fsR : List Frame} {lfs : List LFrame}
    (hx : Kept L.nodes L.heap0 heap) (hlive : Live L heap memo choices fsR lfs)
    (hpl : choices.pool.val.length ≤ heapRoom)
    {πq : Place} {wsL : List Outcome} (hK : L.K lfs = .branch πq wsL)
    (hfresh : Memo.ofEntries (nodeEntries L.fixedL lfs) πq = none)
    {p1 : eval.outcome.Place} (hp1 : PlaceRep L.nodes heap p1 πq)
    {ws : alloc.vec.Vec eval.outcome.Outcome}
    (hws : List.Forall₂ (OutcomeRep L.nodes heap) ws.val wsL)
    (hacc : AccAt L.nodes heap L.K (Before L.K lfs) g missing seen)
    {look : eval.query.astep.Look} {place : eval.outcome.Place} {k : Usize}
    (hcame : ∀ memo', memo.entries.val <+: memo'.entries.val → Came L look place heap memo' k) :
    eval.query.astep.Choices.open choices memo p1 (alloc.vec.Vec.deref ws) ⦃ r =>
      LoopInv L look place (heap, (), r.2, r.1, g, missing, seen, true, k) ∧
      loopMeasure L (heap, (), r.2, r.1, g, missing, seen, true, k) <
        L.TB + 1 - rankAux L.B L.D fsR ⦄ := by
  exact (opening hB hF hBr hx hlive hpl hK hfresh hp1 (ws := ws) hws hacc hcame).2.2.2.2

/-! ## The body of the loop -/

/-- `ReadReps::rep` gives one of the reps it holds (`readReps_rep_spec`, with where it is). -/
theorem readReps_rep_mem_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {rr : eval.query.astep.ReadReps}
    {ps : List Place} {R : Place → ARec} (h : ReadRepsRep nodes heap rr ps R)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) :
    eval.query.astep.ReadReps.rep rr p ⦃ r =>
      (r = none ↔ π ∉ ps) ∧ ∀ x, r = some x → π ∈ ps ∧ RepRep nodes heap x (R π).rep ∧
        x ∈ rr.reps.val ⦄ := by
  unfold eval.query.astep.ReadReps.rep
  obtain ⟨o, ho, hon, hos⟩ := spec_imp_exists (seen_get_spec hn hw h.1 hp)
  rw [ho, bind_ok]
  cases o with
  | none =>
    simp only [spec_ok]
    exact ⟨⟨fun _ => hon.mp rfl, fun _ => trivial⟩, fun x hx => by cases hx⟩
  | some i =>
    have hi := hos i rfl
    obtain ⟨r, hr, hrr⟩ := Lemma.Link.forall₂_getElem?' h.2 hi
    show (do
      let r ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.query.table.Rep)
        rr.reps i
      ok (some r)) ⦃ _ ⦄
    rw [vec_index_ok hr, bind_ok, spec_ok]
    refine ⟨?_, ?_⟩
    · simp only [reduceCtorEq, false_iff, not_not]
      exact List.mem_of_getElem? hi
    intro x hx
    cases hx
    exact ⟨List.mem_of_getElem? hi, hrr, List.mem_of_getElem? hr⟩

/-- What `search` gives, over the tree of `L.K`: a stop for the indices; what was gathered, with no
place missing; or the first place missing, the others appended to `more`. -/
def SearchPost (L : LoopEnv) (more : alloc.vec.Vec eval.outcome.Place) :
    (core.result.Result eval.query.astep.Gathered eval.query.table.Halt) × eval.heap.Heap ×
      alloc.vec.Vec eval.outcome.Place → Prop
  | (res, heap, more') =>
    Kept L.nodes L.heap0 heap ∧
    match res with
    | .Err (.Stop s) => s = .Index
    | .Err (.Need q) => ∃ π ms tl, PlaceRep L.nodes heap q π ∧ (π :: ms).Nodup ∧
        (∀ x, x ∈ π :: ms ↔ Missed L.K L.Leaves x) ∧
        more'.val = more.val ++ tl ∧ List.Forall₂ (PlaceRep L.nodes heap) tl ms
    | .Ok g => more' = more ∧ Fit heap 5 ∧ (∀ q, ¬ Missed L.K L.Leaves q) ∧
        ∃ a rs any, GatheredRep L.nodes heap g a rs any ∧ Exact (Clo (DoneOut L.K L.Leaves)) a ∧
          (∀ ρ, ρ ∈ rs ↔ DoneRead L.K L.Leaves ρ) ∧
          (any = true ↔ ∃ o, DoneOut L.K L.Leaves o)

/-- The premises of the loop that do not change. -/
structure LoopFacts (L : LoopEnv) (p : ir.program.Program) (a : ir.annotations.Annotations)
    (t : eval.context.Tables) (r : eval.request.Request)
    (mode : eval.query.astep.Mode) (reps : eval.query.astep.ReadReps) : Prop where
  nodes : p.exprs.nodes.val = L.nodes
  wfe : WfExprs L.nodes
  raise : RaiseEnv { program := p, annotations := a, tables := t, request := r } L.c
  modeEq : L.m = modeOf' mode
  values : mode = .Values → ∀ fs πq, Reach L.K fs → L.S (nodeEntries L.fixedL fs) = .need πq →
    πq ∈ L.ps → ∀ q, (L.R πq).rep ≠ .top q
  repsRep : ReadRepsRep L.nodes L.heap0 reps L.ps L.R
  wit : WitBound L
  branching : L.B ≤ Usize.max / 2
  fixed : L.fixedR.length + L.D + 2 ≤ Usize.max
  repLen : ∀ x ∈ reps.reps.val, 3 + repLen x ≤ Usize.max

structure LoopHyp (L : LoopEnv) (p : ir.program.Program) (a : ir.annotations.Annotations)
    (t : eval.context.Tables) (r : eval.request.Request) (place : eval.outcome.Place)
    (mode : eval.query.astep.Mode) (reps : eval.query.astep.ReadReps) : Prop
    extends LoopFacts L p a t r mode reps where
  node : NodeOk L ⟨⟨p, a, t, r⟩, reps⟩ place
  cursor : ∀ {fs heap memo k}, NodeAt L fs heap memo → Came L ⟨⟨p, a, t, r⟩, reps⟩ place heap memo k →
    eval.query.astep.concrete_step ⟨⟨p, a, t, r⟩, reps⟩ heap memo place k =
      eval.query.astep.concrete_step ⟨⟨p, a, t, r⟩, reps⟩ heap memo place 0#usize

/-- `table::step_room`: at most a 64th of the indices, or a stop for the indices. -/
theorem table_step_room_spec (i : Usize) : eval.query.table.step_room i ⦃ r => match r with
      | .Ok _ => i.val ≤ stepRoom
      | .Err h => h = .Stop .Index ⦄ := by
  unfold eval.query.table.step_room
  refine spec_bind (Machine.step_room_spec i) ?_
  intro r hr
  cases r with
  | Ok _ => simpa using hr
  | Err s => simp only [spec_ok]; rw [hr.1]

/-- What the body of the loop gives. -/
def BodyPost (L : LoopEnv) (look : eval.query.astep.Look) (place : eval.outcome.Place) (more : alloc.vec.Vec eval.outcome.Place) (n : Nat) :
    ControlFlow LState ((core.result.Result eval.query.astep.Gathered eval.query.table.Halt) ×
      eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × Unit) → Prop
  | .done y => SearchPost L more (y.1,y.2.1,y.2.2.1)
  | .cont x' => LoopInv L look place x' ∧ loopMeasure L x' < n

/-- **The end of the loop**, every leaf visited. -/
theorem search_end {L : LoopEnv} {p : ir.program.Program}
    {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request}
    {place : eval.outcome.Place} {mode : eval.query.astep.Mode} {reps : eval.query.astep.ReadReps}
    {more : alloc.vec.Vec eval.outcome.Place} (hmore : more.val.length ≤ heapRoom)
    (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (choices : eval.query.astep.Choices) (g : eval.query.astep.Gathered)
    (missing : alloc.vec.Vec eval.outcome.Place) (seen : eval.table.KeyTable) (cursor : Usize)
    (n : Nat) (hx : LoopInv L ⟨⟨p, a, t, r⟩, reps⟩ place (heap, (), memo, choices, g, missing, seen, false, cursor)) :
    eval.query.astep.try_search_loop.body plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchBuffer
      plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchStep p a t r reps place mode more p a t r reps heap () memo choices g
      missing seen false cursor ⦃ BodyPost L ⟨⟨p, a, t, r⟩, reps⟩ place more n ⦄ := by
  obtain ⟨hk, -, hfin⟩ := hx
  obtain ⟨hacc, hfit, hml⟩ := hfin rfl
  obtain ⟨b, rs, any, ms, hg, hex, hrd, hany, hseen, hmiss⟩ := hacc
  unfold eval.query.astep.try_search_loop.body
  simp only [Bool.false_eq_true, ↓reduceIte, alloc.vec.Vec.is_empty, bind_ok]
  show (if decide (missing.val.length = 0) = true then _ else _) ⦃ BodyPost L ⟨⟨p, a, t, r⟩, reps⟩ place more n ⦄
  have hlen : missing.val.length = ms.length := hseen.1.length_eq
  cases ms with
  | nil =>
    have hz : missing.val.length = 0 := by simpa using hlen
    simp only [hz, decide_true, ↓reduceIte, spec_ok]
    exact ⟨hk, rfl, hfit, fun q h => by simpa using (hmiss q).mpr h, b, rs, any, hg, hex, hrd, hany⟩
  | cons π ms' =>
    have hnz : ¬ missing.val.length = 0 := by
      rw [hlen]; simp
    simp only [hnz, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hu : 4294967295 ≤ Usize.max := by scalar_tac
    obtain ⟨_,hm',m',rfl,hm'v⟩ := spec_imp_exists (remaining_needs_spec more missing (by omega))
    simp only [hm',uncurry,bind_ok,eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨x, hx0, hxr⟩ := Lemma.Link.forall₂_getElem?' hseen.1 (i := 0) (b := π) rfl
    rw [vec_index_ok hx0, bind_ok, spec_ok]
    refine ⟨hk, π, ms', missing.val.drop 1, hxr, hseen.2.1, hmiss, hm'v, ?_⟩
    have := hseen.1
    rcases hm : missing.val with _ | ⟨y, l⟩
    · rw [hm] at this; cases this
    · rw [hm] at this
      cases this with
      | cons _ hrest => simpa using hrest

/-- **The body of the loop**: one round keeps the invariant and lowers the measure, or stops. -/
theorem search_loop1_body_spec {L : LoopEnv} {p : ir.program.Program}
    {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request}
    {place : eval.outcome.Place} {mode : eval.query.astep.Mode} {reps : eval.query.astep.ReadReps}
    (H : LoopHyp L p a t r place mode reps)
    {more : alloc.vec.Vec eval.outcome.Place} (hmore : more.val.length ≤ heapRoom)
    (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (choices : eval.query.astep.Choices) (g : eval.query.astep.Gathered)
    (missing : alloc.vec.Vec eval.outcome.Place) (seen : eval.table.KeyTable) (searching : Bool)
    (cursor : Usize) (hx : LoopInv L ⟨⟨p, a, t, r⟩, reps⟩ place (heap, (), memo, choices, g, missing, seen, searching, cursor)) :
    eval.query.astep.try_search_loop.body plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchBuffer
      plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchStep p a t r reps place mode more p a t r reps heap () memo choices g
      missing seen searching cursor
      ⦃ BodyPost L ⟨⟨p, a, t, r⟩, reps⟩ place more
        (loopMeasure L (heap, (), memo, choices, g, missing, seen, searching, cursor)) ⦄ := by
  cases searching with
  | false => exact search_end hmore heap memo choices g missing seen cursor _ hx
  | true =>
  have hu : 4294967295 ≤ Usize.max := by scalar_tac
  obtain ⟨hk0, hlv, -⟩ := hx
  obtain ⟨fsR, lfs, hlive, hacc, hcame⟩ := hlv rfl
  obtain ⟨hin, hfR, hME, hnd, ⟨hltB, hlenL⟩, hl⟩ := live_facts H.wit hlive
  have hre := hlive.2.2.2.1
  have hm0 : loopMeasure L (heap, (), memo, choices, g, missing, seen, true, cursor) =
      L.TB + 1 - rankAux L.B L.D fsR := by
    simp [loopMeasure, rankC_eq hlive.1]
  rw [hm0]
  unfold eval.query.astep.try_search_loop.body
  simp only [↓reduceIte]
  refine spec_bind (table_room_spec _) ?_
  intro r1 hr1
  cases r1 with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    subst hr1
    exact ⟨hk0, rfl⟩
  | Ok u =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine spec_bind (table_room_spec _) ?_
  intro r2 hr2
  cases r2 with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    subst hr2
    exact ⟨hk0, rfl⟩
  | Ok u =>
  simp only [bind_ok]
  refine spec_bind (table_room_spec _) ?_
  intro r3 hr3
  cases r3 with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    subst hr3
    exact ⟨hk0, rfl⟩
  | Ok u =>
  simp only [bind_ok]
  replace hr1 : g.reads.val.length ≤ heapRoom := by simpa using hr1
  replace hr2 : missing.val.length ≤ heapRoom := by simpa using hr2
  replace hr3 : choices.pool.val.length ≤ heapRoom := by simpa using hr3
  obtain ⟨res, heap1, hst, hk1, hs⟩ := H.node lfs heap memo hre hk0 hME hnd
  have hat : NodeAt L lfs heap memo := ⟨hre, hk0, hME, hnd⟩
  simp only [plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchStep.resume,
    H.cursor hat hcame, hst, bind_ok, Std.uncurry_apply_pair]
  have hk01 := hk0.trans hk1
  have hlive1 := live_mono hk1.1 hlive
  have hacc1 := accAt_mono hk1.1 hacc
  have hw1 := hk1.2.1
  have hV : ∀ gs, (fun gs => Before L.K lfs gs ∨ gs = lfs) gs ↔ Before L.K lfs gs ∨ gs = lfs :=
    fun _ => Iff.rfl
  rcases res with s | h
  case Err =>
    simp only [bind_ok, from_halt, spec_ok]
    subst hs
    exact ⟨hk01, rfl⟩
  simp only [bind_ok]
  cases s with
  | Done rs o =>
    obtain ⟨hfit, rs', o', hdr, hS, hrs⟩ := hs
    have hfit5 : Fit heap1 5 := by unfold Fit at hfit ⊢; omega
    have hK : L.K lfs = .leaf (.done rs' o') := by simp only [LoopEnv.K, kindOf, hS]
    have hleaf : (L.K lfs).IsLeaf := by rw [hK]; trivial
    have hder : (alloc.vec.Vec.deref rs).val = rs.val := by simp [alloc.vec.Vec.deref]
    have hgo : (do
        let gathered1 ← eval.query.astep.Gathered.add g heap1 (alloc.vec.Vec.deref rs) o
        let (searching1, choices1, memo1) ← eval.query.astep.Choices.advance choices memo
        ok (cont (heap1, (), memo1, choices1, gathered1, missing, seen, searching1, 0#usize)))
        ⦃ BodyPost L ⟨⟨p, a, t, r⟩, reps⟩ place more (L.TB + 1 - rankAux L.B L.D fsR) ⦄ := by
      refine spec_bind (acc_done (reads := alloc.vec.Vec.deref rs) H.wfe hw1
        hV hK (by rw [hder]; exact hdr.1) hdr.2 hfit5 (by omega) hacc1) ?_
      intro g' hg'
      refine spec_bind (after_leaf (look := ⟨⟨p, a, t, r⟩, reps⟩) (place := place) H.wit H.fixed hk01 hlive1 hfit5 (by omega) hleaf hg') ?_
      rintro ⟨s1, c2, m2⟩ hr
      exact (spec_ok _).mpr hr
    simp only [plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchBuffer.collect_leaf,
      Std.bind_assoc,uncurry,bind_ok,eval.query.astep.lists.allocated]
    cases o with
    | Violation v => exact hgo
    | Val v =>
      have ho := hdr.2
      cases ho with
      | val hv =>
      dsimp only
      refine spec_bind (Lists.list_len_spec heap1 v _ hv) ?_
      intro n hn
      cases n with
      | none => exact hgo
      | some n =>
        dsimp only
        refine spec_bind (table_step_room_spec n) ?_
        intro r6 hr6
        cases r6 with
        | Ok u => simpa only [bind_ok] using hgo
        | Err s =>
          simp only [bind_ok, from_halt, spec_ok]
          subst hr6
          exact ⟨hk01, rfl⟩
  | Need q k =>
    obtain ⟨hfit, πq, hq, hS, hfresh⟩ := hs
    have hfit5 : Fit heap1 5 := by unfold Fit at hfit ⊢; omega
    have hrr1 := readRepsRep_mono hk01.1 H.repsRep
    obtain ⟨ro, hro, hron, hros⟩ := spec_imp_exists (readReps_rep_mem_spec H.wfe hw1 hrr1 hq)
    simp only [hro, bind_ok]
    cases ro with
    | none =>
      have hnps : πq ∉ L.ps := hron.mp rfl
      have hK : L.K lfs = .leaf (.miss πq) := by simp only [LoopEnv.K, kindOf, hS, hnps, ↓reduceIte]
      have hleaf : (L.K lfs).IsLeaf := by rw [hK]; trivial
      obtain ⟨⟨b1, seen2⟩, hins, hpost⟩ := spec_imp_exists (acc_miss H.wfe hw1 hV hK hq
        (by omega) hacc1)
      simp only [plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.remember,hins,bind_ok,
        uncurry,eval.query.astep.lists.allocated]
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine spec_bind (after_leaf (look := ⟨⟨p, a, t, r⟩, reps⟩) (place := place) H.wit H.fixed hk01 hlive1 hfit5 (by omega) hleaf
          (hpost.1 rfl)) ?_
        rintro ⟨s1, c2, m2⟩ hr
        exact (spec_ok _).mpr hr
      | true =>
        obtain ⟨hml, hacc2⟩ := hpost.2 rfl
        obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec missing q (by omega))
        simp only [↓reduceIte,plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,hv1,bind_ok,
          uncurry]
        refine spec_bind (after_leaf (look := ⟨⟨p, a, t, r⟩, reps⟩) (place := place) H.wit H.fixed hk01 hlive1 hfit5
          (by rw [hv1v]; simp only [List.length_append, List.length_singleton]; omega) hleaf
          (hacc2 v1 hv1v)) ?_
        rintro ⟨s1, c2, m2⟩ hr
        exact (spec_ok _).mpr hr
    | some rep =>
      obtain ⟨hps, hrep, hmem⟩ := hros rep rfl
      have hwr : 3 + repLen rep ≤ Usize.max := H.repLen rep hmem
      have hcl1 : heap1.cells.val.length + 8 < Usize.max := by
        unfold Fit at hfit; omega
      have hwX : WfHeap ({ program := p, annotations := a, tables := t, request := r } :
          eval.context.Ctx).program.exprs.nodes.val heap1 := by
        show WfHeap p.exprs.nodes.val heap1
        rw [H.nodes]; exact hw1
      have hΦ : FrameRep ({ program := p, annotations := a, tables := t, request := r } :
          eval.context.Ctx).program.exprs.nodes.val heap1 q.frame.val πq.frame := by
        show FrameRep p.exprs.nodes.val heap1 q.frame.val πq.frame
        rw [H.nodes]; exact hq.1
      have hrX : RepRep ({ program := p, annotations := a, tables := t, request := r } :
          eval.context.Ctx).program.exprs.nodes.val heap1 rep (L.R πq).rep := by
        show RepRep p.exprs.nodes.val heap1 rep (L.R πq).rep
        rw [H.nodes]; exact hrep
      obtain ⟨ws, heap3, hwit, hx3, hw3, hcs3, hc3, hws⟩ := witnesses_spec H.raise hwX hk1.2.2 hcl1 hΦ
        hrX mode (fun hm q => H.values hm lfs πq hre hS hps q) hwr
      rw [show ({ program := p, annotations := a, tables := t, request := r } :
          eval.context.Ctx).program.exprs.nodes.val = L.nodes from H.nodes] at hw3 hws
      rw [← H.modeEq] at hws
      have hk03 := hk01.trans ⟨hx3, hw3, hcs3⟩
      have hfit3 : Fit heap3 5 := by unfold Fit at hfit ⊢; omega
      have hlive3 := live_mono hx3 hlive1
      simp only [witness_buffer hwit,bind_ok,uncurry,alloc.vec.Vec.is_empty,
        eval.query.astep.lists.allocated]
      by_cases hemp : ws.val.length = 0
      · have hwe : witnesses L.c πq (L.R πq).rep L.m = [] := by
          have := hws.length_eq
          exact List.eq_nil_of_length_eq_zero (by omega)
        have hK : L.K lfs = .leaf .empty := by
          simp only [LoopEnv.K, kindOf, hS, hps, ↓reduceIte, hwe]
        have hleaf : (L.K lfs).IsLeaf := by rw [hK]; trivial
        have hlen0 : ws.length = 0 := hemp
        simp only [hlen0, decide_true, ↓reduceIte]
        refine spec_bind (after_leaf (look := ⟨⟨p, a, t, r⟩, reps⟩) (place := place) H.wit H.fixed hk03 hlive3 hfit3 (by omega) hleaf
          (acc_skip hV hK (accAt_mono hx3 hacc1))) ?_
        rintro ⟨s1, c2, m2⟩ hr
        exact (spec_ok _).mpr hr
      · have hwsL : witnesses L.c πq (L.R πq).rep L.m ≠ [] := by
          intro h
          have := hws.length_eq
          rw [h] at this
          exact hemp (by simpa using this)
        have hK : L.K lfs = .branch πq (witnesses L.c πq (L.R πq).rep L.m) := by
          simp only [LoopEnv.K, kindOf, hS, hps, ↓reduceIte, hwsL]
        have hlenn : ¬ ws.length = 0 := hemp
        obtain ⟨⟨c2, m2⟩, hop, hpo⟩ := spec_imp_exists (after_open H.wit H.fixed H.branching
          hk03 hlive3 hr3 hK hfresh (Lemma.Link.HeapSpec.heapExtends_place hx3 hq) hws (accAt_mono hx3 hacc1)
          (look := ⟨⟨p, a, t, r⟩, reps⟩) (place := place) (k := k)
          fun m hm => .inr ⟨lfs, heap, heap1, memo, q, hat, hst, hx3, hm⟩)
        simp only [hlenn, decide_false, Bool.false_eq_true, ↓reduceIte,
          plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchBuffer.choose_first,hop,bind_ok,
          uncurry]
        exact (spec_ok _).mpr hpo

/-- **The loop of `search`**: from a state of the invariant, it stops for the indices, or with every
leaf of the tree visited. -/
theorem search_loop1_spec {L : LoopEnv} {p : ir.program.Program}
    {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request}
    {place : eval.outcome.Place} {mode : eval.query.astep.Mode} {reps : eval.query.astep.ReadReps}
    (H : LoopHyp L p a t r place mode reps)
    {more : alloc.vec.Vec eval.outcome.Place} (hmore : more.val.length ≤ heapRoom)
    (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (choices : eval.query.astep.Choices) (g : eval.query.astep.Gathered)
    (missing : alloc.vec.Vec eval.outcome.Place) (seen : eval.table.KeyTable) (searching : Bool)
    (cursor : Usize) (hx : LoopInv L ⟨⟨p, a, t, r⟩, reps⟩ place (heap, (), memo, choices, g, missing, seen, searching, cursor)) :
    eval.query.astep.try_search_loop plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchBuffer
      plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchStep heap p a t r reps place mode more () p a t r reps memo choices g missing
      seen searching cursor ⦃ r => SearchPost L more (r.1,r.2.1,r.2.2.1) ⦄ := by
  unfold eval.query.astep.try_search_loop
  apply loop.spec_decr_nat (measure := loopMeasure L) (inv := LoopInv L ⟨⟨p, a, t, r⟩, reps⟩ place)
  · rintro ⟨heap, ⟨⟩, memo, choices, g, missing, seen, searching, cursor⟩ hx
    exact spec_mono (search_loop1_body_spec H hmore heap memo choices g missing seen searching cursor
      hx)
      (fun r hr => by cases r <;> exact hr)
  · exact hx

end Lemma.Link.QuerySearch
