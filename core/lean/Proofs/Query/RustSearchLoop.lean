module

public import Proofs.Query.RustSearchLoopAcc

/-! Part C7a of goal 5: the main loop of `search` (`search_loop1` of `astep.rs`).

The loop walks the tree of `LoopEnv.K` (`kindOf`) in preorder: the frames of the choices are a node
(`Live`), and what it has gathered and missed is what the leaves before that node give (`AccAt` of
`Before`). When it stops, it has visited every leaf (`Final`).

The rule of the place over the memo of a node is a premise (`NodeOk`): it gives, as the Lean, what
`S` says, and a place it needs is not in the memo. It is discharged from `StepAt` by the caller.

The measure is the position of the node in the preorder of the full tree of branching `B` and height
`D = |ps|` (`RustSearchRank.lean`). The rooms are explicit bounds (`LoopRoom`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.MemoSpec Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Ir
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryWorld (repRep_mono)
open Classical

/-- What the loop of a search is about: the heap it starts from, the tree (`c`, `R`, `ps`, `m`,
`S`, the fixed entries in the Rust and in the Lean), the depth limit, a bound `Cr` on the reads of a
done leaf, a bound `Cost` on the cells that a rule adds, a bound `B` on the witnesses of a place. -/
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
  lim : Nat
  Cr : Nat
  Cost : Nat
  B : Nat

namespace LoopEnv

noncomputable def K (L : LoopEnv) : List LFrame → TNode Place Outcome Lbl :=
  kindOf L.c L.R L.ps L.m L.S L.fixedL

def D (L : LoopEnv) : Nat := L.ps.length

def T (L : LoopEnv) : Nat := treeSize L.B L.D

end LoopEnv

/-- The state of the loop. -/
abbrev LState := eval.heap.Heap × eval.query.table.DepthTable × eval.outcome.Memo ×
  eval.query.astep.Choices × eval.query.astep.Gathered × alloc.vec.Vec eval.outcome.Place ×
  eval.table.KeyTable × Bool

/-- The Rust choices and memo are at the node `lfs` of the tree. -/
def Live (L : LoopEnv) (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (choices : eval.query.astep.Choices) (fsR : List Frame) (lfs : List LFrame) : Prop :=
  ChoicesRep choices fsR ∧ MemoAt memo L.fixedR fsR ∧ FramesRep L.nodes heap fsR lfs ∧
    Reach L.K lfs ∧ (L.fixedL.map (·.place) ++ lfs.map (·.p)).Nodup ∧
    List.Forall₂ (EntryRep L.nodes heap) L.fixedR L.fixedL

/-- When the loop has stopped: every leaf visited. -/
def Final (L : LoopEnv) (heap : eval.heap.Heap) (g : eval.query.astep.Gathered)
    (missing : alloc.vec.Vec eval.outcome.Place) (seen : eval.table.KeyTable) : Prop :=
  AccAt L.nodes heap L.K L.lim L.Cr L.T (fun gs => Reach L.K gs ∧ (L.K gs).IsLeaf) g missing seen ∧
    heap.cells.val.length ≤ L.heap0.cells.val.length + L.T * (L.Cost + 5)

/-- The invariant of the loop. -/
def LoopInv (L : LoopEnv) : LState → Prop
  | (heap, depths, memo, choices, g, missing, seen, searching) =>
    HeapExtends L.heap0 heap ∧ WfHeap L.nodes heap ∧ CellsSmall heap ∧ DepthRep L.nodes heap depths ∧
    (searching = true → ∃ fsR lfs, Live L heap memo choices fsR lfs ∧
      AccAt L.nodes heap L.K L.lim L.Cr (rankAux L.B L.D fsR) (Before L.K lfs) g missing seen ∧
      heap.cells.val.length ≤ L.heap0.cells.val.length + rankAux L.B L.D fsR * (L.Cost + 5)) ∧
    (searching = false → Final L heap g missing seen)

/-- The measure of the loop: what is left of the preorder. -/
noncomputable def loopMeasure (L : LoopEnv) : LState → Nat
  | (_, _, _, choices, _, _, _, searching) =>
    if searching then L.T + 1 - rankC L.B L.D choices else 0

/-- The rule of the place over the memo of a node, as the Lean (`S`), in a heap that extends the
first one and is within the room `Lim`. -/
def NodeOk (L : LoopEnv) (ctx : eval.context.Ctx) (place : eval.outcome.Place) (Lim : Nat) : Prop :=
  ∀ (fs : List LFrame) (heap : eval.heap.Heap) (memo : eval.outcome.Memo), Reach L.K fs →
    HeapExtends L.heap0 heap → WfHeap L.nodes heap → CellsSmall heap →
    heap.cells.val.length ≤ Lim →
    MemoEntriesRep L.nodes heap memo (nodeEntries L.fixedL fs) →
    ((nodeEntries L.fixedL fs).map (·.place)).Nodup →
    ∃ s heap', eval.steps.step ctx heap memo place 0#usize = .ok (s, heap') ∧
      HeapExtends heap heap' ∧ WfHeap L.nodes heap' ∧ CellsSmall heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + L.Cost ∧
      match s with
      | .Done rs o => ∃ rs' o', DoneRep L.nodes heap' rs o rs' o' ∧
          L.S (nodeEntries L.fixedL fs) = .done rs' o'
      | .Need q _ => ∃ πq, PlaceRep L.nodes heap' q πq ∧
          L.S (nodeEntries L.fixedL fs) = .need πq ∧
          Memo.ofEntries (nodeEntries L.fixedL fs) πq = none

/-- The rooms of the loop, as bounds below `Usize.max`. -/
structure LoopRoom (L : LoopEnv) (Lim : Nat) (reps : eval.query.astep.ReadReps) : Prop where
  lim : L.heap0.cells.val.length + L.T * (L.Cost + 5) ≤ Lim
  lim8 : Lim + 8 < Usize.max
  rep : L.T + 3 ≤ Usize.max
  reads : L.T * L.Cr + L.Cr + 2 ≤ Usize.max
  pool : (L.D + 1) * L.B ≤ Usize.max
  fixed : L.fixedR.length + L.D + 2 ≤ Usize.max
  repLen : ∀ x ∈ reps.reps.val, 3 + repLen x ≤ Usize.max

/-! ## What a node holds -/

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ {a : α}, a ∈ l1 → ∃ b ∈ l2, R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hab hr, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr'⟩ := forall₂_mem_left hr h
      exact ⟨b, List.mem_cons_of_mem _ hb, hr'⟩

/-- The entries of the frames stand for the entries of the Lean frames. -/
theorem chosen_rep {nodes : List ir.program.Node} {heap : eval.heap.Heap} :
    ∀ {fsR : List Frame} {es : List eval.outcome.Entry} {lfs : List LFrame},
      List.Forall₂ Chosen fsR es → FramesRep nodes heap fsR lfs →
      List.Forall₂ (EntryRep nodes heap) es (lfs.filterMap chosenE)
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons hc hcs, .cons hf hfs => by
    rename_i f e fsR es g lfs
    obtain ⟨o, ho, hro⟩ := Lists.forall₂_getElem?_right (List.Forall₂.flip hf.2.1) (i := f.t)
      (b := e.outcome) hc.2
    have hce : chosenE g = some ⟨g.p, o, []⟩ := by
      simp only [chosenE, ← hf.2.2, ho, Option.map_some]
    simp only [List.filterMap_cons, hce]
    exact .cons ⟨hc.1 ▸ hf.1, hro⟩ (chosen_rep hcs hfs)

/-- **What a node holds**: the frames are in the tree of branching `B` and height `D`, their memo
stands for the memo of the node, with each place once. -/
theorem live_facts {L : LoopEnv} (hB : ∀ ρ ∈ L.ps, (witnesses L.c ρ (L.R ρ).rep L.m).length ≤ L.B)
    {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {choices : eval.query.astep.Choices}
    {fsR : List Frame} {lfs : List LFrame} (h : Live L heap memo choices fsR lfs) :
    InTree L.B L.D fsR ∧ (∀ f ∈ fsR, f.t < f.ws.length ∧ f.ws.length ≤ L.B) ∧
      MemoEntriesRep L.nodes heap memo (nodeEntries L.fixedL lfs) ∧
      ((nodeEntries L.fixedL lfs).map (·.place)).Nodup ∧ rankAux L.B L.D fsR < L.T ∧
      (∀ f ∈ lfs, f.p ∈ L.ps ∧ f.ws = witnesses L.c f.p (L.R f.p).rep L.m ∧ f.t < f.ws.length) := by
  obtain ⟨hc, hm, hfr, hre, hnd, hfx⟩ := h
  have hl := reachFrom_frames hre
  have hfR : ∀ f ∈ fsR, f.t < f.ws.length ∧ f.ws.length ≤ L.B := by
    intro f hf
    obtain ⟨g, hg, hfg⟩ := forall₂_mem_left hfr hf
    obtain ⟨hp, hw, ht⟩ := hl g hg
    have hlen : f.ws.length = g.ws.length := hfg.2.1.length_eq
    refine ⟨by rw [hfg.2.2, hlen]; exact ht, ?_⟩
    rw [hlen, hw]
    exact hB _ hp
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
  refine ⟨hin, hfR, ⟨?_, hord.1⟩, by rw [hplaces]; exact hnd, rankAux_lt _ _ _ hin, hl⟩
  rw [hes]
  exact List.rel_append hfx (chosen_rep hch hfr)

theorem live_mono {L : LoopEnv} {heap heap' : eval.heap.Heap} (hx : HeapExtends heap heap')
    {memo : eval.outcome.Memo} {choices : eval.query.astep.Choices} {fsR : List Frame}
    {lfs : List LFrame} (h : Live L heap memo choices fsR lfs) : Live L heap' memo choices fsR lfs :=
  ⟨h.1, h.2.1, framesRep_mono hx h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.imp fun _ _ he => ⟨Lists.placeMono hx he.1, Lists.outcomeMono hx he.2⟩⟩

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
theorem after_leaf {L : LoopEnv}
    (hB : ∀ ρ ∈ L.ps, (witnesses L.c ρ (L.R ρ).rep L.m).length ≤ L.B)
    (hF : L.fixedR.length + L.D + 2 ≤ Usize.max)
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {memo : eval.outcome.Memo}
    {choices : eval.query.astep.Choices} {g : eval.query.astep.Gathered}
    {missing : alloc.vec.Vec eval.outcome.Place} {seen : eval.table.KeyTable}
    {fsR : List Frame} {lfs : List LFrame}
    (hx : HeapExtends L.heap0 heap) (hw : WfHeap L.nodes heap) (hcs : CellsSmall heap)
    (hD : DepthRep L.nodes heap depths) (hlive : Live L heap memo choices fsR lfs)
    (hleaf : (L.K lfs).IsLeaf)
    (hacc : AccAt L.nodes heap L.K L.lim L.Cr (rankAux L.B L.D fsR + 1)
      (fun gs => Before L.K lfs gs ∨ gs = lfs) g missing seen)
    (hcells : heap.cells.val.length ≤
      L.heap0.cells.val.length + (rankAux L.B L.D fsR + 1) * (L.Cost + 5)) :
    eval.query.astep.Choices.advance choices memo ⦃ r =>
      LoopInv L (heap, depths, r.2.2, r.2.1, g, missing, seen, r.1) ∧
      loopMeasure L (heap, depths, r.2.2, r.2.1, g, missing, seen, r.1) <
        L.T + 1 - rankAux L.B L.D fsR ⦄ := by
  obtain ⟨hin, hfR, -, -, hlt, -⟩ := live_facts hB hlive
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
    obtain ⟨-, -, -, -, hlt', -⟩ := live_facts hB hlive'
    refine ⟨⟨hx, hw, hcs, hD, fun _ => ⟨fs', lfs', hlive', ?_, ?_⟩, fun h => absurd h (by simp)⟩, ?_⟩
    · exact accAt_congr (fun gs => before_next hre hleaf hln gs) (by omega) hacc
    · exact le_trans hcells (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    · simp only [loopMeasure, ↓reduceIte, rankC_eq hc']
      omega
  · dsimp only at hmv hc' hm'
    subst hmv
    obtain ⟨hnone, -⟩ := nextF_rep hfr
    have hln : tnext lfs = none := hnone.mp hn
    refine ⟨⟨hx, hw, hcs, hD, fun h => absurd h (by simp), fun _ => ⟨?_, ?_⟩⟩, ?_⟩
    · exact accAt_congr (fun gs => before_last hre hleaf hln gs) (by omega) hacc
    · exact le_trans hcells (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    · simp only [loopMeasure, Bool.false_eq_true, ↓reduceIte]
      omega

/-! ## Opening a branch -/

theorem flatten_len_le {B : Nat} : ∀ {fs : List Frame}, (∀ f ∈ fs, f.ws.length ≤ B) →
    (fs.map (·.ws)).flatten.length ≤ fs.length * B
  | [], _ => by simp
  | f :: fs, h => by
    have := flatten_len_le (fs := fs) fun g hg => h g (List.mem_cons_of_mem _ hg)
    have hf := h f List.mem_cons_self
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-- **After a branch**: `Choices::open` goes to its first child. -/
theorem after_open {L : LoopEnv}
    (hB : ∀ ρ ∈ L.ps, (witnesses L.c ρ (L.R ρ).rep L.m).length ≤ L.B)
    (hF : L.fixedR.length + L.D + 2 ≤ Usize.max) (hP : (L.D + 1) * L.B ≤ Usize.max)
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {memo : eval.outcome.Memo}
    {choices : eval.query.astep.Choices} {g : eval.query.astep.Gathered}
    {missing : alloc.vec.Vec eval.outcome.Place} {seen : eval.table.KeyTable}
    {fsR : List Frame} {lfs : List LFrame}
    (hx : HeapExtends L.heap0 heap) (hw : WfHeap L.nodes heap) (hcs : CellsSmall heap)
    (hD : DepthRep L.nodes heap depths) (hlive : Live L heap memo choices fsR lfs)
    {πq : Place} {wsL : List Outcome} (hK : L.K lfs = .branch πq wsL)
    (hfresh : Memo.ofEntries (nodeEntries L.fixedL lfs) πq = none)
    {p1 : eval.outcome.Place} (hp1 : PlaceRep L.nodes heap p1 πq)
    {ws : alloc.vec.Vec eval.outcome.Outcome}
    (hws : List.Forall₂ (OutcomeRep L.nodes heap) ws.val wsL)
    (hacc : AccAt L.nodes heap L.K L.lim L.Cr (rankAux L.B L.D fsR) (Before L.K lfs) g missing seen)
    (hcells : heap.cells.val.length ≤
      L.heap0.cells.val.length + (rankAux L.B L.D fsR + 1) * (L.Cost + 5)) :
    eval.query.astep.Choices.open choices memo p1 (alloc.vec.Vec.deref ws) ⦃ r =>
      LoopInv L (heap, depths, r.2, r.1, g, missing, seen, true) ∧
      loopMeasure L (heap, depths, r.2, r.1, g, missing, seen, true) <
        L.T + 1 - rankAux L.B L.D fsR ⦄ := by
  obtain ⟨hin, hfR, hME, hnd, hlt, hl⟩ := live_facts hB hlive
  obtain ⟨hc, hm, hfr, hre, hnd0, hfx⟩ := hlive
  obtain ⟨hsq, hqps, hwsq, hne⟩ := kindOf_branch hK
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
    obtain ⟨y, hy, hxy⟩ := Lists.forall₂_getElem?_left hME.1 hk
    have := QueryTable.placeRep_eq (hxp ▸ hxy.1) hp1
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
    have h1 : choices.pool.val.length ≤ fsR.length * L.B := by
      rw [hc.2.1]
      exact flatten_len_le fun f hf => (hfR f hf).2
    have h2 : (alloc.vec.Vec.deref ws).val.length ≤ L.B := by
      rw [hder, hlenw, hwsq]
      exact hB _ hqps
    have h3 : fsR.length * L.B + L.B ≤ (L.D + 1) * L.B := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    omega
  refine spec_mono (open_spec choices memo L.fixedR fsR hc hm p1 (alloc.vec.Vec.deref ws) hwsne hnew
    hpool (by omega)) ?_
  rintro ⟨c', m'⟩ ⟨hc', hm'⟩
  dsimp only at hc' hm'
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
  refine ⟨⟨hx, hw, hcs, hD, fun _ => ⟨_, _, hlive', ?_, ?_⟩, fun h => absurd h (by simp)⟩, ?_⟩
  · rw [hrk]
    exact accAt_congr (fun gs => before_open lfs (⟨πq, wsL, 0⟩ : LFrame) rfl gs) (by omega) hacc
  · rw [hrk]; exact hcells
  · simp only [loopMeasure, ↓reduceIte, rankC_eq hc', hrk]
    omega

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
    obtain ⟨r, hr, hrr⟩ := Lists.forall₂_getElem?_right h.2 hi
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

/-- What the loop gives when it stops. -/
def LoopPost (L : LoopEnv) : eval.heap.Heap × eval.query.table.DepthTable ×
    eval.query.astep.Gathered × alloc.vec.Vec eval.outcome.Place → Prop
  | (heap, depths, g, missing) =>
    HeapExtends L.heap0 heap ∧ WfHeap L.nodes heap ∧ CellsSmall heap ∧ DepthRep L.nodes heap depths ∧
      ∃ seen, Final L heap g missing seen

/-- The premises of the loop that do not change. -/
structure LoopHyp (L : LoopEnv) (Lim : Nat) (p : ir.program.Program) (a : ir.annotations.Annotations)
    (t : eval.context.Tables) (r : eval.request.Request) (place : eval.outcome.Place)
    (mode : eval.query.astep.Mode) (reps : eval.query.astep.ReadReps) (limit : Usize) : Prop where
  nodes : p.exprs.nodes.val = L.nodes
  wfe : WfExprs L.nodes
  raise : RaiseEnv { program := p, annotations := a, tables := t, request := r } L.c
  modeEq : L.m = modeOf' mode
  values : mode = .Values → ∀ fs πq, Reach L.K fs → L.S (nodeEntries L.fixedL fs) = .need πq →
    πq ∈ L.ps → ∀ q, (L.R πq).rep ≠ .top q
  repsRep : ReadRepsRep L.nodes L.heap0 reps L.ps L.R
  lim : limit.val = L.lim
  wit : ∀ ρ ∈ L.ps, (witnesses L.c ρ (L.R ρ).rep L.m).length ≤ L.B
  reads : ∀ fs rs o, Reach L.K fs → L.K fs = .leaf (.done rs o) → rs.length ≤ L.Cr
  room : LoopRoom L Lim reps
  node : NodeOk L { program := p, annotations := a, tables := t, request := r } place Lim

theorem body_cells {L : LoopEnv} {heap heap1 : eval.heap.Heap} {n : Nat}
    (h : heap.cells.val.length ≤ L.heap0.cells.val.length + n * (L.Cost + 5))
    (h1 : heap1.cells.val.length ≤ heap.cells.val.length + L.Cost + 5) :
    heap1.cells.val.length ≤ L.heap0.cells.val.length + (n + 1) * (L.Cost + 5) := by
  rw [Nat.succ_mul]
  omega

/-- **The body of the loop**: one round keeps the invariant and lowers the measure. -/
theorem search_loop1_body_spec {L : LoopEnv} {Lim : Nat} {p : ir.program.Program}
    {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request}
    {place : eval.outcome.Place} {mode : eval.query.astep.Mode} {reps : eval.query.astep.ReadReps}
    {limit : Usize} (H : LoopHyp L Lim p a t r place mode reps limit)
    (heap : eval.heap.Heap) (depths : eval.query.table.DepthTable) (memo : eval.outcome.Memo)
    (choices : eval.query.astep.Choices) (g : eval.query.astep.Gathered)
    (missing : alloc.vec.Vec eval.outcome.Place) (seen : eval.table.KeyTable) (searching : Bool)
    (hx : LoopInv L (heap, depths, memo, choices, g, missing, seen, searching)) :
    eval.query.astep.search_loop1.body place mode p a t r reps limit heap depths memo choices g
      missing seen searching ⦃ res => match res with
        | .done y => LoopPost L y
        | .cont x' => LoopInv L x' ∧
            loopMeasure L x' < loopMeasure L (heap, depths, memo, choices, g, missing, seen, searching) ⦄ := by
  obtain ⟨hx0, hw, hcs, hD, hlv, hfin⟩ := hx
  unfold eval.query.astep.search_loop1.body
  cases searching with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    exact ⟨hx0, hw, hcs, hD, seen, hfin rfl⟩
  | true =>
    obtain ⟨fsR, lfs, hlive, hacc, hcells⟩ := hlv rfl
    obtain ⟨hin, hfR, hME, hnd, hlt, hl⟩ := live_facts H.wit hlive
    have hre := hlive.2.2.2.1
    have hcl : heap.cells.val.length ≤ Lim := by
      have := H.room.lim
      have : rankAux L.B L.D fsR * (L.Cost + 5) ≤ L.T * (L.Cost + 5) :=
        Nat.mul_le_mul_right _ (le_of_lt hlt)
      omega
    obtain ⟨s, heap1, hst, hx1, hw1, hcs1, hc1, hs⟩ := H.node lfs heap memo hre hx0 hw hcs hcl hME hnd
    have hm0 : loopMeasure L (heap, depths, memo, choices, g, missing, seen, true) =
        L.T + 1 - rankAux L.B L.D fsR := by
      simp [loopMeasure, rankC_eq hlive.1]
    rw [hm0]
    have hx01 := heapExtends_trans hx0 hx1
    have hlive1 := live_mono hx1 hlive
    have hacc1 := accAt_mono hx1 hacc
    have hD1 := depthRep_extend hx1 hD
    have hV : ∀ gs, (fun gs => Before L.K lfs gs ∨ gs = lfs) gs ↔ Before L.K lfs gs ∨ gs = lfs :=
      fun _ => Iff.rfl
    simp only [↓reduceIte, hst, bind_ok, Std.uncurry_apply_pair]
    cases s with
    | Done rs o =>
      obtain ⟨rs', o', hdr, hS⟩ := hs
      have hK : L.K lfs = .leaf (.done rs' o') := by simp only [LoopEnv.K, kindOf, hS]
      have hleaf : (L.K lfs).IsLeaf := by rw [hK]; trivial
      have hrs : rs'.length ≤ L.Cr := H.reads lfs rs' o' hre hK
      obtain ⟨⟨b, depths2⟩, hwi, hb, hD2, -⟩ :=
        spec_imp_exists (depthTable_within_spec hw1 hD1 hdr.2 limit)
      dsimp only at hb hD2
      simp only [hwi, bind_ok, Std.uncurry_apply_pair]
      have hcells1 := body_cells (heap1 := heap1) hcells (by omega)
      have hcont : ∀ g', AccAt L.nodes heap1 L.K L.lim L.Cr (rankAux L.B L.D fsR + 1)
          (fun gs => Before L.K lfs gs ∨ gs = lfs) g' missing seen →
          (do
            let (searching1, choices2, memo2) ← eval.query.astep.Choices.advance choices memo
            ok (cont (heap1, depths2, memo2, choices2, g', missing, seen, searching1))) ⦃ res =>
            match res with
            | .done y => LoopPost L y
            | .cont x' => LoopInv L x' ∧ loopMeasure L x' < L.T + 1 - rankAux L.B L.D fsR ⦄ := by
        intro g' hg'
        refine spec_bind (after_leaf H.wit H.room.fixed hx01 hw1 hcs1 hD2 hlive1 hleaf hg' hcells1) ?_
        rintro ⟨s1, c2, m2⟩ hr
        exact (spec_ok _).mpr hr
      cases b with
      | true =>
        have hdl : o'.DepthLE L.lim := H.lim ▸ hb.mp rfl
        have hder : (alloc.vec.Vec.deref rs).val = rs.val := by simp [alloc.vec.Vec.deref]
        obtain ⟨g', hadd, hg'⟩ := spec_imp_exists (acc_done (reads := alloc.vec.Vec.deref rs) H.wfe hw1
          hV hK hdl (by rw [hder]; exact hdr.1) hdr.2 hrs
          (by have := H.room.rep; omega)
          (by have := H.room.reads
              have : rankAux L.B L.D fsR * L.Cr ≤ L.T * L.Cr := Nat.mul_le_mul_right _ (le_of_lt hlt)
              omega) hacc1)
        simp only [↓reduceIte, hadd, bind_ok, Std.uncurry_apply_pair]
        exact hcont g' hg'
      | false =>
        have hdl : ¬ o'.DepthLE L.lim := fun h => by simpa using hb.mpr (H.lim ▸ h)
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Std.uncurry_apply_pair]
        exact hcont g (acc_skip hV (Or.inl ⟨rs', o', hK, hdl⟩) hacc1)
    | Need q k =>
      obtain ⟨πq, hq, hS, hfresh⟩ := hs
      have hrr1 := readRepsRep_mono hx01 H.repsRep
      obtain ⟨ro, hro, hron, hros⟩ := spec_imp_exists (readReps_rep_mem_spec H.wfe hw1 hrr1 hq)
      simp only [hro, bind_ok]
      cases ro with
      | none =>
        have hnps : πq ∉ L.ps := hron.mp rfl
        have hK : L.K lfs = .leaf (.miss πq) := by simp only [LoopEnv.K, kindOf, hS, hnps, ↓reduceIte]
        have hleaf : (L.K lfs).IsLeaf := by rw [hK]; trivial
        have hcells1 := body_cells (heap1 := heap1) hcells (by omega)
        obtain ⟨⟨b1, seen2⟩, hins, hpost⟩ := spec_imp_exists (acc_miss H.wfe hw1 hV hK hq
          (by have := H.room.rep; omega) hacc1)
        simp only [hins, bind_ok, Std.uncurry_apply_pair]
        cases b1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Std.uncurry_apply_pair]
          refine spec_bind (after_leaf H.wit H.room.fixed hx01 hw1 hcs1 hD1 hlive1 hleaf
            (hpost.1 rfl) hcells1) ?_
          rintro ⟨s1, c2, m2⟩ hr
          exact (spec_ok _).mpr hr
        | true =>
          obtain ⟨hml, hacc2⟩ := hpost.2 rfl
          obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec missing q (by omega))
          simp only [↓reduceIte, hv1, bind_ok, Std.uncurry_apply_pair]
          refine spec_bind (after_leaf H.wit H.room.fixed hx01 hw1 hcs1 hD1 hlive1 hleaf
            (hacc2 v1 hv1v) hcells1) ?_
          rintro ⟨s1, c2, m2⟩ hr
          exact (spec_ok _).mpr hr
      | some rep =>
        obtain ⟨hps, hrep, hmem⟩ := hros rep rfl
        have hwr : 3 + repLen rep ≤ Usize.max := H.room.repLen rep hmem
        have hcl1 : heap1.cells.val.length + 8 < Usize.max := by
          have := H.room.lim
          have := H.room.lim8
          have : (rankAux L.B L.D fsR + 1) * (L.Cost + 5) ≤ L.T * (L.Cost + 5) :=
            Nat.mul_le_mul_right _ hlt
          rw [Nat.succ_mul] at this
          omega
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
        obtain ⟨ws, heap3, hwit, hx3, hw3, hcs3, hc3, hws⟩ := witnesses_spec H.raise hwX hcs1 hcl1 hΦ
          hrX mode (fun hm q => H.values hm lfs πq hre hS hps q) hwr
        rw [show ({ program := p, annotations := a, tables := t, request := r } :
            eval.context.Ctx).program.exprs.nodes.val = L.nodes from H.nodes] at hw3 hws
        rw [← H.modeEq] at hws
        have hx03 := heapExtends_trans hx01 hx3
        have hlive3 := live_mono hx3 hlive1
        have hD3 := depthRep_extend hx3 hD1
        have hcells3 := body_cells (L := L) (heap1 := heap3) hcells (by omega)
        simp only [hwit, bind_ok, Std.uncurry_apply_pair, alloc.vec.Vec.is_empty]
        by_cases hemp : ws.val.length = 0
        · have hwe : witnesses L.c πq (L.R πq).rep L.m = [] := by
            have := hws.length_eq
            exact List.eq_nil_of_length_eq_zero (by omega)
          have hK : L.K lfs = .leaf .empty := by
            simp only [LoopEnv.K, kindOf, hS, hps, ↓reduceIte, hwe]
          have hleaf : (L.K lfs).IsLeaf := by rw [hK]; trivial
          have hlen0 : ws.length = 0 := hemp
          simp only [hlen0, decide_true, ↓reduceIte, bind_ok, Std.uncurry_apply_pair]
          refine spec_bind (after_leaf H.wit H.room.fixed hx03 hw3 hcs3 hD3 hlive3 hleaf
            (acc_skip hV (Or.inr hK) (accAt_mono hx3 hacc1)) hcells3) ?_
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
          have hcells3' : heap3.cells.val.length ≤
              L.heap0.cells.val.length + (rankAux L.B L.D fsR + 1) * (L.Cost + 5) := hcells3
          obtain ⟨⟨c2, m2⟩, hop, hpo⟩ := spec_imp_exists (after_open H.wit H.room.fixed H.room.pool
            hx03 hw3 hcs3 hD3 hlive3 hK hfresh (Lists.placeMono hx3 hq) hws (accAt_mono hx3 hacc1)
            hcells3')
          simp only [hlenn, decide_false, Bool.false_eq_true, ↓reduceIte, hop, bind_ok,
            Std.uncurry_apply_pair]
          exact (spec_ok _).mpr hpo

/-- **The loop of `search`**: from a state of the invariant, it stops, with every leaf of the tree
visited (`Final`). -/
theorem search_loop1_spec {L : LoopEnv} {Lim : Nat} {p : ir.program.Program}
    {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request}
    {place : eval.outcome.Place} {mode : eval.query.astep.Mode} {reps : eval.query.astep.ReadReps}
    {limit : Usize} (H : LoopHyp L Lim p a t r place mode reps limit)
    (heap : eval.heap.Heap) (depths : eval.query.table.DepthTable) (memo : eval.outcome.Memo)
    (choices : eval.query.astep.Choices) (g : eval.query.astep.Gathered)
    (missing : alloc.vec.Vec eval.outcome.Place) (seen : eval.table.KeyTable) (searching : Bool)
    (hx : LoopInv L (heap, depths, memo, choices, g, missing, seen, searching)) :
    eval.query.astep.search_loop1 heap depths place mode p a t r reps limit memo choices g missing
      seen searching ⦃ LoopPost L ⦄ := by
  unfold eval.query.astep.search_loop1
  apply loop.spec_decr_nat (measure := loopMeasure L) (inv := LoopInv L)
  · rintro ⟨heap, depths, memo, choices, g, missing, seen, searching⟩ hx
    exact spec_mono (search_loop1_body_spec H heap depths memo choices g missing seen searching hx)
      (fun r hr => by cases r <;> exact hr)
  · exact hx

end Lemma.Link.QuerySearch
