module

public import Proofs.Query.RustSearchOk
public import Proofs.Query.RustSearchModes
public import Proofs.Machine.Env
public import Proofs.Bytes.RequestRoom

/-! The fields of `LoopHyp` from the
context of a search with no fixed entries.

- `witB`, `witB_le`: a bound `B` on the witnesses of the places with a set (the field `wit`).
- `node_env`: `StepEnv` and `StepSide` at every node (`witnesses_stepReady`), with `SideCost` a
  named premise at every node.
- `nodeOk_search`: the field `node` (`nodeOk_of_stepAt` with `node_env`).
- `fold_reads`, `fold_values`: the fields `reads` and `values` at a folded maker.
- `strict_fold_hs`: the premise `hs` of `strict_fold_spec`. The premises left: `StepAt` of the
  family, `RowsFixed` (for `SearchTotal`), `GoodP` of `π` and of the places with a set, `SideCost` at the nodes, the
  cost bounds `hCost`, `hCostN`, and the rooms (`LoopRoom`, `NodeRoom`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW
open Classical

/-- A bound on the witnesses of the places of `ps`. -/
noncomputable def witB (c : Ctx) (R : Place → ARec) (ps : List Place) (m : Mode) : Nat :=
  (ps.map fun ρ => (witnesses c ρ (R ρ).rep m).length).foldr max 0

theorem witB_le {c : Ctx} {R : Place → ARec} {m : Mode} : ∀ {ps : List Place}, ∀ ρ ∈ ps,
    (witnesses c ρ (R ρ).rep m).length ≤ witB c R ps m
  | [], ρ, h => by simp at h
  | x :: ps, ρ, h => by
    simp only [witB, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · have := witB_le (c := c) (R := R) (m := m) ρ h
      simp only [witB] at this
      omega

/-- The heap admitted at a node, with the same reachability and memo facts as `NodeOk`. -/
def AtNode (L : LoopEnv) (Lim : Nat) (P : eval.heap.Heap → Prop) : Prop :=
  ∀ (fs : List LFrame) (heap : eval.heap.Heap) (memo : eval.outcome.Memo), Reach L.K fs →
    HeapExtends L.heap0 heap → WfHeap L.nodes heap → CellsSmall heap →
    heap.cells.val.length ≤ Lim →
    MemoEntriesRep L.nodes heap memo (nodeEntries L.fixedL fs) →
    ((nodeEntries L.fixedL fs).map (·.place)).Nodup → P heap

abbrev NodeRoom (L : LoopEnv) (Lim : Nat) := AtNode L Lim HeapStepRoom

theorem NodeRoom.of_wide {L : LoopEnv} {Lim : Nat} (margin : Lim + 2 ^ 45 ≤ Usize.max) :
    NodeRoom L Lim := by
  intro fs heap memo reach ext wf small used entries nd
  exact .inl (by unfold HeapRoom; omega)

open Lemma.Bytes in
theorem NodeRoom.of_admitted {L : LoopEnv} {Lim N cells base : Nat}
    (admit : L.c.prog.queryRoom L.c.ann N cells base ≤ AddressWidth.w32.roomLimit)
    (bound : Lim ≤ base + Room.Hq L.c.prog L.c.ann N cells)
    (chunks : AtNode L Lim fun h =>
      (∀ c ∈ h.ids.val, AddressWidth.w32.fits c.val.length idBytes) ∧
      (∀ c ∈ h.rows.val, AddressWidth.w32.fits c.val.length rowBytes) ∧
      (∀ c ∈ h.dims.val, AddressWidth.w32.fits c.val.length dimBytes)) :
    NodeRoom L Lim := by
  intro fs heap memo reach ext wf small used entries nd
  obtain ⟨ids, rows, dims⟩ := chunks fs heap memo reach ext wf small used entries nd
  exact requestHeapStep admit (used.trans bound) ids rows dims

open Lemma.Bytes in
theorem chunk_fits {α : Type} {chunks : List (alloc.vec.Vec α)} {cs : List eval.heap.Cell}
    {lens : eval.heap.Cell → List Nat} {b : Nat} (width : b ≤ 24)
    (sized : ChunksSized chunks cs lens)
    (bound : ∀ c ∈ cs, ∀ n ∈ lens c, n * b ≤ AddressWidth.w32.roomLimit) :
    ∀ v ∈ chunks, AddressWidth.w32.fits v.val.length b := by
  intro v hv
  apply AddressWidth.fits_of_room _ (by change b < 2 ^ 28; omega)
  rcases sized v hv with small | ⟨c, hc, n, hn, le⟩
  · exact (Nat.mul_le_mul small width).trans (by decide)
  · exact (Nat.mul_le_mul_right _ le).trans (bound c hc n hn)

open Lemma.Bytes in
theorem NodeRoom.of_ranges {L : LoopEnv} {Lim N cells base : Nat}
    (admit : L.c.prog.queryRoom L.c.ann N cells base ≤ AddressWidth.w32.roomLimit)
    (bound : Lim ≤ base + Room.Hq L.c.prog L.c.ann N cells)
    (ranges : AtNode L Lim fun h => ∀ c ∈ h.cells.val,
      (∀ n ∈ idLens c, n * idBytes ≤ AddressWidth.w32.roomLimit) ∧
      (∀ n ∈ rowLens c, n * rowBytes ≤ AddressWidth.w32.roomLimit) ∧
      (∀ n ∈ dimLens c, n * dimBytes ≤ AddressWidth.w32.roomLimit)) :
    NodeRoom L Lim := by
  apply of_admitted admit bound
  intro fs heap memo reach ext wf small used entries nd
  have fit := ranges fs heap memo reach ext wf small used entries nd
  obtain ⟨ids, _, dims, rows, _⟩ := wf.sized.2.2.2
  exact ⟨chunk_fits (by decide) ids (fun c hc => (fit c hc).1),
    chunk_fits (by decide) rows (fun c hc => (fit c hc).2.1),
    chunk_fits (by decide) dims (fun c hc => (fit c hc).2.2)⟩

/-- **`StepEnv` and `StepSide` at a node with physical room** (`witnesses_stepReady`): the context of the world,
the records exact at the places with a set, `GoodP` of them and of `π`, and `SideCost` at every
node. -/
theorem node_env_at {A : Annotations} {LL : Limits} {w : World} (H : TS.Hyp w A LL)
    (hann : w.ctx.ann = A) {L : LoopEnv} {ctx : eval.context.Ctx} {π : Place}
    (hc : L.c = w.ctx) (hfx : L.fixedL = []) (hnodes : ctx.program.exprs.nodes.val = L.nodes)
    (hC : CtxRep ctx L.heap0 w.ctx) (hWf : WfCtx ctx L.heap0) (hR : StepInput w.ctx)
    (hδ : w.ctx.δ = δRust)
    (hA : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ)) (hg : ∀ ρ ∈ L.ps, GoodP w A ρ)
    (hgπ : GoodP w A π) (hst : TS.SearchStep L.m π)
    (hcost : ∀ fs, Reach L.K fs → TS.SideCost w.ctx (Memo.ofEntries (nodeEntries L.fixedL fs)) π) :
    ∀ (fs : List LFrame) (heap : eval.heap.Heap) (memo : eval.outcome.Memo), Reach L.K fs →
      HeapExtends L.heap0 heap → WfHeap L.nodes heap → CellsSmall heap →
      HeapStepRoom heap →
      MemoEntriesRep L.nodes heap memo (nodeEntries L.fixedL fs) →
      ((nodeEntries L.fixedL fs).map (·.place)).Nodup →
      StepEnv ctx heap L.c LL memo (nodeEntries L.fixedL fs) ∧
        StepSide L.c (Memo.ofEntries (nodeEntries L.fixedL fs)) π := by
  intro fs heap memo hr hx hw hcs room hME hnd
  have hcf := hcost fs hr
  have hK : L.K = kindOf L.c L.R L.ps L.m L.S [] := by simp only [LoopEnv.K, hfx]
  rw [hK] at hr
  obtain ⟨hW, hdom⟩ := node_wit hr
  rw [hfx] at hME hnd hcf ⊢
  rw [hc] at hW ⊢
  have hw' : WfHeap ctx.program.exprs.nodes.val heap := hnodes ▸ hw
  exact TS.witnesses_stepReady H hann (Machine.ctxRep_mono hx hWf hC) (Machine.wfCtx_mono hx hw' hWf) hR hδ
    (hnodes ▸ hME) room hcs hnd hW hdom hA hg hgπ hst hcf

/-- **`StepEnv` and `StepSide` at every node** (`witnesses_stepReady`): the context of the world,
the records exact at the places with a set, `GoodP` of them and of `π`, and `SideCost` at every
node. -/
theorem node_env {A : Annotations} {LL : Limits} {w : World} (H : TS.Hyp w A LL)
    (hann : w.ctx.ann = A) {L : LoopEnv} {Lim : Nat} {ctx : eval.context.Ctx} {π : Place}
    (hc : L.c = w.ctx) (hfx : L.fixedL = []) (hnodes : ctx.program.exprs.nodes.val = L.nodes)
    (hC : CtxRep ctx L.heap0 w.ctx) (hWf : WfCtx ctx L.heap0) (hR : StepInput w.ctx)
    (hδ : w.ctx.δ = δRust) (hLim : NodeRoom L Lim)
    (hA : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ)) (hg : ∀ ρ ∈ L.ps, GoodP w A ρ)
    (hgπ : GoodP w A π) (hst : TS.SearchStep L.m π)
    (hcost : ∀ fs, Reach L.K fs → TS.SideCost w.ctx (Memo.ofEntries (nodeEntries L.fixedL fs)) π) :
    ∀ (fs : List LFrame) (heap : eval.heap.Heap) (memo : eval.outcome.Memo), Reach L.K fs →
      HeapExtends L.heap0 heap → WfHeap L.nodes heap → CellsSmall heap →
      heap.cells.val.length ≤ Lim →
      MemoEntriesRep L.nodes heap memo (nodeEntries L.fixedL fs) →
      ((nodeEntries L.fixedL fs).map (·.place)).Nodup →
      StepEnv ctx heap L.c LL memo (nodeEntries L.fixedL fs) ∧
        StepSide L.c (Memo.ofEntries (nodeEntries L.fixedL fs)) π := by
  intro fs heap memo hr hx hw hcs hcl hME hnd
  exact node_env_at H hann hc hfx hnodes hC hWf hR hδ hA hg hgπ hst hcost fs heap memo hr hx hw hcs
    (hLim fs heap memo hr hx hw hcs hcl hME hnd) hME hnd

/-- **The field `node`** of `LoopHyp`, from `StepAt` of the family of `π`. -/
theorem nodeOk_search {fam : Expr → Prop} (hSA : StepAt fam) {A : Annotations} {LL : Limits}
    {w : World} (H : TS.Hyp w A LL) (hann : w.ctx.ann = A) {L : LoopEnv} {Lim : Nat}
    {ctx : eval.context.Ctx} {place : eval.outcome.Place} {π : Place}
    (hc : L.c = w.ctx) (hfx : L.fixedL = []) (hnodes : ctx.program.exprs.nodes.val = L.nodes)
    (hSdef : L.S = stepRes L.c π) (hp : PlaceRep L.nodes L.heap0 place π) (hfam : fam π.expr)
    (hfits : ∀ q, π.expr = .number q → Fits q)
    (hx : L.c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u)
    (hTot : SearchTotal L.c π L.K L.fixedL)
    (hC : CtxRep ctx L.heap0 w.ctx) (hWf : WfCtx ctx L.heap0) (hR : StepInput w.ctx)
    (hδ : w.ctx.δ = δRust) (hLim : NodeRoom L Lim)
    (hA : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ)) (hg : ∀ ρ ∈ L.ps, GoodP w A ρ)
    (hgπ : GoodP w A π) (hst : TS.SearchStep L.m π)
    (hcost : ∀ fs, Reach L.K fs → TS.SideCost w.ctx (Memo.ofEntries (nodeEntries L.fixedL fs)) π)
    (hCost : ∀ fs rs o, Reach L.K fs → L.S (nodeEntries L.fixedL fs) = .done rs o →
      16 + 4 * max rs.dedup.length o.listLen + suppliedCost L.c π + shapeCost π ≤ L.Cost)
    (hCostN : 16 + suppliedCost L.c π + shapeCost π ≤ L.Cost) :
    NodeOk L ctx place Lim :=
  nodeOk_of_stepAt (LL := LL) hSA hnodes hSdef hp hfam hfits hx hTot
    (node_env H hann hc hfx hnodes hC hWf hR hδ hLim hA hg hgπ hst hcost) hCost hCostN

/-- **The field `node`** of `LoopHyp` with the cost free of `suppliedCost`: from
`StepAt` of the family of `π` and `StepRefinesGrow.given`, the objects of a `given` at every node
in `L.Ob` (`nodeOk_of_stepGrow`). -/
theorem nodeOk_searchG {fam : Expr → Prop} (hSA : StepAt fam) (hGG : StepRefinesGrow.given) (hProj : StepRefinesGrow.project)
    (hNB : StepRefinesGrow.nameBinder)
    {A : Annotations} {LL : Limits}
    {w : World} (H : TS.Hyp w A LL) (hann : w.ctx.ann = A) {L : LoopEnv} {Lim : Nat}
    {ctx : eval.context.Ctx} {place : eval.outcome.Place} {π : Place}
    (hc : L.c = w.ctx) (hfx : L.fixedL = []) (hnodes : ctx.program.exprs.nodes.val = L.nodes)
    (hSdef : L.S = stepRes L.c π) (hp : PlaceRep L.nodes L.heap0 place π) (hfam : fam π.expr)
    (hfits : ∀ q, π.expr = .number q → Fits q)
    (hx : L.c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u)
    (hTot : SearchTotal L.c π L.K L.fixedL)
    (hC : CtxRep ctx L.heap0 w.ctx) (hWf : WfCtx ctx L.heap0) (hR : StepInput w.ctx)
    (hδ : w.ctx.δ = δRust) (hLim : NodeRoom L Lim)
    (hA : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ)) (hg : ∀ ρ ∈ L.ps, GoodP w A ρ)
    (hgπ : GoodP w A π) (hst : TS.SearchStep L.m π)
    (hcost : ∀ fs, Reach L.K fs → TS.SideCost w.ctx (Memo.ofEntries (nodeEntries L.fixedL fs)) π)
    (hCost : (∀ l fb, π.expr ≠ .given l fb) → ∀ fs rs o, Reach L.K fs →
      L.S (nodeEntries L.fixedL fs) = .done rs o →
      searchStepCost π (16 + 4 * max rs.dedup.length o.listLen + shapeCost π) ≤ L.Cost)
    (hCostN : NeedCost π L.Cost)
    (hOb : ∀ fs, Reach L.K fs →
      ∀ x ∈ GrowObjs.given L.c (Memo.ofEntries (nodeEntries L.fixedL fs)) π, x ∈ L.Ob) :
    NodeOk L ctx place Lim :=
  nodeOk_of_stepGrow (LL := LL) hSA hGG hProj hNB hnodes hSdef hp hfam hfits hx hTot
    (node_env H hann hc hfx hnodes hC hWf hR hδ hLim hA hg hgπ hst hcost) hCost hCostN hOb

/-- The selected heap has room from its own previously allocated chunks. -/
theorem nodeOkAt_search {fam : Expr → Prop} (hSA : StepAt fam) {A : Annotations} {LL : Limits}
    {w : World} (H : TS.Hyp w A LL) (hann : w.ctx.ann = A) {L : LoopEnv} {Lim : Nat}
    {ctx : eval.context.Ctx} {place : eval.outcome.Place} {π : Place}
    (hc : L.c = w.ctx) (hfx : L.fixedL = []) (hnodes : ctx.program.exprs.nodes.val = L.nodes)
    (hSdef : L.S = stepRes L.c π) (hp : PlaceRep L.nodes L.heap0 place π) (hfam : fam π.expr)
    (hfits : ∀ q, π.expr = .number q → Fits q)
    (hx : L.c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u)
    (hTot : SearchTotal L.c π L.K L.fixedL)
    (hC : CtxRep ctx L.heap0 w.ctx) (hWf : WfCtx ctx L.heap0) (hR : StepInput w.ctx)
    (hδ : w.ctx.δ = δRust) {heap : eval.heap.Heap} (hLim : HeapStepRoom heap)
    (hA : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ)) (hg : ∀ ρ ∈ L.ps, GoodP w A ρ)
    (hgπ : GoodP w A π) (hst : TS.SearchStep L.m π)
    (hcost : ∀ fs, Reach L.K fs → TS.SideCost w.ctx (Memo.ofEntries (nodeEntries L.fixedL fs)) π)
    (hCost : ∀ fs rs o, Reach L.K fs → L.S (nodeEntries L.fixedL fs) = .done rs o →
      16 + 4 * max rs.dedup.length o.listLen + suppliedCost L.c π + shapeCost π ≤ L.Cost)
    (hCostN : 16 + suppliedCost L.c π + shapeCost π ≤ L.Cost) :
    NodeOkAt L ctx place Lim heap :=
  nodeOkAt_of_stepAt (LL := LL) hSA hnodes hSdef hp hfam hfits hx hTot
    (fun fs memo reach ext wf small _ => node_env_at H hann hc hfx hnodes hC hWf hR hδ
      hA hg hgπ hst hcost fs heap memo reach ext wf small hLim) hCost hCostN

theorem nodeOkAt_searchG {fam : Expr → Prop} (hSA : StepAt fam) (hGG : StepRefinesGrow.given) (hProj : StepRefinesGrow.project)
    (hNB : StepRefinesGrow.nameBinder)
    {A : Annotations} {LL : Limits}
    {w : World} (H : TS.Hyp w A LL) (hann : w.ctx.ann = A) {L : LoopEnv} {Lim : Nat}
    {ctx : eval.context.Ctx} {place : eval.outcome.Place} {π : Place}
    (hc : L.c = w.ctx) (hfx : L.fixedL = []) (hnodes : ctx.program.exprs.nodes.val = L.nodes)
    (hSdef : L.S = stepRes L.c π) (hp : PlaceRep L.nodes L.heap0 place π) (hfam : fam π.expr)
    (hfits : ∀ q, π.expr = .number q → Fits q)
    (hx : L.c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u)
    (hTot : SearchTotal L.c π L.K L.fixedL)
    (hC : CtxRep ctx L.heap0 w.ctx) (hWf : WfCtx ctx L.heap0) (hR : StepInput w.ctx)
    (hδ : w.ctx.δ = δRust) {heap : eval.heap.Heap} (hLim : HeapStepRoom heap)
    (hA : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ)) (hg : ∀ ρ ∈ L.ps, GoodP w A ρ)
    (hgπ : GoodP w A π) (hst : TS.SearchStep L.m π)
    (hcost : ∀ fs, Reach L.K fs → TS.SideCost w.ctx (Memo.ofEntries (nodeEntries L.fixedL fs)) π)
    (hCost : (∀ l fb, π.expr ≠ .given l fb) → ∀ fs rs o, Reach L.K fs →
      L.S (nodeEntries L.fixedL fs) = .done rs o →
      searchStepCost π (16 + 4 * max rs.dedup.length o.listLen + shapeCost π) ≤ L.Cost)
    (hCostN : NeedCost π L.Cost)
    (hOb : ∀ fs, Reach L.K fs →
      ∀ x ∈ GrowObjs.given L.c (Memo.ofEntries (nodeEntries L.fixedL fs)) π, x ∈ L.Ob) :
    NodeOkAt L ctx place Lim heap :=
  nodeOkAt_of_stepGrow (LL := LL) hSA hGG hProj hNB hnodes hSdef hp hfam hfits hx hTot
    (fun fs memo reach ext wf small _ => node_env_at H hann hc hfx hnodes hC hWf hR hδ
      hA hg hgπ hst hcost fs heap memo reach ext wf small hLim) hCost hCostN hOb

/-- **The field `reads`** at a folded maker: a done leaf reads the operands. -/
theorem fold_reads {c : Ctx} {R : Place → ARec} {ps : List Place} {m : Mode} {π : Place}
    {πs : List Place} (hfo : foldOperands c π = some πs) :
    ∀ fs rs o, Reach (SK c R ps m π) fs → SK c R ps m π fs = .leaf (.done rs o) →
      rs.dedup.length ≤ πs.dedup.length := by
  intro fs rs o hr hk
  obtain ⟨M, -, -, hs, -⟩ := leaf_done_sound hr hk
  rw [step_reads_fold hfo hs]

/-- **The field `values`** at a folded maker whose operands have sets, none `top`: a place needed
at a node is an operand. -/
theorem fold_values {c : Ctx} {R : Place → ARec} {ps : List Place} {m : Mode} {π : Place}
    {πs : List Place} (hfo : foldOperands c π = some πs)
    (hTot : SearchTotal c π (SK c R ps m π) [])
    (htop : (πs.map fun ρ => (R ρ).rep).any ARep.isTop = false) :
    ∀ fs πq, Reach (SK c R ps m π) fs → stepRes c π (nodeEntries [] fs) = .need πq →
      ∀ q, (R πq).rep ≠ .top q := by
  intro fs πq hr hS q hq
  obtain ⟨M', rs, o, -, hs, hfm⟩ := stepRes_need hS (hTot fs hr)
  have hmem : πq ∈ πs := step_reads_fold hfo hs ▸ (firstMissing_some hfm).1
  have : (πs.map fun ρ => (R ρ).rep).any ARep.isTop = true :=
    List.any_eq_true.mpr ⟨_, List.mem_map_of_mem hmem, by rw [hq]; rfl⟩
  rw [htop] at this
  cases this

/-! ## The search of a folded maker -/

/-- The loop of the search of `strict_fold` at `π`: the mode `values`, no fixed entries, the reads
bounded by the operands `πs`, the witnesses by `witB`. -/
noncomputable def foldEnv (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (w : World)
    (R : Place → ARec) (ps : List Place) (π : Place) (πs : List Place) (Cost : Nat) : LoopEnv where
  nodes := ctx.program.exprs.nodes.val
  heap0 := heap
  c := w.ctx
  R := R
  ps := ps
  m := .values
  S := stepRes w.ctx π
  fixedR := []
  fixedL := []
  lim := w.depthLimit
  Cr := πs.dedup.length
  Cost := Cost
  B := witB w.ctx R ps .values

/-- Rust can enter the values search only for a non-violation maker
whose operands have no Top record. The scan itself allocates no heap cells. -/
def FoldGate (R : Place → ARec) (π : Place) (πs : List Place) : Prop :=
  foldViolate π.expr = false ∧ (πs.map fun ρ => (R ρ).rep).any ARep.isTop = false

noncomputable def foldGrowth (R : Place → ARec) (π : Place) (πs : List Place) (L : LoopEnv) : Nat :=
  if FoldGate R π πs then L.T * (L.Cost + 5) else 0

/-- The table of the instance of a folded size has the unit. -/
theorem fold_size {c : Ctx} {π : Place} {πs : List Place} (hfo : foldOperands c π = some πs)
    {mm u : Nat} (he : π.expr = .sizeOf mm u) :
    ∃ (D : Definition) (e : Expr), c.prog.definitions[π.frame.instance.definition]? = some D ∧
      D.size mm u = some e := by
  obtain ⟨Φ, x⟩ := π
  simp only at he
  subst he
  obtain ⟨D, hD, e, he, -⟩ : ∃ D, c.prog.definitions[Φ.instance.definition]? = some D ∧
      ∃ e, D.size mm u = some e ∧ [(⟨Φ, e⟩ : Place)] = πs := by
    simpa [foldOperands, Option.bind_eq_some_iff] using hfo
  exact ⟨D, e, hD, he⟩

theorem foldLoopHyp {fam : Expr → Prop} (hSA : StepAt fam) {A : Annotations} {LL : Limits}
    {w : World} (H : TS.Hyp w A LL) (hann : w.ctx.ann = A)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {π : Place} {πs : List Place} {Cost Lim : Nat}
    (hC : CtxRep ctx heap w.ctx) (hWf : WfCtx ctx heap) (hR : StepInput w.ctx)
    (hδ : w.ctx.δ = δRust) (hn : WfExprs ctx.program.exprs.nodes.val)
    (h : ReadRepsRep ctx.program.exprs.nodes.val heap rr ps R) (hlimit : limit.val = w.depthLimit)
    (hfo : foldOperands w.ctx π = some πs)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place π) (hfam : fam π.expr)
    (hfits : ∀ q, π.expr = .number q → Fits q)
    (hx : w.ctx.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u)
    (hsz : ∀ m u, π.expr = .sizeOf m u → π.frame = π.frame.instance.sizeFrame)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ ps, GoodP w A ρ) (hgπ : GoodP w A π)
    (hRF : TS.RowsFixed w)
    (hcost : ∀ fs, Reach (SK w.ctx R ps .values π) fs →
      TS.SideCost w.ctx (Memo.ofEntries (nodeEntries [] fs)) π)
    (hCost : ∀ fs rs o, Reach (SK w.ctx R ps .values π) fs →
      stepRes w.ctx π (nodeEntries [] fs) = .done rs o →
      16 + 4 * max rs.dedup.length o.listLen + suppliedCost w.ctx π + shapeCost π ≤ Cost)
    (hCostN : 16 + suppliedCost w.ctx π + shapeCost π ≤ Cost)
    (hroom : LoopRoom (foldEnv ctx heap w R ps π πs Cost) Lim rr)
    (hLim : NodeRoom (foldEnv ctx heap w R ps π πs Cost) Lim) :
    (πs.map fun ρ => (R ρ).rep).any ARep.isTop = false →
    LoopHyp (foldEnv ctx heap w R ps π πs Cost) Lim ctx.program ctx.annotations ctx.tables
      ctx.request place .Values rr limit := by
  intro htop
  set L := foldEnv ctx heap w R ps π πs Cost with hL
  have hK : L.K = SK w.ctx R ps .values π := rfl
  have hk : Folded π.expr := folded_of_operands hfo
  have hsize : ∀ mm u, π.expr = .sizeOf mm u → π.frame = π.frame.instance.sizeFrame ∧
      ∃ (D : Definition) (e : Expr), w.ctx.prog.definitions[π.frame.instance.definition]? = some D ∧
        D.size mm u = some e := fun mm u he => ⟨hsz mm u he, fold_size hfo he⟩
  have hTot : SearchTotal w.ctx π (SK w.ctx R ps .values π) [] :=
    searchTotal_witnesses H hRF hA hg hgπ (folded_notElement hk) (Or.inr (Or.inl hk))
      (fun h => nomatch h) hsize
  exact
    { nodes := rfl
      wfe := hn
      raise := ⟨hC.1, hWf.1, hδ, hWf.2.2.2.2⟩
      modeEq := rfl
      values := fun _ fs πq hr hS _ q => fold_values hfo hTot htop fs πq hr hS q
      repsRep := h
      lim := hlimit
      wit := wit_of_ps witB_le
      reads := fold_reads hfo
      room := hroom
      node := nodeOk_search (LL := LL) hSA H hann (L := L) (ctx := ctx) rfl rfl rfl rfl hp hfam
        hfits hx hTot hC hWf hR hδ hLim hA hg hgπ (searchStep_values hk) hcost hCost hCostN }

/-- **The premise `hs` of `strict_fold_spec`**: the search in the mode `values` gives `Ok` and
`SearchOk`. -/
theorem strict_fold_hs {fam : Expr → Prop} (hSA : StepAt fam) {A : Annotations} {LL : Limits}
    {w : World} (H : TS.Hyp w A LL) (hann : w.ctx.ann = A)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {π : Place} {πs : List Place} {Cost Lim : Nat}
    (hC : CtxRep ctx heap w.ctx) (hWf : WfCtx ctx heap) (hR : StepInput w.ctx)
    (hδ : w.ctx.δ = δRust) (hn : WfExprs ctx.program.exprs.nodes.val) (hcs : CellsSmall heap)
    (hD : DepthRep ctx.program.exprs.nodes.val heap depths)
    (h : ReadRepsRep ctx.program.exprs.nodes.val heap rr ps R) (hlimit : limit.val = w.depthLimit)
    (hfo : foldOperands w.ctx π = some πs)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place π) (hfam : fam π.expr)
    (hfits : ∀ q, π.expr = .number q → Fits q)
    (hx : w.ctx.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u)
    (hsz : ∀ m u, π.expr = .sizeOf m u → π.frame = π.frame.instance.sizeFrame)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ ps, GoodP w A ρ) (hgπ : GoodP w A π)
    (hRF : TS.RowsFixed w)
    (hcost : ∀ fs, Reach (SK w.ctx R ps .values π) fs →
      TS.SideCost w.ctx (Memo.ofEntries (nodeEntries [] fs)) π)
    (hCost : ∀ fs rs o, Reach (SK w.ctx R ps .values π) fs →
      stepRes w.ctx π (nodeEntries [] fs) = .done rs o →
      16 + 4 * max rs.dedup.length o.listLen + suppliedCost w.ctx π + shapeCost π ≤ Cost)
    (hCostN : 16 + suppliedCost w.ctx π + shapeCost π ≤ Cost)
    (hroom : FoldGate R π πs → LoopRoom (foldEnv ctx heap w R ps π πs Cost) Lim rr)
    (hLim : NodeRoom (foldEnv ctx heap w R ps π πs Cost) Lim) :
    foldViolate π.expr = false → (∀ ρ ∈ πs, ρ ∈ ps) → (πs.map fun ρ => (R ρ).rep).any ARep.isTop = false →
      eval.query.astep.search heap depths { ctx := ctx, reps := rr, limit := limit } place
        .Values (Array.to_slice (Std.Array.empty eval.outcome.Entry))
        (alloc.vec.Vec.new eval.outcome.Place) ⦃ r =>
        ∃ g, r.1 = .Ok g ∧ SearchOk ctx.program.exprs.nodes.val w R .values π heap r.2.1 r.2.2.1 g ∧
          r.2.1.cells.val.length ≤
            heap.cells.val.length + foldGrowth R π πs (foldEnv ctx heap w R ps π πs Cost) ⦄ := by
  intro maker hall htop
  have gate : FoldGate R π πs := ⟨maker,htop⟩
  specialize hroom gate
  rw [foldGrowth,ite_eq_left gate]
  set L := foldEnv ctx heap w R ps π πs Cost with hL
  have hK : L.K = SK w.ctx R ps .values π := rfl
  have hk : Folded π.expr := folded_of_operands hfo
  have hsize : ∀ mm u, π.expr = .sizeOf mm u → π.frame = π.frame.instance.sizeFrame ∧
      ∃ (D : Definition) (e : Expr), w.ctx.prog.definitions[π.frame.instance.definition]? = some D ∧
        D.size mm u = some e := fun mm u he => ⟨hsz mm u he, fold_size hfo he⟩
  have hTot : SearchTotal w.ctx π (SK w.ctx R ps .values π) [] :=
    searchTotal_witnesses H hRF hA hg hgπ (folded_notElement hk) (Or.inr (Or.inl hk))
      (fun h => nomatch h) hsize
  have HL := foldLoopHyp hSA H hann hC hWf hR hδ hn h hlimit hfo hp hfam hfits hx hsz
    hA hg hgπ hRF hcost hCost hCostN hroom hLim htop
  refine spec_mono (search_ok_spec (L := L) (look := { ctx := ctx, reps := rr, limit := limit }) HL
    depths _ _ (by simp [Array.to_slice, Std.Array.empty]; rfl) rfl rfl hWf.2.2.1 hcs hD
    (by have := hroom.rep; simp; omega) rfl rfl rfl hA (folded_notElement hk) H hRF hg hgπ
    (Or.inr (Or.inl hk)) (fun h => nomatch h) hsize
    (fun M rs o hs ρ hρ => hall ρ (step_reads_fold hfo hs ▸ hρ))) ?_
  rintro r ⟨g, h1, h2, h3⟩
  exact ⟨g, h1, h2, grow_nil.mp h3⟩

end Lemma.Link.QuerySearch
