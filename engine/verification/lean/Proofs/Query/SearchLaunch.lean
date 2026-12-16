module
public import Proofs.Query.RustLists2Keyed
public import Proofs.Bytes.Reads
public import Proofs.Query.RustWorldRulesGivenAll
public import Proofs.Plan.OccRep
public import Proofs.Query.QueryAStepLookup
public import Proofs.Query.RustAStepAdd

/-! The actual node lookup, search mode and charge of a call from abstract_step.
Keep the loop premises before the semantic postcondition forgets them. -/

@[expose] public section

open Lemma.Proofs Classical Aeneas Aeneas.Std Result Lemma.Link Lemma.Ir Lemma.Link.QuerySearch
open Lemma.Link.HeapSpec Lemma.Ir.AbsStep

namespace Lemma.Link.QueryAStep

/-- An end reads its operand and at most the pending place of the selected thunk. -/
theorem end_read_tail (first : Bool) {c : Ctx} {M : Memo} {Φ : Ir.Frame} {l : Expr} {rs o}
    (hs : Step c M ⟨Φ, Lists.endExpr first l⟩ rs o) :
    ∃ tl, rs = ⟨Φ, l⟩ :: tl ∧ tl.length ≤ 1 := by
  rcases Lists.end_step_inv first hs with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl, _⟩ |
    ⟨_, _, _, rt, _, _, _, hf, rfl⟩
  · exact ⟨[], rfl, by simp⟩
  · exact ⟨[], rfl, by simp⟩
  · exact ⟨rt, rfl, Lists.forces_len_le hf⟩

/-- A map step reads exactly its operand. -/
theorem map_read_eq {c : Ctx} {M : Memo} {Φ : Ir.Frame} {l b : Expr} {rs o}
    (hs : Step c M ⟨Φ, .map l b⟩ rs o) : rs = [⟨Φ, l⟩] := by cases hs <;> rfl

def directMode (n : ir.program.Node) : Option eval.query.astep.Mode :=
  match n with
  | .Project .. => some .Pass
  | _ => searchNode n

theorem directMode_of_search {n m} (h : searchNode n = some m) : directMode n = some m := by
  cases n <;> first | exact h | cases h

def OperandLimit (h : eval.heap.Heap) (rr : eval.query.astep.ReadReps) : ir.program.Node → Prop
  | .And es | .Or es => es.val.length ≤ 2^28 ∧ h.cells.val.length + es.val.length + 1 ≤ 2^55 ∧
      ∃ nodes gs R, WfHeap nodes h ∧ ReadRepsRep nodes h rr gs R
  | .Unique .. | .Index .. | .Lookup .. => False
  | .Prim .. | .Range .. | .Lower .. | .Upper .. | .Member .. | .Violate .. | .SizeOf .. => False
  | .First .. | .Last .. | .Map .. | .Filter .. | .Sort .. | .Find .. | .Any .. | .All .. | .Sum .. | .Product .. => False
  | _ => True

/-- The step producer returns every occurrence before the depth test.
This bound is independent of the retained accumulator and its distinct-read cost. -/
def RawLeaves (L : LoopEnv) : Prop :=
  ∀ fs rs o, Reach L.K fs → L.K fs = .leaf (.done rs o) → rs.length ≤ Lemma.Bytes.readsCap

theorem rawLeaves {c : Ctx} {π : Place} {R gs m} (rep : StepInput c)
    (site : c.prog.HasExpr π.expr ∨ ∃ a b, π.expr = .sizeOf a b)
    (kind : Searched π.expr ∨ Folded π.expr) :
    ∀ fs rs o, Reach (SK c R gs m π) fs → SK c R gs m π fs = .leaf (.done rs o) →
      rs.length ≤ Lemma.Bytes.readsCap := by
  intro fs rs o reach leaf
  obtain ⟨M,-,-,step,-⟩ := leaf_done_sound reach leaf
  have count := rep.1.2.1
  refine Lemma.Bytes.step_reads_le_of_list ?_ (count.2.2.2.2.2.2.2.1 _) site
    (fun d hd => (count.2.2.2.1 d hd).2.1) rep.2.2.2.2.2.2.2.2 step
  intro list
  obtain ⟨Φ,x⟩ := π
  cases x <;> simp [Searched,Folded,Expr.bodyOp?] at kind list

/-- The actual operand count before any lookup can suspend or remove duplicates. -/
def RawSite (ctx : eval.context.Ctx) (p : eval.outcome.Place) : Prop :=
  ∀ n, ctx.program.exprs.nodes.val[p.expr.val]? = some n → (nodeParts n).length ≤ 2^28

theorem rawSite {ctx : eval.context.Ctx} {p : eval.outcome.Place} {c : Ctx} {x : Expr}
    (rep : StepInput c) (site : c.prog.HasExpr x ∨ ∃ a b, x = .sizeOf a b)
    (expr : ExprRep ctx.program.exprs.nodes.val p.expr.val x) : RawSite ctx p := by
  intro n slot
  rw [(expr.parts_rep slot).length_eq]
  rcases site with mem | ⟨a,b,rfl⟩
  · exact rep.1.2.1.2.2.2.2.2.2.2.1 _ mem
  · simp [Expr.parts]

/-- Inputs of the concrete given at a single visit, before the search
changes the memo or advances the choices. -/
def GivenReady (ctx : eval.context.Ctx) (p : eval.outcome.Place) (h : eval.heap.Heap)
    (m : eval.outcome.Memo) (u : Usize) : Prop :=
  ∃ c LL es Φ l, StepEnv ctx h c LL m es ∧ PendingOk c (Memo.ofEntries es) ∧
    FrameRep ctx.program.exprs.nodes.val h p.frame.val Φ ∧ NatRep u l

theorem visitDimensions {w A LL ctx heap depths limit rr gs R}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R) : Machine.GlobalBytes.DimensionEnv ctx :=
  ⟨w.ctx,E.hC.1,E.hR.1.2,
      .of_small (Nat.le_of_not_gt fun lt => E.H.setup.planned.hsmall (Or.inr (Or.inl lt))),
      E.H.setup.planned.haccepted.htyped.2.1⟩

/-- The fixed-list search carries a typed memo at every reachable visit. -/
def BodyInput (ctx : eval.context.Ctx) (p : eval.outcome.Place) (h : eval.heap.Heap)
    (m : eval.outcome.Memo) : Prop :=
  ∃ (w : World), ∃ A LL es Φ x, StepEnv ctx h w.ctx LL m es ∧
    PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,x⟩ ∧
    Ir.QueryDepthW.TS.Hyp w A LL ∧ GoodP w A ⟨Φ,x⟩ ∧
    Ir.QueryDepthW.TS.MemoTyW w.ctx.prog A (Memo.ofEntries es)

/-- Only the abstract operator handles junctions, find, quantifiers and keyed construction.
A direct visit retains the literal fit or the actual frame for application. -/
def VisitInput (ctx : eval.context.Ctx) (p : eval.outcome.Place) (h : eval.heap.Heap)
    (m : eval.outcome.Memo) : ir.program.Node → Prop
  | .Number q => Rational.Valid q
  | .Apply _ n args => WfExprs ctx.program.exprs.nodes.val ∧ ∃ Φ nl ars,
      FrameRep ctx.program.exprs.nodes.val h p.frame.val Φ ∧ NatRep n nl ∧
      ArgsRep ctx.program.exprs.nodes.val args.val ars
  | .Given u _ => HeapStepRoom h → GivenReady ctx p h m u
  | .Filter .. | .Sort .. | .Sum .. | .Product .. => HeapStepRoom h → BodyInput ctx p h m
  | .And .. | .Or .. | .Find .. | .Any .. | .All .. | .Unique .. | .Index .. => False
  | _ => True

def VisitSite (ctx : eval.context.Ctx) (p : eval.outcome.Place) (L : LoopEnv) (lim : Nat) : Prop :=
  RawSite ctx p ∧ Machine.GlobalBytes.DimensionEnv ctx ∧ ∀ n, ctx.program.exprs.nodes.val[p.expr.val]? = some n →
    ∀ fs h m, Reach L.K fs → HeapExtends L.heap0 h → WfHeap L.nodes h → CellsSmall h →
      h.cells.val.length ≤ lim → MemoEntriesRep L.nodes h m (nodeEntries L.fixedL fs) →
      ((nodeEntries L.fixedL fs).map (·.place)).Nodup → VisitInput ctx p h m n

def OrdinaryVisit : Expr → Prop
  | .number .. | .apply .. | .given .. | .filter .. | .sort .. | .sum .. | .product ..
  | .and .. | .or .. | .find .. | .any .. | .all .. | .unique .. | .index .. => False
  | _ => True

theorem visitOther {ctx p L lim x} (dims : Machine.GlobalBytes.DimensionEnv ctx) (raw : RawSite ctx p)
    (expr : ExprRep ctx.program.exprs.nodes.val p.expr.val x)
    (other : OrdinaryVisit x) : VisitSite ctx p L lim := by
  refine ⟨raw,dims,?_⟩
  intro n slot fs h m reach ext wf small size memo nd
  have found : ∃ k, ctx.program.exprs.nodes.val[p.expr.val]? = some k ∧ VisitInput ctx p h m k := by
    clear slot
    cases expr <;> first | exact False.elim other | (refine ⟨_,by assumption,?_⟩; trivial)
  obtain ⟨k,get,ready⟩ := found
  cases Option.some.inj (get.symm.trans slot)
  exact ready

theorem directInput {ctx : eval.context.Ctx} {p : eval.outcome.Place} {h m n mode x Φ}
    (kind : directMode n = some mode) (slot : ctx.program.exprs.nodes.val[p.expr.val]? = some n)
    (rep : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,x⟩) (we : WfExprs ctx.program.exprs.nodes.val)
    (fit : ∀ q, x = .number q → Fits q)
    (given : ∀ u fb, n = .Given u fb → HeapStepRoom h → GivenReady ctx p h m u) : VisitInput ctx p h m n := by
  obtain ⟨frame,expr⟩ := rep
  have found : ∃ k, ctx.program.exprs.nodes.val[p.expr.val]? = some k ∧
      ∀ mode, directMode k = some mode →
      (∀ u fb, k = .Given u fb → HeapStepRoom h → GivenReady ctx p h m u) → VisitInput ctx p h m k := by
    clear slot kind given
    cases expr with
    | number get valid eq sz =>
      exact ⟨_,get,fun _ _ _ => Rational.valid_iff.mpr ⟨valid,fit _ (by rw [eq])⟩⟩
    | apply get hd hn ha => exact ⟨_,get,fun _ _ _ => ⟨we,Φ,_,_,frame,hn,ha⟩⟩
    | _ =>
      refine ⟨_,by assumption,?_⟩
      intro md eq ready
      first | trivial | exact ready _ _ rfl
  obtain ⟨k,get,input⟩ := found
  cases Option.some.inj (get.symm.trans slot)
  exact input mode kind given

def Launch (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (depths : eval.query.table.DepthTable)
    (limit : Usize) (rr : eval.query.astep.ReadReps) (p : eval.outcome.Place)
    (count budget : Nat) : Prop :=
  ∃ n mode, ∃ L : LoopEnv, ∃ Lim paid,
    eval.query.astep.is_element ctx heap p = ok false ∧
    ctx.program.exprs.nodes.val[p.expr.val]? = some n ∧ directMode n = some mode ∧
    LoopHyp L Lim ctx.program ctx.annotations ctx.tables ctx.request p mode rr limit ∧
    SearchCharge L ctx p paid ∧ (paid = uniformCharge L ∨ ∃ extra, paid = unaryPaid L.T extra) ∧
    L.heap0 = heap ∧ L.ps.length = count ∧ L.fixedR = [] ∧ L.fixedL = [] ∧
    WfHeap L.nodes L.heap0 ∧ CellsSmall L.heap0 ∧ DepthRep L.nodes L.heap0 depths ∧ DoneDom L ∧ RawLeaves L ∧ VisitSite ctx p L Lim ∧
    L.heap0.cells.val.length + paid L.T + unheld L.nodes L.heap0 L.Ob ≤ budget

inductive Dispatch (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (depths : eval.query.table.DepthTable) (limit : Usize) (rr : eval.query.astep.ReadReps)
    (p : eval.outcome.Place) (count budget : Nat) : Prop where
  | element : eval.query.astep.is_element ctx heap p = ok true →
      Dispatch ctx heap depths limit rr p count budget
  | search : Launch ctx heap depths limit rr p count budget →
      Dispatch ctx heap depths limit rr p count budget
  | fold {A LL w gs R π parts cost lim} : eval.query.astep.is_element ctx heap p = ok false →
      FoldPrem stepAtAll A LL w ctx heap depths limit rr gs R p π parts cost lim →
      gs.length = count →
      heap.cells.val.length + foldGrowth R π parts (foldEnv ctx heap w R gs π parts cost) ≤ budget →
      Dispatch ctx heap depths limit rr p count budget
  | body {w A LL gs R Φ x l e lI L lim bill sz} :
      eval.query.astep.is_element ctx heap p = ok false →
      AStepEnv w A LL ctx heap depths limit rr gs R →
      PlaceRep ctx.program.exprs.nodes.val heap p ⟨Φ,x⟩ →
      Expr.bodyOp? x = some (l,e) → ExprRep ctx.program.exprs.nodes.val (lI : Usize).val l →
      (∃ n, ctx.program.exprs.nodes.val[p.expr.val]? = some n ∧ bodyNode n = some lI) →
      BodyRest w A LL ctx heap limit rr gs R p lI Φ x l e (alloc.vec.Vec.new _) L lim bill sz →
      gs.length = count → heap.cells.val.length + bill ≤ budget →
      Dispatch ctx heap depths limit rr p count budget
  | ends {w A LL gs R Φ first l lI L lim} :
      eval.query.astep.is_element ctx heap p = ok false →
      AStepEnv w A LL ctx heap depths limit rr gs R →
      ctx.program.exprs.nodes.val[p.expr.val]? = some (if first then .First lI else .Last lI) →
      PlaceRep ctx.program.exprs.nodes.val heap {p with expr := lI} ⟨Φ,l⟩ →
      EndRest w ctx heap limit rr gs R p Φ first l (alloc.vec.Vec.new _) L lim →
      gs.length = count → heap.cells.val.length + (L.T * (L.Cost + 5) +
        2 * QueryLists.opLists gs R ⟨Φ,l⟩) ≤ budget →
      Dispatch ctx heap depths limit rr p count budget
  | keyed {w A LL gs R Φ x l b lI D} :
      eval.query.astep.is_element ctx heap p = ok false →
      AStepEnv w A LL ctx heap depths limit rr gs R →
      PlaceRep ctx.program.exprs.nodes.val heap p ⟨Φ,x⟩ →
      ((x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true)) →
      ctx.program.exprs.nodes.val[p.expr.val]? = some (if b then .Index lI else .Unique lI) →
      ExprRep ctx.program.exprs.nodes.val lI.val l →
      QueryLists.KeyedPrem w heap gs R Φ l →
      (∀ v ts, (∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v) → v.asList? = some ts →
        QueryLists.keyedListGrow w.ctx.prog (repOf (QueryLists.hideR gs R)) ts ≤ D) →
      heap.cells.val.length + D ≤ budget →
      Dispatch ctx heap depths limit rr p count budget
  | lookup {w A LL gs R Φ t ks} :
      eval.query.astep.is_element ctx heap p = ok false →
      AStepEnv w A LL ctx heap depths limit rr gs R →
      GoodP w A ⟨Φ,.lookup t ks⟩ →
      PlaceRep ctx.program.exprs.nodes.val heap p ⟨Φ,.lookup t ks⟩ →
      (∀ q ∈ gs, Demand.Demands w ⟨Φ,.lookup t ks⟩ q) →
      (∀ rows, MayOut w ⟨Φ,t⟩ (.val (.keyed rows)) → heap.cells.val.length + rows.length + 8 ≤ Usize.max) →
      gs.length = count → heap.cells.val.length + lookupBill ks ≤ budget →
      Dispatch ctx heap depths limit rr p count budget
  | operator {n} : eval.query.astep.is_element ctx heap p = ok false →
      ctx.program.exprs.nodes.val[p.expr.val]? = some n → directMode n = none → OperandLimit heap rr n →
      Dispatch ctx heap depths limit rr p count budget

theorem searchHyp {w A LL ctx heap depths limit rr gs R p} {π : Place} {mode Cr Cost Lim Ob}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    (hmode : modeOf' mode = modeOf π.expr)
    (leaves : ∀ fs rs o, Reach (SK w.ctx R gs (modeOf π.expr) π) fs →
      SK w.ctx R gs (modeOf π.expr) π fs = .leaf (.done rs o) → rs.dedup.length ≤ Cr)
    (room : LoopRoom (searchEnv ctx heap w R gs π Cr Cost Ob) Lim rr)
    (node : NodeOk (searchEnv ctx heap w R gs π Cr Cost Ob) ctx p Lim) :
    LoopHyp (searchEnv ctx heap w R gs π Cr Cost Ob) Lim ctx.program ctx.annotations
      ctx.tables ctx.request p mode rr limit where
  nodes := rfl
  wfe := E.hn
  raise := ⟨E.hC.1,E.hWf.1,E.hδ,E.hWf.2.2.2.2⟩
  modeEq := hmode.symm
  values := fun h => (modeOf_ne_values π.expr (hmode.symm.trans (congrArg modeOf' h))).elim
  repsRep := E.hrr
  lim := E.hlimit
  wit := wit_of_ps witB_le
  reads := leaves
  room := room
  node := node

end Lemma.Link.QueryAStep
