module
public import Proofs.ExecutionAmountLoop

/-! A measured member uses the same context at both ends of a
range and across its items. Only the heap and allocation state advance. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

structure MeasuredEnv (u : given.MeasuredInput) (h : heap.Heap) (c : Ctx) (es : List Entry)
    (Φ : Frame) (l : Nat) (t : Ty) (bound : Nat) : Prop where
  model : StepEnvCore u.ctx h c u.memo es
  pending : PendingOk c (Memo.ofEntries es)
  stored : (es.map (·.place)).Nodup
  program : planWork c.prog c.ann ≤ bound
  member : ∃ D decl, c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some decl
  wf : t.WF c.prog Φ.instance.definition
  source : SupRep u.ctx.program.exprs.nodes.val h u.member Φ Φ.instance l t
  small : CellsSmall h

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {u : given.MeasuredInput}
    {c : Ctx} {es : List Entry} {Φ : Frame} {l : Nat} {t : Ty} {bound : Nat}
    {e : ir.syntax.Elem} {id : Usize} {dim : Dimension} {raw : request.ReqVal}
    {value : ReqVal} {ns : List Nat} {result : outcome.Stepped}

theorem MeasuredEnv.extend (env : MeasuredEnv u h c es Φ l t bound)
    (ext : HeapExtends h out) (valid : WfHeap u.ctx.program.exprs.nodes.val out)
    (small : CellsSmall out) : MeasuredEnv u out c es Φ l t bound :=
  ⟨ga_stepEnv_ext env.model ext valid,env.pending,env.stored,env.program,env.member,env.wf,
    ga_supRep_ext ext env.source,small⟩

def MeasuredResult (m : Machine) (live : M → List Event → Prop) (bound : Nat) (prior : List Event)
    (nodes : List ir.program.Node) (h : heap.Heap)
    (call : Result (core.result.Result outcome.Stepped storage.Stop × heap.Heap × M))
    (result : outcome.Stepped) (out : heap.Heap) : Prop :=
  ∃ writes, SuppliedUnitCost m.bits bound writes ∧ ∃ next,
    (call = ok (.Ok result,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
    ∃ reason partialHeap, call = ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
      WfHeap nodes partialHeap ∧ GrowthStop m (prior ++ writes) reason

theorem StrictHost.measured_leaf (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : MeasuredEnv u h c es Φ l t bound)
    (element : ElemRep e (.measure (.dimension dim)))
    (node : u.ctx.request.values.val[id.val]? = some raw)
    (rep : ReqValRep u.ctx.request.values.val h id.val value)
    (shape : Shape c Φ.instance.definition l (.elem (.measure (.dimension dim))) value)
    (known : KnownRep u.ctx.program.exprs.nodes.val h c (Memo.ofEntries es) True u.known value)
    (room : ReqStepRoom value) (named : value.Named)
    (counts : List.Forall₂ (KnownReads h u.known) value.pathsRead ns)
    (budget : ns.sum ≤ stepRoom) (safe : ReadRoom h (leafCells value))
    (limit : h.cells.val.length + leafCells value ≤ bound)
    (run : given.reads_leaf u.ctx h u.memo u.known u.member (leafKind e) id = ok (result,out)) :
    HeapExtends h out ∧ WfHeap u.ctx.program.exprs.nodes.val out ∧ CellsSmall out ∧
    out.cells.val.length ≤ h.cells.val.length + leafCells value ∧
    (match result with
    | .Need _ k => k = 0#usize
    | .Done reads o => reads.val.length ≤ ns.sum + ns.length ∧
        ∃ x, OutcomeRep u.ctx.program.exprs.nodes.val out o x) ∧
    MeasuredResult m live bound prior u.ctx.program.exprs.nodes.val h
      (given.MeasuredInput.amount host u h raw state) result out := by
  obtain ⟨check,test,iff⟩ := gvShapeLeaf_proof gvSizeRow_proof gvUnitRank_proof gvMemberRank_proof
    u.ctx h c u.memo es u.known True u.member e id raw Φ Φ.instance l t _ value env.model env.member
    env.source element (by simp) node rep named known
  have yes := iff.mpr shape
  have typed : (Meas.dimension dim).Named := by
    cases e with
    | Measure d => exact gvr_measRep_named element
    | _ => exact False.elim element
  have original := shape
  cases shape with
  | @amount n fs d fit nonempty indexed units =>
    cases rep with
    | @amount _ q factors _ _ get hv hq related =>
      rw [node] at get
      cases Option.some.inj get
      simp only [given.reads_leaf,vec_index_ok node,test,yes,bind_ok,ite_true] at run
      let A : AmIn := ⟨u.ctx,h,c,u.memo,es,u.known,u.member,Φ,Φ.instance,l,t,q,factors.deref,
        n,fs,.dimension dim,ns⟩
      have okA : AmOk A :=
        ⟨env.model,env.pending,sizeNodes_of_program env.model.1.2.2.2,env.source,
          Rational.valid_iff.mpr ⟨hv,by rw [hq]; exact fit⟩,hq,by simpa [A] using related,
          original,typed,named,known,⟨counts,by dsimp only [A]; omega⟩,safe,room _ .refl,env.small⟩
      have resultSpec := (am_loop amountHelpers A okA A.fl.length (0#usize) (by simp) okA.initial).1
        (result,out) run (by simpa [AmIn.ks] using PathsReadW.nil)
      obtain ⟨ext,wf,small,len,info⟩ := resultSpec
      have checked := b.measured_amount (fs := factors) (result := result) (out := out)
        width here paid okA env.stored budget limit env.program env.wf rfl run
      refine ⟨ext,wf,small,len,?_,?_⟩
      case refine_2 =>
        unfold MeasuredResult
        simpa only [measuredInput,A] using! checked
      cases result with
      | Need p k => exact amount_cursor amountHelpers okA okA.initial run
      | Done reads o =>
        obtain ⟨len,⟨_,x,_,outRep⟩,_⟩ := info
        exact ⟨len,x,outRep⟩

end Lemma.Ir.Execution
