module
public import Proofs.Query.InspectionKeys
public import Proofs.ExecutionStrict
public import Proofs.ExecutionThunks
public import Proofs.Machine.Intern
public import Proofs.Apply.Cells

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable eval.query.table QueryRequired Lemma.Link.Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry : Usize} {bound : Nat}
    {h : heap.Heap} {s : IdSet} {keys : Set Key} {k : Key} {path u : Usize}
    {nodes : List ir.program.Node} {label : Nat}

/-- A missing key need not be a materialised path in a representation of
the memo. Its insertion can require one cell before the ordered set grows. -/
theorem MergeHost.inspection_leaf (b : MergeHost host m live word entry)
    (runtime : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (wf : WfHeap nodes h) (exprs : WfExprs nodes)
    (rep : KSet h (.Keys s) keys) (base : PathRep h path.val k) (decl : NatRep u label)
    (few : h.cells.val.length + 2 ≤ bound) (room : bound + 1 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1)) :
    ∃ writes, Addressable m.bits writes ∧ ∃ mid,
      (∃ i out, h.try_path_push host path (.Label u) state = ok (.Ok i,out,mid) ∧
        Lemma.eval.cells.path_push h path (.Label u) = ok (i,out) ∧ Grew nodes h out 1 ∧
        live mid (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        ∃ more, Addressable m.bits more ∧ ∃ next,
          (∃ added dst, IdSet.try_insert (table.IndexBuffer.Blanket host) s i mid =
            ok (.Ok added,dst,next) ∧ live next (prior ++ writes ++ more) ∧
            Passed m (prior ++ writes ++ more) ∧ IdSet.insert s i = ok (added,dst) ∧
            KSet out (.Keys dst) (insert (k ++ [.label label]) keys)) ∨
          ∃ reason dst, IdSet.try_insert (table.IndexBuffer.Blanket host) s i mid =
            ok (.Err reason,dst,next) ∧ GrowthStop m (prior ++ writes ++ more) reason) ∨
      ∃ reason, h.try_path_push host path (.Label u) state = ok (.Err reason,h,mid) ∧
        GrowthStop m (prior ++ writes) reason := by
  obtain ⟨⟨i,out⟩,push,grew,key⟩ := spec_imp_exists (Apply.path_push_grew
    (Lemma.Machine.gvInternAt_of exprs) (s := .Label u) (g := .label label) wf (by omega) base decl)
  dsimp only at grew key
  obtain ⟨zs,charged,mid,result⟩ := runtime.collect.single (length := 0)
    (d := .PathPush path (.Label u)) width here paid trivial (by omega)
    (bound := bound) (by omega) push
  refine ⟨zs,charged.layout cells items,mid,result.imp_left ?_⟩
  rintro ⟨run,alive,pass⟩
  have length : out.cells.val.length ≤ h.cells.val.length + 1 := grew.2.2.1
  obtain ⟨ws,charge,rest⟩ := b.inspection_insert width alive pass (kSet_mono grew.1 rep)
    key (bound := bound) (by omega) (by omega)
  exact ⟨i,out,run,push,grew,alive,pass,ws,charge.layout cells (by omega),rest⟩

end Lemma.Ir.Execution
