module
public import Proofs.Query.InspectionForms
public import Proofs.Query.InspectionStrict
public import Proofs.Query.RequiredStrict

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Inspection

open Lemma.eval query.inspection QueryRequired InspectionScan InspectionMarks

variable {memo : outcome.Memo} {nodes : List ir.program.Node} {c : Ctx} {es : List Entry}
    {bound n : Nat} {keys : Set Key} {scan dst : Scan} {h out : heap.Heap} {e : Entry}

variable {M : Type} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event}

open plan.occurrences.Direct.Insts

variable {host : storage.Storage M} {ctx : eval.context.Ctx} {p : outcome.Place}
    {Φ : Frame} {x : Expr} {reads : List Place} {result : Outcome}

variable {l : Nat} {fb : Option Expr} {t inst u : Usize} {actual : Option Usize}

open query.machine

def UsesParts : Expr → Prop
  | .given .. | .isVeto .. | .name .. | .binder .. | .violate .. => False
  | _ => True

variable {tableBuf : table.IndexBuffer M} {frameBuf : cells.FrameBuffer M}
    {appBuf : steps.ApplicationBuffer M} {node : ir.program.Node}

set_option maxHeartbeats 2400000 in
theorem parts_call {next : M} {answer : core.result.Result (alloc.vec.Vec Usize) storage.Stop}
    (uses : UsesParts x) (expr : ExprRep ctx.program.exprs.nodes.val p.expr.val x)
    (form : ctx.program.exprs.nodes.val[p.expr.val]? = some node)
    (read : cells.frame_instance h p.frame = ok inst)
    (ids : try_strict_parts tableBuf.plantypingSlotSelfUsizeInst node state = ok (answer,next)) :
    Scan.visit tableBuf frameBuf appBuf scan ctx h memo p state =
    (match answer with
     | .Err reason => ok (.Err reason,scan,h,next)
     | .Ok parts => do
         let dst ← operands memo scan.marks.slice p.frame (alloc.vec.Vec.deref parts)
         ok (.Ok (),{scan with marks := ⟨dst⟩},h,next)) := by
  unfold Scan.visit
  simp only [read,vec_index_ok form,bind_ok]
  cases expr <;> try contradiction
  all_goals
    clear uses
    simp only [form,Option.some.injEq] at *
    subst node
    simp only [ids,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    cases answer <;> simp only [alloc.vec.Vec.deref_mut,lift,bind_ok,uncurry,WorldId.from_err]

end Lemma.Ir.Execution.Inspection
