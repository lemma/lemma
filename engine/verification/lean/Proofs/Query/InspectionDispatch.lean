module
public import Proofs.Query.InspectionParts
public import Proofs.Query.InspectionFree
public import Proofs.Query.InspectionMember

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

variable {word entry : Usize}

theorem dispatch
    (ready : Ready ctx.program.exprs.nodes.val c es memo bound keys (n+1) scan h)
    (answer : IsAnswer c es) (get : es[n]? = some ⟨⟨Φ,x⟩,result,reads⟩)
    (active : scan.marks.val[n]? = some true) (exprs : WfExprs ctx.program.exprs.nodes.val)
    (place : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,x⟩)
    (prog : ProgramRep ctx.program c.prog) (tables : TablesRep ctx.program ctx.annotations ctx.tables)
    (here : live state prior) (pass : Passed m prior)
    (merge : MergeHost host m live word entry) (runtime : StrictHost host m live)
    (width : m.bits = Usize.numBits) (room : bound + 1 ≤ Usize.max)
    (layout : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (small : x.strictParts.length ≤ bound) :
    Progress host m live prior state ctx memo p scan h c es bound keys n := by
  by_cases uses : UsesParts x
  · have hx : ExprRep ctx.program.exprs.nodes.val p.expr.val x := place.2
    obtain ⟨node,form⟩ : ∃ node, ctx.program.exprs.nodes.val[p.expr.val]? = some node := by
      cases hx <;> exact ⟨_,by assumption⟩
    exact ordinary ready answer get active exprs place here pass merge width room layout items uses
      form (by rw [(strictIds_rep hx form).length_eq]; exact small)
  cases x <;> try exact (uses trivial).elim
  case isVeto => exact MarkOnly.progress here pass (inspect ready answer get active exprs place)
  case violate => exact MarkOnly.progress here pass (stated ready answer get active exprs place)
  case binder => exact MarkOnly.progress here pass (binder ready answer get active exprs place)
  case «name» => exact MarkOnly.progress here pass (reference ready answer get active exprs place prog tables)
  case given => exact given ready answer get active exprs place here pass merge runtime width room layout items

theorem visits (law : IsAnswer c es) (exprs : WfExprs ctx.program.exprs.nodes.val)
    (prog : ProgramRep ctx.program c.prog) (tables : TablesRep ctx.program ctx.annotations ctx.tables)
    (merge : MergeHost host m live word entry) (runtime : StrictHost host m live)
    (width : m.bits = Usize.numBits) (room : bound + 1 ≤ Usize.max)
    (layout : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (small : ∀ a ∈ es, a.place.expr.strictParts.length ≤ bound) :
    Visits host m live ctx memo keys (Ready ctx.program.exprs.nodes.val c es memo bound keys) := by
  refine ⟨Ready.size,Ready.finish,Ready.skip,?_⟩
  intro i a g re state prior ready active get here pass
  obtain ⟨⟨⟨Φ,x⟩,res,rs⟩,he,link⟩ := Lemma.Ir.forall₂_getElem? ready.2.2.1.1 get
  exact dispatch ready law he active exprs link.1 prog tables here pass merge runtime width room
    layout items (small _ (List.mem_of_getElem? he))

end Lemma.Ir.Execution.Inspection
