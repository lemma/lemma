module
public import Proofs.Query.InspectionStep

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Inspection

open Lemma.eval query.inspection QueryMust InspectionScan InspectionMarks

variable {memo : outcome.Memo} {nodes : List ir.program.Node} {c : Ctx} {es : List Entry}
    {bound n : Nat} {keys : Set Key} {scan dst : Scan} {h out : heap.Heap} {e : Entry}

variable {M : Type} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event}

open plan.occurrences.Direct.Insts

variable {host : storage.Storage M} {ctx : eval.context.Ctx} {p : outcome.Place}
    {Φ : Frame} {x : Expr} {reads : List Place} {result : Outcome}

variable {l : Nat} {fb : Option Expr} {t inst u : Usize} {actual : Option Usize}

open query.machine

theorem ordinary {word entry : Usize} {node : ir.program.Node}
    (ready : Ready ctx.program.exprs.nodes.val c es memo bound keys (n+1) scan h)
    (answer : IsAnswer c es) (get : es[n]? = some ⟨⟨Φ,x⟩,result,reads⟩)
    (active : scan.marks.val[n]? = some true) (exprs : WfExprs ctx.program.exprs.nodes.val)
    (place : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,x⟩)
    (here : live state prior) (pass : Passed m prior)
    (merge : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (room : bound + 1 ≤ Usize.max)
    (layout : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (uses : UsesParts x) (form : ctx.program.exprs.nodes.val[p.expr.val]? = some node)
    (small : (strictIds node).length ≤ bound) :
    Progress host m live prior state ctx memo p scan h c es bound keys n := by
  obtain ⟨inst,read,_⟩ := spec_imp_exists (gv_frame_instance place.1)
  obtain ⟨writes,charge,next,result'⟩ :=
    merge.strict_parts_run width (by omega) node small here pass
  have fit := charge.layout layout (by omega)
  unfold Progress
  rcases result' with ⟨v,checked,alive,paid,direct⟩ | ⟨reason,checked,stop⟩
  case inr =>
    refine ⟨writes,fit,scan,h,next,.inr ⟨reason,?_,stop⟩⟩
    exact parts_call (answer := .Err reason) (next := next) uses place.2 form read checked
  obtain ⟨dst,run,len,marked⟩ := spec_imp_exists (strict_read ready.2.1 exprs ready.2.2.1
    answer get (marks := scan.marks.slice) (Nat.le_of_succ_le ready.size.1)
    place form (by omega) direct)
  have grant := parts_call (answer := .Ok v) (next := next) (scan := scan) (memo := memo)
    (tableBuf := table.IndexBuffer.Blanket host) (frameBuf := cells.FrameBuffer.Blanket host)
    (appBuf := steps.ApplicationBuffer.Blanket host) uses place.2 form read (state := state) checked
  have plain := parts_call (answer := .Ok v) (next := ()) (scan := scan) (memo := memo)
    (tableBuf := Lemma_irEvalTableIndexBuffer) (frameBuf := Lemma_irEvalCellsFrameBuffer)
    (appBuf := Lemma_irEvalStepsApplicationBuffer) uses place.2 form read (state := ()) direct
  simp only [run,bind_ok] at grant plain
  refine ⟨writes,fit,{scan with marks := ⟨dst⟩},h,next,.inl ⟨grant,alive,paid,?_,plain⟩⟩
  refine And.left (b := Stepped c es n scan ({scan with marks := ⟨dst⟩} : Scan) h h) ?_
  refine ready.marked answer get active ?_ len ?_ rfl
  · rintro k ⟨j,eq,_⟩
    change x = .given j none at eq
    subst x
    exact uses
  intro i a ha
  refine (marked i a ha).trans ?_
  apply or_congr_right
  constructor
  · rintro ⟨y,part,eq⟩
    rw [eq]
    exact .strict part
  · intro edge
    change Edge c.prog ⟨Φ,x⟩ a.place at edge
    generalize a.place = ρ at edge ⊢
    cases edge <;> try contradiction
    exact ⟨_,by assumption,rfl⟩

end Lemma.Ir.Execution.Inspection
