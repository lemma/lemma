module
public import Proofs.Query.InspectionForms
public import Proofs.Query.InspectionHits
public import Proofs.Steps.GivenContext

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Inspection

open Lemma.eval query.inspection QueryRequired InspectionScan InspectionMarks Lemma.Link.Lists

variable {memo : outcome.Memo} {nodes : List ir.program.Node} {c : Ctx} {es : List Entry}
    {bound n : Nat} {keys : Set Key} {scan dst : query.inspection.Scan} {h out : heap.Heap} {e : Entry}

variable {M : Type} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event}

open plan.occurrences.Direct.Insts

variable {host : storage.Storage M} {ctx : eval.context.Ctx} {p : outcome.Place}
    {Φ : Frame} {x : Expr} {reads : List Place} {result : Outcome}

theorem reference {l : Nat}
    (ready : Ready ctx.program.exprs.nodes.val c es memo bound keys (n+1) scan h)
    (answer : IsAnswer c es) (get : es[n]? = some ⟨⟨Φ,.name l⟩,result,reads⟩)
    (active : scan.marks.val[n]? = some true) (exprs : WfExprs ctx.program.exprs.nodes.val)
    (place : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,.name l⟩)
    (prog : ProgramRep ctx.program c.prog) (tables : TablesRep ctx.program ctx.annotations ctx.tables)
    : MarkOnly ctx memo p scan h c es bound keys n := by
  intro M host state
  obtain ⟨scope,expr⟩ := place
  dsimp only at scope expr
  obtain ⟨inst,read,hinst⟩ := spec_imp_exists (gv_frame_instance scope)
  have valid : ∃ D md, c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some md := by
    have step := answer.2 n _ get
    cases step with
    | «name» hd hm _ => exact ⟨_,_,hd,hm⟩
  obtain ⟨D,md,hd,hm⟩ := valid
  cases expr with
  | @«name» _ u _ form label =>
    obtain ⟨d,getDef,defRep⟩ := spec_imp_exists (gv_instance_definition hinst)
    obtain ⟨o,lookup,related⟩ := spec_imp_exists (Lemma.Link.given_member prog tables d u)
    rw [defRep.1,label.1,hd] at related
    dsimp only at related
    rw [hm] at related
    obtain ⟨mr,rfl,member⟩ := related
    have edge : Edge c.prog ⟨Φ,.name l⟩ ⟨Φ.instance.frame l,md.expr⟩ := .name hd hm
    obtain ⟨j,a,lt,ha,eq⟩ := read_earlier answer get (edge.read (answer.2 n _ get))
    obtain ⟨b,_,link⟩ := (Lemma.Machine.memoRep_get ready.2.2.1).2 j a ha
    have original := link.1
    rw [eq] at original
    obtain ⟨frame,checked⟩ := frame_hit host state ready.2.1 hinst label original.1
    obtain ⟨dst,run,len,marked⟩ := spec_imp_exists (mark_read ready.2.1 exprs ready.2.2.1
      answer get (marks := scan.marks.slice) (Nat.le_of_succ_le ready.size.1)
      (p := ⟨b.place.frame,mr.expr⟩) (π := ⟨Φ.instance.frame l,md.expr⟩)
      ⟨original.1,member.2.2.2.1⟩ edge)
    unfold Scan.visit
    simp only [read,vec_index_ok form,getDef,lookup,bind_ok,alloc.vec.Vec.deref_mut,lift,uncurry,
      cells.FrameBuffer.Blanket.frame,Lemma_irEvalCellsFrameBuffer.frame,checked,frame,
      core.result.Result.Insts.CoreOpsTry.branch,run]
    refine ⟨_,rfl,rfl,?_⟩
    refine ready.marked answer get active (by simp [Leaf]) ?_ ?_ rfl
    · exact len
    · intro i z hz
      refine (marked i z hz).trans ?_
      apply or_congr_right
      constructor
      · intro same
        rw [same]
        exact edge
      · intro other
        generalize z.place = ρ at other ⊢
        cases other with
        | «name» d' m' =>
          rw [hd] at d'
          cases d'
          rw [hm] at m'
          cases m'
          rfl
        | strict part => simp [Expr.strictParts,Expr.bodyOp?] at part

end Lemma.Ir.Execution.Inspection
