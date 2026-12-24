module
public import Proofs.Query.InspectionDispatch
public import Proofs.Machine.PlaceRoom

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Inspection

open Lemma.eval query.inspection QueryMust InspectionScan InspectionMarks Lemma.Link.Lists

variable {memo : outcome.Memo} {nodes : List ir.program.Node} {c : Ctx} {es : List Entry}
    {bound n : Nat} {keys : Set Key} {scan dst : query.inspection.Scan} {h out : heap.Heap} {e : Entry}

variable {M : Type} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event}

open plan.occurrences.Direct.Insts

variable {host : storage.Storage M} {ctx : eval.context.Ctx} {p : outcome.Place}
    {Φ : Frame} {x : Expr} {reads : List Place} {result : Outcome}

variable {l : Nat} {fb : Option Expr} {t inst u : Usize} {actual : Option Usize}

open QueryTable

variable {word entry : Usize}


def DirectProgress (ctx : eval.context.Ctx) (memo : outcome.Memo)
    (p : outcome.Place) (scan : query.inspection.Scan) (h : heap.Heap) (c : Ctx) (es : List Entry)
    (bound : Nat) (keys : Set Key) (n : Nat) : Prop :=
  Scan.visit Lemma_irEvalTableIndexBuffer Lemma_irEvalCellsFrameBuffer
      Lemma_irEvalStepsApplicationBuffer scan ctx h memo p () ⦃ r =>
    match r.1 with
    | .Ok _ => Grew ctx.program.exprs.nodes.val h r.2.2.1 1 ∧
        Ready ctx.program.exprs.nodes.val c es memo bound keys n r.2.1 r.2.2.1 ∧
        Stepped c es n scan r.2.1 h r.2.2.1
    | .Err reason => reason = .Index ∧ heapRoom < bound ⦄

theorem MarkOnly.direct (same : MarkOnly ctx memo p scan h c es bound keys n) :
    DirectProgress ctx memo p scan h c es bound keys n := by
  obtain ⟨dst,_,plain,next⟩ := same Unit
    ⟨fun _ _ v => ok ((1#usize,alloc.vec.Vec.len v),v),fun _ v _ => ok (true,(),v)⟩ ()
  unfold DirectProgress
  rw [plain,spec_ok]
  exact ⟨(Grew.refl next.1.2.1).mono (by omega),next⟩

theorem direct_insert {path : Usize}
    (ready : Ready ctx.program.exprs.nodes.val c es memo bound keys (n+1) scan h)
    (answer : IsAnswer c es) (get : es[n]? = some ⟨⟨Φ,.given l none⟩,result,reads⟩)
    (active : scan.marks.val[n]? = some true) (exprs : WfExprs ctx.program.exprs.nodes.val)
    (scope : cells.frame_instance h p.frame = ok inst)
    (form : ctx.program.exprs.nodes.val[p.expr.val]? = some (.Given u none))
    (arg : cells.instance_argument h inst u = ok none)
    (free : Φ.instance.argument l = none)
    (pathCall : cells.instance_path h inst = ok path)
    (base : PathRep h path.val Φ.instance.path) (decl : NatRep u l)
    : DirectProgress ctx memo p scan h c es bound keys n := by
  obtain ⟨len,wf,rep,s,credit,front,meaning⟩ := ready
  have onEntry := (front.marked n _ (by omega) get).mp active
  have space := (credit.turn get).1 onEntry
  obtain ⟨r,check,status⟩ := spec_imp_exists (Lemma.Machine.room_spec (alloc.vec.Vec.len h.cells))
  unfold DirectProgress Scan.visit
  simp only [scope,arg,vec_index_ok form,bind_ok,core.option.Option.is_none,
    Option.isNone_none,↓reduceIte,check,pathCall,Lemma_irEvalStepsApplicationBuffer.extend]
  cases r with
  | Err reason =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,spec_ok]
    simp only [alloc.vec.Vec.len_val,alloc.vec.Vec.length] at status
    exact ⟨status.1,by omega⟩
  | Ok =>
    simp only [alloc.vec.Vec.len_val,alloc.vec.Vec.length] at status
    have big : 8 ≤ Usize.max := by scalar_tac
    obtain ⟨⟨i,out⟩,push,grew,key⟩ := spec_imp_exists (Apply.path_push_grew
      (Lemma.Machine.gvInternAt_of exprs) (s := .Label u) (g := .label l) wf (by omega) base decl)
    dsimp only at grew key
    have growth := grew.2.2.1
    have prev := kSet_mono grew.1 front.keys
    obtain ⟨xs,ids,paths,-⟩ := prev
    have count := ids_length_le ids.2.1 paths
    obtain ⟨⟨added,dst⟩,direct,inserted⟩ := spec_imp_exists (idSet_insert_spec ids i (by omega))
    have room : out.cells.val.length + 2 ≤ Usize.max := by omega
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,push,uncurry,direct_insert_id,
      direct,spec_ok]
    have advance : ∀ t, Front es (n+1) t scan h →
        Front es n (visit c.prog ⟨⟨Φ,.given l none⟩,result,reads⟩ t)
          ({scan with keys := dst} : query.inspection.Scan) out := by
      intro t ft
      refine ft.advance answer get active rfl ?_ ?_
      · intro j a _
        exact (or_iff_left (no_given_edge free c.prog a.place)).symm
      · convert inspection_id (kSet_mono grew.1 ft.keys) key room direct using 1
        ext k
        simp [Leaf,free,Frame.keyOf,or_comm,eq_comm]
    refine ⟨grew,⟨by omega,grew.2.1,heapExtends_memo grew.1 rep,_,
      (credit.turn get).2 _ (by omega) (fun off => (off onEntry).elim),
      advance _ front,fun k => (meaning k).trans (visit_owes _ _).symm⟩,?_⟩
    intro a ha
    obtain rfl := Option.some.inj (get.symm.trans ha)
    refine ⟨advance,.inr ⟨i,Φ.instance.path ++ [.label l],⟨l,rfl,free,rfl⟩,key,?_⟩⟩
    rw [ids.1]
    exact inserted.2.1


theorem direct_given (ready : Ready ctx.program.exprs.nodes.val c es memo bound keys (n+1) scan h)
    (answer : IsAnswer c es) (get : es[n]? = some ⟨⟨Φ,.given l fb⟩,result,reads⟩)
    (active : scan.marks.val[n]? = some true) (exprs : WfExprs ctx.program.exprs.nodes.val)
    (place : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,.given l fb⟩)
    : DirectProgress ctx memo p scan h c es bound keys n := by
  obtain ⟨scope,expr⟩ := place
  dsimp only at scope expr
  obtain ⟨inst,read,hinst⟩ := spec_imp_exists (gv_frame_instance scope)
  cases expr with
  | @givenNone _ u _ form label =>
    obtain ⟨o,arg,found⟩ := spec_imp_exists (gv_instance_argument hinst u)
    rw [label.1] at found
    cases o with
    | some t =>
      obtain ⟨τ,binding,ht⟩ := found
      exact MarkOnly.direct (supplied_argument ready answer get active exprs read form arg binding ht)
    | none =>
      obtain ⟨path,call,base⟩ := spec_imp_exists (gv_instance_path hinst)
      exact direct_insert ready answer get active exprs read form arg found call base label
  | @givenSome _ u _ _ _ form label _ =>
    obtain ⟨o,arg,found⟩ := spec_imp_exists (gv_instance_argument hinst u)
    rw [label.1] at found
    cases o with
    | some t =>
      obtain ⟨τ,binding,ht⟩ := found
      exact MarkOnly.direct (supplied_argument ready answer get active exprs read form arg binding ht)
    | none => exact MarkOnly.direct (fallback ready answer get active read form arg found)

open query.machine

theorem direct_parts {node : ir.program.Node}
    (ready : Ready ctx.program.exprs.nodes.val c es memo bound keys (n+1) scan h)
    (answer : IsAnswer c es) (get : es[n]? = some ⟨⟨Φ,x⟩,result,reads⟩)
    (active : scan.marks.val[n]? = some true) (exprs : WfExprs ctx.program.exprs.nodes.val)
    (place : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,x⟩)
    (uses : UsesParts x) (form : ctx.program.exprs.nodes.val[p.expr.val]? = some node)
    (small : (strictIds node).length ≤ Usize.max) :
    DirectProgress ctx memo p scan h c es bound keys n := by
  obtain ⟨inst,read,_⟩ := spec_imp_exists (gv_frame_instance place.1)
  obtain ⟨⟨r,token⟩,direct,v,eq,_⟩ := spec_imp_exists (try_strict_parts_spec node small)
  cases token
  change r = .Ok v at eq
  subst r
  obtain ⟨dst,run,len,marked⟩ := spec_imp_exists (strict_read ready.2.1 exprs ready.2.2.1
    answer get (marks := scan.marks.slice) (Nat.le_of_succ_le ready.size.1)
    place form small direct)
  have plain := parts_call (answer := .Ok v) (next := ()) (scan := scan) (memo := memo)
    (tableBuf := Lemma_irEvalTableIndexBuffer) (frameBuf := Lemma_irEvalCellsFrameBuffer)
    (appBuf := Lemma_irEvalStepsApplicationBuffer) uses place.2 form read (state := ()) direct
  unfold DirectProgress
  simp only [plain,run,bind_ok,spec_ok]
  refine And.intro ((Grew.refl ready.2.1).mono (by omega)) ?_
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

theorem direct_step
    (ready : Ready ctx.program.exprs.nodes.val c es memo bound keys (n+1) scan h)
    (answer : IsAnswer c es) (get : es[n]? = some ⟨⟨Φ,x⟩,result,reads⟩)
    (active : scan.marks.val[n]? = some true) (exprs : WfExprs ctx.program.exprs.nodes.val)
    (place : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,x⟩)
    (prog : ProgramRep ctx.program c.prog) (tables : TablesRep ctx.program ctx.annotations ctx.tables)
    (small : x.strictParts.length ≤ Usize.max) :
    DirectProgress ctx memo p scan h c es bound keys n := by
  by_cases uses : UsesParts x
  · have hx : ExprRep ctx.program.exprs.nodes.val p.expr.val x := place.2
    obtain ⟨node,form⟩ : ∃ node, ctx.program.exprs.nodes.val[p.expr.val]? = some node := by
      cases hx <;> exact ⟨_,by assumption⟩
    exact direct_parts ready answer get active exprs place uses
      form (by rw [(strictIds_rep hx form).length_eq]; exact small)
  cases x <;> try exact (uses trivial).elim
  case isVeto => exact MarkOnly.direct (inspect ready answer get active exprs place)
  case violate => exact MarkOnly.direct (stated ready answer get active exprs place)
  case binder => exact MarkOnly.direct (binder ready answer get active exprs place)
  case «name» => exact MarkOnly.direct (reference ready answer get active exprs place prog tables)
  case given => exact direct_given ready answer get active exprs place

end Lemma.Ir.Execution.Inspection
