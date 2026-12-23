module
public import Proofs.Query.RuleSupplied
public import Proofs.Query.FallbackChecked
public import Proofs.ExecutionStated
public import Proofs.ExecutionRows

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lists query.astep WorldId

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {stride : Usize} {bound limit : Nat}
    {c : Ctx} {ctx : context.Ctx} {h : heap.Heap}

structure SupplyLayout (m : Machine) (bound limit : Nat) (stride : Usize) : Prop where
  room : bound + 4 ≤ Usize.max
  cells : (bound + 4) * 96 < 2 ^ (m.bits - 1)
  items : max 65536 (bound + 1) * 16 < 2 ^ (m.bits - 1)
  types : 6 * limit * 16 < 2 ^ (m.bits - 1)
  outcomes : 2 * stride.val < 2 ^ (m.bits - 1)

/-- The shape rejection is always the first possible outcome. Its source is
built before the outcome vector grows. -/
theorem StrictHost.supply_shape (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (layout : SupplyLayout m bound limit stride)
    (space : h.cells.val.length + 8 ≤ bound)
    (setup : Setup c c.ann) (program : planWork c.prog c.ann ≤ limit)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    {f : Usize} {Φ : Frame} (frame : FrameRep ctx.program.exprs.nodes.val h f.val Φ)
    {ty : ir.syntax.Ty} {t : Ty} (typed : TyRep ty t) (valid : t.WF c.prog Φ.instance.definition)
    {o : outcome.Outcome} {g : heap.Heap}
    (raised : outcomes.raise ctx h f (.Shape ty) = ok (o,g)) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (SupplyBuffer.Blanket.shape_failure host state ctx h f ty = ok (.Ok o,next,g) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason dst, SupplyBuffer.Blanket.shape_failure host state ctx h f ty =
        ok (.Err reason,next,dst) ∧ GrowthStop m (prior ++ writes) reason := by
  have room := layout.room
  obtain ⟨xs,charge,next,result⟩ := b.raise_single width here paid env wf frame (by omega)
    (.shape setup program typed valid) raised
  have cells := layout.cells
  have items := layout.items
  refine ⟨_,charge.layout (work := bound) (by omega) layout.types (by omega) (by omega),next,?_⟩
  rcases result with ⟨ok',alive,pass⟩ | ⟨reason,dst,err,-,-,stop⟩
  · exact .inl ⟨by simp [SupplyBuffer.Blanket.shape_failure,ok',uncurry],alive,pass⟩
  · exact .inr ⟨reason,dst,by simp [SupplyBuffer.Blanket.shape_failure,err,uncurry],stop⟩

theorem StrictHost.supply_list (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (layout : SupplyLayout m bound limit stride)
    {nodes : List ir.program.Node} (valid : WfHeap nodes h)
    (space : h.cells.val.length ≤ bound)
    {t : Usize} {x : Thunk} (ht : ThunkRep nodes h t.val x) :
    let slice := Array.to_slice (Array.make 1#usize [t])
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (∃ i g, steps.ListBuffer.Blanket.list host state h slice = ok (.Ok i,next,g) ∧
        h.intern (.List slice) = ok (i,g) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, steps.ListBuffer.Blanket.list host state h slice = ok (.Err reason,next,h) ∧
        GrowthStop m (prior ++ writes) reason := by
  let vec : alloc.vec.Vec Usize := .from [t] (by simp; scalar_tac)
  have room := layout.room
  obtain ⟨⟨i,g⟩,made,-⟩ := spec_imp_exists (Lists.value_list_spec h vec [x] valid
    (by omega) (by have := usize_big; simp [vec]; omega)
    (by simp [ids,vec]; exact ht))
  unfold cells.value_list at made
  obtain ⟨xs,cost,next,run⟩ := b.collect.complete (bound := bound) (length := 1)
    width here paid (by omega) space valid.inv.few.1 (by simp [vec,deref_val])
    (list_payload vec.deref) made
  have cells := layout.cells
  have items := layout.items
  have same : Array.to_slice (Array.make 1#usize [t]) = vec.deref := rfl
  simp only [same,steps.ListBuffer.Blanket.list,heap.Heap.try_list]
  refine ⟨_,cost.layout (by omega) (by omega),next,?_⟩
  rcases run with ⟨call,active,pass⟩ | ⟨reason,call,stop⟩
  · exact .inl ⟨i,g,by simp [call,uncurry],made,active,pass⟩
  · exact .inr ⟨reason,by simp [call,uncurry],stop⟩

set_option maxHeartbeats 1500000 in
/-- A request may fail the member shape, or supply rows. The possible row
has position zero and no bindings. The list is stored only after its ready
thunk and payload have been allocated. -/
theorem StrictHost.supply_outcomes (b : StrictHost host m live)
    (slots : SlotsAt outcome.Outcome host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (layout : SupplyLayout m bound limit stride)
    (space : h.cells.val.length + 8 ≤ bound)
    (setup : Setup c c.ann) (program : planWork c.prog c.ann ≤ limit)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h) (delta : c.δ = δRust) (small : CellsSmall h)
    {p : outcome.Place} {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hp : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ, .given l fb⟩)
    (hb : Φ.instance.argument l = none) {D : Definition} {decl : MemberDecl}
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some decl)
    {rows : Bool} (can : ∀ dd, RowsOf decl.ty dd → rows = true) :
    supplied_outcomes (SupplyBuffer.Blanket host) ctx h p rows state ⦃ r =>
      WorldEnded m live prior id
        (do let (out,g,_) ← supplied_outcomes Lemma_irEvalQueryAstepSupplyBuffer ctx h p rows ()
            ok (out,g)) r ⦄ := by
  have room := layout.room
  have model : RaiseEnv ctx c := ⟨env.1,wf.1,delta,wf.2.2.2.2⟩
  obtain ⟨ty,unbound,info⟩ := spec_imp_exists (unbound_given_spec env.1 model.2.2.2 hp hD hm)
  cases ty with
  | none => exact absurd hb info
  | some raw =>
  obtain ⟨-,typed⟩ := info
  have valid : decl.ty.WF c.prog Φ.instance.definition :=
    setup.planned.htyped.member_wf (l := l) (by simp [Program.memberTy,hD,hm])
  obtain ⟨o,g,raised,-,glen,-,gwf,-⟩ :=
    raise_one model wf.2.2.1 small (by omega) hp.1 (r := .Shape raw) (q := .shape decl.ty)
      typed (by simp [ReqSmall,reqValueLens])
  obtain ⟨xs,ax,next,result⟩ :=
    b.supply_shape width here paid layout space setup program env wf hp.1 typed valid raised
  unfold supplied_outcomes
  rcases result with ⟨call,active,pass⟩ | ⟨reason,dst,call,stop⟩
  case inr =>
    simp only [unbound,bind_ok,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,from_err,spec_ok]
    exact .stopped paid ax stop rfl
  simp only [unbound,call,uncurry,Lemma_irEvalQueryAstepSupplyBuffer.shape_failure,
    copy_ty_ok,raised,Std.bind_assoc,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes ax paid ?_
  have bytes := layout.outcomes
  obtain ⟨g1,t,result⟩ := slots.write width active pass (v := alloc.vec.Vec.new _) o
    (by simp; scalar_tac)
  have ay := g1.push_layout (n := 0) (stride := stride.val) (bits := m.bits) (by omega)
  rcases result with ⟨dst,write,push,ready,through⟩ | ⟨reason,write,stop⟩
  case inr =>
    simp only [write,uncurry,bind_ok,from_err,spec_ok]
    exact .stopped pass ay stop rfl
  simp only [write,uncurry,bind_ok,Lemma_irPlanTypingSlot.store,push]
  refine WorldEnded.after_writes ay pass ?_
  obtain ⟨dd,check,definition⟩ := spec_imp_exists (possible_definition typed)
  rw [check,bind_ok]
  cases dd with
  | none =>
    simp only [uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using ready)
      (by simpa using through) rfl
  | some d =>
  obtain ⟨e,rep,row⟩ := definition
  obtain ⟨thunk,h1,step,grow,meaning⟩ := possible_row wf.1.1 gwf rep (by omega)
  obtain ⟨zs,charge,t1,result⟩ := b.row_step width ready through (bound := bound)
    (by simp) gwf (by omega) (by omega) step
  have az := row_layout charge le_rfl layout.cells layout.items
  simp only [can e row,massert,↓reduceIte,bind_ok]
  rcases result with ⟨call1,live1,pass1⟩ | ⟨reason,dst1,call1,-,-,stop⟩
  case inr =>
    simp only [call1,uncurry,bind_ok,from_err,spec_ok]
    exact .stopped through az stop rfl
  simp only [call1,step.direct,uncurry,bind_ok,lift]
  refine WorldEnded.after_writes az through ?_
  have len := grow.2.2.1
  obtain ⟨ws,aw,t2,result⟩ :=
    b.supply_list width live1 pass1 layout grow.2.1 (by omega) meaning
  rcases result with ⟨i,g2,call2,direct,live2,pass2⟩ | ⟨reason,call2,stop⟩
  case inr =>
    simp only [call2,uncurry,bind_ok,from_err,spec_ok]
    exact .stopped pass1 aw stop rfl
  simp only [call2,Lemma_irEvalStepsListBuffer.list,direct,uncurry,bind_ok]
  refine WorldEnded.after_writes aw pass1 ?_
  have one : dst.val.length = 1 := by
    obtain ⟨dst',push',eq⟩ := Lemma.Link.gv_push_ok (alloc.vec.Vec.new _) o (by simp; scalar_tac)
    rw [push] at push'
    cases ok_injective push'
    simp [eq]
  obtain ⟨g3,t3,result⟩ := slots.write width live2 pass2 (v := dst) (.Val i) (by omega)
  have av := g3.push_layout (n := dst.val.length) (stride := stride.val) (bits := m.bits)
    (by simpa only [one] using bytes)
  rcases result with ⟨dst3,call3,direct3,live3,pass3⟩ | ⟨reason,call3,stop⟩
  · simp only [call3,direct3,uncurry,bind_ok,spec_ok]
    exact .granted av live3 pass3 rfl
  · simp only [call3,uncurry,bind_ok,from_err,spec_ok]
    exact .stopped pass2 av stop rfl

end Lemma.Ir.Execution
