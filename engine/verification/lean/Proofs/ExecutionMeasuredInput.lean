module
public import Proofs.ExecutionMeasuredScan
public import Proofs.ExecutionInput

/-! A measured input uses its original named paths. On a list, the
two passes and the ready thunks fit the supplied value's allowance. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lemma.Machine

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {u : given.MeasuredInput}
    {c : Ctx} {es : List Entry} {Φ : Frame} {l bound : Nat} {t : Ty}
    {id cursor : Usize} {raw : request.ReqVal} {value : ReqVal} {ns : List Nat}
    {result : outcome.Stepped}

theorem StrictHost.measured_input (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : MeasuredEnv u h c es Φ l t bound)
    (kind : MeasuredType t) (node : u.ctx.request.values.val[id.val]? = some raw)
    (rep : ReqValRep u.ctx.request.values.val h id.val value)
    (shape : Shape c Φ.instance.definition l t value)
    (known : KnownRep u.ctx.program.exprs.nodes.val h c (Memo.ofEntries es)
      (Shape c Φ.instance.definition l t value) u.known value)
    (fit : ReqStepRoom value) (named : value.Named)
    (counts : List.Forall₂ (KnownReads h u.known) value.pathsRead ns)
    (budget : ns.sum ≤ stepRoom) (safe : HeapStepRoom h)
    (limit : h.cells.val.length + value.cost ≤ bound)
    (run : given.reads_top u.ctx h u.memo u.known u.member id cursor = ok (result,out)) :
    MeasuredResult m live bound prior u.ctx.program.exprs.nodes.val h
      (match raw with
      | .List items => paths.try_measured_list host u h items.deref cursor state
      | _ => given.MeasuredInput.element host u h raw state) result out := by
  obtain ⟨check,test,iff⟩ := gvShapeTop_proof gvSizeRow_proof gvUnitRank_proof gvMemberRank_proof
    u.ctx h c u.memo es u.known _ u.member id raw Φ Φ.instance l t value env.model env.member
    env.source node rep named known
  have yes := iff.mpr shape
  have typed := env.source.2.2.2.2.2
  simp only [given.reads_top,vec_index_ok node,test,yes,bind_ok,ite_true] at run
  cases t with
  | keyed => exact False.elim kind
  | elem E =>
    obtain ⟨e,ty,element⟩ : ∃ e, u.member.ty = .Elem e ∧ ElemRep e E := by
      cases eq : u.member.ty <;> rw [eq] at typed
      case Elem e => exact ⟨e,rfl,typed⟩
      all_goals exact False.elim typed
    rw [ty] at run
    have room := ReadRoom.of_step safe fit (heap' := h) (by omega)
    rw [show topCells value = elemCells value by cases shape <;> rfl] at room
    have checked := b.measured_elem width here paid env kind element node rep shape
      (known.of_holds shape) fit named counts budget room (by have := gv_elemCells_cost value; omega) run
    cases raw <;> try exact checked
    cases rep <;> simp only [node,Option.some.injEq,reduceCtorEq] at *
    contradiction
  | list E =>
    obtain ⟨e,ty,element⟩ : ∃ e, u.member.ty = .List e ∧ ElemRep e E := by
      cases eq : u.member.ty <;> rw [eq] at typed
      case List e => exact ⟨e,rfl,typed⟩
      all_goals exact False.elim typed
    rw [ty] at run
    change MeasuredItem E at kind
    have original := shape
    cases shape with
    | rowsInst | rowsRow => cases kind
    | @list _ xs _ each =>
      cases rep with
      | @list _ items _ get related =>
        rw [node] at get
        cases Option.some.inj get
        obtain ⟨bs,charged,sum⟩ := gvr_list_known (ctx := u.ctx) (es := es)
          original fit named known counts budget
        have paths := path_count counts
        have length : items.val.length = xs.length := by simpa [ids] using related.length_eq
        have ⟨few,units⟩ := fit _ .refl
        have ⟨price,size⟩ := kind.budget xs each
        simp only [ReqVal.cost] at limit
        have space : h.cells.val.length + 2 * seqCells elemCells xs + items.val.length + 64 ≤
            Usize.max := by
          unfold HeapStepRoom at safe
          have : 4294967295 ≤ Usize.max := by scalar_tac
          omega
        have data : MeasuredBatch u h c es Φ l E e items xs bs bound :=
          ⟨env,ty,kind,element,each,related,charged,by omega,by omega,space,by omega⟩
        exact b.measured_scan width here paid data
          ⟨heapExtends_refl _,env.model.2.1.2.2.1,env.small,by omega⟩ run

end Lemma.Ir.Execution
