module
public import Proofs.Query.JunctionChecked
public import Proofs.Query.DistinctWrites
public import Proofs.Query.FoldOperandWrites
public import Proofs.Query.DirectAndOr
public import Proofs.Query.DirectDispatch

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.Lists
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {place word entry stride : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {h : heap.Heap} {w : Late.World}
    {paths seen : List Place} {R : Place → ARec}

theorem same_operands (hn : WfExprs nodes) (hw : WfHeap nodes h)
    {xs ys : List outcome.Place}
    (hx : List.Forall₂ (PlaceRep nodes h) xs paths)
    (hy : List.Forall₂ (PlaceRep nodes h) ys paths) : xs = ys := by
  induction hx generalizing ys with
  | nil => cases hy; rfl
  | @cons a π rest qs ha _ ih =>
    cases hy with
    | @cons b _ _ _ hb tail =>
      obtain ⟨f,e⟩ := Lemma.Machine.placeRep_inj hn hw ha hb
      have eq : a = b := by cases a; cases b; congr
      exact congrArg₂ List.cons eq (ih tail)

open Classical in
theorem MergeHost.distinct_replay (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h)
    {ps : Slice outcome.Place} (hp : List.Forall₂ (PlaceRep nodes h) ps.val paths)
    (room : paths.length + 2 ≤ Usize.max)
    (cells : (paths.length + 1) * 96 < 2 ^ (m.bits - 1))
    (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : paths.length * place.val < 2 ^ (m.bits - 1)) :
    ∃ xs, Addressable m.bits xs ∧ ∃ next,
      let call := try_distinct (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) ps state
      (∃ dst, call = ok (.Ok dst,next) ∧ live next (prior ++ xs) ∧ Passed m (prior ++ xs) ∧
        Lemma.Link.QueryLists.directDistinct ps = ok dst ∧ List.Forall₂ (PlaceRep nodes h) dst.val paths.eraseDups) ∨
      ∃ reason, call = ok (.Err reason,next) ∧ GrowthStop m (prior ++ xs) reason := by
  obtain ⟨⟨r,t⟩,call,xs,ax,run⟩ := spec_imp_exists
    (b.distinct_operands slots width here paid hn hw hp room cells start bytes)
  refine ⟨_,ax,t,?_⟩
  rcases run with ⟨active,granted,v,eq,rep⟩ | ⟨reason,eq,stop,_⟩
  · obtain ⟨dst,direct,witness⟩ := spec_imp_exists (distinct_spec hn hw hp room)
    have same : dst = v := by apply alloc.vec.Vec.ext; exact same_operands hn hw witness rep
    subst dst
    cases eq
    exact .inl ⟨v,call,active,granted,direct,rep⟩
  · cases eq
    exact .inr ⟨reason,call,stop⟩

open Classical in
theorem StrictHost.checked_and_or (b : StrictHost host m live)
    (merge : MergeHost host m live word entry)
    (fresh : FreshHost outcome.Place host m live place)
    (slots : SlotsAt outcome.Place host m live place)
    (reps : SlotsAt query.table.Rep host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {A : Annotations} {ctx : context.Ctx} {rr : ReadReps} {loc : outcome.Place}
    {Φ : Ir.Frame} {op : Expr} {es : List Expr} {esV : alloc.vec.Vec Usize} {absorb : Bool}
    (P : RepsAt w A ⟨ctx,rr⟩ h seen R)
    (Q : PlaceAt w A ctx.program.exprs.nodes.val h loc ⟨Φ,op⟩)
    (hx : (op = .and es ∧ absorb = false) ∨ (op = .or es ∧ absorb = true))
    (he : List.Forall₂ (ExprRep ctx.program.exprs.nodes.val) (esV.val.map (·.val)) es)
    (hcap : h.cells.val.length ≤ heapRoom)
    (count : ∀ ρ ∈ seen, (R ρ).rep.size ≤ bound)
    (few : es.length + 1 ≤ bound)
    (enough : bound + 2 ≤ Usize.max) (items : 65536 * 4 < 2 ^ (m.bits - 1))
    (cells : (h.cells.val.length + 2) * 96 < 2 ^ (m.bits - 1))
    (copies : (bound + 1) * 96 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1))
    (payload : bound * stride.val < 2 ^ (m.bits - 1))
    (more : alloc.vec.Vec outcome.Place) :
    try_and_or (plan.premises.TableBuffer.Blanket outcome.Place host)
      (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket outcome.Place host)
      (plan.typing.Slot.Blanket query.table.Rep host) (eval.cells.OperandBuffer.Blanket host)
      h ⟨ctx,rr⟩ loc.frame (alloc.vec.Vec.deref esV) absorb state ⦃ StepEnded m live prior
        (fun r => junctionAnswer ctx h rr loc more esV absorb = ok (r.1,r.2,more) ∧
          BodyPost ctx.program.exprs.nodes.val w A h seen ⟨Φ,op⟩ more (r.1,r.2,more)) ⦄ := by
  have hn := P.env.wf.1.1
  have hw := P.env.wf.2.2.1
  have spec := andOr_rule_spec (more := more) P.env.fam P Q hx he hcap
  have len : Slice.len (alloc.vec.Vec.deref esV) = alloc.vec.Vec.len esV := by
    apply UScalar.eq_of_val_eq
    simp
  have size : (alloc.vec.Vec.len esV).val = es.length := by simpa using he.length_eq
  simp only [junctionAnswer,direct_and_or]
  unfold try_and_or
  dsimp only at spec ⊢
  obtain ⟨r,initial,valid⟩ := spec_imp_exists (table_step_room_spec (alloc.vec.Vec.len esV))
  cases r with
  | Err reason =>
    simp only [len,initial,bind_ok,QueryWorld.branch_err',QueryWorld.from_residual_err',
      spec_ok] at spec ⊢
    refine ⟨[],by simp [Addressable],.inl ?_⟩
    rw [List.append_nil]
    exact ⟨here,paid,rfl,spec⟩
  | Ok u =>
    simp only [len,initial,bind_ok,QueryWorld.branch_ok'] at spec ⊢
    have length : es.length ≤ stepRoom := by rw [← size]; exact valid
    have limit : 4294967295 ≤ Usize.max := by scalar_tac
    have fit : es.length * place.val < 2 ^ (m.bits - 1) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : es.length ≤ bound)) bytes
    have space : Addressable m.bits (freshEvents es.length place.val) := by
      by_cases zero : es.length = 0 <;> simp [Addressable,freshEvents,zero,fit]
    obtain ⟨s,run⟩ := fresh_column fresh width here paid (alloc.vec.Vec.len esV)
    rw [size] at run
    rcases run with ⟨start,active,grants⟩ | ⟨reason,start,stop⟩
    case inr =>
      simp only [start,uncurry,lists.allocated,bind_ok,QueryWorld.branch_err',
        QueryWorld.from_residual_err',spec_ok]
      exact ⟨_,space,.inr ⟨reason,rfl,stop,stop.denied paid space⟩⟩
    obtain ⟨v,hv,hvr⟩ := spec_imp_exists (Lists.places_of_rep loc.frame Φ
      (alloc.vec.Vec.deref esV) es Q.rep.1 (by rw [deref_val]; exact he))
    simp only [hv,bind_ok] at spec ⊢
    unfold reads.places_of at hv
    simp only [start,uncurry,lists.allocated,bind_ok,QueryWorld.branch_ok',hv]
    have repr : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h)
        (alloc.vec.Vec.deref v).val (es.map fun e => (⟨Φ,e⟩ : Place)) := by rw [deref_val]; exact hvr
    obtain ⟨xs,ax,t,run⟩ := merge.distinct_replay slots width active grants hn hw repr
      (by rw [List.length_map]; omega) (by rw [List.length_map]; omega) (by omega)
      (by rwa [List.length_map])
    apply StepEnded.before space paid
    rcases run with ⟨qs,call,active1,paid1,direct,rep⟩ | ⟨reason,call,stop⟩
    case inr =>
      simp only [call,uncurry,bind_ok,QueryWorld.branch_err',
        QueryWorld.from_residual_err',spec_ok]
      exact ⟨_,ax,.inr ⟨reason,rfl,stop,stop.denied grants ax⟩⟩
    simp only [direct,bind_ok] at spec ⊢
    simp only [call,uncurry,bind_ok,QueryWorld.branch_ok']
    obtain ⟨ys,ay,u,run⟩ := merge.gather_start width active1 paid1
    have layout := ay.layout (bits := m.bits) (by omega) (by omega)
    rcases run with ⟨g,init,active2,paid2,empty⟩ | ⟨reason,init,stop⟩
    case inr =>
      simp only [init,uncurry,bind_ok,QueryWorld.branch_err',
        QueryWorld.from_residual_err',spec_ok]
      exact StepEnded.prepend ⟨_,layout,.inr ⟨reason,rfl,stop,stop.denied paid1 layout⟩⟩ ax grants
    simp only [empty,bind_ok] at spec ⊢
    simp only [init,uncurry,bind_ok,QueryWorld.branch_ok']
    have hg := gathered_new_spec ctx.program.exprs.nodes.val h
    rw [empty,spec_ok] at hg
    have small : (andOrPlaces Φ es).length ≤ es.length := by
      have := ((nodup_eraseDups (es.map fun e => (⟨Φ,e⟩ : Place))).subperm fun _ hr =>
        List.mem_eraseDups.mp hr).length_le
      simpa [andOrPlaces] using this
    have hq : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h)
        (alloc.vec.Vec.deref qs).val (andOrPlaces Φ es) := by rw [deref_val]; exact rep
    obtain ⟨⟨res,dst,g1,final⟩,execute,zs,az,result⟩ := spec_imp_exists
      (b.checked_junction merge slots reps width active2 paid2 hn hw (look := ⟨ctx,rr⟩)
        P.reps P.recs count (list := none) (lam := none) trivial hq hg exact_empty
        (by omega) (by rw [aRep_empty_size0]; omega) (by simp; omega) enough items cells copies
        bytes (by
          rw [hq.length_eq]
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
            (by omega : (andOrPlaces Φ es).length ≤ bound)) payload) absorb)
    rw [execute]
    simp only [uncurry,bind_ok]
    rcases result with ⟨live3,pass3,same,_⟩ | ⟨reason,eq,stop,witness⟩
    · dsimp only at same
      simp only [same,bind_ok] at spec ⊢
      cases res <;> simp only [uncurry,bind_ok,QueryWorld.branch_ok',QueryWorld.branch_err',
        QueryWorld.from_residual_err',Gathered.into_result,spec_ok] at spec ⊢
      all_goals exact StepEnded.prepend (StepEnded.prepend
        ⟨_,az,.inl ⟨live3,pass3,rfl,spec⟩⟩ layout paid1) ax grants
    · cases eq
      simp only [bind_ok,QueryWorld.branch_err',QueryWorld.from_residual_err',spec_ok]
      exact StepEnded.prepend (StepEnded.prepend
        ⟨_,az,.inr ⟨reason,rfl,stop,witness⟩⟩ layout paid1) ax grants

end Lemma.Ir.Execution
