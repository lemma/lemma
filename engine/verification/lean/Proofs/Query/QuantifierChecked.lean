module
public import Proofs.Query.JunctionChecked
public import Proofs.Query.RowFrameWrites
public import Proofs.Query.RustLists1Over

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.Lists
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {place word entry stride cell header thunk : Usize}
    {bound : Nat} {h : heap.Heap} {w : Late.World} {A : Annotations} {a : lists.At}
    {R : Place → ARec} {seen rs : List Place} {Φ : Ir.Frame} {x l e : Expr} {vI eI : Usize}
    {v : Value} {ts : List Thunk} {g : Gathered} {Ag : ARep} {any : Bool}
    {T : Outcome → Prop} {absorb : Bool}

/-- The list call may suspend with its first missing operand. A storage stop
    instead identifies the denied allocation after the caller's prefix. -/
def ListEnded (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (post : core.result.Result Unit query.table.Halt × heap.Heap × Gathered → Prop)
    (r : core.result.Result Unit query.table.Halt × heap.Heap × Gathered × M) : Prop :=
  ∃ xs, Addressable m.bits xs ∧
    ((live r.2.2.2 (prior ++ xs) ∧ Passed m (prior ++ xs) ∧ post (r.1,r.2.1,r.2.2.1)) ∨
      ∃ reason, r.1 = .Err (.Stop reason) ∧ GrowthStop m (prior ++ xs) reason ∧
        reason = .Refused ∧ ∃ before bytes after, xs = before ++ .allocate bytes :: after ∧
          m.grants (prior ++ before) bytes = false)

set_option maxHeartbeats 650000 in
theorem StrictHost.checked_quantifier (b : StrictHost host m live)
    (rows : Collector Usize host m live heap.Heap.ids cell word header thunk 8)
    (fresh : FreshHost outcome.Place host m live place)
    (merge : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (reps : SlotsAt query.table.Rep host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (P : ListAt w A a h seen R Φ x l vI v ts)
    (hxb : (x = .any l e ∧ absorb = true) ∨ (x = .all l e ∧ absorb = false))
    (he : ExprRep a.look.ctx.program.exprs.nodes.val eI.val e)
    (hg : GatheredRep a.look.ctx.program.exprs.nodes.val h g Ag rs any)
    (hAg : Exact (Clo T) Ag) (space : Ag.size ≤ bound)
    (count : ∀ ρ ∈ seen, (R ρ).rep.size ≤ bound)
    (few : rs.length + 2 * ts.length + 1 ≤ bound)
    (enough : bound + 2 ≤ Usize.max) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (cells : (h.cells.val.length + 3 * ts.length + 2) * 96 < 2 ^ (m.bits - 1))
    (copies : (bound + 1) * 96 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1))
    (thunks : ts.length * thunk.val < 2 ^ (m.bits - 1))
    (payload : ts.length * stride.val < 2 ^ (m.bits - 1))
    (more : alloc.vec.Vec outcome.Place) {lI : Usize}
    (node : a.look.ctx.program.exprs.nodes.val[a.place.expr.val]? = some (if absorb then .Any lI eI else .All lI eI)) :
    lists.try_quantifier (steps_lists.MapBuffer.Blanket host)
        (Lemma.eval.cells.OperandBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket query.table.Rep host)
        (plan.typing.Slot.Blanket outcome.Place host) h a vI eI absorb g state ⦃
      ListEnded m live prior fun r =>
        Lemma.Size.directOver h a vI g more = ok (r.1,r.2.1,r.2.2,more) ∧
        OverPost a.look.ctx.program.exprs.nodes.val w A h seen ⟨Φ,x⟩ rs T more
          (r.1,r.2.1,r.2.2,more) ⦄ := by
  have hn := P.reps.env.wf.1.1
  have hw := P.reps.env.wf.2.2.1
  have small := P.room.asList_len P.val P.elems
  have capped : h.cells.val.length ≤ heapRoom := P.room.1
  have big : 4294967295 ≤ Usize.max := by scalar_tac
  have fit : ts.length * place.val < 2 ^ (m.bits - 1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : ts.length ≤ bound)) bytes
  obtain ⟨⟨out,h1,s⟩,call,xs,ax,step⟩ := spec_imp_exists
    (rows.checked_element_places fresh width here paid hw hn P.room (p := a.place)
      P.place.rep.1 P.place.rep.2 he P.val P.elems
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 96 (Nat.le_succ _)) cells) items thunks fit)
  unfold lists.try_quantifier
  dsimp only at step
  rcases step with ⟨active,grants,tv,pv,eq,rowsEq,grow,_,positions⟩ | ⟨reason,eq,_,_,stop,witness⟩
  case inr =>
    subst out
    simp only [call,uncurry,lists.allocated,bind_ok,QueryWorld.branch_err',
      QueryWorld.from_residual_err',spec_ok]
    exact ⟨_,ax,.inr ⟨reason,rfl,stop,witness⟩⟩
  subst out
  simp only [call,uncurry,lists.allocated,bind_ok,QueryWorld.branch_ok']
  have spec := after_element_places (more := more) P hxb hg hAg (by omega) (by omega)
    (pv := pv) grow positions
  have pos : List.Forall₂ (PlaceRep a.look.ctx.program.exprs.nodes.val h1)
      (alloc.vec.Vec.deref pv).val (elementPlaces x Φ ts e) := by rwa [deref_val]
  have len := elementPlaces_length (Φ := Φ) (cond := e) x ts
  have heap1 : h1.cells.val.length ≤ h.cells.val.length + 3 * ts.length := grow.2.2.1
  obtain ⟨⟨r,h2,g2,next⟩,run,ys,ay,result⟩ := spec_imp_exists
    (b.checked_junction merge slots reps width active grants hn grow.2.1 (look := a.look)
      (readRepsRep_mono grow.1 P.reps.reps) P.reps.recs count
      (list := some a.rho) (lam := some ⟨Φ,l⟩) (placeRep_mono (nodesMono_refl _) grow.1 P.rho)
      pos (gatheredRep_mono grow.1 hg) hAg (by omega) space (by omega) enough (by omega)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 96 (Nat.add_le_add_right heap1 2)) cells)
      copies bytes (by rwa [pos.length_eq,len]) absorb)
  rw [run,spec_ok]
  refine ⟨_,ax.append ay,?_⟩
  rw [← List.append_assoc]
  dsimp only at result
  rcases result with ⟨active2,pass2,same,_⟩ | ⟨reason,eq,stop,_⟩
  · rw [same,spec_ok] at spec
    refine .inl ⟨active2,pass2,?_,spec⟩
    rw [over_list_junction _ _ _ (lI := lI) (eI := eI) absorb (by rw [P.ctx]; exact node)]
    simp only [rowsEq,uncurry,bind_ok,same]
  · have failure := stop
    rw [List.append_assoc] at failure
    exact .inr ⟨reason,eq,stop,failure.denied paid (ax.append ay)⟩

end Lemma.Ir.Execution
