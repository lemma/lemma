module
public import Proofs.Query.ConditionStrict
public import Proofs.Query.ConditionAlign
public import Proofs.Query.InspectionParts

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions InspectionMarks QueryRequired PatternWitness.Work PlanRoom

variable {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root : outcome.Place} {π : Place}
  {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {word parent slot : Usize} {bound : Nat}
  {users : Rows} {v : Votes} {row : outcome.Entry} {node : ir.program.Node}
  {split : query.conditions.Split}

def Regular : ir.program.Node → Prop
  | .Name _ => False
  | .Choose _ bs _ => bs.len ≠ 1#usize
  | _ => True

set_option maxHeartbeats 1500000 in
theorem gate_parts_with {slot : plan.typing.Slot M Usize} {frames : cells.FrameBuffer M}
    (raw : memo.entries.val[parent.val]? = some row)
    (form : ctx.program.exprs.nodes.val[row.place.expr.val]? = some node)
    (ordinary : Regular node) {s : M} {answer : core.result.Result Indices storage.Stop}
    (call : query.machine.try_strict_parts slot node state =
      ok (answer,s)) :
    Votes.gate slot frames
        v ctx h memo parent split state =
    (match answer with
     | .Err reason => ok (.Err reason,v,h,s)
     | .Ok parts => do
         let (r,dst,t) ← Votes.strict slot v memo parent
           row.place.frame parts.deref s
         ok (r,dst,h,t)) := by
  unfold Votes.gate
  simp only [vec_index_ok raw,bind_ok,vec_index_ok form]
  cases node <;> try contradiction
  case Choose =>
    simp only [Regular] at ordinary
    simp only [ordinary,↓reduceIte,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    cases answer <;> simp only [bind_ok,WorldId.from_err]
  all_goals
    simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    cases answer <;> simp only [bind_ok,WorldId.from_err]

theorem gate_parts (raw : memo.entries.val[parent.val]? = some row)
    (form : ctx.program.exprs.nodes.val[row.place.expr.val]? = some node)
    (ordinary : Regular node) {s : M} {answer : core.result.Result Indices storage.Stop}
    (call : query.machine.try_strict_parts (plan.typing.Slot.Blanket _ host) node state =
      ok (answer,s)) :
    Votes.gate (plan.typing.Slot.Blanket _ host) (cells.FrameBuffer.Blanket host)
        v ctx h memo parent split state =
    (match answer with
     | .Err reason => ok (.Err reason,v,h,s)
     | .Ok parts => do
         let (r,dst,t) ← Votes.strict (plan.typing.Slot.Blanket _ host) v memo parent
           row.place.frame parts.deref s
         ok (r,dst,h,t)) := by
  have hgate := gate_parts_with (frames := cells.FrameBuffer.Blanket host) (v := v) (h := h) (split := split)
    raw form ordinary call
  cases answer <;> exact hgate

def Applied (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (post : Votes → Prop) (h : heap.Heap)
    (r : core.result.Result Unit storage.Stop × Votes × heap.Heap × M) :=
  r.2.2.1 = h ∧ Written m live prior post (r.1,r.2.1,r.2.2.2)

variable {e : Entry}

theorem mapped_parts (input : QueryInputs ctx h c memo es root π)
    (get : es[parent.val]? = some e)
    (place : PlaceRep ctx.program.exprs.nodes.val h row.place e.place)
    (form : ctx.program.exprs.nodes.val[row.place.expr.val]? = some node)
    {ids : Indices} (direct : ids.val.map (·.val) = strictIds node) :
    List.Forall₂ (fun id q => PlaceRep ctx.program.exprs.nodes.val h
      ⟨row.place.frame,id⟩ q ∧ HasEntry es q) ids.val
      (e.place.expr.strictParts.map fun x => ⟨e.place.frame,x⟩) := by
  have rep := strictIds_rep place.2 form
  rw [← direct,List.forall₂_map_left_iff] at rep
  rw [List.forall₂_map_right_iff]
  apply List.forall₂_iff_get.mpr
  refine ⟨rep.length_eq,?_⟩
  intro i hi hj
  refine ⟨⟨place.1,(List.forall₂_iff_get.mp rep).2 i hi hj⟩,?_⟩
  obtain ⟨j,r,_,hr,hx⟩ := read_earlier input.total.1 get
    ((input.total.1.2 _ _ get).strictRead (List.get_mem _ _))
  exact ⟨r,List.mem_of_getElem? hr,hx⟩

variable [DecidableEq Place]

theorem ordinary_gate (input : QueryInputs ctx h c memo es root π)
    (get : es[parent.val]? = some e) (raw : memo.entries.val[parent.val]? = some row)
    (place : PlaceRep ctx.program.exprs.nodes.val h row.place e.place)
    (form : ctx.program.exprs.nodes.val[row.place.expr.val]? = some node)
    (ordinary : Regular node) (reg : Registered (es.map Entry.place) v users)
    (merge : MergeHost host m live word slot) (width : m.bits = Usize.numBits)
    (small : ∀ q, (users q).length + e.place.expr.strictParts.length ≤ bound)
    (room : bound + 2 ≤ Usize.max) (bytes : bound * word.val < 2 ^ (m.bits - 1))
    (layout : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (items : 16 * 8 < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    Votes.gate (plan.typing.Slot.Blanket _ host) (cells.FrameBuffer.Blanket host)
        v ctx h memo parent split state ⦃ r =>
      Applied m live prior (fun dst => Registered (es.map Entry.place) dst
        ((e.place.expr.strictParts.map fun x => (⟨e.place.frame,x⟩ : Place)).foldl
          (link e.place) users) ∧ dst.left = v.left) h r ⦄ := by
  have cap : (strictIds node).length ≤ bound := by
    rw [(strictIds_rep place.2 form).length_eq]
    have := small π
    omega
  obtain ⟨writes,charge,s,⟨parts,checked,alive,through,direct⟩ | ⟨reason,checked,stop⟩⟩ :=
    merge.strict_parts_run width (by omega) node cap active paid
  case inr =>
    rw [gate_parts raw form ordinary checked]
    simp only [spec_ok]
    exact ⟨rfl,WorldEnded.stopped paid (charge.layout layout items) stop rfl,by nofun⟩
  have work := try_strict_parts_spec node (by omega)
  rw [direct,spec_ok] at work
  obtain ⟨w,ok,ids⟩ := work
  simp only [core.result.Result.Ok.injEq] at ok
  subst w
  have mapped := mapped_parts input get place form ids
  have owner : (es.map Entry.place)[parent.val]? = some e.place := by simp [get]
  obtain ⟨⟨result,dst,t⟩,call,done⟩ := spec_imp_exists (strict_edges (i := 0#usize) input reg
    owner (parts := parts.deref) (by rw [deref_val,show (0#usize).val = 0 by rfl,List.drop_zero]; exact mapped)
    merge.ids width (by simpa using small) room bytes alive through)
  rw [gate_parts raw form ordinary checked]
  simp only [Votes.strict,call,uncurry,bind_ok,spec_ok]
  exact ⟨rfl,done.1.prepend (charge.layout layout items) paid,done.2⟩

end Lemma.Ir.Execution.Conditions
