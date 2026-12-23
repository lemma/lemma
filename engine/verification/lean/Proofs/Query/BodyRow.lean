module
public import Proofs.Query.BodyChecked
public import Proofs.Query.QuantifierChecked
public import Proofs.Query.FindChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.Lists
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {place word entry stride cell header thunk flag item : Usize}
    {bound : Nat} {h : heap.Heap} {w : Late.World} {A : Annotations} {a : lists.At}
    {R : Place → ARec} {seen rs : List Place} {Φ : Ir.Frame} {x l e : Expr} {vI eI : Usize}
    {v : Value} {ts : List Thunk} {g : Gathered} {Ag : ARep} {any : Bool}
    {T : Outcome → Prop}

private theorem body_row_layout {n k r B cap : Nat}
    (space : 6 * (n + 3 * k + 3) ≤ B) (few : r + 1 + 2 * k ≤ B)
    (cells : (B + 4) * 96 < cap) (items : max 65536 B * 16 < cap) :
    65536 * 8 < cap ∧ (n + 3 * k + 2) * 96 < cap ∧ (B + 1) * 96 < cap ∧
    r + 2 * k + 1 ≤ B ∧ r + k + 1 ≤ B ∧ 6 * (n + 3 * k) ≤ B := by
  refine ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_max_left 65536 B)
    (by decide : 8 ≤ 16)) items,?_,?_,?_,?_,?_⟩
  all_goals clear items
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 96 (by omega)) cells
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 96 (by omega)) cells
  all_goals omega

set_option maxHeartbeats 1300000 in
/-- Each row uses the current host history, whether it evaluates the full
    list, stops at a matching predicate or reaches a decisive Boolean. -/
theorem MergeHost.checked_body_row (b : MergeHost host m live word entry)
    (strict : StrictHost host m live)
    (rows : Collector Usize host m live heap.Heap.ids cell word header thunk 8)
    (fresh : FreshHost outcome.Place host m live place)
    (slots : SlotsAt outcome.Place host m live place)
    (reps : SlotsAt query.table.Rep host m live stride)
    (flags : SlotsAt Bool host m live flag) (candidates : SlotsAt Candidate host m live item)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (P : ListAt w A a h seen R Φ x l vI v ts) (body : ListBody x l e)
    (hg : GatheredRep a.look.ctx.program.exprs.nodes.val h g Ag rs any)
    (hAg : Exact (Clo T) Ag)
    (more : MorePlaces) (hmore : more.val.length + ts.length ≤ bound)
    (space : 6 * (h.cells.val.length + 3 * ts.length + 3) ≤ bound)
    (few : rs.length + 1 + 2 * ts.length ≤ bound)
    (ag : Ag.size ≤ bound) (count : ∀ ρ ∈ seen, (R ρ).rep.size ≤ bound)
    (room : bound + 2 ≤ Usize.max) (cells : (bound + 4) * 96 < 2 ^ (m.bits - 1))
    (items : max 65536 bound * 16 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1))
    (thunks : ts.length * thunk.val < 2 ^ (m.bits - 1))
    (payload : ts.length * stride.val < 2 ^ (m.bits - 1))
    (bf : ts.length * flag.val < 2 ^ (m.bits - 1))
    (bi : ts.length * item.val < 2 ^ (m.bits - 1))
    (search : EwX x l e → ∀ i : Usize, ExprRep a.look.ctx.program.exprs.nodes.val i.val e →
      BodySpace host m live bound w A a h seen R Φ x l vI v i) :
    lists.over_list (steps_lists.FindBuffer.Blanket host) (SearchBuffer.Blanket host)
        (SearchStep.Blanket host) (plan.typing.Slot.Blanket query.table.Rep host)
        (plan.typing.Slot.Blanket Bool host) (plan.typing.Slot.Blanket Candidate host)
        h a vI g more state ⦃ BodyEnded m live prior
        (fun r => Lemma.Size.directOver h a vI g more = ok r ∧
         OverPost a.look.ctx.program.exprs.nodes.val w A h seen ⟨Φ,x⟩ rs T more r) ⦄ := by
  obtain ⟨small,copyRoom,copies,fewRows,ewRows,ewSpace⟩ := body_row_layout space few cells items
  have hop := P.place.rep.2
  unfold lists.over_list
  rw [P.ctx]
  rcases body with ew | rfl | rfl | rfl
  · have row := fun (i : Usize) (he : ExprRep a.look.ctx.program.exprs.nodes.val i.val e) =>
      b.checked_elementwise rows fresh slots width here paid P ew he hg hAg more hmore
        ewRows room copies small bytes thunks ewSpace (search ew i he)
    rcases ew with rfl | ⟨d,rfl⟩ | ⟨ty,rfl⟩ | rfl
    · cases hop with
      | filter node _ he =>
        rw [HeapSpec.vec_index_ok node,bind_ok]
        unfold Lemma.Size.directOver Lemma.Size.rowCall lists.over_list
        rw [P.ctx,HeapSpec.vec_index_ok node,bind_ok]
        exact row _ he
    · cases hop with
      | sort node _ he =>
        rw [HeapSpec.vec_index_ok node,bind_ok]
        unfold Lemma.Size.directOver Lemma.Size.rowCall lists.over_list
        rw [P.ctx,HeapSpec.vec_index_ok node,bind_ok]
        exact row _ he
    · cases hop with
      | sum node _ he _ =>
        rw [HeapSpec.vec_index_ok node,bind_ok]
        unfold Lemma.Size.directOver Lemma.Size.rowCall lists.over_list
        rw [P.ctx,HeapSpec.vec_index_ok node,bind_ok]
        exact row _ he
    · cases hop with
      | product node _ he =>
        rw [HeapSpec.vec_index_ok node,bind_ok]
        unfold Lemma.Size.directOver Lemma.Size.rowCall lists.over_list
        rw [P.ctx,HeapSpec.vec_index_ok node,bind_ok]
        exact row _ he
  · cases hop with
    | find node _ he =>
      rw [HeapSpec.vec_index_ok node,bind_ok]
      obtain ⟨⟨r,dst,g1,next⟩,call,post⟩ := spec_imp_exists
        (strict.checked_find rows fresh b slots reps flags candidates width here
        paid P he hg hAg space few room cells items bytes thunks payload bf bi more node)
      simp only [call,Std.uncurry_apply_pair,bind_ok,spec_ok]
      exact post
  · cases hop with
    | any node _ he =>
      rw [HeapSpec.vec_index_ok node,bind_ok]
      obtain ⟨⟨r,dst,g1,next⟩,call,post⟩ := spec_imp_exists
        (strict.checked_quantifier (absorb := true) (e := e) rows fresh b slots reps width here paid P
        (.inl ⟨rfl,rfl⟩) he hg hAg ag count fewRows room small copyRoom copies bytes
        thunks payload more node)
      simp only [call,Std.uncurry_apply_pair,bind_ok,spec_ok]
      exact post
  · cases hop with
    | all node _ he =>
      rw [HeapSpec.vec_index_ok node,bind_ok]
      obtain ⟨⟨r,dst,g1,next⟩,call,post⟩ := spec_imp_exists
        (strict.checked_quantifier (absorb := false) (e := e) rows fresh b slots reps width here paid P
        (.inr ⟨rfl,rfl⟩) he hg hAg ag count fewRows room small copyRoom copies bytes
        thunks payload more node)
      simp only [call,Std.uncurry_apply_pair,bind_ok,spec_ok]
      exact post

end Lemma.Ir.Execution
