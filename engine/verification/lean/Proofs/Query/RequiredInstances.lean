module
public import Proofs.Query.RequiredHost
public import Proofs.Query.RequiredPartWrites
public import Proofs.Query.WalkAppChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable RequiredLoop
open query.machine plan.occurrences.Direct.Insts WorldStorage
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.RequiredRule Lemma.Ir.Possible

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row stride : Usize}
    {bound : Nat} {ms : Requireds} {Z : Option Sizes} {nodes : List ir.program.Node}
    {c : Ctx} {dp : Option Nat} {S : Place → Set Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Link.Lists WorldEnsure

open Lemma.Ir.RecordJoin Lemma.Ir.Record

theorem MergeHost.instance_loop (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (room : bound ≤ Usize.max) {values : Slice Usize}
    {Js : List Instance}
    (hf : List.Forall₂ (fun i j => ValueRep nodes heap i.val (.inst j)) values.val Js)
    (v : alloc.vec.Vec Usize) (j : Usize)
    (small : v.val.length + (values.val.length - j.val) ≤ bound) :
    MergeRun m live bound
      (fun state => query.world.try_insts_of_loop (plan.typing.Slot.Blanket _ host) heap state values v j)
      (fun state => query.world.try_insts_of_loop (Lemma_irPlanTypingSlot _) heap state values v j) := by
  intro state prior active pass
  unfold query.world.try_insts_of_loop
  dsimp only
  conv in (loop _ ((),v,j)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  simp only [query.world.try_insts_of_loop.body]
  by_cases lt : j < Slice.len values
  case neg =>
    refine ⟨[],.empty,state,.inl ⟨v,?_⟩⟩
    simp only [lt,↓reduceIte,bind_ok,List.append_nil]
    exact ⟨trivial,active,pass,trivial⟩
  have inside : j.val < values.val.length := lt
  have few : v.val.length < bound := by omega
  have hlt : j.val < Js.length := by rw [← hf.length_eq]; exact inside
  obtain ⟨x,hx,hv⟩ := Lemma.Link.forall₂_getElem?' hf (List.getElem?_eq_getElem hlt)
  obtain ⟨val,hj,j',rfl,-⟩ := spec_imp_exists (gv_instance_of_value hv)
  obtain ⟨g,s,⟨t,write,push,here,paid⟩ | ⟨reason,write,stop⟩⟩ :=
    SlotsAt.write b.ids width active pass (v := v) j' (few.trans_le room)
  · have eq := (Lemma.Size.Aeneas_Std_alloc_vec_Vec_push v _).out push
    obtain ⟨k,inc,kv⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
    have succ : k.val = j.val + 1 := by simpa using kv
    obtain ⟨ys,bill,last,out⟩ := b.instance_loop width room hf t k (by simp [eq]; omega) here paid
    refine ⟨_,.append (.push (g := g) b.wordSize few) bill,last,?_⟩
    simp only [lt,↓reduceIte,slice_index_ok hx,hj,write,Lemma_irPlanTypingSlot.store,push,
      uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,inc,← List.append_assoc]
    exact out
  · refine ⟨_,.push (g := g) b.wordSize few,s,.inr ⟨reason,?_,stop⟩⟩
    simp only [lt,↓reduceIte,slice_index_ok hx,hj,write,
      uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]
termination_by values.val.length - j.val

theorem MergeHost.instances_run (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (room : bound ≤ Usize.max)
    {r : query.table.Rep} {a : ARep} (h : RepRep nodes heap r a)
    (small : heap.cells.val.length ≤ bound) :
    MergeRun m live bound
      (query.world.try_insts_of (plan.typing.Slot.Blanket _ host) heap r)
      (query.world.try_insts_of (Lemma_irPlanTypingSlot _) heap r) := by
  obtain ⟨values,call,hf⟩ := QuerySearch.borrowed_instances h
  unfold query.world.try_insts_of
  simp only [call,bind_ok]
  exact b.instance_loop width room hf _ 0#usize
    (by simpa [alloc.vec.Vec.new,hf.length_eq] using (QuerySearch.repRep_insts_le h).trans small)

end Lemma.Ir.Execution
