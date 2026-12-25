module
public import Proofs.Query.RustRequiredParts
public import Proofs.Query.RequiredMerge
public import Proofs.Query.WalkRowStep

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval QueryRequired
open query.machine plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry : Usize} {bound : Nat}

theorem MergeHost.part_write (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (room : bound ≤ Usize.max)
    (v : alloc.vec.Vec Usize) (x : Usize) (small : v.val.length < bound)
    {f : alloc.vec.Vec Usize → MergeCall M (alloc.vec.Vec Usize)}
    {d : alloc.vec.Vec Usize → MergeCall Unit (alloc.vec.Vec Usize)}
    (rest : ∀ t : alloc.vec.Vec Usize, t.val = v.val ++ [x] → MergeRun m live bound (f t) (d t)) :
    MergeRun m live bound
      (fun state => do
        let (r,s,t) ← plan.typing.Slot.Blanket.store host state v x
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue _ => f t s
        | .Break residual =>
          let r' ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (alloc.vec.Vec Usize) (core.convert.FromSame storage.Stop) residual
          ok (r',s))
      (fun state => do
        let (r,s,t) ← Lemma_irPlanTypingSlot.store state v x
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue _ => d t s
        | .Break residual =>
          let r' ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (alloc.vec.Vec Usize) (core.convert.FromSame storage.Stop) residual
          ok (r',s)) := by
  intro state prior active pass
  obtain ⟨g,s,⟨t,write,push,here,paid⟩ | ⟨reason,write,stop⟩⟩ :=
    SlotsAt.write b.ids width active pass (v := v) x (small.trans_le room)
  · have eq := (Lemma.Size.Aeneas_Std_alloc_vec_Vec_push v x).out push
    obtain ⟨ys,bill,last,out⟩ := rest t eq here paid
    refine ⟨_,.append (.push (g := g) b.wordSize small) bill,last,?_⟩
    simp only [write,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,← List.append_assoc]
    exact out
  · refine ⟨_,.push (g := g) b.wordSize small,s,.inr ⟨reason,?_,stop⟩⟩
    simp only [write,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]

theorem MergeHost.append_parts_run (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (room : bound ≤ Usize.max) (parts : Slice Usize)
    (v : alloc.vec.Vec Usize) (j : Usize) (small : v.val.length + (parts.val.length - j.val) ≤ bound)
    {state : M} {prior : List Event} (active : live state prior) (pass : Passed m prior) :
    ∃ writes, MergeWrites bound writes ∧ ∃ next dst,
      (append_parts_loop (plan.typing.Slot.Blanket _ host) v parts state j = ok (.Ok (),dst,next) ∧
        append_parts_loop (Lemma_irPlanTypingSlot _) v parts () j = ok (.Ok (),dst,()) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, append_parts_loop (plan.typing.Slot.Blanket _ host) v parts state j =
          ok (.Err reason,dst,next) ∧ GrowthStop m (prior ++ writes) reason := by
  unfold append_parts_loop
  conv in (loop _ (v,(),j)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  simp only [append_parts_loop.body.eq_def _ parts v _ j]
  by_cases lt : j < Slice.len parts
  case neg =>
    refine ⟨[],.empty,state,v,.inl ?_⟩
    simp only [lt,↓reduceIte,bind_ok,List.append_nil]
    exact ⟨trivial,trivial,active,pass⟩
  have inside : j.val < parts.val.length := lt
  have few : v.val.length < bound := by omega
  obtain ⟨g,s,⟨t,write,push,here,paid⟩ | ⟨reason,write,stop⟩⟩ :=
    SlotsAt.write b.ids width active pass (v := v) parts.val[j.val] (few.trans_le room)
  · have eq := (Lemma.Size.Aeneas_Std_alloc_vec_Vec_push v _).out push
    obtain ⟨k,inc,kv⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
    have succ : k.val = j.val + 1 := by simpa using kv
    obtain ⟨ys,bill,last,dst,out⟩ := b.append_parts_run width room parts t k
      (by simp [eq]; omega) here paid
    refine ⟨_,.append (.push (g := g) b.wordSize few) bill,last,dst,?_⟩
    simp only [lt,↓reduceIte,slice_index_ok (List.getElem?_eq_getElem inside),write,
      Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      inc,← List.append_assoc]
    exact out
  · refine ⟨_,.push (g := g) b.wordSize few,s,v,.inr ⟨reason,?_,stop⟩⟩
    simp only [lt,↓reduceIte,slice_index_ok (List.getElem?_eq_getElem inside),write,
      uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]
termination_by parts.val.length - j.val

def gatherParts {S : Type} (slot : plan.typing.Slot S Usize) (v : alloc.vec.Vec Usize)
    (parts : Slice Usize) : MergeCall S (alloc.vec.Vec Usize) := fun state => do
  let (r,out,next) ← append_parts slot v parts state
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue _ => ok (.Ok out,next)
  | .Break residual =>
    let r' ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (alloc.vec.Vec Usize) (core.convert.FromSame storage.Stop) residual
    ok (r',next)

theorem MergeHost.gather_parts (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (room : bound ≤ Usize.max) (v : alloc.vec.Vec Usize)
    (parts : Slice Usize) (small : v.val.length + parts.val.length ≤ bound) :
    MergeRun m live bound (gatherParts (plan.typing.Slot.Blanket _ host) v parts)
      (gatherParts (Lemma_irPlanTypingSlot _) v parts) := by
  intro state prior active pass
  obtain ⟨xs,bill,next,dst,out⟩ :=
    b.append_parts_run width room parts v 0#usize (by simpa using small) active pass
  refine ⟨xs,bill,next,?_⟩
  rcases out with ⟨write,direct,here,paid⟩ | ⟨reason,write,stop⟩
  · refine .inl ⟨dst,?_,here,paid,?_⟩ <;>
      simp only [gatherParts,append_parts,write,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  · refine .inr ⟨reason,?_,stop⟩
    simp only [gatherParts,append_parts,write,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err]

theorem MergeHost.factor_parts (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (room : bound ≤ Usize.max)
    (fs : alloc.vec.Vec ir.program.Factor) (v : alloc.vec.Vec Usize) (j : Usize)
    (small : v.val.length + (fs.val.length - j.val) ≤ bound)
    {state : M} {prior : List Event} (active : live state prior) (pass : Passed m prior) :
    ∃ writes, MergeWrites bound writes ∧ ∃ next,
      (∃ dst, try_strict_parts_loop (plan.typing.Slot.Blanket _ host) fs state v j = ok (.Ok dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        try_strict_parts_loop (Lemma_irPlanTypingSlot _) fs () v j = ok (.Ok dst,())) ∨
      ∃ reason, try_strict_parts_loop (plan.typing.Slot.Blanket _ host) fs state v j =
          ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  unfold try_strict_parts_loop
  conv in (loop _ ((),v,j)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  simp only [try_strict_parts_loop.body.eq_def _ fs _ v j]
  by_cases lt : j < alloc.vec.Vec.len fs
  case neg =>
    refine ⟨[],.empty,state,.inl ⟨v,?_,by simpa using active,by simpa using pass,?_⟩⟩ <;>
      simp only [lt,↓reduceIte,bind_ok]
  have inside : j.val < fs.val.length := lt
  have few : v.val.length < bound := by omega
  obtain ⟨g,s,⟨t,write,push,here,paid⟩ | ⟨reason,write,stop⟩⟩ :=
    SlotsAt.write b.ids width active pass (v := v) fs.val[j.val].instance (few.trans_le room)
  · have eq := (Lemma.Size.Aeneas_Std_alloc_vec_Vec_push v _).out push
    obtain ⟨k,inc,kv⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
    have succ : k.val = j.val + 1 := by simpa using kv
    obtain ⟨ys,bill,last,out⟩ := b.factor_parts width room fs t k
      (by simp [eq]; omega) here paid
    refine ⟨_,.append (.push (g := g) b.wordSize few) bill,last,?_⟩
    simp only [lt,↓reduceIte,vec_index_ok (List.getElem?_eq_getElem inside),write,
      Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      inc,← List.append_assoc]
    exact out
  · refine ⟨_,.push (g := g) b.wordSize few,s,.inr ⟨reason,?_,stop⟩⟩
    simp only [lt,↓reduceIte,vec_index_ok (List.getElem?_eq_getElem inside),write,
      uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]
termination_by fs.val.length - j.val

end Lemma.Ir.Execution
