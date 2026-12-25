module
public import Proofs.Query.ConditionMandatory
public import Proofs.Query.ConditionCandidates
public import Proofs.Query.RustRequiredSet
public import Proofs.Query.GraphGivensLoop

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions QueryRequired QueryTable PlanRoom

variable {h : heap.Heap} {es : List Entry} {c : Ctx} {region : Region c} {answers : Answers}
  {id : Usize} {k : Key} {base : Place → Bool} {nodes : List ir.program.Node}

/-- The memo numbering and the accepting table numbering may differ.
Only the relation between the keys in a row and its place is relevant. -/
structure Columns {c : Ctx} (region : Region c) (h : heap.Heap) (es : List Entry) (answers : Answers) : Prop where
  length : answers.rows.val.length = es.length
  row : ∀ (i : Nat) y, (es.map Entry.place)[i]? = some y →
    ∃ (j : Usize) (ks : query.machine.KeySet), answers.rows.val[i]? = some j ∧
      answers.sets.val[j.val]? = some ks ∧ KSet h ks {k | region.seed y k}

theorem bit_read {ks : query.machine.KeySet} {s : Set Key} (wf : WfHeap nodes h)
    (key : PathRep h id.val k) (rep : KSet h ks s) (b : Bool) (bit : b = true ↔ k ∈ s) :
    (match (generalizing := false) ks with
      | .All => ok true
      | .Keys keys => query.table.IdSet.contains keys id) = ok b := by
  cases ks with
  | All =>
    change s = Set.univ at rep
    subst s
    exact congrArg ok (bit.mpr trivial).symm
  | Keys keys =>
    obtain ⟨xs,table,paths,meaning⟩ := rep
    obtain ⟨got,call,rfl⟩ := spec_imp_exists (idSet_contains_spec table id)
    exact call.trans (by
      congr 1
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,bit,meaning]
      constructor
      · exact fun mem => ⟨_,mem,key⟩
      · rintro ⟨j,mem,path⟩
        rw [(wfHeap_iff.mp wf).2.1.path _ _ _ key path]
        exact mem)

theorem column_loop {bits : alloc.vec.Vec Bool} {i : Usize}
    (wf : WfHeap nodes h) (key : PathRep h id.val k) (rep : Columns region h es answers)
    (meaning : ∀ y, HasEntry es y → (base y = true ↔ region.seed y k))
    (seen : bits.val = ((es.map Entry.place).take i.val).map base)
    (limit : i.val ≤ es.length) :
    Answers.column_loop answers.sets answers.rows id bits i ⦃ dst =>
      dst.val = (es.map Entry.place).map base ⦄ := by
  have count := rep.length
  have room := answers.rows.property
  have size := alloc.vec.Vec.len_val answers.rows
  simp only [alloc.vec.Vec.length] at size
  unfold Answers.column_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i < answers.rows.len
  case neg =>
    have eq : i.val = (es.map Entry.place).length := by rw [List.length_map]; scalar_tac
    rw [eq,List.take_length] at seen
    simp only [Answers.column_loop.body,lt,↓reduceIte,bind_ok,spec_ok,seen]
  have inside : i.val < (es.map Entry.place).length := by rw [List.length_map]; scalar_tac
  obtain ⟨j,add,inc⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have succ : j.val = i.val + 1 := by scalar_tac
  have atRow := List.getElem?_eq_getElem inside
  obtain ⟨row,ks,which,get,valid⟩ := rep.row _ _ atRow
  have value := bit_read wf key valid _ (meaning _ (entry_of_at atRow))
  have len : bits.val.length = i.val := by simp [seen,limit]
  rw [List.length_map] at inside
  obtain ⟨next,push,contents⟩ := gv_push_ok bits (base ((es.map Entry.place)[i.val]'(by simpa))) (by omega)
  have cont := column_loop (i := j) (bits := next) wf key rep meaning (by
    rw [contents,seen,succ,List.take_succ_eq_append_getElem (by simpa),List.map_append,List.map_singleton])
    (by omega)
  simp only [Answers.column_loop.body,lt,↓reduceIte,vec_index_ok which,vec_index_ok get,bind_ok,add]
  cases ks with
  | All =>
    simp only [ok.injEq] at value
    rw [← value] at push
    simp only [bind_ok,push]
    exact cont
  | Keys keys =>
    dsimp only at value
    simp only [value,bind_ok,push]
    exact cont
termination_by es.length - i.val
decreasing_by have below : i.val < es.length := by simpa using inside
              omega

theorem column {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {prior : List Event} {stride : Usize} {state : M}
    (wf : WfHeap nodes h) (key : PathRep h id.val k) (rep : Columns region h es answers)
    (meaning : ∀ y, HasEntry es y → (base y = true ↔ region.seed y k))
    (fresh : FreshHost Bool host m live stride) (width : m.bits = Usize.numBits)
    (room : es.length * stride.val < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    ∃ dst : alloc.vec.Vec Bool, FlagsFor (es.map Entry.place) dst.deref.val base ∧
      PlanRoom.Supplied m live (prior ++ freshEvents es.length stride.val)
        (answers.column (plan.premises.TableBuffer.Blanket _ host) id state) dst := by
  have count : answers.rows.len.val = es.length := rep.length
  obtain ⟨s,status⟩ := supply_row fresh active paid width answers.rows.len (by rwa [count,← width])
  rw [count] at status
  obtain ⟨dst,run,bits⟩ := spec_imp_exists (column_loop (bits := alloc.vec.Vec.new Bool) (i := 0#usize)
    wf key rep meaning (by simp [alloc.vec.Vec.new]) (by simp))
  refine ⟨dst,?_,s,?_⟩
  · intro j q get
    rw [deref_val,bits,List.getElem?_map,get]
    rfl
  rcases status with ⟨first,here,pass⟩ | ⟨first,denied⟩
  · exact .inl ⟨by simp only [Answers.column,first,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,run],here,pass⟩
  · exact .inr ⟨by simp only [Answers.column,first,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err],denied⟩

end Lemma.Ir.Execution.Conditions
