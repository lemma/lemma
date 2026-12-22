module
public import Proofs.ExecutionEntryIndex
public import Proofs.ExecutionInputPaths

/-! Binding resolution and insertion share the order of the input.
An invalid reference returns the index as supplied by the caller. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {entry word : Usize} {req : request.Request}
    {ids : Slice Usize} {keys : List Key} {h : heap.Heap}

def inputError : request.BindingError → BindingError
  | .Path i => .path i.val
  | .Duplicate i => .duplicate i.val
  | .Value i => .value i.val

def RejectsBinding (ids : List Usize) (values : alloc.vec.Vec request.ReqVal)
    (pairs : List (Usize × Usize)) (r : request.Request) (err : request.BindingError) : Prop :=
  ∃ (i : Nat) (path value : Usize), pairs[i]? = some (path,value) ∧
    BoundKeys ids values (pairs.take i) r ∧
    resolveBinding ids (fun k => (firstEntry r k.val).isSome)
      values.val.length path.val value.val = .error (inputError err)

theorem PathIds.inside (table : PathIds h ids.val keys) (id : Usize) (mem : id ∈ ids.val) :
    id.val < h.cells.val.length := by
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨key,_,rep⟩ := forall₂_getElem? table get
  exact rep.lt

theorem deliver (access : BindingHost host m live entry word)
    (alive : live state prior) (paid : Passed m prior)
    (empty : req.entries.val = []) (blank : req.first.val = [])
    (rows : Slice (Usize × Usize)) (table : PathIds h ids.val keys) :
    req.try_bindings host ids rows state ⦃ r => match r.1 with
      | .Err reason => BindingStop m prior rows.val.length h.cells.val.length reason
      | .Ok bad =>
        (∃ events, BindingTrail host m live entry word state prior req r.2.2 events r.2.1 ∧
          live r.2.2 events ∧ Passed m events) ∧
        match bad with
        | some err => RejectsBinding ids.val req.values rows.val r.2.1 err
        | none => BoundKeys ids.val req.values rows.val r.2.1 ⦄ := by
  unfold request.Request.try_bindings request.Request.try_bindings_loop
  apply loop.spec_decr_nat
    (measure := fun (q : request.Request × M × Usize) => rows.val.length - q.2.2.val)
    (inv := fun ⟨r,s,i⟩ => i.val ≤ rows.val.length ∧
      BoundKeys ids.val req.values (rows.val.take i.val) r ∧
      ∃ events, BindingTrail host m live entry word state prior req s events r ∧
        live s events ∧ Passed m events)
  · rintro ⟨r,s,i⟩ ⟨le,valid,events,trail,here,pass⟩
    simp only at le valid trail here ⊢
    unfold request.Request.try_bindings_loop.body
    by_cases done : i ≥ rows.len
    · simp only [done,ite_true,spec_ok]
      have last : i.val = rows.val.length := by simp at done; omega
      rw [last,List.take_length] at valid
      exact ⟨⟨_,trail,here,pass⟩,valid⟩
    have lt : i.val < rows.val.length := by simpa using done
    obtain ⟨path,value,pair⟩ : ∃ path value, rows.val[i.val]? = some (path,value) :=
      ⟨_,_,List.getElem?_eq_getElem lt⟩
    have read : Slice.index_usize rows i = ok (path,value) := slice_index_ok pair
    simp only [done,ite_false,read,bind_ok,uncurry]
    by_cases absent : path ≥ ids.len
    · simp only [absent,ite_true,spec_ok]
      refine ⟨⟨_,trail,here,pass⟩,i.val,path,value,pair,valid,?_⟩
      simp [resolveBinding,List.getElem?_eq_none (show ids.val.length ≤ path.val from absent),inputError]
    have index : path.val < ids.val.length := by simpa using absent
    let key := ids.val[path.val]
    have atKey : ids.val[path.val]? = some key := List.getElem?_eq_getElem index
    have address : Slice.index_usize ids path = ok key := slice_index_ok atKey
    obtain ⟨hit,lookup,rep⟩ := spec_imp_exists (given_first_entry r key)
    simp only [absent,ite_false,address,lookup,bind_ok]
    cases hit with
    | some seen =>
      simp only [core.option.Option.is_some,Option.isSome,ite_true,spec_ok]
      refine ⟨⟨_,trail,here,pass⟩,i.val,path,value,pair,valid,?_⟩
      simp [resolveBinding,atKey,← rep,inputError]
    | none =>
      have fresh : firstEntry r key.val = none := rep.symm
      simp only [core.option.Option.is_some,Option.isSome,Bool.false_eq_true,ite_false]
      by_cases over : value ≥ r.values.len
      · simp only [over,ite_true,spec_ok]
        refine ⟨⟨_,trail,here,pass⟩,i.val,path,value,pair,valid,?_⟩
        have bad : req.values.val.length ≤ value.val := by rw [← valid.same]; exact over
        simp [resolveBinding,atKey,fresh,bad,inputError]
      have used : r.entries.val.length = i.val := by
        rw [← List.Forall₂.length_eq valid.ordered,List.length_take,Nat.min_eq_left le]
      obtain ⟨⟨out,next,t⟩,call,post⟩ := spec_imp_exists (trail.supply access here pass key value
        (show r.entries.val.length < rows.val.length by omega) (table.inside key (List.mem_of_getElem? atKey))
        rows.property h.cells.property)
      simp only [over,ite_false,call,bind_ok]
      cases out with
      | Err reason =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact post.2
      | Ok =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        step as ⟨k,succ⟩
        refine ⟨by omega,?_,post.2,by omega⟩
        rw [succ,List.take_add_one,pair]
        exact valid.add atKey fresh (by simpa using over) post.1
  · simp only
    exact ⟨Nat.zero_le _,BoundKeys.empty empty blank,_,.startAt,alive,paid⟩

end Lemma.Ir.Execution
