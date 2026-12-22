module
public import Proofs.ExecutionSuffix
public import Proofs.Machine.Stacks

/-! The input path table, including aliases and unused keys. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

abbrev PathParts := Slice (alloc.vec.Vec heap.Seg)

def inputParents (prefixes : Slice (Option Usize)) : List (Option Nat) :=
  prefixes.val.map (fun p => p.map (·.val))

def inputKeys (parts : PathParts) : List Key :=
  parts.val.map (fun row => row.val.map inputSegment)

def pathSegments (keys : List Key) : Nat := (keys.map List.length).sum

def PathIds (h : heap.Heap) (ids : List Usize) (keys : List Key) : Prop :=
  List.Forall₂ (fun id key => PathRep h id.val key) ids keys

variable {h : heap.Heap} {ids : Slice Usize} {keys : List Key}
    {prefixes : Slice (Option Usize)} {i : Usize}

theorem parent_at (root : PathRep h 0 []) (le : i.val ≤ ids.val.length)
    (table : PathIds h (ids.val.take i.val) keys) :
    request.path_parent prefixes ids i ⦃ r => match r with
      | none => inputPrefix keys [] ((inputParents prefixes)[i.val]?.join) = none
      | some id => ∃ key, inputPrefix keys [] ((inputParents prefixes)[i.val]?.join) = some key ∧
        PathRep h id.val key ⦄ := by
  have length : keys.length = i.val := by
    rw [← List.Forall₂.length_eq table,List.length_take, Nat.min_eq_left le]
  unfold request.path_parent
  by_cases absent : i ≥ prefixes.len
  · have endOf : prefixes.val.length ≤ i.val := by simpa using absent
    simp [absent,inputParents,List.getElem?_eq_none endOf,inputPrefix,root]
  have lt : i.val < prefixes.val.length := by simpa using absent
  have read : Slice.index_usize prefixes i = ok prefixes.val[i.val] :=
    slice_index_ok (List.getElem?_eq_getElem lt)
  cases parent : prefixes.val[i.val] with
  | none =>
    simp [absent,read,inputParents,List.getElem?_eq_getElem lt,parent,inputPrefix,root]
  | some p =>
    by_cases future : p ≥ i
    · have invalid : keys.length ≤ p.val := by rw [length]; exact future
      simp [absent,read,show i.val ≤ p.val from future,inputParents,List.getElem?_eq_getElem lt,parent,inputPrefix,
        List.getElem?_eq_none invalid]
    have index : p.val < i.val := by simpa using future
    have saved : p.val < keys.length := by omega
    obtain ⟨id,atId,rep⟩ := Lemma.Machine.scan_forall₂_get? table p.val keys[p.val]
      (List.getElem?_eq_getElem saved)
    rw [List.getElem?_take_of_lt index] at atId
    have get : Slice.index_usize ids p = ok id := slice_index_ok atId
    simp [absent,read,Nat.not_le.mpr index,get,inputParents,List.getElem?_eq_getElem lt,parent,inputPrefix,
      List.getElem?_eq_getElem saved,rep]

theorem pathSegments_step {parts : PathParts} (lt : i.val < parts.val.length) :
    pathSegments ((inputKeys parts).drop i.val) = parts.val[i.val].val.length +
      pathSegments ((inputKeys parts).drop (i.val+1)) := by
  have next : i.val < (inputKeys parts).length := by simpa [inputKeys]
  rw [List.drop_eq_getElem_cons next]
  simp [pathSegments,inputKeys,Nat.add_comm]

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {cell word : Usize} {parts : PathParts}

structure PathsReady (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (cell word : Usize) (parts : PathParts)
    (prefixes : Slice (Option Usize)) (initial : M) (start : List Event)
    (base out : heap.Heap) (ids : Slice Usize) (next : M) : Prop where
  heap : InputHeap m.bits out
  extendsBase : HeapExtends base out
  size : out.cells.val.length ≤ base.cells.val.length + pathSegments (inputKeys parts)
  paths : ∃ keys, ResolvedPaths (inputParents prefixes) (inputKeys parts) keys ∧
    PathIds out ids.val keys
  paid : ∃ events, InputTrail host m live cell word initial start base next events out ∧
    live next events ∧ Passed m events

theorem input_paths (access : PathHost host m live cell word)
    (data : InputHeap m.bits h) (alive : live state prior) (paid : Passed m prior)
    (count : ids.val.length = parts.val.length) :
    request.try_paths host h parts prefixes ids state ⦃ r => match r.1 with
      | .Err reason => CellStop m prior (h.cells.val.length + pathSegments (inputKeys parts)) reason
      | .Ok (some bad) => RejectedPath (inputParents prefixes) (inputKeys parts) bad.val ∧
        ∃ events, InputTrail host m live cell word state prior h r.2.2.2 events r.2.1 ∧
          live r.2.2.2 events ∧ Passed m events
      | .Ok none => PathsReady host m live cell word parts prefixes state prior h
          r.2.1 r.2.2.1 r.2.2.2 ⦄ := by
  have same : ids.len = parts.len := by simp [UScalar.eq_equiv,count]
  unfold request.try_paths
  simp only [same,bne_self_eq_false,Bool.false_eq_true,not_false_eq_true,massert,ite_true,bind_ok]
  by_cases extra : prefixes.len > parts.len
  · simp only [extra,ite_true,spec_ok]
    exact ⟨Or.inl (by simpa [inputParents,inputKeys] using extra),_,.startAt,alive,paid⟩
  have good : (inputParents prefixes).length ≤ (inputKeys parts).length := by
    simpa [inputParents,inputKeys] using extra
  simp only [extra,ite_false,request.try_paths_loop]
  apply loop.spec_decr_nat
    (measure := fun (q : heap.Heap × Slice Usize × M × Usize) => parts.val.length - q.2.2.2.val)
    (inv := fun ⟨cur,slots,s,k⟩ => k.val ≤ parts.val.length ∧ slots.val.length = parts.val.length ∧
      InputHeap m.bits cur ∧ HeapExtends h cur ∧
      cur.cells.val.length + pathSegments ((inputKeys parts).drop k.val) ≤
        h.cells.val.length + pathSegments (inputKeys parts) ∧
      (∃ keys, ResolvedPaths (inputParents prefixes) ((inputKeys parts).take k.val) keys ∧
        PathIds cur (slots.val.take k.val) keys) ∧
      ∃ events, InputTrail host m live cell word state prior h s events cur ∧
        live s events ∧ Passed m events)
  · rintro ⟨cur,slots,s,k⟩ ⟨le,length,valid,ext,cost,⟨ks,paths,table⟩,events,trail,here,pass⟩
    simp only at le length valid ext cost paths table trail here ⊢
    unfold request.try_paths_loop.body
    by_cases done : k ≥ parts.len
    · simp only [done,ite_true,spec_ok]
      have endAt : k.val = parts.val.length := by simp at done; omega
      rw [List.take_of_length_le (by simp [inputKeys,endAt])] at paths
      rw [List.take_of_length_le (by omega)] at table
      exact ⟨valid,ext,by omega,⟨ks,paths,table⟩,_,trail,here,pass⟩
    have lt : k.val < parts.val.length := by simpa using done
    have part : (inputKeys parts)[k.val]? = some (parts.val[k.val].val.map inputSegment) := by
      simp [inputKeys,List.getElem?_eq_getElem lt]
    have read : Slice.index_usize parts k = ok parts.val[k.val] :=
      slice_index_ok (List.getElem?_eq_getElem lt)
    obtain ⟨parent,call,post⟩ := spec_imp_exists (parent_at (prefixes := prefixes)
      valid.root (by omega) table)
    simp only [done,ite_false,call,bind_ok]
    cases parent with
    | none =>
      simp only [spec_ok]
      exact ⟨Or.inr ⟨good,ks,_,paths,part,Or.inl post⟩,_,trail,here,pass⟩
    | some id =>
      obtain ⟨key,address,rep⟩ := post
      let row := alloc.vec.Vec.deref parts.val[k.val]
      obtain ⟨b,verify,named⟩ := spec_imp_exists (check_suffix row)
      unfold row at verify
      simp only [read,bind_ok,verify]
      cases b with
      | false =>
        simp only [Bool.false_eq_true,ite_false,spec_ok]
        have bad : ¬Key.Named (parts.val[k.val].val.map inputSegment) := by
          simpa [row] using named
        exact ⟨Or.inr ⟨good,ks,_,paths,part,Or.inr bad⟩,_,trail,here,pass⟩
      | true =>
        obtain ⟨⟨result,out,next⟩,add,wrote⟩ := spec_imp_exists
          (store_suffix (parts := row) access valid here pass trail rep (named.mp rfl))
        have stepCost := pathSegments_step lt
        unfold row at add
        simp only [ite_true,add,bind_ok]
        cases result with
        | Err reason =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          simp only [row,deref_val] at wrote
          exact CellStop.earlier (count := cur.cells.val.length + parts.val[k.val].val.length)
            (count' := h.cells.val.length + pathSegments (inputKeys parts))
            wrote (List.prefix_refl _) (by omega)
        | Ok path =>
          simp only [row,deref_val] at wrote
          obtain ⟨outValid,grows,added,atPath,stored⟩ := wrote
          simp only [core.result.Result.Insts.CoreOpsTry.branch]
          step with Slice.update_spec slots k path (by simp; omega) as ⟨updated,set⟩
          step as ⟨j,succ⟩
          refine ⟨by omega,by simp [set,length],outValid,heapExtends_trans ext grows,
            by rw [succ]; omega,?_,stored,by omega⟩
          rw [succ,List.take_add_one,part,set,Slice.set_val_eq,
            Lemma.Machine.take_set_succ _ _ _ (by omega)]
          refine ⟨ks ++ [key ++ parts.val[k.val].val.map inputSegment],.next paths ?_ ?_,?_⟩
          · rwa [List.length_take,Nat.min_eq_left (by simp [inputKeys]; omega)]
          · simpa [row] using named.mp rfl
          · exact List.rel_append (List.Forall₂.imp (fun _ _ x => pathRep_mono grows x) table)
              (.cons atPath .nil)
  · simp only
    exact ⟨Nat.zero_le _,count,data,heapExtends_refl _,by simp,
      ⟨[],by simp; exact .nil,by simp [PathIds]⟩,_,.startAt,alive,paid⟩

end Lemma.Ir.Execution
