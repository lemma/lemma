module
public import Proofs.Machine.BytesRawGather
public import Proofs.Bytes.HeapSlots

/-! A put may append to the current tail, including an inherited tail.
Only a miss of the chunk test pushes an empty vector. Both loops append
to the same allocation, so every prefix is bounded by the stored chunk. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs

namespace Lemma.Machine.GlobalBytes

abbrev Chunks (α : Type) := alloc.vec.Vec (alloc.vec.Vec α)

variable {α : Type}

abbrev chunkBody (xs : Slice α) (c : Usize) (z : Chunks α × Usize) :=
  eval.heap.put_loop0.body xs c z.1 z.2

def ChunkAt (xs : Slice α) (c : Usize) (base : alloc.vec.Vec α) (n : Nat)
    (z : Chunks α × Usize) :=
  z.2.val ≤ xs.val.length ∧ z.1.val.length = n ∧
  ∃ w, z.1.val[c.val]? = some w ∧ w.val = base.val ++ xs.val.take z.2.val

def ChunkWalk (xs : Slice α) (c : Usize) (before after : Chunks α)
    (base out : alloc.vec.Vec α) :=
  History (chunkBody xs c) (fun z _ => ChunkAt xs c base before.val.length z)
    (before,0#usize) after ∧ after.val.length = before.val.length ∧
  after.val[c.val]? = some out ∧ out.val = base.val ++ xs.val

theorem chunkWalk {xs : Slice α} {c : Usize} {before after : Chunks α} {base}
    (atC : before.val[c.val]? = some base)
    (run : loop (chunkBody xs c) (before,0#usize) = ok after) :
    ∃ out, ChunkWalk xs c before after base out := by
  obtain ⟨path,len,out,pos,eq⟩ := historyOfCall (ChunkAt xs c base before.val.length)
    (fun y => y.val.length = before.val.length ∧ ∃ w, y.val[c.val]? = some w ∧
      w.val = base.val ++ xs.val) (work := fun z _ => ChunkAt xs c base before.val.length z)
    run ⟨by simp,rfl,base,atC,by simp⟩ (by
      rintro ⟨v,i⟩ inv r body
      refine ⟨inv,?_⟩
      obtain ⟨le,len,w,get,eq⟩ := inv
      dsimp only at le len get eq
      dsimp only [chunkBody,eval.heap.put_loop0.body] at body
      split at body
      · have lt : i.val < xs.val.length := by scalar_tac
        simp only [vec_index_mut_ok get,bind_ok,slice_index_ok (List.getElem?_eq_getElem lt)] at body
        obtain ⟨u,push,body⟩ := (bind_eq_ok ..).mp body
        obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
        cases Result.ok_injective body
        have next : j.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
        refine ⟨show j.val ≤ _ by omega,by simp [alloc.vec.Vec.set_val_eq,len],u,?_,?_⟩
        · rw [alloc.vec.Vec.set_val_eq]
          exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp get).1
        · dsimp only
          rw [Replay.vec_push_ok_val push,eq,next,List.append_assoc,List.take_append_getElem lt]
      · cases Result.ok_injective body
        have last : i.val = xs.val.length := by scalar_tac
        exact ⟨len,w,get,by simpa [last] using eq⟩)
  exact ⟨out,path,len,pos,eq⟩

/-- Each prefix has room for both buffers on a reallocating push. -/
def PushRoom (n width : Nat) := ∀ k ≤ n, GraphRoom k width

theorem pushRoom {n width} (fit : VecFits n width) (size : width ≤ 248) : PushRoom n width :=
  fun _ le => graphRoomWide (VecFits.mono fit le le_rfl) size

def PutPath (old : Chunks α) (a b : Slice α) (out : Chunks α) (width : Nat) :=
  ∃ initial mid c first left both,
    (initial = old ∨ old.push (alloc.vec.Vec.new _) = ok initial) ∧
    c.val = initial.val.length - 1 ∧ initial.val[c.val]? = some first ∧
    ChunkWalk a c initial mid first left ∧ ChunkWalk b c mid out left both ∧
    PushRoom initial.val.length chunkBytes ∧ PushRoom both.val.length width

theorem putPath {old : Chunks α} {a b out width inst span}
    (size : width ≤ 40) (call : eval.heap.put inst old a b = ok (span,out))
    (outer : VecFits out.val.length chunkBytes) (inner : ChunksFit out.val width) :
    PutPath old a b out width := by
  unfold eval.heap.put at call
  obtain ⟨fits,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨initial,choose,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨c,sub,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨first,get,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨mid,one,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨last,two,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨n,-,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  have pos := QueryCanon.vec_index_eq_ok get
  obtain ⟨left,w1⟩ := chunkWalk (xs := a) pos one
  obtain ⟨both,w2⟩ := chunkWalk (xs := b) w1.2.2.1 two
  rw [w2.2.1,w1.2.1] at outer
  refine ⟨initial,mid,c,first,left,both,?_,by simpa using (usize_sub_eq_ok.mp sub).2,
    pos,w1,w2,pushRoom outer (by decide),
    pushRoom (inner _ (List.mem_of_getElem? w2.2.2.1)) (by omega)⟩
  split at choose
  · cases Result.ok_injective choose
    exact .inl rfl
  · exact .inr choose

end Lemma.Machine.GlobalBytes
