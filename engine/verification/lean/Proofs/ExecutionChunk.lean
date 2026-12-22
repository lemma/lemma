module
public import Proofs.ExecutionInputStart
public import Proofs.Heap.ChunksPut

/-! A payload reservation covers one complete range. A failed growth
never changes the list of chunks or their contents. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {T M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {header stride count : Usize}
    {chunks : alloc.vec.Vec (alloc.vec.Vec T)} {a b : Nat}

def UsesTail (chunks : alloc.vec.Vec (alloc.vec.Vec T)) (count : Usize)
    (last : alloc.vec.Vec T) : Prop :=
  chunks.val[chunks.val.length-1]? = some last ∧ fitsTail last.val.length count.val

/-- Only one branch observes the outer vector. The other observes the actual
capacity of the last chunk, including any spare room left by earlier writes. -/
structure ChunkHost (a b : Nat) (header stride : Usize) (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (s : M) (events : List Event)
    (chunks : alloc.vec.Vec (alloc.vec.Vec T)) (count : Usize) : Prop where
  reuse : ∀ last, UsesTail chunks count last →
    AtCapacity b host m live stride s events last (last.val.length + count.val - 1)
  outer : (¬ ∃ last, UsesTail chunks count last) →
    AtCapacity a host m live header s events chunks
  fresh : FreshHost T host m live stride

/-- A success either backs exactly the extension in the current last
chunk or delivers a fresh buffer for the new range and its header. -/
inductive ChunkReady (host : storage.Storage M) (initial : M)
    (chunks : alloc.vec.Vec (alloc.vec.Vec T)) (count : Usize) (a b : Nat) :
    M → Option (alloc.vec.Vec T) → Prop where
  | keep {last next} {cap : Usize} : UsesTail chunks count last → cap.val = b →
      Backed host initial next last (last.val.length + count.val) cap →
      ChunkReady host initial chunks count a b next none
  | add {middle next} {cap : Usize} : (¬ ∃ last, UsesTail chunks count last) → cap.val = a →
      Backed host initial middle chunks (chunks.val.length + 1) cap →
      Backed host middle next (alloc.vec.Vec.new T) count.val 0#usize →
      ChunkReady host initial chunks count a b next (some (alloc.vec.Vec.new T))

open Classical in
noncomputable def tailUsed (chunks : alloc.vec.Vec (alloc.vec.Vec T)) (count : Usize) : Option Nat :=
  if h : ∃ last, UsesTail chunks count last then some h.choose.val.length else none

theorem tail_used {last : alloc.vec.Vec T} (fits : UsesTail chunks count last) :
    tailUsed chunks count = some last.val.length := by
  have yes : ∃ v, UsesTail chunks count v := ⟨last,fits⟩
  have same := Option.some.inj (yes.choose_spec.1.symm.trans fits.1)
  rw [tailUsed,dite_eq_left yes,same]

noncomputable def rangeWrites (a b : Nat) (header stride : Usize)
    (chunks : alloc.vec.Vec (alloc.vec.Vec T)) (count : Usize) : List Event :=
  chunkEvents a b header.val stride.val chunks.val.length count.val (tailUsed chunks count)

theorem range_layout {bits : Nat} (head : (chunks.val.length + 1) * header.val < 2 ^ (bits - 1))
    (payload : max 65536 count.val * stride.val < 2 ^ (bits - 1)) :
    Addressable bits (rangeWrites a b header stride chunks count) := by
  unfold rangeWrites
  by_cases use : ∃ last, UsesTail chunks count last
  · obtain ⟨last,fits⟩ := use
    rw [tail_used fits,chunkEvents]
    have room := fits.2
    unfold fitsTail at room
    have le : last.val.length + count.val ≤ max 65536 count.val := by omega
    have valid := lt_of_le_of_lt (Nat.mul_le_mul_right stride.val le) payload
    unfold bufferEvents
    split <;> simp [Addressable,valid]
  · rw [tailUsed,dite_eq_right use,chunkEvents]
    apply Addressable.append
    · unfold appendEvents
      split <;> simp [Addressable,head]
    · have valid := lt_of_le_of_lt (Nat.mul_le_mul_right stride.val
        (le_max_right 65536 count.val)) payload
      simp [freshEvents,Addressable,valid]

theorem fresh_same {advanced : alloc.vec.Vec (alloc.vec.Vec T)}
    (inst : core.marker.Copy T) {left right : Slice T}
    (size : count.val = left.val.length + right.val.length)
    (fresh : ¬ ∃ last, UsesTail chunks count last)
    (room : chunks.val.length < Usize.max)
    (added : chunks.push (alloc.vec.Vec.new T) = ok advanced) :
    heap.put inst advanced left right = heap.put inst chunks left right := by
  obtain ⟨mid,call,eq⟩ := spec_imp_exists (alloc.vec.Vec.push_spec chunks
    (alloc.vec.Vec.new T) room)
  rw [added,ok.injEq] at call
  subst mid
  obtain ⟨old,check,yes⟩ := spec_imp_exists
    (fits_tail_spec (alloc.vec.Vec.deref chunks) count)
  rw [deref_val] at yes
  have no : old = false := Bool.eq_false_iff.mpr (fun same => fresh (yes.mp same))
  obtain ⟨latest,checkNext,hit⟩ := spec_imp_exists
    (fits_tail_spec (alloc.vec.Vec.deref advanced) count)
  rw [deref_val,eq] at hit
  have good : latest = true := hit.mpr ⟨alloc.vec.Vec.new T,by simp,Or.inl rfl⟩
  have sum : left.len + right.len = ok count := by
    exact usize_add_eq_ok.mpr ⟨by scalar_tac,by simpa using size⟩
  unfold heap.put
  simp only [sum,bind_ok,check,checkNext,no,good,ite_true,Bool.false_eq_true,ite_false,added]

/-- Checking room observes the capacity of the destination before a write.
The logical contents and all earlier spans survive success and failure. -/
theorem try_chunk (physical : ChunkHost a b header stride host m live state prior chunks count)
    (here : live state prior) (paid : Passed m prior) (width : m.bits = Usize.numBits)
    (room : chunks.val.length < Usize.max) :
    let events := prior ++ rangeWrites a b header stride chunks count
    heap.try_chunk host chunks count state ⦃ r =>
      r.2.1 = chunks ∧ match r.1 with
      | .Err reason => GrowthStop m events reason
      | .Ok buffer => ChunkReady host state chunks count a b r.2.2 buffer ∧
          live r.2.2 events ∧ Passed m events ⦄ := by
  obtain ⟨hit,check,correct⟩ := spec_imp_exists (fits_tail_spec (alloc.vec.Vec.deref chunks) count)
  rw [deref_val] at correct
  unfold heap.try_chunk rangeWrites
  simp only [check,bind_ok]
  cases hit with
  | true =>
    obtain ⟨last,hv,hf⟩ := correct.mp rfl
    have fits : UsesTail chunks count last := ⟨hv,hf⟩
    have inside := (List.getElem?_eq_some_iff.mp hv).1
    obtain ⟨i,index,eq⟩ := usize_sub_ok (x := chunks.len) (y := 1#usize) (by scalar_tac)
    have il : i.val = chunks.val.length - 1 := by scalar_tac
    have atLast : chunks.val[i.val]? = some last := by rw [il]; exact hv
    have keep : alloc.vec.Vec.set chunks i last = chunks := by
      apply vec_eq_of_val
      rw [alloc.vec.Vec.set_val_eq,il]
      apply List.ext_getElem?
      intro j
      rw [getElem?_set_eq _ inside]
      split
      · next h => rw [← h,hv]
      · rfl
    have max := chunk_le_max
    unfold fitsTail at hf
    obtain ⟨size,add,total⟩ := usize_add_ok (x := last.len) (y := count) (by
      have le : count.val ≤ Usize.max := by scalar_tac
      rw [alloc.vec.Vec.len_val,alloc.vec.Vec.length]
      omega)
    rw [alloc.vec.Vec.len_val,alloc.vec.Vec.length] at total
    have observed : AtCapacity b host m live stride state prior last (size.val - 1) := by
      rw [total]
      exact physical.reuse last fits
    obtain ⟨⟨decision,next,v⟩,reserve,same,status⟩ := spec_imp_exists
      (observed.reserve_count (count := size) here paid width)
    change v = last at same
    subst v
    simp only [ite_true,index,bind_ok,vec_index_mut_ok atLast,uncurry,add,reserve,
      tail_used fits,chunkEvents,← total]
    cases decision with
    | Err reason =>
      have fail := status.2 []
      rw [List.append_nil] at fail
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,keep]
      simp
      exact growthStop_of status.1 fail
    | Ok =>
      obtain ⟨alive,passed,cap,eq,back⟩ := status
      rw [total] at back
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,keep,spec_ok]
      exact ⟨trivial,.keep fits eq back,alive,passed⟩
  | false =>
    have fresh : ¬ ∃ last, UsesTail chunks count last := fun would => Bool.false_ne_true (correct.mpr would)
    obtain ⟨⟨decision,middle,v⟩,reserve,same,status⟩ := spec_imp_exists
      ((physical.outer fresh).reserve_next here paid width room)
    change v = chunks at same
    subst v
    simp only [Bool.false_eq_true,ite_false,reserve,bind_ok,uncurry,
      tailUsed,dite_eq_right fresh,chunkEvents,← List.append_assoc]
    cases decision with
    | Err reason =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      simp [-List.append_assoc]
      exact growthStop_of status.1 (status.2 _)
    | Ok =>
      obtain ⟨alive,passed,cap,eq,back⟩ := status
      obtain ⟨⟨result,next,buffer⟩,allocate,empty,storage⟩ := spec_imp_exists
        (reserve_input physical.fresh alive passed width count)
      change buffer = alloc.vec.Vec.new T at empty
      subst buffer
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,allocate,uncurry]
      cases result with
      | Err reason =>
        simp only [bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        simp [-List.append_assoc]
        exact storage
      | Ok =>
        simp only [bind_ok,spec_ok]
        exact ⟨trivial,.add fresh eq back storage.2.2,storage.1,storage.2.1⟩

end Lemma.Ir.Execution
