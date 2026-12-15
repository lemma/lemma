module
public import Proofs.Machine.BytesChildBatches

/-! A key walk merges into a growing vector and a parallel instance index.
Hits extend an existing read set. Misses allocate an independent copy. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Link Lemma.Ir.Room
open Lemma.Link.QueryWorld Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Link.TableSpec
open Lemma.eval.query.world Lemma.eval.query.table Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

def Bank (v : Children) (idx : KeyTable) : Prop :=
  Owned v ∧ ∃ first, KeyTable.new = ok first ∧ IndexHistory first idx

theorem bankNew {idx} (word : Usize.max = 2^64-1) (fresh : KeyTable.new = ok idx) :
    Bank (alloc.vec.Vec.new _) idx := by
  obtain ⟨t,kt,empty,-⟩ := keyTable_new_ok
  cases Result.ok_injective (kt.symm.trans fresh)
  exact ⟨⟨wideRoomOf (by simp) (by decide),by simp⟩,idx,kt,indexHistory word kt .refl (by simp [empty])⟩

abbrev MergeState := Children × KeyTable × Usize

def mergeBody (add : Children) (z : MergeState) :=
  eval.query.world.World.merge_loop.body add z.1 z.2.1 z.2.2

def MergeAction (add : Children) (z : MergeState) (r : ControlFlow MergeState (Children × KeyTable)) : Prop :=
  let (v,t,i) := z
  (¬ i < add.len) ∨ ∃ x, add.val[i.val]? = some x ∧
    ((∃ b idx s out j, t.get (x.«instance»,0#usize,0#usize) = ok none ∧
        t.insert (x.«instance»,0#usize,0#usize) v.len = ok (b,idx) ∧
        x.reads.copy = ok s ∧ v.push {x with reads := s} = ok out ∧ r = .cont (out,idx,j)) ∨
     (∃ k y b s j, t.get (x.«instance»,0#usize,0#usize) = ok (some k) ∧
        v.val[k.val]? = some y ∧ y.reads.insert_all x.reads = ok (b,s) ∧
        Inserts y.reads.index s.index ∧ r = .cont (v.set k {y with reads := s},t,j)))

def MergeBuilt (first : KeyTable) (z : MergeState) : Prop :=
  Inserts first z.2.1 ∧ ∀ x ∈ z.1.val, Built x.reads

theorem mergeAction {add : Children} {first} {z : MergeState} {r} (h : IndexOk z.1.val z.2.1)
    (start : MergeBuilt first z) (eq : mergeBody add z = ok r) :
    MergeAction add z r ∧ ∀ u, r = .cont u → MergeBuilt first u := by
  obtain ⟨v,t,i⟩ := z
  change IndexOk v.val t at h
  simp only [mergeBody,eval.query.world.World.merge_loop.body] at eq
  split at eq
  · rename_i lt
    have le : i.val < add.val.length := by simpa using lt
    obtain ⟨x,slot⟩ : ∃ x, add.val[i.val]? = some x := ⟨_,List.getElem?_eq_getElem le⟩
    rw [vec_index_ok slot,bind_ok] at eq
    obtain ⟨o,get,eq⟩ := (bind_eq_ok ..).mp eq
    cases o with
    | none =>
      obtain ⟨⟨out,idx⟩,miss,eq⟩ := (bind_eq_ok ..).mp eq
      obtain ⟨⟨b,t'⟩,ins,miss⟩ := (bind_eq_ok ..).mp miss
      obtain ⟨s,copy,miss⟩ := (bind_eq_ok ..).mp miss
      obtain ⟨u,push,miss⟩ := (bind_eq_ok ..).mp miss
      cases Result.ok_injective miss
      obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
      cases Result.ok_injective eq
      refine ⟨.inr ⟨x,slot,.inl ⟨_,_,_,_,j,get,ins,copy,push,rfl⟩⟩,?_⟩
      intro u equality
      cases equality
      refine ⟨.step start.1 ins,?_⟩
      intro y mem
      dsimp only at mem
      rw [Replay.vec_push_ok_val push] at mem
      rcases List.mem_append.mp mem with old | new
      · exact start.2 y old
      cases List.mem_singleton.mp new
      exact copyBuilt copy
    | some k =>
      obtain ⟨o,call,info⟩ := spec_imp_exists (get_spec t (x.«instance»,0#usize,0#usize) h.1)
      cases Result.ok_injective (call.symm.trans get)
      have found : keyGet t x.«instance».val 0 0 = some k.val := by simpa using info.symm
      obtain ⟨-,-,y,atK,-⟩ := h.2.2.2 _ _ _ _ found
      obtain ⟨⟨out,idx⟩,hit,eq⟩ := (bind_eq_ok ..).mp eq
      simp only [vec_index_mut_ok atK,bind_ok] at hit
      obtain ⟨⟨b,s⟩,union,hit⟩ := (bind_eq_ok ..).mp hit
      cases Result.ok_injective hit
      obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
      cases Result.ok_injective eq
      refine ⟨.inr ⟨x,slot,.inr ⟨k,y,b,s,j,get,atK,union,join union,rfl⟩⟩,?_⟩
      intro u equality
      cases equality
      refine ⟨start.1,?_⟩
      intro a mem
      dsimp only at mem
      rw [alloc.vec.Vec.set_val_eq] at mem
      rcases List.mem_or_eq_of_mem_set mem with old | rfl
      · exact start.2 a old
      exact (start.2 y (List.mem_of_getElem? atK)).more (join union)
  · rename_i endStep
    cases Result.ok_injective eq
    exact ⟨.inl endStep,fun _ e => by cases e⟩

def MergeStorage : MergeCheck := fun v idx add out last =>
  eval.query.world.World.merge v idx add = ok (out,last) ∧ Owned add ∧ Bank out last ∧
    History (mergeBody add) (fun z r => Bank z.1 z.2.1 ∧ MergeAction add z r)
      (v,idx,0#usize) (out,last)

theorem mergeStorage {v idx add out last} (word : Usize.max = 2^64-1)
    (prev : Bank v idx) (operand : Owned add) (run : MergeRun v idx add out last) :
    MergeStorage v idx add out last := by
  obtain ⟨call,len,ps,cap,ix,reads,other⟩ := run
  have room : v.val.length + add.val.length + 2 * ps.length + 2 ≤ Usize.max := by
    have a := prev.1.1.1
    have b := operand.1.1
    unfold VecFits bReached isizeMax at a b
    omega
  obtain ⟨q,eq,path,-,-,final,-⟩ := spec_imp_exists (merge_trace v idx add ix reads other room)
  cases Result.ok_injective (eq.symm.trans call)
  obtain ⟨owned,first,new,prior⟩ := prev
  have init : MergeBuilt first (v,idx,0#usize) :=
    ⟨prior.1,fun x mem => by
      obtain ⟨t,fresh,h⟩ := (owned.2 x mem).2.2
      exact ⟨t,fresh,h.1⟩⟩
  have pay {z : MergeState} (inv : MergeInv ps v.val add.val z) (built : MergeBuilt first z) :
      Bank z.1 z.2.1 := by
    obtain ⟨-,okIndex,all,keys,-⟩ := inv
    have subset : insts z.1.val ⊆ insts out.val := by
      intro x hx
      apply (final x).mpr
      refine ((keys x).mp hx).imp_right ?_
      intro h
      obtain ⟨y,mem,eq⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨y,List.mem_of_mem_take mem,eq⟩
    have n := (indexOk_nodup okIndex).length_le_of_subset subset
    simp only [insts,List.length_map] at n
    exact ⟨⟨wideRoomOf (n.trans len) (by decide),fun x mem =>
      ⟨⟨ps,cap,all x mem⟩,retained word cap (all x mem) (built.2 x mem)⟩⟩,
      first,new,indexHistory word new built.1 (okIndex.2.1.le.trans (n.trans (len.trans (by decide))))⟩
  refine ⟨call,operand,?_⟩
  suffices ∀ z, MergeBuilt first z →
      History (mergeBody add) (fun s _ => MergeInv ps v.val add.val s) z (out,last) →
      Bank out last ∧ History (mergeBody add) (fun s r => Bank s.1 s.2.1 ∧ MergeAction add s r)
        z (out,last) from this _ init path
  intro z built history
  generalize result : (out,last) = q at history
  induction history with
  | @stop z t eq inv =>
    subst t
    have bank := pay inv built
    have action := (mergeAction inv.2.1 built eq).1
    refine ⟨?_,.stop eq ⟨bank,action⟩⟩
    obtain ⟨cur,t,i⟩ := z
    simp only [mergeBody,eval.query.world.World.merge_loop.body] at eq
    split at eq
    · obtain ⟨x,-,eq⟩ := (bind_eq_ok ..).mp eq
      obtain ⟨o,-,eq⟩ := (bind_eq_ok ..).mp eq
      obtain ⟨⟨v',t'⟩,-,eq⟩ := (bind_eq_ok ..).mp eq
      obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
      cases Result.ok_injective eq
    cases Result.ok_injective eq
    exact bank
  | more eq inv _ ih =>
    obtain ⟨action,growth⟩ := mergeAction inv.2.1 built eq
    obtain ⟨lastBank,rest⟩ := ih (growth _ rfl) result
    exact ⟨lastBank,.more eq ⟨pay inv built,action⟩ rest⟩

end Lemma.Machine.GlobalBytes
