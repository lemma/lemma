module
public import Proofs.Machine.BytesSearchState

/-! Storage across one translated visit. The two tables begin separately and
grow only through their own insertions. A replaced rep has its own creator. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

def FromNew (t : KeyTable) : Prop := ∃ first, KeyTable.new = ok first ∧ Inserts first t

theorem FromNew.more {t u} (a : FromNew t) (b : Inserts t u) : FromNew u := by
  obtain ⟨first,new,path⟩ := a
  exact ⟨first,new,path.trans b⟩

def SeenStorage (v : ReadVec) (t : KeyTable) : Prop :=
  GraphRoom v.val.length placeBytes ∧ ∃ first, KeyTable.new = ok first ∧ IndexHistory first t

theorem seenStorage (word : Usize.max = 2^64-1) {v t} (room : SeenRoom v t) (path : FromNew t) :
    SeenStorage v t := by
  obtain ⟨first,new,ins⟩ := path
  exact ⟨graphRoom room.1 (by decide),first,new,indexOfRoom word new ins room.2⟩

def MadeGathered (g : Gathered) := RepSets Built g.rep ∧ FromNew g.seen

theorem madeNew {g} (call : Gathered.new = ok g) : MadeGathered g := by
  unfold Gathered.new eval.query.table.Rep.empty at call
  obtain ⟨r,empty,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨t,new,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  obtain ⟨parts,init,empty⟩ := (bind_eq_ok ..).mp empty
  cases Result.ok_injective empty
  exact ⟨Creator.emptyParts _ init,t,new,.refl⟩

/-- Both branches include the index operation. Only the successful insertion
moves the vector's end. -/
theorem readGrowth {g : Gathered} {p u} (call : g.read p = ok u) :
    u.rep = g.rep ∧ Inserts g.seen u.seen ∧ g.reads.val <+: u.reads.val ∧
    u.reads.val.length ≤ g.reads.val.length + 1 ∧
    u.seen.entries.val.length ≤ g.seen.entries.val.length + 1 := by
  unfold Gathered.read at call
  obtain ⟨⟨b,t⟩,ins,call⟩ := (bind_eq_ok ..).mp call
  cases b with
  | true =>
    obtain ⟨v,push,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨rfl,.step .refl ins,⟨[p],(Replay.vec_push_ok_val push).symm⟩,
      by simp [Replay.vec_push_ok_val push],(insertLength ins).2⟩
  | false =>
    cases Result.ok_injective call
    exact ⟨rfl,.step .refl ins,List.prefix_refl _,Nat.le_succ _,(insertLength ins).2⟩

def ReadGrowth (g u : Gathered) : Prop :=
  u.rep = g.rep ∧ Inserts g.seen u.seen ∧ g.reads.val <+: u.reads.val

theorem addGrowth {g : Gathered} {rs i u} (call : g.add_loop rs i = ok u) : ReadGrowth g u := by
  unfold Gathered.add_loop at call
  apply QueryCanon.loop_ok_inv (fun z => ReadGrowth g z.1) (ReadGrowth g) ?_
    (show ReadGrowth g g from ⟨rfl,.refl,List.prefix_refl _⟩) call
  rintro ⟨x,j⟩ ⟨eq,path,pre⟩ r body
  change Gathered.add_loop.body rs x j = ok r at body
  dsimp only [Gathered.add_loop.body] at body
  split at body
  · obtain ⟨p,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨y,read,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨k,-,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    obtain ⟨same,ins,next,-⟩ := readGrowth read
    exact ⟨same.trans eq,path.trans ins,pre.trans next⟩
  · cases Result.ok_injective body
    exact ⟨eq,path,pre⟩

theorem madeAdd {g : Gathered} {h rs o u} (prior : MadeGathered g)
    (call : g.add h rs o = ok u) : MadeGathered u := by
  unfold Gathered.add at call
  obtain ⟨r,add,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨x,loopCall,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  obtain ⟨same,path,-⟩ := addGrowth loopCall
  change RepSets Built x.rep ∧ FromNew x.seen
  rw [same]
  exact ⟨Creator.addRep _ add,prior.2.more path⟩

/-- The copy into the pool is the complete witness vector. Recover the
length from the returned loop, then apply the existing contents theorem. -/
theorem poolCopy {c : Choices} {m q ws next memo}
    (call : c.open m q ws = ok (next,memo)) : next.pool.val = c.pool.val ++ ws.val := by
  unfold Choices.open at call
  obtain ⟨v,loopCall,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨a,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨b,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨e,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨t,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨o,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨m',-,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  have bound : c.pool.val.length + ws.val.length ≤ v.val.length := by
    unfold Choices.open_loop at loopCall
    refine QueryCanon.loop_ok_inv
      (fun z : alloc.vec.Vec eval.outcome.Outcome × Usize =>
        c.pool.val.length + z.2.val ≤ z.1.val.length)
      (fun u => c.pool.val.length + ws.val.length ≤ u.val.length) ?_ (by simp) loopCall
    rintro ⟨u,i⟩ len r body
    change Choices.open_loop.body ws u i = ok r at body
    dsimp only [Choices.open_loop.body] at body
    split at body
    · rename_i lt
      obtain ⟨o,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨y,push,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      obtain ⟨j',eq,val⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      cases Result.ok_injective (inc.symm.trans eq)
      change c.pool.val.length + j.val ≤ y.val.length
      simp only [Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
      dsimp only at len
      scalar_tac
    · cases Result.ok_injective body
      change c.pool.val.length + ws.val.length ≤ u.val.length
      dsimp only at len
      scalar_tac
  obtain ⟨u,eq,val⟩ := spec_imp_exists (open_loop_spec c.pool ws (bound.trans v.property))
  cases Result.ok_injective (loopCall.symm.trans eq)
  exact val

end Lemma.Machine.GlobalBytes
