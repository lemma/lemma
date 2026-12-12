module
public import Proofs.Machine.BytesGlobalWalk

/-! Insert-only storage of the two wanted passes and of each copy.
Use the actual table returned by the generated loop, including duplicates. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Room
open Lemma.Link.HeapSpec
open Lemma.Link.QueryWorld Lemma.eval.query.world Lemma.eval.query.table Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

theorem copyIndex {src dst : Globals} (copy : src.copy = ok dst) :
    ∃ t, KeyTable.new = ok t ∧ Inserts t dst.places.index := by
  unfold Globals.copy at copy
  obtain ⟨is,items,copy⟩ := (bind_eq_ok ..).mp copy
  obtain ⟨edges,-,copy⟩ := (bind_eq_ok ..).mp copy
  cases Result.ok_injective copy
  exact copyBuilt items

theorem ownGrowth {W : eval.query.world.World} {out mid : Globals} {own flags}
    (call : W.global_reads_of_loop0 out own (alloc.vec.Vec.new Bool) 0#usize =
      ok (wdone W mid flags)) : Inserts out.places.index mid.places.index := by
  unfold eval.query.world.World.global_reads_of_loop0 at call
  refine QueryCanon.loop_ok_inv (fun z => Inserts out.places.index z.1.places.index)
    (fun z => Inserts out.places.index z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.places.index)
    ?_ .refl call
  rintro ⟨cur,a,i⟩ prev r eq
  simp only [eval.query.world.World.global_reads_of_loop0.body] at eq
  split at eq
  · obtain ⟨is,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨b,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨wanted,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨⟨added,next⟩,ins,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
    cases Result.ok_injective eq
    exact prev.trans (join ins)
  · cases Result.ok_injective eq
    exact prev

theorem stepsGrowth {mid last : Globals} {steps wanted}
    (call : eval.query.world.World.global_reads_of_loop2 mid steps wanted 0#usize = ok last) :
    Inserts mid.places.index last.places.index := by
  unfold eval.query.world.World.global_reads_of_loop2 at call
  refine QueryCanon.loop_ok_inv (fun z => Inserts mid.places.index z.1.places.index)
    (fun z => Inserts mid.places.index z.places.index) ?_ .refl call
  rintro ⟨cur,i⟩ prev r eq
  simp only [eval.query.world.World.global_reads_of_loop2.body] at eq
  split at eq
  · obtain ⟨⟨k,id,is⟩,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨b,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨next,part,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
    cases Result.ok_injective eq
    split at part
    · obtain ⟨⟨added,more⟩,ins,part⟩ := (bind_eq_ok ..).mp part
      cases Result.ok_injective part
      exact prev.trans (join ins)
    · cases Result.ok_injective part
      exact prev
  · cases Result.ok_injective eq
    exact prev

structure OutputSpace (g : Globals) : Prop where
  ids : SetSpace g.places
  index : g.places.index.entries.val.length ≤ graphLimit
  edges : GraphRoom g.edges.val.length bClassEdge

theorem outputSpace {g h ids es} (rep : GlobalsRep h g ids es)
    (size : ids.length ≤ 2^56) (len : es.length ≤ 2^56) : OutputSpace g := by
  exact ⟨setSpace rep.1 size, (QueryTable.idSetRep_entries rep.1).trans (size.trans (by decide)),
    graphRoomOf (rep.2.length_eq.le.trans (len.trans (by decide))) (by decide)⟩

def CopySpace (src dst : Globals) : Prop :=
  OutputSpace src ∧ OutputSpace dst ∧ ∃ t, KeyTable.new = ok t ∧ IndexHistory t dst.places.index

theorem copySpace {src dst h} (word : Usize.max = 2 ^ 64 - 1) (copy : GlobalCopy h src dst)
    (size : src.places.items.val.length ≤ 2^56 ∨ dst.places.items.val.length ≤ 2^56)
    (len : src.edges.val.length ≤ 2^56 ∨ dst.edges.val.length ≤ 2^56) : CopySpace src dst := by
  obtain ⟨call,ids,es,left,right⟩ := copy
  have n : ids.length ≤ 2^56 := by
    rcases size with a | b
    · rwa [← left.1.1,List.length_map]
    · rwa [← right.1.1,List.length_map]
  rw [left.2.length_eq,right.2.length_eq,or_self] at len
  have dest := outputSpace right n len
  obtain ⟨first,new,path⟩ := copyIndex call
  exact ⟨outputSpace left n len,dest,first,new,indexHistory word new path dest.index⟩

def WantSpace (first : KeyTable) (W : eval.query.world.World) (gw : GlobalWalk) (out g : Globals) : Prop :=
  ∃ mid flags wanted, W.global_reads_of_loop0 out gw.own (alloc.vec.Vec.new Bool) 0#usize =
      ok (wdone W mid flags) ∧
    eval.query.world.World.global_reads_of_loop1 gw.steps flags true = ok wanted ∧
    eval.query.world.World.global_reads_of_loop2 mid gw.steps wanted 0#usize = ok g ∧
    GraphRoom flags.val.length 1 ∧ GraphRoom wanted.val.length 1 ∧
    SetSpace mid.places ∧ GraphRoom mid.edges.val.length bClassEdge ∧
    IndexHistory first mid.places.index ∧ IndexHistory first g.places.index ∧ OutputSpace g

theorem wantSpace {first W gw out g np} (word : Usize.max = 2 ^ 64 - 1) (new : KeyTable.new = ok first)
    (size : np ≤ 2^55) (tour : TourSpace first gw out) (run : WantRun np W gw out g)
    (last : OutputSpace g) : WantSpace first W gw out g := by
  obtain ⟨mid,flags,wanted,ps,a,b,c,fe,we,me,-,read,cap⟩ := run
  have start := ownGrowth a
  rw [tour.places] at start
  have endPath := stepsGrowth c
  have flag : GraphRoom flags.val.length 1 := by
    rw [fe]
    exact graphRoom (VecFits.mono tour.own.1 le_rfl (by decide)) (by decide)
  exact ⟨mid,flags,wanted,a,b,c,flag,we.symm ▸ flag,readsSpace (cap.trans size) read,
    me.symm ▸ tour.edges,indexHistory word new start (endPath.length.trans last.index),
    indexHistory word new (start.trans endPath) last.index,last⟩

end Lemma.Machine.GlobalBytes
