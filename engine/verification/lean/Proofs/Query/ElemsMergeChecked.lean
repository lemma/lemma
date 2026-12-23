module
public import Proofs.Query.GivenRowsChecked
public import Proofs.Query.RecordSpace
public import Proofs.Query.WayPlaceWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lists QueryTable eval.query.table Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {bound n : Nat} {nodes : List ir.program.Node} {word entry cell item header size : Usize}

theorem MergeHost.elems_add (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior)
    {h : heap.Heap} {ps : List Place} {ws : query.ways.Ways}
    {el : query.world.Elems} {E : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes h ps el E F) {r : Record} {a : ARec}
    (hr : RecordRep nodes h ps ws r a)
    (thunks : 2 * h.cells.val.length ≤ bound) (places : 2 * ps.length ≤ bound) :
    el.try_add (table.IndexBuffer.Blanket host) r state ⦃ t =>
      WorldEnded m live prior id
        (do let (out,d,_) ← el.try_add directIds r (); ok (out,d)) t ⦄ := by
  have tlen := hel.1.length
  have flen := hel.2.length
  obtain ⟨⟨ts,te,-⟩,⟨fs,fe,-⟩⟩ := hel
  obtain ⟨-,⟨us,ue,ur⟩,⟨ys,ye,yr⟩,-⟩ := hr
  obtain ⟨ulen,ylen⟩ := record_set_bounds ue ur ye yr
  rw [idSetRep_length te] at tlen
  rw [idSetRep_length fe] at flen
  unfold query.world.Elems.try_add
  obtain ⟨xs,charge,next,result⟩ := b.way_set width here paid te ue (by omega) room
  have ax := charge.layout cells start
  rcases result with ⟨c,d,get,alive,pass,same,-⟩ | ⟨reason,d,get,stop⟩
  case inr =>
    simp [get,uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact .stopped paid ax stop rfl
  simp only [get,same,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes ax paid ?_
  obtain ⟨ys,bill,last,result⟩ := b.way_set width alive pass fe ye (by omega) room
  have ay := bill.layout cells start
  rcases result with ⟨c',d',get',ready,through,same',-⟩ | ⟨reason,d',get',stop⟩
  · simp only [get',same',uncurry,bind_ok,spec_ok]
    exact .granted ay ready through rfl
  · simp [get',uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact .stopped pass ay stop rfl

end Lemma.Ir.Execution
