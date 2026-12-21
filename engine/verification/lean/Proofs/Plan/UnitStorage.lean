module
public import Proofs.Plan.UnitCapacity
public import Proofs.Plan.SearchStorage
public import Specification.Ir.UnitIndexStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec TableSpec eval.context

noncomputable def unitStorage (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (word entry : Usize) (buffers : SearchBuffers) : List Event :=
  unitIndexEvents (rp.definitions.val.map fun d => d.tables.val.length).sum
    (rp.definitions.val.map rowsOf).sum ra.unit_ranks.val.length
    (rp.exprs.nodes.val.map sizeWeight).sum word.val entry.val ++ searchStorage rp word entry buffers

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event} {word entry : Usize}

def UnitReady (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (word entry : Usize) (buffers : SearchBuffers)
    (rp : ir.program.Program) (ra : ir.annotations.Annotations) (prior : List Event) : Prop :=
  SearchReady host m live word entry buffers rp
    (prior ++ unitIndexEvents (rp.definitions.val.map fun d => d.tables.val.length).sum
      (rp.definitions.val.map rowsOf).sum ra.unit_ranks.val.length
      (rp.exprs.nodes.val.map sizeWeight).sum word.val entry.val)

/-- All four reservations are made in order. Even when a later one is
denied, the prefix includes every earlier grant and its two buffers. -/
theorem checked_units {buffers : SearchBuffers} {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {members roots : eval.table.KeyTable} {out : Tables}
    (physical : CountingHost host m live word entry)
    (search : UnitReady host m live word entry buffers rp ra prior)
    (okSearch : DiscoveryReady rp) (fits : SearchFits rp)
    (here : live state prior) (passed : Passed m prior)
    (room : UnitRoom rp ra) (ordinary : indexed_tables rp ra members roots = ok out) :
    UnitBacked rp ra out ∧ Supplied m live (prior ++ unitStorage rp ra word entry buffers)
      (try_indexed_tables host rp ra members roots state) out := by
  refine ⟨indexed_capacity room ordinary,?_⟩
  obtain ⟨tab,row,rank,node⟩ := room
  have large := Lemma.Ir.nodeLimit_large
  have limit := Lemma.Ir.nodeLimit_room.1
  obtain ⟨⟨nt,nr,ns⟩,count,ht,hr,hs⟩ := spec_imp_exists (unit_counts_spec rp (by omega) (by omega))
  dsimp only at ht hr hs
  have small := sizeWeight_sum rp.exprs.nodes.val
  unfold UnitReady unitIndexEvents at search
  rw [← ht,← hr,← hs] at search
  simp only [← List.append_assoc] at search
  unfold unitStorage unitIndexEvents
  rw [← ht,← hr,← hs]
  unfold indexed_tables at ordinary
  unfold try_indexed_tables
  simp only [count,bind_ok,uncurry] at ordinary ⊢
  obtain ⟨a,ma,_,_,one⟩ := counted_index physical here passed nt (by omega)
  simp only [List.append_assoc] at ⊢
  rw [← List.append_assoc prior]
  refine one.continueWith ?_ ?_
  case refine_2 =>
    intro s denied
    simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  intro s oneOk alive pass
  simp only [oneOk,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨b,mb,_,_,two⟩ := counted_index physical alive pass nr (by omega)
  rw [← List.append_assoc]
  refine two.continueWith ?_ ?_
  case refine_2 =>
    intro t denied
    simp [denied,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  intro t twoOk liveT passT
  simp only [twoOk,bind_ok,uncurry]
  obtain ⟨c,mc,_,_,three⟩ := counted_index physical liveT passT ra.unit_ranks.len rank
  rw [← List.append_assoc]
  refine three.continueWith ?_ ?_
  case refine_2 =>
    intro u denied
    simp [denied,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  intro u threeOk liveU passU
  simp only [threeOk,bind_ok,uncurry]
  obtain ⟨d,md,_,_,four⟩ := counted_index physical liveU passU ns (by omega)
  rw [← List.append_assoc]
  refine four.continueWith ?_ ?_
  case refine_2 =>
    intro v denied
    simp [denied,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  intro v granted liveV passV
  simp only [ma,mb,mc,md,bind_ok] at ordinary
  obtain ⟨names,discover,finish⟩ := (bind_eq_ok ..).mp ordinary
  obtain ⟨last,status⟩ := checked_applications physical search liveV passV okSearch fits node discover
  refine ⟨last,?_⟩
  rcases status with ⟨built,alive,pass⟩ | ⟨denied,failure⟩
  · exact .inl ⟨by simp only [granted,bind_ok,uncurry,built,finish],alive,pass⟩
  · refine .inr ⟨?_,failure⟩
    simp [granted,denied,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end Lemma.Link.PlanRoom
