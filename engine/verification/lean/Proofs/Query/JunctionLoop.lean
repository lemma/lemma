module
public import Proofs.Query.JunctionFinish

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {place word entry : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {h : heap.Heap} {g : Gathered}
    {a : ARep} {rs : List Place} {any : Bool}

theorem StrictHost.junction_loop {state : M} {prior : List Event} {g : Gathered}
    (b : StrictHost host m live) (merge : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h)
    {ps : Slice outcome.Place} {paths : List Place}
    (positions : List.Forall₂ (PlaceRep nodes h) ps.val paths)
    {reps : Slice query.table.Rep} {sc : List Place} {R : Place → ARec}
    (hr : List.Forall₂ (RepRep nodes h) reps.val (sc.map fun ρ => (R ρ).rep))
    {w : Late.World} (he : ∀ ρ ∈ sc, Late.ARec.Rep w ρ (R ρ))
    {n k : Usize} (hk : k.val ≤ n.val) (hm : n.val ≤ sc.length) (hl : sc.length ≤ paths.length)
    (hg : GatheredRep nodes h g a (readsAdd rs (paths.take k.val)) any)
    {T : Outcome → Prop} (ha : Exact (Clo T) a)
    (room : h.cells.val.length + 3 ≤ Usize.max) (space : a.size ≤ bound)
    (few : rs.length + paths.length ≤ bound)
    (enough : bound + 2 ≤ Usize.max) (items : 65536 * 4 < 2 ^ (m.bits - 1))
    (cells : (h.cells.val.length + 2) * 96 < 2 ^ (m.bits - 1))
    (copies : (bound + 1) * 96 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1))
    {absorb hit every values violation present : Bool}
    (flags : JunctionFlags w absorb R sc paths.length n.val k.val hit every values violation present) :
    JunctionRun m live prior
      (lists.junction_results_loop (Lemma.eval.cells.OperandBuffer.Blanket host)
        (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket outcome.Place host)
        h ps reps n absorb g state k hit every values violation present)
      (lists.junction_results_loop directBool directIds directJPlace h ps reps n absorb g ()
        k hit every values violation present) := by
  rcases Nat.lt_or_eq_of_le hk with lt | eq
  case inr =>
    have : k = n := by scalar_tac
    subst k
    exact b.junction_finish merge width here paid hw hg ha room space enough items cells copies
      ps reps n absorb hit every values violation present
  obtain ⟨p,π,g1,k1,o,e,v,f,t,hp,hπ,read,replay,inc,rep,step⟩ :=
    junction_paid_step hn hw positions hr he lt hm hl (by omega) hg flags
  have len := length_readsAdd rs (paths.take k.val)
  rw [List.length_take] at len
  obtain ⟨xs,ax,s,run⟩ := merge.gather_read slots width here paid hn hw hg hπ (by omega)
    enough copies (by omega) bytes
  apply JunctionRun.prepend ax
  rcases run with ⟨dst,write,active,granted,ordinary⟩ | ⟨reason,discarded,write,stop⟩
  case inr =>
    refine ⟨[],by simp [Addressable],s,.inr ⟨reason,h,discarded,?_,by simpa using stop⟩⟩
    unfold lists.junction_results_loop
    rw [loop.eq_1]
    have notEnd : ¬ k ≥ n := Nat.not_le.mpr lt
    dsimp only
    simp [lists.junction_results_loop.body,notEnd,typ_slice_index _ _ _ hp,write,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  rw [read] at ordinary
  cases ok_injective ordinary
  have checked := replay (Lemma.eval.cells.OperandBuffer.Blanket host) _ _ _ _ write
  have ordinary := replay directBool directIds directJPlace () () (by simp only [direct_read,read,bind_ok])
  have tail := b.junction_loop merge slots width active granted hn hw positions hr he
    (by omega : k1.val ≤ n.val) hm hl rep ha room space few enough items cells copies bytes step
  unfold lists.junction_results_loop
  rw [loop.eq_1,loop.eq_1]
  dsimp only
  rw [checked,ordinary,bind_ok,bind_ok]
  exact tail
termination_by n.val - k.val
decreasing_by omega

end Lemma.Ir.Execution
