module

public import Proofs.Query.FindFailure

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.Lists QueryDecide
open Lemma.plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {place word entry : Usize} {bound : Nat}
    {h : heap.Heap} {g : Gathered} {a : lists.At} {c : Ctx} {Φ : Frame}
    {rs : List Place} {C : ARep} {any : Bool}

theorem StrictHost.find_tail (b : StrictHost host m live)
    (merge : MergeHost host m live word entry) (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep a.ctx h c) (wf : WfCtx a.ctx h) (delta : c.δ = δRust)
    (frame : FrameRep a.ctx.program.exprs.nodes.val h a.place.frame.val Φ)
    (small : CellsSmall h) (hg : GatheredRep a.ctx.program.exprs.nodes.val h g C rs any)
    {ρ : Place} (rho : PlaceRep a.ctx.program.exprs.nodes.val h a.rho ρ)
    (space : 6 * (h.cells.val.length + 3) ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 4) * 96 < 2 ^ (m.bits - 1))
    (items : max 65536 bound * 16 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1))
    {ps : alloc.vec.Vec outcome.Place} {paths : List Place}
    (positions : List.Forall₂ (PlaceRep a.ctx.program.exprs.nodes.val h) ps.val paths)
    {reps : alloc.vec.Vec query.table.Rep} {A : List ARep} {ts : List Thunk} {R : Place → ARec}
    (hr : List.Forall₂ (RepRep a.ctx.program.exprs.nodes.val h) reps.val (findPrefix A))
    (len : A.length = paths.length) (rows : paths.length = ts.length)
    {forced : alloc.vec.Vec Bool} {found : alloc.vec.Vec Candidate}
    (fv : forced.val = findForced (findPrefix A) (ts.map (forcesB R)))
    (hdr : ∀ (j : Nat) x t o, (findPrefix A)[j]? = some x → ts[j]? = some t →
      found.val[j]? = some o → FoundRel a.ctx.program.exprs.nodes.val h R x t o)
    (hdl : found.val.length = (findPrefix A).length)
    {n : Usize} (hm : n.val = findReads A (ts.map (forcesB R)))
    (few : rs.length + 1 + 2 * ts.length ≤ bound) :
    findTailWith (steps_lists.FindBuffer.Blanket host) (table.IndexBuffer.Blanket host)
      (plan.typing.Slot.Blanket outcome.Place host) h a ps reps forced found n g state
      ⦃ ListEnded m live prior (fun r => findTail h a ps reps forced found n g =
        ok (r.1,r.2.1,r.2.2,())) ⦄ := by
  have hn := wf.1.1
  have hw := wf.2.2.1
  have copies : (bound + 1) * 96 < 2 ^ (m.bits - 1) := by omega
  have start : 16 * 8 < 2 ^ (m.bits - 1) := by omega
  have hlen : A.length = (ts.map (forcesB R)).length := by simp [len,rows]
  have atMost := findPrefix_length_le A
  have count : n.val = findReads (findPrefix A) forced.val := by
    rw [fv,findReads_prefix A _ hlen,hm]
  have hmA : n.val ≤ (findPrefix A).length := count.trans_le (findReads_le _ _)
  have size : (alloc.vec.Vec.len ps).val = A.length := by
    change ps.val.length = _
    rw [positions.length_eq,len]
  unfold findTail findTailWith
  refine GatherResult.then_list (h := h)
    (merge.gather_read slots width here paid hn hw hg rho (by omega) room copies start bytes) paid ?_ ?_
  · intros; simp only [uncurry,bind_ok,lists.allocated,QueryWorld.branch_err',QueryWorld.from_residual_err']
  intro g1 s xs active grants read
  have spec := gathered_read_spec hn hw hg rho (by omega)
  rw [read,spec_ok] at spec
  have loop := merge.find_results_paid slots width hn hw (by omega) room copies start bytes
    (ps := ps.deref) (paths := paths) (by rw [deref_val]; exact positions)
    (reps := reps.deref) (As := findPrefix A) (by rw [deref_val]; exact hr) (by omega)
    (forced := forced.deref) (by rw [deref_val,fv,findForced_length_min]; omega)
    (found := found.deref) (ts := ts) (R := R) (by rw [deref_val]; exact hdr)
    (by rw [deref_val]; exact hdl) (by rw [deref_val]; exact foundAt_thunk fv)
    (n := n) hmA (by rw [deref_val]; exact count) active grants spec.1 (k := 0#usize)
    (by split <;> simp <;> omega)
  simp only [direct_read,read,uncurry,bind_ok,lists.allocated,QueryWorld.branch_ok',lists.find_results]
  obtain ⟨ys,ay,t,⟨g2,call,active2,pass2,direct,B,paths2,has,hg2⟩ | ⟨reason,dst,call,stop⟩⟩ := loop
  case inr =>
    simp only [call,uncurry,bind_ok,QueryWorld.branch_err',QueryWorld.from_residual_err',spec_ok]
    exact ListEnded.refused ay grants stop
  refine spec_mono ?_ (fun _ done => ListEnded.prepend (xs := ys) done ay grants)
  simp only [call,direct,uncurry,bind_ok,QueryWorld.branch_ok',
    after_candidates g2 t hlen hr hm size,after_candidates g2 () hlen hr hm size]
  cases noneMatches A (ts.map (forcesB R)) with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,spec_ok]
    exact ListEnded.now active2 pass2 rfl
  | true =>
    simp only [↓reduceIte]
    exact b.find_failure merge width active2 pass2 env wf delta frame small hg2 space room cells items

end Lemma.Ir.Execution
