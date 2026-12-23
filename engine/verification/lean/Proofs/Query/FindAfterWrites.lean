module

public import Proofs.Query.FindTailWrites
public import Proofs.Query.FindCandidateWrites
public import Proofs.Query.JunctionWrites
public import Proofs.Query.RustLists1FindAll

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.Lists QueryDecide
open Lemma.plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {place word entry flag item stride : Usize} {bound : Nat}
    {h : heap.Heap} {g : Gathered} {a : lists.At} {c : Ctx} {Φ : Frame}
    {rs seen : List Place} {C : ARep} {any : Bool} {R : Place → ARec}

set_option maxHeartbeats 1300000 in
theorem StrictHost.find_after (b : StrictHost host m live)
    (merge : MergeHost host m live word entry) (slots : SlotsAt outcome.Place host m live place)
    (reps : SlotsAt query.table.Rep host m live stride)
    (flags : SlotsAt Bool host m live flag) (candidates : SlotsAt Candidate host m live item)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep a.ctx h c) (wf : WfCtx a.ctx h) (delta : c.δ = δRust)
    (frame : FrameRep a.ctx.program.exprs.nodes.val h a.place.frame.val Φ)
    (small : CellsSmall h) (hg : GatheredRep a.ctx.program.exprs.nodes.val h g C rs any)
    {ρ : Place} (rho : PlaceRep a.ctx.program.exprs.nodes.val h a.rho ρ)
    (given : ReadRepsRep a.ctx.program.exprs.nodes.val h a.look.reps seen R)
    (space : 6 * (h.cells.val.length + 3) ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 4) * 96 < 2 ^ (m.bits - 1))
    (items : max 65536 bound * 16 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1))
    {ps : alloc.vec.Vec outcome.Place} {paths : List Place}
    (positions : List.Forall₂ (PlaceRep a.ctx.program.exprs.nodes.val h) ps.val paths)
    {tv : alloc.vec.Vec Usize} {ts : List Thunk}
    (ht : List.Forall₂ (fun (i : Usize) t => ThunkRep a.ctx.program.exprs.nodes.val h i.val t) tv.val ts)
    (rows : paths.length = ts.length)
    (payload : ts.length * stride.val < 2 ^ (m.bits - 1))
    (bf : ts.length * flag.val < 2 ^ (m.bits - 1))
    (bi : ts.length * item.val < 2 ^ (m.bits - 1))
    (few : rs.length + 1 + 2 * ts.length ≤ bound) :
    findAfter (steps_lists.FindBuffer.Blanket host) (table.IndexBuffer.Blanket host)
      (plan.typing.Slot.Blanket outcome.Place host) (plan.typing.Slot.Blanket query.table.Rep host)
      (plan.typing.Slot.Blanket Bool host) (plan.typing.Slot.Blanket Candidate host) h a tv ps g state
      ⦃ ListEnded m live prior (fun r => directAfter h a tv ps g () = ok (r.1,r.2.1,r.2.2,())) ⦄ := by
  have hn := wf.1.1
  have hw := wf.2.2.1
  have copies : (bound + 1) * 96 < 2 ^ (m.bits - 1) := by omega
  have start : 16 * 8 < 2 ^ (m.bits - 1) := by omega
  have count : ∀ ρ ∈ seen, (R ρ).rep.size ≤ bound :=
    fun ρ hp => Nat.le_trans (given_size given ρ hp) (by omega)
  have size : ∀ ρ ∈ seen, (R ρ).rep.size + 2 ≤ Usize.max :=
    fun ρ hp => Nat.le_trans (Nat.add_le_add_right (count ρ hp) 2) room
  have pos : List.Forall₂ (PlaceRep a.ctx.program.exprs.nodes.val h) ps.deref.val paths :=
    by rwa [deref_val]
  obtain ⟨xs,ax,s,first⟩ := merge.predicate_prefix reps width here paid hn hw given count room
    copies start pos (by rwa [deref_val,positions.length_eq,rows]) (alloc.vec.Vec.new query.table.Rep)
    true none
  simp only [predicatePrefix] at first
  unfold directAfter findAfter lists.find_conditions
  rcases first with ⟨out,call,active,grants,direct⟩ | ⟨reason,call,stop⟩
  case inr =>
    simp only [call,uncurry,bind_ok,QueryWorld.branch_err',QueryWorld.from_residual_err',spec_ok]
    exact ListEnded.refused ax paid stop
  refine spec_mono ?_ (fun _ done => ListEnded.prepend (xs := xs) done ax paid)
  simp only [call,direct,uncurry,bind_ok]
  cases out with
  | Err err =>
    simp only [QueryWorld.branch_err',QueryWorld.from_residual_err',bind_ok,spec_ok]
    exact ListEnded.now active grants rfl
  | Ok tests =>
    have scan := find_conditions_spec (look := a.look) hn hw given size pos (by omega)
    rw [lists.find_conditions,direct,spec_ok] at scan
    obtain ⟨_,hr⟩ := scan.2 tests rfl
    rw [fScan_map] at hr
    let A := paths.map fun ρ => (R ρ).rep
    have length : A.length = paths.length := by simp [A]
    have limit : (findPrefix A).length ≤ ts.length := by
      have := findPrefix_length_le A
      omega
    have ordered : List.Forall₂ (RepRep a.ctx.program.exprs.nodes.val h) tests.deref.val
        (findPrefix A) := by rw [deref_val]; exact hr
    have thunks : List.Forall₂ (fun (i : Usize) t => ThunkRep a.ctx.program.exprs.nodes.val h i.val t)
        tv.deref.val ts := by rwa [deref_val]
    obtain ⟨ys,ay,t,second⟩ := merge.find_candidates_paid flags candidates width active grants hn hw given
      count (by omega) (by omega) room copies start thunks ordered limit
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ limit) bf)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ limit) bi)
      (alloc.vec.Vec.new Bool) (alloc.vec.Vec.new Candidate) rfl
    simp only [QueryWorld.branch_ok',bind_ok,lists.find_candidates]
    rcases second with ⟨pair,run,active2,pass2,ordinary⟩ | ⟨reason,run,stop⟩
    case inr =>
      simp only [run,uncurry,bind_ok,QueryWorld.branch_err',QueryWorld.from_residual_err',spec_ok]
      exact ListEnded.refused ay grants stop
    refine spec_mono ?_ (fun _ done => ListEnded.prepend (xs := ys) done ay grants)
    simp only [run,ordinary,uncurry,bind_ok]
    cases pair with
    | Err err =>
      simp only [QueryWorld.branch_err',QueryWorld.from_residual_err',bind_ok,spec_ok]
      exact ListEnded.now active2 pass2 rfl
    | Ok value =>
      rcases value with ⟨forced,found⟩
      have trace := find_candidates_spec (look := a.look) hn hw given size thunks ordered limit
      rw [lists.find_candidates,ordinary,spec_ok] at trace
      obtain ⟨hdl,_,_,fv,hdr⟩ := trace
      rw [hdl,List.take_length] at fv
      have len : A.length = (ts.map (forcesB R)).length := by simp [length,rows]
      obtain ⟨n,measure,hm⟩ := spec_imp_exists (find_reads_prefix_spec
        (heap := h) tests.deref forced.deref len ordered (by rw [deref_val]; exact fv))
      simp only [QueryWorld.branch_ok',bind_ok,measure]
      have tail := b.find_tail merge slots width active2 pass2 env wf delta frame small hg rho
        space room cells items bytes positions hr length rows fv hdr hdl hm few
      split
      · split
        · rw [spec_ok]; exact ListEnded.now active2 pass2 rfl
        · exact tail
      · exact tail

end Lemma.Ir.Execution
