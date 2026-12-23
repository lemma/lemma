module
public import Proofs.Query.KeyReadsLoopChecked
public import Proofs.Query.ForceInstancesChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage QueryTable WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {h : heap.Heap} {ps : List Place} {p pi : outcome.Place} {π ρ : Place}
    {R E : Place → ARec} {index : Nat}

open eval.query.astep plan.occurrences.Direct.Insts Lemma.Size RecordJoin

open QueryDepthW QueryDepthW.Rank QueryDepthW.Family Record

open Lists
variable {cell item header stride : Usize} {dst : heap.Heap} {t e f : Usize}

set_option maxHeartbeats 1500000 in
/-- The scan uses the actual candidate vector produced by forcing this
element. A refusal leaves all previous reads and their allocations paid. -/
theorem RecordHost.key_reads (b : RecordHost host m live word entry place flag record row)
    (strict : StrictHost host m live)
    (slots : SlotsAt (Usize × Option outcome.Place) host m live stride)
    (here : live state prior) (paid : Passed m prior)
    {id : Usize} (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {τ : Thunk} (ht : ThunkRep nodes h t.val τ)
    (hb : ∀ e Ψ, τ = .pending e Ψ → Below w c.ann π ⟨Ψ,e⟩)
    (hk : ∀ J, Late.ForceOut w τ (.val (.inst J)) → ∃ qs, keyPlaces w.ctx.prog J = some qs)
    {reads : IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S)
    (space : held W h + (keyReads C + 2) ≤ bound) :
    W.key_reads (RecordBuffer.Blanket host) (cells.FrameBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
        h t reads state ⦃ r => WorldEnded m live prior Halt.Stop
        (do let (out,t',g,d,_) ← W.key_reads Lemma_irEvalQueryWorldRecordBuffer
              Lemma_irEvalCellsFrameBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
              h t reads ()
            ok (out,t',g,d))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  have few : ps.length < bound := by
    have := A.known.core.table.1.length_eq
    unfold held at space
    omega
  unfold eval.query.world.World.key_reads
  simp only [Std.bind_assoc,uncurry]
  refine spec_bind (b.force_instances slots here paid A layout budget few
    (by unfold held at space; omega) bytes ht hb) ?_
  rintro ⟨result,W1,s1⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨live1,pass1,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  obtain ⟨⟨r,t',g⟩,call,eq,post⟩ := spec_imp_exists (forced_insts_spec A ht hb)
  dsimp only at eq post
  subst g
  rw [call,bind_ok] at same
  dsimp only at same
  cases ok_injective same
  simp only [try_forced_eq,call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err err =>
    simp only [bind_ok,from_halt,spec_ok]
    exact .granted ax live1 pass1 rfl
  | Ok fs =>
  obtain ⟨ps1,n1,G1,K1,hfs,hrec⟩ := post
  have cap1 := (Link_WorldStorage_directForced caps _).out call
  have cost1 := cap1.2.2.size
  dsimp only at cost1
  have count : fs.val.length ≤ C.insts + 1 := cap1.2.1
  have few1 : ps1.length < bound := by
    have := K1.core.table.1.length_eq
    unfold held at space cost1
    omega
  simp only [bind_ok]
  refine WorldEnded.after_writes ax paid ?_
  have A1 := A.next G1 K1
  have read := hr.mono G1.step.places
  refine spec_bind (b.pending_read live1 pass1 A1 layout few1 ht read) ?_
  rintro ⟨result,W2,reads1,s2⟩ ⟨ys,ay,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨live2,pass2,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass1 ay stop rfl
  obtain ⟨⟨r,t',d,⟨⟩⟩,call2,post⟩ := spec_imp_exists (pending_read_spec A1 ht read)
  rw [call2,bind_ok] at same
  cases ok_injective same
  simp only [call2,uncurry,bind_ok]
  cases result with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ay live2 pass2 rfl
  | Ok _ =>
  obtain ⟨ps2,n2,G2,K2,seen⟩ := post
  have cap2 := (eval_query_world_World_pending_read cap1.2.2.caps _ _).out call2
  have cost2 := cap2.1.2.size
  dsimp only at cost2
  have key : ∀ J ∈ forcedInsts R τ, ∃ qs, keyPlaces w.ctx.prog J = some qs :=
    fun J hJ => hk J ((forcedInsts_force hrec).mp hJ)
  simp only [bind_ok]
  refine WorldEnded.after_writes ay pass1 ?_
  refine b.key_reads_loop strict live2 pass2 (A1.next G2 K2) layout items cap2.1.2.caps
    hfs.insts key seen (j := 0#usize) ?_
  have step := Nat.mul_le_mul_right (2 * C.keys) count
  unfold Lemma.Size.keyReads at space
  dsimp only
  rw [show (0#usize).val = 0 by rfl,Nat.sub_zero]
  omega

end Lemma.Ir.Execution
