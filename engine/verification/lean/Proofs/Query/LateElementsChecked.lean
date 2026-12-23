module
public import Proofs.Query.ForceChecked
public import Proofs.Query.SizeRules
public import Proofs.Query.SupplyLoopChecked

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

set_option maxHeartbeats 1400000 in
/-- Each pending thunk can add one place. A refusal during the join comes
after the allocations of that thunk, including a previous-round copy. -/
theorem RecordHost.late_elements (b : RecordHost host m live word entry place flag record row)
    {state : M} {prior : List Event} {W : eval.query.world.World} {ps : List Place}
    (here : live state prior) (paid : Passed m prior)
    {id : Usize} (A : WorldEnsure.At nodes c w R E id.val π pi W h ps) (cut : w.cut)
    (layout : RecordLayout m place flag record row bound)
    (budget : LateBudget W E (Near w c.ann π) bound)
    {C : Caps} {ctx : context.Ctx} (hw : Held C ctx W h)
    {s : IdSet} {xs : List Nat} {els : List Thunk}
    (hts : IdSetRep s xs) (htf : List.Forall₂ (fun i t => ThunkRep nodes h i t) xs els)
    (hg : ∀ e Ψ, Thunk.pending e Ψ ∈ els → Near w c.ann π ⟨Ψ,e⟩)
    {rep : Rep} {B : ARep} (hB : RepRep nodes h rep B)
    {i : Usize} (space : held W h + (s.items.val.length - i.val) ≤ bound)
    (size : 6 * h.cells.val.length ≤ bound) :
    W.late_outcomes_loop (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        h s rep state i ⦃ r => WorldEnded m live prior Halt.Stop
      (do let (out,t,g,a,_) ← W.late_outcomes_loop Lemma_irEvalQueryWorldRecordBuffer
            directIds h s rep () i
          ok (out,t,g,a)) (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  unfold eval.query.world.World.late_outcomes_loop
  conv in (loop _ (W,h,rep,(),i)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  conv in (eval.query.world.World.late_outcomes_loop.body _ _ s W h rep () i) =>
    unfold eval.query.world.World.late_outcomes_loop.body
  conv in (eval.query.world.World.late_outcomes_loop.body _ _ s W h rep state i) =>
    unfold eval.query.world.World.late_outcomes_loop.body
  by_cases lt : i < alloc.vec.Vec.len s.items
  case neg =>
    simp only [lt,↓reduceIte,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have inside : i.val < s.items.val.length := lt
  have few : ps.length < bound := by
    have := A.known.core.table.1.length_eq
    unfold held at space
    omega
  have get : xs[i.val]? = some s.items.val[i.val].val := by
    rw [← hts.1,List.getElem?_map,List.getElem?_eq_getElem inside]; rfl
  obtain ⟨τ,atT,thunk⟩ := Lemma.Ir.forall₂_getElem? htf get
  have near : ∀ e Ψ, τ = .pending e Ψ → Near w c.ann π ⟨Ψ,e⟩ :=
    fun e Ψ eq => hg e Ψ (eq ▸ List.mem_of_getElem? atT)
  simp only [lt,↓reduceIte,vec_index_ok (List.getElem?_eq_getElem inside),bind_ok,Std.bind_assoc]
  refine spec_bind ((b.force_thunk here paid A layout few (by omega) thunk).2 cut
    (fun ρ eq => budget ρ (near _ _ eq))) ?_
  rintro ⟨result,t,g,s1⟩ ⟨ys,ay,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
    exact .stopped paid ay stop rfl
  obtain ⟨⟨r,t',g',⟨⟩⟩,call,eq,post⟩ := spec_imp_exists (late_rep_spec A cut thunk near)
  dsimp only at eq post
  subst g'
  rw [call,bind_ok] at same
  cases ok_injective same
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ay active pass rfl
  | Ok val =>
  obtain ⟨ps1,n,move,known,meaning⟩ := post
  have cap := (eval_query_world_World_late_rep hw _).out call
  have cost := cap.2.size
  dsimp only at cost
  have l := repRep_size hB
  have r := repRep_size meaning
  have room := layout.room
  simp only [bind_ok]
  refine WorldEnded.after_writes ay paid ?_
  obtain ⟨zs,charge,next,join⟩ := b.merge.join_reps b.width hB meaning (by omega) room active pass
  have az := charge.layout layout.cells layout.start
  rcases join with ⟨dst,write,ready,through,direct⟩ | ⟨reason,write,stop⟩
  case inr =>
    simp only [write,uncurry,bind_ok,lists.allocated,
      from_halt,spec_ok]
    exact .stopped pass az stop rfl
  obtain ⟨dst',joined,D,nextRep,-⟩ :=
    spec_imp_exists (rep_join_spec eqvV (eqvV_iff A.known.wf) hB meaning (by omega))
  have eq := direct_copy_result (call := Rep.try_join directIds rep val ()) joined
  rw [direct] at eq
  cases ok_injective eq
  obtain ⟨i1,inc,atNext⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
  have succ : i1.val = i.val + 1 := by simpa using atNext
  simp only [write,direct,uncurry,bind_ok,lists.allocated,inc]
  refine WorldEnded.after_writes az pass ?_
  exact b.late_elements ready through (A.next move known) cut layout (budget.move move)
    cap.2.caps hts htf hg nextRep (i := i1) (by omega) size
termination_by s.items.val.length - i.val

end Lemma.Ir.Execution
