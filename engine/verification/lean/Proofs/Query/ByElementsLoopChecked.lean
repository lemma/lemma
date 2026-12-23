module
public import Proofs.Query.ElementsKnownChecked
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

set_option maxHeartbeats 2400000 in
/-- Each iteration forces one element, merges its possible values and
records the ID of its operand if it was pending. -/
theorem RecordHost.by_elements_loop (b : RecordHost host m live word entry place flag record row)
    {state : M} {prior : List Event} {W : eval.query.world.World} {ps : List Place}
    (here : live state prior) (paid : Passed m prior)
    {id : Usize} (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (hw : Held C ctx W h)
    {s : IdSet} {xs : List Nat} {els : List Thunk}
    (hts : IdSetRep s xs) (htf : List.Forall₂ (fun i t => ThunkRep nodes h i t) xs els)
    (hg : ∀ e Ψ, Thunk.pending e Ψ ∈ els → Below w c.ann π ⟨Ψ,e⟩)
    {rep : Rep} {B : ARep} (hB : RepRep nodes h rep B)
    {reads : IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S)
    {i : Usize} (space : held W h + 2 * (s.items.val.length - i.val) ≤ bound)
    (size : 6 * h.cells.val.length ≤ bound) :
    W.by_elements_loop (RunBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        h s rep reads state i ⦃ r => WorldEnded m live prior Halt.Stop
      (do let (out,t,g,a,d,_) ← W.by_elements_loop Lemma_irEvalQueryWorldRunBuffer
            directIds h s rep reads () i
          ok (out,t,g,a,d)) (r.1,(r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1),r.2.2.2.2.2) ⦄ := by
  unfold eval.query.world.World.by_elements_loop
  conv in (loop _ (W,h,rep,reads,(),i)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  conv in (eval.query.world.World.by_elements_loop.body _ _ s W h rep reads () i) =>
    unfold eval.query.world.World.by_elements_loop.body
  conv in (eval.query.world.World.by_elements_loop.body _ _ s W h rep reads state i) =>
    unfold eval.query.world.World.by_elements_loop.body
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
  have near : ∀ e Ψ, τ = .pending e Ψ → Below w c.ann π ⟨Ψ,e⟩ :=
    fun e Ψ eq => hg e Ψ (eq ▸ List.mem_of_getElem? atT)
  simp only [lt,↓reduceIte,vec_index_ok (List.getElem?_eq_getElem inside),bind_ok,Std.bind_assoc]
  refine spec_bind ((b.force_thunk here paid A layout few (by omega) thunk).1 budget) ?_
  rintro ⟨result,t,g,s1⟩ ⟨ys,ay,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
    exact .stopped paid ay stop rfl
  obtain ⟨⟨r,t',g',⟨⟩⟩,call,eq,post⟩ := spec_imp_exists (force_rep_spec A thunk near)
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
  rcases val with ⟨val,op⟩
  obtain ⟨ps1,n,move,known,meaning,operand⟩ := post
  dsimp only at meaning operand
  have cap := (eval_query_world_World_force_rep hw _).out call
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
  have A1 := A.next move known
  have B1 := budget.move A.known.core move
  have S1 := hr.mono move.step.places
  cases τ with
  | ready v =>
    dsimp only at operand
    subst op
    simp only [bind_ok]
    exact b.by_elements_loop ready through A1 layout B1 cap.2.caps hts htf hg nextRep S1
      (i := i1) (by omega) size
  | pending e Ψ =>
    dsimp only at operand
    obtain ⟨p,rfl,hp,-⟩ := operand
    have few1 : ps1.length < bound := by
      have := known.core.table.1.length_eq
      unfold held at cost space
      omega
    simp only [Std.bind_assoc,uncurry]
    refine spec_bind (b.checked_rule_id ready through known.core hp few1 layout) ?_
    rintro ⟨result,out,v⟩ ⟨ds,d1,ans⟩
    dsimp only at ans ⊢
    rcases ans with ⟨live4,pass4,run⟩ | ⟨reason,rfl,stop,-⟩
    case inr =>
      simp only [from_halt,bind_ok,spec_ok]
      exact .stopped through d1 stop rfl
    have cap1 := (eval_query_world_World_rule_id cap.2.caps p).out run
    have cost1 := cap1.2.size
    dsimp only at cost1
    have ruled := WorldEnsure.rule_id_spec A1 hp
    rw [run,spec_ok] at ruled
    simp only [try_rule_eq,run,uncurry,bind_ok]
    cases result with
    | Err reason =>
      simp only [from_halt,bind_ok,uncurry,spec_ok]
      exact .granted d1 live4 pass4 rfl
    | Ok j =>
      obtain ⟨ps2,k,move2,known2,hj⟩ := ruled
      refine WorldEnded.after_writes d1 through ?_
      have repr := S1.choose_spec.1
      have count := S1.length
      rw [idSetRep_length repr] at count
      obtain ⟨ys,bill,next,⟨added,dst,ins,alive,through2,ord⟩ | ⟨reason,dst,ins,stop⟩⟩ :=
        b.merge.decision_insert b.width live4 pass4 repr (bound := bound) (by omega) (by omega) j
      all_goals have bill' := bill.layout layout.cells layout.start
      case inr =>
        simp only [ins,uncurry,bind_ok,from_halt,spec_ok]
        exact .stopped pass4 bill' stop rfl
      have seen := (S1.mono move2.step.places).insert known2.core.placesRoom hj
      rw [ord,spec_ok] at seen
      simp only [ins,direct_insert_id,ord,uncurry,bind_ok]
      refine WorldEnded.after_writes bill' pass4 ?_
      exact b.by_elements_loop alive through2 (A1.next move2 known2) layout
        (B1.move known.core move2) cap1.2.caps hts htf hg nextRep seen (i := i1) (by dsimp only; omega) size
termination_by s.items.val.length - i.val

end Lemma.Ir.Execution
