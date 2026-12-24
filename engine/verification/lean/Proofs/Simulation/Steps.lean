module
public import Proofs.Simulation.Guard
public import Proofs.Simulation.Host
public import Proofs.Query.SearchGiven
public import Proofs.Query.SearchOperator

/-! The two calls of the query that answer by the meaning of the data: the checked step of a search
and the checked visit of a path end next to the direct call, wherever the guard holds. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Simulation

open Lemma.eval Lemma.Link.QuerySearch Lemma.Link.Follow
open Lemma.Machine Lemma.Link.Lists QueryDepthW QueryDepthW.Rank QueryDepthW.Family QueryDepthW.TS
open plan.occurrences.Direct.Insts Lemma.Link.PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event}

/-- The outcomes of the entries have a largest list. -/
theorem entries_weight (es : List Entry) (k : Nat) :
    ∃ W, ∀ q o, Memo.ofEntries es q = some o → o.listLen * k ≤ W := by
  refine ⟨(es.map fun e => e.outcome.listLen * k).sum,fun q o eq => ?_⟩
  obtain ⟨e,member,_,rfl⟩ := Lemma.Link.Lists.kd_ofEntries_exists eq
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨e,member,rfl⟩)

theorem visit_ends (b : DependencyMachine host m live) (paid : Passed m prior)
    (here : live state prior) (ctx : context.Ctx) (h : heap.Heap) (memo : outcome.Memo)
    (np : paths.NamedPaths) (p : stacks.Pending) (keep : Bool) :
    Sim m live prior (stacks.VisitBuffer.Blanket.visit host state ctx h memo np p keep)
      (visit () ctx h memo np p keep) := by
  intro r run
  unfold visit at run
  split at run
  case isFalse => simp at run
  rename_i holds
  obtain ⟨rfl,start,w,A,es,π,o,env,met,inv,rep,path,free,good,room,has⟩ := holds
  obtain ⟨p,cursor⟩ := p
  dsimp only at start
  subst start
  obtain ⟨⟨r,cache,dst⟩,plain,finish⟩ := (HeapSpec.bind_eq_ok ..).mp run
  cases ok_injective finish
  obtain ⟨stack,_⟩ : ∃ stack, stacks.PlaceStack.new = ok stack := ⟨_,rfl⟩
  have side := met_side env.fam env.rep met env.small path good room has
  have model := env.core met
  obtain ⟨H,heavy⟩ := entries_weight es (w.ctx.prog.maxKey + 1)
  let W := H + h.cells.val.length + suppliedCost w.ctx π + w.ctx.requestPaths +
    w.ctx.requestIndex + planWork w.ctx.prog w.ctx.ann
  obtain ⟨next,call,rfl | ⟨i,writes,_,_,alive,grants⟩⟩ |
      ⟨reason,next,part,held,call,_,_,i,writes,_,_,stop⟩ :=
    checked_visit_live (W := W) (p := ⟨p,0#usize⟩) (b.steps _ _ here) b.width paid stack model side
      ⟨met.rep,met.nodup⟩ rep room.1 env.small
      (fun q v eq => (heavy q v eq).trans (by omega)) (parts_room env.rep has) (by omega)
      (by omega) (fun q eq => (path.no_lit.1 q eq).elim)
      (free.2.2 (Memo.ofEntries es)) (gvCtxAgree model) inv.1 (fun _ _ h => h) inv.2.1
      (by omega) (by omega) (by omega) plain
  · exact ⟨_,visit_of_step call,[],.inl ⟨by simpa using paid,by simpa [Paired.rel] using here⟩⟩
  · exact ⟨_,visit_of_step call,writes,.inl ⟨grants,by simpa [Paired.rel] using alive⟩⟩
  · exact ⟨_,visit_of_step call,writes,.inr (.inl ⟨reason,rfl,stop⟩)⟩

theorem resume_ends (b : DependencyMachine host m live) (paid : Passed m prior)
    (here : live state prior) (look : query.astep.Look) (h : heap.Heap) (memo : outcome.Memo)
    (target : outcome.Place) (cursor : Usize) :
    Sim m live prior (query.astep.SearchStep.Blanket.resume host state look h memo target cursor)
      (resume () look h memo target cursor) := by
  intro r run
  unfold resume at run
  split at run
  case isFalse => simp at run
  rename_i holds
  obtain ⟨w,A,initial,ps,R,π,mode,fixed,F,fs,P,node,came⟩ := holds
  obtain ⟨⟨r,dst⟩,plain,finish⟩ := (HeapSpec.bind_eq_ok ..).mp run
  cases ok_injective finish
  obtain ⟨H,heavy⟩ := entries_weight (nodeEntries F fs) (w.ctx.prog.maxKey + 1)
  let W := H + h.cells.val.length + suppliedCost w.ctx π + w.ctx.requestIndex +
    planWork w.ctx.prog w.ctx.ann
  have ends : ∃ Q, ResumeWrites (query.astep.SearchStep.Blanket host) m live look target h memo
      cursor Q := by
    obtain ⟨n,read⟩ := ExprRep.node P.rep.2
    by_cases given : ∃ lu fb, n = .Given lu fb
    · obtain ⟨lu,fb,rfl⟩ := given
      exact ⟨_,b.strict.resume_given_writes b.width P node came read P.parts (limit := W)
        (by omega) (by omega) (by omega)⟩
    · exact ⟨_,resume_ordinary_writes b.width P node came read
        (fun l fb eq => given ⟨l,fb,eq⟩) P.parts (W := W) (by omega) (by omega)
        (fun q v eq => (heavy q v eq).trans (by omega)) b.steps⟩
  obtain ⟨Q,ends⟩ := ends
  obtain ⟨xs,_,mid,⟨alive,grants,call⟩ | ⟨reason,part,call,stop⟩⟩ := ends state prior here paid
  · exact ⟨_,call _ _ plain,xs,.inl ⟨grants,by simpa [Paired.rel] using alive⟩⟩
  · exact ⟨_,call,xs,.inr (.inl ⟨reason,rfl,stop⟩)⟩

end Lemma.Simulation
