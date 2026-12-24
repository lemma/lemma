module
public import Proofs.Query.GraphGivensLoop
public import Proofs.Query.GraphChainHost

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph HeapSpec QueryTable
open query.graph plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry pat edge : Usize} {bound : Nat}

/-- A label first reads the facts of its parent path. A non-label cannot
designate a member, so it leaves the cache and grant history unchanged. -/
theorem StrictHost.row_fallback (cache : StrictHost host m live)
    (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    {nodes : List ir.program.Node} {heap : heap.Heap} {ctx : context.Ctx} {c : Ctx}
    (env : PathsSpec.PEnv nodes ctx heap c) (few : heap.cells.val.length ≤ bound)
    {paths : paths.Paths} {ps : List Usize} (inv : PathsInv ctx heap c paths ps)
    (key : Usize) {κ : Key} (hp : PathRep heap key.val κ)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior) :
    try_key_of_fallback (eval.paths.PathBuffer.Blanket host) ctx heap paths key state ⦃ r =>
      WorldEnded m live prior id
        (do let (a,t,_) ← try_key_of_fallback Lemma_irEvalPathsPathBuffer ctx heap paths key ()
            ok (a,t)) r ⦄ := by
  unfold try_key_of_fallback
  generalize hi : key.val = i at hp
  cases hp with
  | nil hc =>
    subst i
    simp only [vec_index_ok hc,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  | @push _ before seg k g hc path _ =>
    subst hi
    simp only [vec_index_ok hc,bind_ok]
    cases seg with
    | Label l =>
      obtain ⟨⟨z,t,u⟩,run,result⟩ := spec_imp_exists (read_path_spec
        (cachePaths cache prior bound) few (state := state)
        ⟨[],.empty,by simpa using here,by simpa using paid⟩ env inv before k path)
      cases z with
      | Err reason =>
        obtain ⟨xs,charge,stop⟩ := result
        simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
          WorldId.from_err,spec_ok]
        exact WorldEnded.stopped paid (charge.layout le_rfl cells) stop rfl
      | Ok fact =>
        obtain ⟨⟨xs,charge,active,grants⟩,read,_⟩ := result
        simp only [run,read,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
        cases fact.site with
        | none =>
          simp only [uncurry,bind_ok,spec_ok]
          exact .granted (charge.layout le_rfl cells) active grants rfl
        | some d =>
          obtain ⟨choice,test,_⟩ := spec_imp_exists
            (has_fallback_spec env.agree.prog env.agree.tables d l)
          simp only [test,uncurry,bind_ok,spec_ok]
          exact .granted (charge.layout le_rfl cells) active grants rfl
    | Application | Position =>
      simp only [uncurry,bind_ok,spec_ok]
      exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl

/-- Reach takes every chain. Known takes the very same chain only after
the member's fallback has been established from its own instance. -/
theorem GraphHost.chosen_key (b : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    {nodes : List ir.program.Node} {heap : heap.Heap} {ctx : context.Ctx} {c : Ctx}
    (env : PathsSpec.PEnv nodes ctx heap c)
    {paths : paths.Paths} {ps : List Usize} (inv : PathsInv ctx heap c paths ps)
    {g : GraphBuilder} {keys : List (Usize × Usize)} {cnt : Nat} (trie : TrieRep heap g keys cnt)
    (key : Usize) {κ : Key} (hp : PathRep heap key.val κ)
    (hz : Segment.position 0 ∉ κ) (ne : κ ≠ [])
    (space : heap.cells.val.length + cnt + κ.length + 2 ≤ bound) (ends : Ends)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior) :
    try_chain_key (graphOps host) (eval.paths.PathBuffer.Blanket host)
        ctx heap paths g key ends state ⦃ r =>
      WorldEnded m live prior id
        (do let (a,t,w,_) ← try_chain_key Lemma_irEvalQueryGraphEdgeBuffer
              Lemma_irEvalPathsPathBuffer ctx heap paths g key ends ()
            ok (a,t,w)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  have room := b.room
  have all : ∀ (p : eval.paths.Paths) {u : M} {xs : List Event}, live u xs → Passed m xs →
      try_chain_key (graphOps host) (eval.paths.PathBuffer.Blanket host)
        ctx heap p g key .All u ⦃ r =>
      WorldEnded m live xs id
        (do let (a,t,w,_) ← try_chain_key Lemma_irEvalQueryGraphEdgeBuffer
              Lemma_irEvalPathsPathBuffer ctx heap p g key .All ()
            ok (a,t,w)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
    intro p u xs h1 p1
    simp only [try_chain_key,ends_eq_all',isAllE,bind_ok,↓reduceIte]
    obtain ⟨⟨r,dst,z⟩,write,ys,fit,⟨h2,p2,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
      spec_imp_exists (b.chain cache cells h1 p1 env.hw trie hp ne space)
    case inr =>
      change r = .Err reason at eq
      subst r
      simp only [write,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact WorldEnded.stopped p1 fit stop rfl
    obtain ⟨out,chain,_⟩ := spec_imp_exists (chain_spec env.hw trie key hp ne (by omega))
    simp only [chain,bind_ok,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl⟩ := same
    simp only [write,chain_direct chain,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
    exact .granted fit h2 p2 rfl
  cases ends with
  | All => exact all paths here paid
  | Fallback =>
    simp only [try_chain_key,ends_eq_all',isAllE,bind_ok,Bool.false_eq_true,↓reduceIte]
    obtain ⟨⟨r,dst,t⟩,run,xs,a,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
      spec_imp_exists (cache.row_fallback cells env (by omega) inv key hp here paid)
    case inr =>
      change r = .Err reason at eq
      subst r
      simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
    obtain ⟨⟨fb,next⟩,call,_⟩ := spec_imp_exists (key_of_fallback_spec env inv key hp hz)
    have direct := fallback_direct call
    simp only [direct,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl⟩ := same
    simp only [run,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine WorldEnded.after_writes a paid ?_
    cases fb with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,uncurry,bind_ok,spec_ok]
      exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
    | true =>
      have add := all next h1 p1
      simp only [try_chain_key,ends_eq_all',isAllE,bind_ok,↓reduceIte,
        core.result.Result.Insts.CoreOpsTry.branch] at add
      exact add

end Lemma.Ir.Execution
