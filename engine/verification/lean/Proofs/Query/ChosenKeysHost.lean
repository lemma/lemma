module
public import Proofs.Query.ChosenKeyHost

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph HeapSpec QueryTable
open query.graph plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry pat edge : Usize} {bound : Nat}

/-- A single visit extends the path cache and adds at most one chain. -/
theorem chosen_progress {nodes : List ir.program.Node} {heap : heap.Heap}
    {ctx : context.Ctx} {c : Ctx} (env : PathsSpec.PEnv nodes ctx heap c)
    {paths : paths.Paths} {ps : List Usize} (inv : PathsInv ctx heap c paths ps)
    {g : GraphBuilder} {keys : List (Usize × Usize)} {cnt : Nat} (trie : TrieRep heap g keys cnt)
    (key : Usize) {κ : Key} (hp : PathRep heap key.val κ)
    (hz : Segment.position 0 ∉ κ) (ne : κ ≠ [])
    (room : heap.cells.val.length + cnt + 4 ≤ Usize.max) (ends : Ends) :
    try_chain_key Lemma_irEvalQueryGraphEdgeBuffer Lemma_irEvalPathsPathBuffer
      ctx heap paths g key ends () ⦃ r => r.1 = .Ok () ∧
        (∃ ps', PathsInv ctx heap c r.2.1 ps') ∧
        ∃ keys' cnt', TrieRep heap r.2.2.1 keys' cnt' ∧ cnt' ≤ cnt + 1 ⦄ := by
  obtain ⟨dst,call,more,_,updated,_⟩ := spec_imp_exists (chain_spec env.hw trie key hp ne room)
  have run := chain_direct call
  simp only [try_chain_key,ends_eq_all',bind_ok]
  cases ends with
  | All =>
    simp only [isAllE,↓reduceIte,run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
    exact ⟨trivial,⟨ps,inv⟩,more,cnt+1,updated,le_rfl⟩
  | Fallback =>
    obtain ⟨⟨fb,next⟩,check,_,ps',inv',_⟩ :=
      spec_imp_exists (key_of_fallback_spec env inv key hp hz)
    have read := fallback_direct check
    cases fb <;> simp only [isAllE,Bool.false_eq_true,↓reduceIte,run,read,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
    · exact ⟨trivial,⟨ps',inv'⟩,keys,cnt,trie,by omega⟩
    · exact ⟨trivial,⟨ps',inv'⟩,more,cnt+1,updated,le_rfl⟩

theorem GraphHost.chosen_loop (b : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    {nodes : List ir.program.Node} {heap : heap.Heap} {ctx : context.Ctx} {c : Ctx}
    (env : PathsSpec.PEnv nodes ctx heap c) (ks : Slice Usize) {K : List Key}
    (rep : KeysRep heap ks.val K) (ends : Ends) :
    ∀ n : Nat, ∀ (paths : eval.paths.Paths) (g : GraphBuilder) (i : Usize),
      i.val + n = ks.val.length → ∀ {ps : List Usize}, PathsInv ctx heap c paths ps →
      ∀ {keys : List (Usize × Usize)} {cnt : Nat}, TrieRep heap g keys cnt →
      2 * heap.cells.val.length + cnt + n + 4 ≤ bound →
      ∀ {state : M} {prior : List Event}, live state prior → Passed m prior →
      try_chain_keys_loop (graphOps host) (eval.paths.PathBuffer.Blanket host)
        ctx.program ctx.annotations ctx.tables ctx.request heap paths g ks ends state i ⦃ r =>
        WorldEnded m live prior id
          (do let (a,t,w,_) ← try_chain_keys_loop Lemma_irEvalQueryGraphEdgeBuffer
                Lemma_irEvalPathsPathBuffer ctx.program ctx.annotations ctx.tables
                ctx.request heap paths g ks ends () i
              ok (a,t,w)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro paths g i len ps inv keys cnt trie space state prior here paid
    unfold try_chain_keys_loop
    conv in (loop _ (paths,g,(),i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    have stop : ¬ i < ks.len := by simpa using (show ¬ i.val < ks.val.length by omega)
    simp only [uncurry,try_chain_keys_loop.body,stop,↓reduceIte,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  | succ n ih =>
    intro paths g i len ps inv keys cnt trie space state prior here paid
    unfold try_chain_keys_loop
    conv in (loop _ (paths,g,(),i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    have lt : i.val < ks.val.length := by omega
    have more : i < ks.len := by simpa using lt
    obtain ⟨j,inc,js⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have jv : j.val = i.val + 1 := by simpa using js
    have kl := List.Forall₂.length_eq rep
    obtain ⟨κ,get⟩ : ∃ k, K[i.val]? = some k := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨key,atKey,path,hz,ne⟩ := Lemma.Link.forall₂_getElem?' rep get
    have length := pathRep_length_le env.hw path
    have valid := path.lt
    have room := b.room
    simp only [try_chain_keys_loop.body,more,↓reduceIte,HeapSpec.slice_index_ok atKey,bind_ok]
    obtain ⟨⟨r,p,o,t⟩,run,xs,a,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
      spec_imp_exists (b.chosen_key cache cells env inv trie key path hz ne (by omega) ends here paid)
    case inr =>
      change r = .Err reason at eq
      subst r
      rw [run]
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
    obtain ⟨⟨z,p',o',⟨⟩⟩,direct,hz',⟨ps',inv'⟩,next,cnt',updated,limit⟩ :=
      spec_imp_exists (chosen_progress env inv trie key path hz ne (by omega) ends)
    change z = .Ok () at hz'
    subst z
    simp only [direct,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl,rfl⟩ := same
    rw [run,direct]
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,inc]
    refine WorldEnded.after_writes a paid ?_
    exact ih p' o' j (by omega) inv' updated (by omega) h1 p1

/-- A completed walk produces the paths and graph of the ordinary caller,
including the unchanged graph on an empty or fully excluded slice. -/
theorem GraphHost.chosen_keys (b : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    {nodes : List ir.program.Node} {heap : heap.Heap} {ctx : context.Ctx} {c : Ctx}
    (env : PathsSpec.PEnv nodes ctx heap c)
    {paths : paths.Paths} {ps : List Usize} (inv : PathsInv ctx heap c paths ps)
    {g : GraphBuilder} {keys : List (Usize × Usize)} {cnt : Nat} (trie : TrieRep heap g keys cnt)
    (ks : Slice Usize) {K : List Key} (rep : KeysRep heap ks.val K) (ends : Ends)
    (space : 2 * heap.cells.val.length + cnt + ks.val.length + 4 ≤ bound)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior) :
    try_chain_keys (graphOps host) (eval.paths.PathBuffer.Blanket host)
        ctx heap paths g ks ends state ⦃ r =>
      WorldEnded m live prior id
        (do let (a,t,w,_) ← try_chain_keys Lemma_irEvalQueryGraphEdgeBuffer
              Lemma_irEvalPathsPathBuffer ctx heap paths g ks ends ()
            ok (a,t,w)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ :=
  b.chosen_loop cache cells env ks rep ends ks.val.length paths g
    0#usize (by simp) inv trie space here paid

end Lemma.Ir.Execution
