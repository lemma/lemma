module
public import Proofs.Query.GraphSpellingHost
public import Proofs.Query.GraphChainHost
public import Proofs.Query.KnownEntries
public import Proofs.Steps.GivenAt

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph HeapSpec QueryTable
open query.table plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry pat edge stride : Usize} {bound : Nat}

/-- A duplicate request entry is skipped before consulting the cache.
The first occurrence pays for spelling, then for a chain only on a match. -/
theorem GraphHost.known_entry (b : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    (sets : SlotsAt IdSet host m live stride) (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    {nodes : List ir.program.Node} {heap : heap.Heap} (hw : WfHeap nodes heap)
    (ctx : context.Ctx) {f : Key → Option ReqVal} (hr : RequestRep heap ctx.request f)
    (hz : ∀ κ, f κ ≠ none → Segment.position 0 ∉ κ ∧ κ ≠ [])
    (kg : query.graph.KeyGraph) (wf : GraphWf kg) (few : kg.nodes.val < bound)
    {sp : query.graph.Spelling} {keys : List (Usize × Usize)} (rep : SpellRep heap kg sp keys)
    {g : query.graph.GraphBuilder} {paths : List (Usize × Usize)} {c : Nat} (trie : TrieRep heap g paths c)
    (space : 2 * heap.cells.val.length + c + 4 ≤ bound)
    (i : Usize) (lt : i.val < ctx.request.entries.val.length)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior) :
    query.graph.try_known_entry (graphOps host) (eval.paths.PathBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) ctx heap g sp i state ⦃ r =>
      WorldEnded m live prior id
        (do let (a,t,v,_) ← query.graph.try_known_entry directEdges Lemma_irEvalPathsPathBuffer
              (Lemma_irPlanTypingSlot _) ctx heap g sp i ()
            ok (a,t,v)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  obtain ⟨⟨kid,vid⟩,atKey⟩ : ∃ t, ctx.request.entries.val[i.val]? = some t :=
    ⟨_,List.getElem?_eq_getElem lt⟩
  obtain ⟨κ,_,hp,_⟩ := hr.1 _ (List.mem_of_getElem? atKey)
  have nonempty := (hz κ (req_of_entry hr atKey hp)).2
  simp only at hp
  have room := b.room
  have len := pathRep_length_le hw hp
  have index := hp.lt
  obtain ⟨first,test,_⟩ := spec_imp_exists (first_entry_is_spec (ctx := ctx) hr kid i ⟨_,atKey,rfl⟩)
  unfold query.graph.try_known_entry
  simp only [vec_index_ok atKey,uncurry,bind_ok,test]
  cases first
  · simp only [Bool.false_eq_true,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  · simp only [↓reduceIte]
    obtain ⟨⟨r,val,t⟩,run,xs,a,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
      spec_imp_exists (b.spell cache cells sets bytes hw kg wf few rep kid hp (by omega) here paid)
    case inr =>
      change r = .Err reason at eq
      subst r
      simp only [graphOps,run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
    obtain ⟨_,direct,yes,updated,rfl,_⟩ :=
      spec_imp_exists (spelling_spells_spec hw wf ⟨by omega,by omega⟩ rep kid hp)
    simp only [direct,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl⟩ := same
    simp only [QueryTable.directIds] at direct
    simp only [graphOps,directEdges,run,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine WorldEnded.after_writes a paid ?_
    cases yes
    · simp only [Bool.false_eq_true,↓reduceIte,uncurry,bind_ok,spec_ok]
      exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
    · obtain ⟨⟨r,dst,u⟩,write,ys,fit,⟨h2,p2,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
        spec_imp_exists (b.chain cache cells h1 p1 hw trie hp nonempty (by omega))
      simp only [graphOps] at write
      case inr =>
        change r = .Err reason at eq
        subst r
        simp only [graphOps] at write
        simp only [↓reduceIte,write,uncurry,bind_ok,WorldId.from_err,spec_ok]
        exact WorldEnded.stopped p1 fit stop rfl
      obtain ⟨out,chain,_⟩ := spec_imp_exists (chain_spec hw trie kid hp nonempty (by omega))
      have added := direct_unit_result (call := query.graph.GraphBuilder.try_chain
        Lemma_irEvalQueryGraphEdgeBuffer Lemma_irEvalPathsPathBuffer g heap kid ()) chain
      simp only [chain,bind_ok,ok.injEq,Prod.mk.injEq] at same
      obtain ⟨rfl,rfl⟩ := same
      simp only [↓reduceIte,write,added,uncurry,bind_ok,spec_ok]
      exact WorldEnded.granted fit h2 p2 rfl

/-- Count distinct request keys, even when the input contains many
occurrences of one key. The spelling cache is shared across this loop. -/
theorem GraphHost.known_scan (b : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    (sets : SlotsAt IdSet host m live stride) (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    {nodes : List ir.program.Node} {heap : heap.Heap} (hw : WfHeap nodes heap)
    (ctx : context.Ctx) {f : Key → Option ReqVal} (hr : RequestRep heap ctx.request f)
    (hz : ∀ κ, f κ ≠ none → Segment.position 0 ∉ κ ∧ κ ≠ [])
    (kg : query.graph.KeyGraph) (wf : GraphWf kg) (few : kg.nodes.val < bound)
    (E : Key → Prop) (cnt : Nat) (space : 3 * heap.cells.val.length + cnt + 4 ≤ bound) :
    ∀ n : Nat, ∀ (g : query.graph.GraphBuilder) (sp : query.graph.Spelling) (i : Usize),
      i.val + n = ctx.request.entries.val.length →
      ∀ {paths keys : List (Usize × Usize)} {c : Nat}, TrieRep heap g paths c →
      c ≤ cnt + (entryIds ctx.request i.val).card → SpellRep heap kg sp keys →
      (∀ k, EndLang heap g paths k ↔ E k ∨ EntryKeys heap ctx.request kg i.val k) →
      ∀ {state : M} {prior : List Event}, live state prior → Passed m prior →
      query.graph.try_known_entries_loop (graphOps host) (eval.paths.PathBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) ctx.program ctx.annotations ctx.tables ctx.request
        heap g state sp i ⦃ r => WorldEnded m live prior id
          (do let (a,t,_) ← query.graph.try_known_entries_loop directEdges Lemma_irEvalPathsPathBuffer
                (Lemma_irPlanTypingSlot _) ctx.program ctx.annotations ctx.tables ctx.request
                heap g () sp i
              ok (a,t)) r ⦄ := by
  intro n
  induction n with
  | zero =>
    intro g sp i len paths keys c trie count rep lang state prior here paid
    have done : ¬ i < alloc.vec.Vec.len ctx.request.entries := by
      simpa using Nat.not_lt_of_ge (le_of_eq len.symm)
    unfold query.graph.try_known_entries_loop
    conv in (loop _ (g,(),sp,i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    simp only [query.graph.try_known_entries_loop.body,done,↓reduceIte,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  | succ n ih =>
    intro g sp i len paths keys c trie count rep lang state prior here paid
    have lt : i.val < ctx.request.entries.val.length := by omega
    have more : i < alloc.vec.Vec.len ctx.request.entries := by simpa using lt
    have used := entryIds_le hr i.val
    have room := b.room
    obtain ⟨j,inc,js⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have jv : j.val = i.val + 1 := by simpa using js
    unfold query.graph.try_known_entries_loop
    conv in (loop _ (g,(),sp,i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    simp only [query.graph.try_known_entries_loop.body,more,↓reduceIte,inc]
    obtain ⟨⟨r,val,v,t⟩,run,xs,a,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
      spec_imp_exists (b.known_entry cache cells sets bytes hw ctx hr hz kg wf few rep trie
        (by omega) i lt here paid)
    case inr =>
      change r = .Err reason at eq
      subst r
      simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
    obtain ⟨_,direct,dst,updated,moreKeys,moreCount,rfl,trie2,count2,⟨_,_,rep2⟩,lang2⟩ :=
      spec_imp_exists (known_entry_spec hw hr hz wf trie rep i lt ⟨by omega,by omega⟩ lang)
    simp only [direct,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl,rfl⟩ := same
    simp only [direct,run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine WorldEnded.after_writes a paid ?_
    exact ih dst updated j (by omega) trie2 (by rw [jv]; omega) rep2
      (by rw [jv]; exact lang2) h1 p1

theorem GraphHost.known_entries (b : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    {header flag index out : Usize} (prune : PruneHost host m live header flag word index out bound)
    (sets : SlotsAt IdSet host m live stride) (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    {nodes : List ir.program.Node} {heap : heap.Heap} (hw : WfHeap nodes heap)
    (ctx : context.Ctx) {f : Key → Option ReqVal} (hr : RequestRep heap ctx.request f)
    (hz : ∀ κ, f κ ≠ none → Segment.position 0 ∉ κ ∧ κ ≠ [])
    (kg : query.graph.KeyGraph) (wf : GraphWf kg) (few : kg.nodes.val < bound)
    (edges : kg.edges.val.length ≤ bound)
    {g : query.graph.GraphBuilder} {paths : List (Usize × Usize)} {c : Nat} (trie : TrieRep heap g paths c)
    (space : 3 * heap.cells.val.length + c + 4 ≤ bound)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior) :
    query.graph.try_known_entries (graphOps host) (eval.paths.PathBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket _ host) (plan.typing.Slot.Blanket _ host)
        ctx heap g kg state ⦃ r => WorldEnded m live prior id
        (do let dst ← directKnownEntries ctx heap g kg; ok (.Ok (),dst)) r ⦄ := by
  have room := b.room
  obtain ⟨dst,direct,_⟩ := spec_imp_exists (known_entries_lang hw hr hz wf trie ⟨by omega,by omega⟩)
  rw [direct,bind_ok]
  obtain ⟨_,init,sp,rfl,rep⟩ := spec_imp_exists (spelling_new_spec (heap := heap) hw wf (by omega))
  obtain ⟨⟨r,t⟩,run,xs,a,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
    spec_imp_exists (b.spell_start cache cells prune sets bytes kg wf few edges here paid)
  unfold query.graph.try_known_entries
  case inr =>
    change r = .Err reason at eq
    subst r
    simp only [query.graph.try_known_entries,graphOps,run,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid a stop rfl
  simp only [init,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,_⟩ := same
  simp only [graphOps,run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes a paid ?_
  have step := b.known_scan cache cells sets bytes hw ctx hr hz kg wf few
    (EndLang heap g paths) c space ctx.request.entries.val.length g sp 0#usize
    (by simp) trie (by simp) rep (by
      intro k
      have := entryKeys_zero (heap := heap) (rq := ctx.request) (kg := kg) k
      simp [this]) h1 p1
  have actual := direct_unit_result (call := query.graph.try_known_entries directEdges
    Lemma_irEvalPathsPathBuffer (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanTypingSlot _)
    ctx heap g kg ()) direct
  unfold query.graph.try_known_entries at actual
  simp only [QueryTable.directIds] at init
  simp only [directEdges,init,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at actual
  simpa only [graphOps,directEdges,actual,uncurry,bind_ok] using step

end Lemma.Ir.Execution
