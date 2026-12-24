module
public import Proofs.Query.GraphWrites
public import Proofs.Query.GraphTrie
public import Proofs.ExecutionPathCache

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph eval.query.graph
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat}

/-- A trie maps paths to graph nodes. Terminal nodes may intervene, so
the node identifiers need not equal the positions in the path table. -/
theorem StrictHost.graph_register (b : StrictHost host m live)
    (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    (here : live state prior) (paid : Passed m prior)
    {base ix : paths.PathIndex} {keys : List (Usize × Usize)} (index : IxMap base keys)
    (few : keys.length < bound) {path value : Usize} {added : Bool}
    (direct : base.insert path 0#usize value = ok (added,ix)) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (paths.PathBuffer.Blanket.register host state base path value =
        ok (.Ok added,next,ix) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason other, paths.PathBuffer.Blanket.register host state base path value =
        ok (.Err reason,next,other) ∧ GrowthStop m (prior ++ writes) reason := by
  have space : ∀ t, cachedTable base t → t.entries.val.length < bound := by
    intro t ht
    unfold cachedTable at ht
    cases eq : base.table with
    | none =>
      simp only [eq] at ht
      obtain ⟨_,fresh,empty,_⟩ := spec_imp_exists TableSpec.new_spec
      rw [ht,ok.injEq] at fresh
      subst_vars
      simp only [empty,List.length_nil]
      omega
    | some dst =>
      simp only [eq] at ht
      subst dst
      have len := congrArg List.length (index.keys eq)
      simp only [List.length_map] at len
      exact len.trans_lt few
  obtain ⟨⟨decision,next,out⟩,call,result⟩ := spec_imp_exists
    (b.register_path (start := prior) (state := state)
      ⟨[],.empty,by simpa using here,by simpa using paid⟩ space direct)
  cases decision with
  | Err reason =>
    obtain ⟨xs,bill,stop⟩ := result
    exact ⟨_,bill.layout le_rfl cells,next,.inr ⟨reason,out,call,stop⟩⟩
  | Ok yes =>
    dsimp only at result
    obtain ⟨⟨xs,bill,active,pass⟩,rfl,rfl⟩ := result
    exact ⟨_,bill.layout le_rfl cells,next,.inl ⟨call,active,pass⟩⟩

end Lemma.Ir.Execution
