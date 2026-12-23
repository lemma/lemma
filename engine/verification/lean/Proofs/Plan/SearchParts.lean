module
public import Proofs.Plan.SearchRecord
public import Proofs.Encode.IntakeStack

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec Encode eval.context eval.stacks

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop}
  {word entry app : Usize} {g : SearchGrowth}

def SearchResult (m : Machine) (live : M → List Event → Prop) (history : List Event)
    {α : Type} (out : α) (call : Result (core.result.Result Unit eval.storage.Stop × α × M)) : Prop :=
  ∃ next, (call = ok (.Ok (),out,next) ∧ live next history ∧ Passed m history) ∨
    ∃ reason partialState, call = ok (.Err reason,partialState,next) ∧ GrowthStop m history reason

/-- Capacity is read on the stack that the preceding pushes left behind.
Each child consumes the grants of its older siblings before it is visited. -/
def PartsReady (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (word : Usize) (g : SearchGrowth)
    (node : ir.program.Node) : Nat → IdStack → List Event → Prop
  | 0, _, _ => True
  | n + 1, s, prior =>
    (∀ {state}, live state prior → Passed m prior →
      g.stack.At host m live word state prior s.items) ∧
    ∀ (i x : Usize) t, i.val = n → plan.occurrences.part node i = ok x → s.push x = ok t →
      PartsReady host m live word g node n t
        (prior ++ g.pushes word.val s.items.val.length s.top.val 1)

/-- Each child is pushed in reverse order. A popped slot costs no new
allocation, including when a later root reuses a previous root's stack. -/
theorem search_parts (physical : SearchPlatform host m live word) (g : SearchGrowth)
    (s : IdStack) (node : ir.program.Node) (parts : alloc.vec.Vec Usize) (i : Usize)
    (view : ids parts = partsOutside node) (active : StackOk s)
    (within : i.val ≤ parts.val.length) (room : s.top.val + i.val ≤ Usize.max) :
    ∃ out, ApplicationSearch.push_parts directSearch s node i () = ok (.Ok (),out,()) ∧
      ∀ {state : M} {prior : List Event}, live state prior → Passed m prior →
        PartsReady host m live word g node i.val s prior →
        SearchResult m live (prior ++ g.pushes word.val s.items.val.length s.top.val i.val) out
        (ApplicationSearch.push_parts (SearchBuffer.Blanket host) s node i state) := by
  unfold ApplicationSearch.push_parts ApplicationSearch.push_parts_loop
  rw [loop.eq_def]
  by_cases positive : i > 0#usize
  · have pos : 0 < i.val := by simpa using positive
    obtain ⟨j,dec,hj⟩ := spec_imp_exists (UScalar.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
    have step : i.val = j.val + 1 := by scalar_tac
    have inParts : j.val < parts.val.length := by omega
    let x := parts.val[j.val]
    have read := outside_read view j (w := x) (List.getElem?_eq_getElem inParts)
    obtain ⟨t,push,okT,_,top,high⟩ := spec_imp_exists (stack_push_storage s x active (by omega))
    have split : g.pushes word.val s.items.val.length s.top.val i.val =
        g.pushes word.val s.items.val.length s.top.val 1 ++
          g.pushes word.val t.items.val.length t.top.val j.val := by
      unfold SearchGrowth.pushes
      rw [top, high,show s.top.val + i.val = s.top.val + 1 + j.val by omega,
        Growth.stack_split]
    obtain ⟨out,run,rest⟩ := search_parts physical g t node parts j view okT (by omega) (by omega)
    refine ⟨out,?_,?_⟩
    · simp only [ApplicationSearch.push_parts_loop.body,positive,ite_true,dec,bind_ok,read,
        Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalContextSearchBuffer.push,push,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
      exact run
    · intro state prior here passed observed
      rw [loop.eq_def]
      rw [step,PartsReady] at observed
      rw [split,← List.append_assoc]
      obtain ⟨next,h⟩ := search_push (g := g) (observed.1 here passed) here passed
        physical.width active (by omega) push
      simp only [ApplicationSearch.push_parts_loop.body,positive,ite_true,dec,bind_ok,read,
        SearchBuffer.Blanket.push]
      rcases h with ⟨call,alive,pass⟩ | ⟨reason,call,stop⟩
      · have result := rest alive pass (observed.2 j x t rfl read push)
        simpa only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          ApplicationSearch.push_parts,ApplicationSearch.push_parts_loop,ApplicationSearch.push_parts_loop.body,SearchBuffer.Blanket.push] using result
      · refine ⟨next,.inr ⟨reason,s,?_,stop.extend _⟩⟩
        simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
  · have zero : i.val = 0 := by scalar_tac
    have used : s.top.val ≤ s.items.val.length := active
    simp only [ApplicationSearch.push_parts_loop.body,positive,ite_false,bind_ok,
      SearchGrowth.pushes,zero,Nat.add_zero,Nat.sub_eq_zero_of_le used,Growth.writes,List.append_nil]
    refine ⟨s,rfl,?_⟩
    intro state prior here passed _
    rw [loop.eq_def]
    simp only [positive,ite_false,bind_ok]
    exact ⟨state,.inl ⟨rfl,here,passed⟩⟩
termination_by i.val

end Lemma.Link.PlanRoom
