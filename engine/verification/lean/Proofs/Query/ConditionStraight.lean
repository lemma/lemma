module
public import Proofs.Query.ConditionFast
public import Proofs.Query.RequiredMachine

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval query.machine plan.occurrences.Direct.Insts RequiredLoop PlanRoom

variable {origin : SolveStart} {ctx : eval.context.Ctx} {c : Ctx} {depth : Nat}
  {π : Place} {W₀ W : query.world.World} {h₀ h : heap.Heap} {memo : outcome.Memo}
  {ms : Requireds} {id root : Usize} {es : List Entry} {e : outcome.Entry}

theorem _root_.Lemma.Link.RequiredLoop.Solution.can_split_deref
    (sol : Solution origin true ctx.program.exprs.nodes.val c (some depth) π W h (ms,id))
    (setup : Setup c c.ann) (law : TotalLaw c es) (entry : HasEntry es π) :
    can_split ctx W.table.places.deref ms.made.deref
      ⦃ r => r = false → ∀ k, RequiredByForm c c.ann π k ↔ Required c c.ann π k ⦄ := by
  have slice {T : Type} (v : alloc.vec.Vec T) : v.deref = v.slice :=
    Slice.ext _ _ (deref_val v)
  rw [slice,slice]
  exact sol.can_split_spec setup law entry

/-- A negative split test lets the public direct call return the root set
    without allocating any condition tables. -/
theorem Conditions.direct_straight
    (sol : Solution origin true ctx.program.exprs.nodes.val c (some depth) π W h (ms,id))
    (setup : Setup c c.ann) (law : TotalLaw c es) (entry : HasEntry es π)
    (off : can_split ctx W.table.places.deref ms.made.deref = ok false)
    (get : memo.entries.val[root.val]? = some e)
    (run : try_solve Lemma_irEvalQueryMachineRequiredBuffer W₀ h₀ e.place true () =
      ok (.Ok (ms,id),W,h,())) :
    ∃ out, query.dependencies ctx W₀ h₀ memo root = ok (.Ok out,W,h) ∧
      KeyFound (Required c c.ann π) h out := by
  have decision := (post_spec (sol.can_split_deref (ctx := ctx) setup law entry)).out off rfl
  have eq : Required c c.ann π = RequiredByForm c c.ann π := by
    funext k
    exact propext (decision k).symm
  obtain ⟨ks,loc,keys⟩ := sol.entry_set
  obtain ⟨out,call,answer⟩ := output_direct ks
  refine ⟨out,?_,by rw [eq]; exact answer keys⟩
  simp only [query.dependencies,query.machine.dependencies,vec_index_ok get,run,uncurry,
    bind_ok,core.result.Result.Insts.CoreOpsTry.branch,off,Bool.false_eq_true,↓reduceIte,
    vec_index_ok loc,call]

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state next : M} {prior writes : List Event} {word slot place flag record row stride : Usize}
    {bound : Nat}

/-- The checked fast path transfers the solve's exact reservation prefix
    to output. Any refusal is attributed to the actual failed allocation. -/
theorem RequiredHost.checked_straight (b : RequiredHost host m live word slot place flag record row stride bound)
    (sol : Solution origin true ctx.program.exprs.nodes.val c (some depth) π W h (ms,id))
    (setup : Setup c c.ann) (law : TotalLaw c es) (entry : HasEntry es π)
    (off : can_split ctx W.table.places.deref ms.made.deref = ok false)
    (get : memo.entries.val[root.val]? = some e)
    (run : try_solve Lemma_irEvalQueryMachineRequiredBuffer W₀ h₀ e.place true () =
      ok (.Ok (ms,id),W,h,()))
    (checked : try_solve (RequiredBuffer.Blanket host) W₀ h₀ e.place true state =
      ok (.Ok (ms,id),W,h,next))
    (cells : h.cells.val.length ≤ bound)
    (paid : Passed m prior) (fit : Addressable m.bits writes)
    (active : live next (prior ++ writes)) (pass : Passed m (prior ++ writes)) :
    query.machine.dependencies (RequiredBuffer.Blanket host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (steps.ApplicationBuffer.Blanket host) ctx W₀ h₀ memo root state ⦃ r =>
        WorldEnded m live prior _root_.id (query.dependencies ctx W₀ h₀ memo root)
          (r.1,(r.2.1,r.2.2.1),r.2.2.2) ∧
        ∀ out, r.1 = .Ok out → KeyFound (Required c c.ann π) r.2.2.1 out ⦄ := by
  obtain ⟨out,direct,correct⟩ := Conditions.direct_straight sol setup law entry off get run
  obtain ⟨ks,loc,keys⟩ := sol.entry_set
  have finish : output Lemma_irEvalQueryMachineRequiredBuffer ks () = ok (.Ok out,()) := by
    obtain ⟨v,call,_⟩ := output_direct ks
    simp only [query.dependencies,query.machine.dependencies,vec_index_ok get,run,uncurry,
      bind_ok,core.result.Result.Insts.CoreOpsTry.branch,off,Bool.false_eq_true,↓reduceIte,
      vec_index_ok loc,call] at direct
    cases ok_injective direct
    exact call
  simp only [query.machine.dependencies,vec_index_ok get,checked,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,off,Bool.false_eq_true,↓reduceIte,vec_index_ok loc]
  refine spec_bind (b.machine_output keys cells active pass) ?_
  rintro ⟨r,s⟩ ⟨more,space,answer⟩
  dsimp only at answer
  simp only [uncurry,spec_ok]
  rcases answer with ⟨ready,grants,same⟩ | ⟨reason,rfl,stop,_⟩
  · cases ok_injective (same.symm.trans finish)
    refine ⟨WorldEnded.prepend (.granted space ready grants direct) fit paid,?_⟩
    intro key eq
    cases eq
    exact correct
  · exact ⟨WorldEnded.prepend (.stopped pass space stop rfl) fit paid,fun _ bad => by cases bad⟩

end Lemma.Ir.Execution
