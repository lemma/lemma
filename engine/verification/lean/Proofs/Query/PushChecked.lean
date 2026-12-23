module
public import Proofs.Query.StackChecked
public import Proofs.Query.WorldSlots
public import Proofs.Query.DirectCompute
public import Proofs.Query.WalkRowStep

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world eval.query.ways
open WorldStorage WorldId NeedStackSpec plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row stride : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {h : heap.Heap} {ps : List Place} {p : outcome.Place} {π : Place} {st : List Nat}

/-- A dependency is interned before its stack link is reserved. The id
    vector and the link vector can have different spare capacities. -/
theorem RecordHost.push_need (b : RecordHost host m live word entry place flag record row)
    (links : SlotsAt (Option Link) host m live stride)
    (here : live state prior) (paid : Passed m prior)
    (inv : WorldCore nodes c w W h ps) (hp : PlaceRep nodes h p π)
    (few : ps.length < bound) (layout : RecordLayout m place flag record row bound)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1)) (stack : StackRep W.stack st)
    (unused : ∀ i : Nat, ps[i]? = some π → W.waiting.val[i]? ≠ some true) :
    W.push_need (RoundBuffer.Blanket host) p state ⦃ r =>
      WorldEnded m live prior id (do
        let (a,t,_) ← W.push_need Lemma_irEvalQueryWorldRoundBuffer p ()
        ok (a,t)) r ⦄ := by
  unfold eval.query.world.World.push_need
  refine spec_bind (b.checked_id here paid inv hp few layout) ?_
  rintro ⟨result,out,next⟩ ⟨xs,space,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,_⟩
  case inr =>
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,from_err,spec_ok]
    exact .stopped paid space stop rfl
  rw [try_id_eq,same,bind_ok]
  cases result with
  | Err s =>
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,from_err,spec_ok]
    exact .granted space active pass rfl
  | Ok i =>
  have growth := world_id_growth inv hp
  rw [same,spec_ok] at growth
  obtain ⟨ps1,n,⟨one,-⟩,pre,len,core1,eq,-,wait,-,-,-,atKey⟩ := growth
  change ps1[i.val]? = some π at atKey
  have lt := (List.getElem?_eq_some_iff.mp atKey).1
  dsimp only at eq
  have link : StackRep out.stack st := by rw [eq]; exact stack
  have free : out.waiting.val[i.val]? = some false := by
    cases get : out.waiting.val[i.val]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp get
      rw [core1.waitingLen] at this
      omega
    | some val =>
      cases val
      · rfl
      rw [wait] at get
      obtain ⟨hl,old⟩ := getElem?_rep_false get
      rw [inv.waitingLen] at hl
      obtain ⟨suffix,hs⟩ := pre
      rw [← hs,List.getElem?_append_left hl] at atKey
      exact False.elim (unused _ atKey old)
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,vec_index_ok free,
    Bool.false_eq_true,↓reduceIte]
  refine WorldEnded.after_writes space paid ?_
  obtain ⟨⟨res,dst,⟨⟩⟩,run,okResult,-⟩ := spec_imp_exists (push_spec link i (by have := layout.room; omega))
  change res = _ at okResult
  subst res
  refine spec_bind (links.stack_push b.width active pass (by omega) layout.room bytes run) ?_
  rintro ⟨r,t,s⟩ ⟨ys,fit,ans⟩
  dsimp only at ans ⊢
  rcases ans with ⟨ready,through,e⟩ | ⟨reason,rfl,stop,_⟩
  · cases ok_injective e
    simp only [run,uncurry,bind_ok,spec_ok]
    exact .granted fit ready through rfl
  · simp only [uncurry,bind_ok,from_err,spec_ok]
    exact .stopped pass fit stop rfl

end Lemma.Ir.Execution
