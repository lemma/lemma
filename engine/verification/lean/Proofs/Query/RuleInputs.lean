module
public import Proofs.Query.RuleReadWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage QueryTable WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {h : heap.Heap} {ps : List Place} {p pi : outcome.Place} {π ρ : Place}
    {R E : Place → ARec} {index : Nat}

open QuerySearch eval.query.astep plan.occurrences.Direct.Insts

/-- The selected representative and the read index are funded before the
    two element sets. If collecting reads suspends, neither set is allocated. -/
theorem RecordHost.checked_rule_inputs (b : RecordHost host m live word entry place flag record row)
    (here : live state prior) (paid : Passed m prior)
    {id : Usize} (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    {a : eval.query.astep.AResult} {D : ARep} {sr : List Place}
    (rep : RepRep nodes h a.rep D)
    (reads : List.Forall₂ (PlaceRep nodes h) a.reads.val sr)
    (size : D.size ≤ bound) (few : ps.length + sr.length ≤ bound) :
    try_rule_inputs (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host) W a state ⦃ r =>
      WorldEnded m live prior Halt.Stop (do
        let (res,t,_) ← try_rule_inputs Lemma_irEvalQueryWorldRecordBuffer directIds W a ()
        ok (res,t)) r ⦄ := by
  obtain ⟨xs,bill,s1,ans⟩ := b.merge.replica b.width here paid rep size layout.room
  have fit := bill.layout layout.cells layout.start
  conv => lhs; unfold try_rule_inputs
  rcases ans with ⟨copy,cp,active,pass,direct⟩ | ⟨reason,cp,stop⟩
  case inr =>
    simp only [cp,uncurry,bind_ok,query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
      from_halt,spec_ok]
    exact .stopped paid fit stop rfl
  have dc : a.rep.copy = ok copy := by
    simp only [Rep.copy,direct,uncurry,bind_ok,plan.types.copied]
  have init := (MergeWrites.start (bound := bound) b.merge.wordSize).layout layout.cells layout.start
  obtain ⟨s2,⟨empty,c2,h2,p2,d2⟩ | ⟨reason,c2,stop⟩⟩ := b.merge.empty_decision b.width active pass
  case inr =>
    simp only [cp,c2,uncurry,bind_ok,query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
      from_halt,spec_ok]
    exact WorldEnded.prepend (.stopped pass init stop rfl) fit paid
  have h0 := idSet_new_spec
  rw [d2,spec_ok] at h0
  simp only [cp,c2,uncurry,bind_ok,query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
  have list : List.Forall₂ (PlaceRep nodes h)
      ((alloc.vec.Vec.deref a.reads).val.drop (0#usize).val) sr := by
    simpa [deref_val] using reads
  unfold try_insert_ids
  refine spec_bind (b.checked_insert_loop h2 p2 A layout (PlacesOf.empty h0) list few) ?_
  rintro ⟨res,t,ids,s3⟩ ⟨ys,space,answer⟩
  dsimp only at answer ⊢
  refine spec_mono ?_ fun r proof => WorldEnded.prepend (WorldEnded.prepend proof init pass) fit paid
  rcases answer with ⟨h3,p3,same⟩ | ⟨reason,rfl,stop,_⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped p2 space stop rfl
  obtain ⟨⟨result,out,dst,⟨⟩⟩,call,_⟩ := spec_imp_exists (insert_ids_spec A
    (qs := alloc.vec.Vec.deref a.reads) (by simpa [deref_val] using reads) (PlacesOf.empty h0))
  unfold try_insert_ids at call
  simp only [call,bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  simp only [inputs_eq _ _ dc d2,try_insert_ids,call,bind_ok,uncurry]
  cases result with
  | Err err =>
    simp only [bind_ok,uncurry,from_halt,spec_ok]
    exact .granted space h3 p3 rfl
  | Ok u =>
    obtain ⟨s4,⟨els,c4,h4,p4,d4⟩ | ⟨reason,c4,stop⟩⟩ := b.merge.empty_decision b.width h3 p3
    case inr =>
      simp only [c4,uncurry,bind_ok,
        from_halt,spec_ok]
      exact WorldEnded.prepend (.stopped p3 init stop rfl) space p2
    rw [d2,ok.injEq] at d4
    subst els
    obtain ⟨s5,⟨families,c5,h5,p5,d5⟩ | ⟨reason,c5,stop⟩⟩ := b.merge.empty_decision b.width h4 p4
    case inr =>
      simp only [c4,c5,uncurry,bind_ok,
        from_halt,spec_ok]
      exact WorldEnded.prepend (WorldEnded.prepend (.stopped p4 init stop rfl) init p3) space p2
    rw [d2,ok.injEq] at d5
    subst families
    simp only [c4,c5,uncurry,bind_ok,
      spec_ok]
    exact WorldEnded.prepend (WorldEnded.prepend (.granted init h5 p5 rfl) init p3) space p2

end Lemma.Ir.Execution
