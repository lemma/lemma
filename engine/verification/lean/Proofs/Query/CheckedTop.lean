module
public import Proofs.Query.WorldRecordReads
public import Proofs.Query.DirectTop
public import Proofs.Query.TopRead

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage QueryTable WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {h : heap.Heap} {ps : List Place} {p pi : outcome.Place} {π ρ : Place}
    {R E : Place → ARec} {index : Nat}

theorem RecordHost.checked_top (b : RecordHost host m live word entry place flag record row)
    (here : live state prior) (paid : Passed m prior)
    (A : WorldEnsure.Open nodes c w R E W h ps) (hp : PlaceRep nodes h p ρ)
    (few : ps.length < bound) (layout : RecordLayout m place flag record row bound)
    (budget : ∀ i : Nat, ps[i]? = some ρ → W.finished.val[i]? = some true →
      ∀ src, W.table.records.val[i]? = some src → recSize src (R ρ) ≤ bound) :
    eval.query.world.World.try_top_record (RecordBuffer.Blanket host) W p state ⦃ r =>
      WorldEnded m live prior Halt.Stop (Lemma.Link.WorldStorage.directTop W p) r ⦄ := by
  unfold eval.query.world.World.try_top_record
  refine spec_bind (b.checked_rule_id here paid A.core hp few layout) ?_
  rintro ⟨result,out,next⟩ ⟨xs,space,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,_⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid space stop rfl
  rw [top_eq,same,bind_ok]
  cases result
  case Err =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .granted space active pass rfl
  case Ok i =>
    obtain ⟨_,ps1,n,pre,known,finished,records,hi,-⟩ := rule_fields A.core hp same
    have hil := (List.getElem?_eq_some_iff.mp hi).1
    have hfl : i.val < out.finished.val.length := by rw [known.finishedLen]; exact hil
    obtain ⟨val,hv⟩ : ∃ v, out.finished.val[i.val]? = some v := ⟨_,List.getElem?_eq_getElem hfl⟩
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,vec_index_ok hv]
    cases val
    case false =>
      simp only [Bool.false_eq_true,↓reduceIte,spec_ok]
      exact .granted space active pass rfl
    obtain ⟨src,read,atSlot⟩ := spec_imp_exists (placeTable_record_spec known.table hil)
    rw [finished] at hv
    obtain ⟨old,done⟩ := WorldId.getElem?_rep_false hv
    rw [A.core.finishedLen] at old
    have pos := QueryWays.pre_get_lt pre old hi
    have saved := QueryWays.pre_get_lt records (A.core.table.2.2.1.symm ▸ old) atSlot
    obtain ⟨shown,source,rep⟩ := A.recs i.val ρ src pos done saved
    obtain ⟨top,test,-⟩ := spec_imp_exists (rep_is_top_spec rep.1.1)
    rw [source.fields.1] at test
    simp only [↓reduceIte,read,bind_ok,test]
    cases top
    case false =>
      simp only [Bool.false_eq_true,↓reduceIte,spec_ok]
      exact .granted space active pass rfl
    have sameRecord : shown = src := by
      rcases source with h | ⟨_,_,_,_,_,_,_,_,nonTop,_⟩
      · exact h.2
      exact Bool.noConfusion (Eq.mp ok.injEq (test.symm.trans nonTop))
    subst shown
    have size := budget i.val pos done src saved
    obtain ⟨ys,charge,after,⟨copy,call,ready,passed,direct⟩ | ⟨reason,call,stop⟩⟩ :=
      b.merge.copy_sized b.width rep.1 size layout.room active pass
    · have ordinary : src.copy = ok copy := by
        simp only [Record.copy,direct,uncurry,bind_ok,plan.types.copied]
      simp only [↓reduceIte,RecordBuffer.Blanket.duplicate,call,bind_ok,uncurry,
        query.astep.lists.allocated,spec_ok,ordinary]
      exact WorldEnded.prepend (.granted (charge.layout layout.cells layout.start) ready passed rfl)
        space paid
    · simp only [↓reduceIte,RecordBuffer.Blanket.duplicate,call,bind_ok,uncurry,
        query.astep.lists.allocated,from_halt,spec_ok]
      exact WorldEnded.prepend (.stopped pass (charge.layout layout.cells layout.start) stop rfl)
        space paid

end Lemma.Ir.Execution
