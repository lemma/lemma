module
public import Proofs.Query.WorldRecordReads
public import Proofs.Query.DirectRun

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

/-- Compare the two returned buffers and the answer, retaining the host for the next call. -/
def ReadEnded {α β : Type} (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (direct : Result (core.result.Result α Halt × eval.query.world.World × β × Unit))
    (r : core.result.Result α Halt × eval.query.world.World × β × M) : Prop :=
  WorldEnded m live prior Halt.Stop
    (do let (out,t,buf,_) ← direct; ok (out,t,buf))
    (r.1,(r.2.1,r.2.2.1),r.2.2.2)

/-- The checked operand read copies just the outcome summary. It agrees with
    projecting from the direct record, including suspension on a fresh id. -/
theorem RecordHost.checked_operand (b : RecordHost host m live word entry place flag record row)
    (here : live state prior) (paid : Passed m prior)
    (A : WorldEnsure.Open nodes c w R E W h ps) (hp : PlaceRep nodes h p ρ)
    (few : ps.length < bound) (layout : RecordLayout m place flag record row bound)
    (budget : ∀ i : Nat, ps[i]? = some ρ → W.finished.val[i]? = some true →
      ∀ src, W.table.records.val[i]? = some src → recSize src (R ρ) ≤ bound) :
    ReadBuffer.Blanket.operand host state W p ⦃ r =>
      WorldEnded m live prior Halt.Stop (directRep W p) (r.1,r.2.2,r.2.1) ⦄ := by
  unfold ReadBuffer.Blanket.operand directRep
  refine spec_bind (b.checked_rule_id here paid A.core hp few layout) ?_
  rintro ⟨result,out,next⟩ ⟨xs,space,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,_⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid space stop rfl
  rw [recall_eq,same,bind_ok]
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
      simp only [Bool.false_eq_true,↓reduceIte,spec_ok,bind_ok,uncurry,from_halt]
      exact .granted space active pass rfl
    obtain ⟨src,read,atSlot⟩ := spec_imp_exists (placeTable_record_spec known.table hil)
    rw [finished] at hv
    obtain ⟨old,done⟩ := WorldId.getElem?_rep_false hv
    rw [A.core.finishedLen] at old
    have pos := QueryWays.pre_get_lt pre old hi
    have saved := QueryWays.pre_get_lt records (A.core.table.2.2.1.symm ▸ old) atSlot
    obtain ⟨shown,source,rep⟩ := A.recs i.val ρ src pos done saved
    have res : Resolves w out src shown := source.keep fun j t flag stored =>
      ⟨by rw [finished]; exact WorldEnsure.getElem?_padded flag, QueryWays.pre_get records stored⟩
    have size : recSize shown (R ρ) ≤ bound := by
      simpa only [recSize,res.fields.2.1,res.fields.2.2.1] using budget i.val pos done src saved
    have small : (R ρ).rep.size ≤ bound := by
      unfold recSize ARec.size at size
      omega
    obtain ⟨ys,charge,after,⟨copy,call,ready,passed,direct⟩ | ⟨reason,call,stop⟩⟩ :=
      b.merge.replica b.width active pass rep.1.1 small layout.room
    · have ordinary : shown.rep.copy = ok copy := by
        simp only [Rep.copy,direct,uncurry,bind_ok,plan.types.copied]
      obtain ⟨full,fullCall,_⟩ := spec_imp_exists (record_copy_spec rep.1 (Nat.add_le_add_right size 2 |>.trans layout.room))
      have projection : full.rep = copy := by
        rw [copy_record,ordinary,bind_ok] at fullCall
        obtain ⟨_,_,call1⟩ := (bind_eq_ok ..).mp fullCall
        obtain ⟨_,_,call2⟩ := (bind_eq_ok ..).mp call1
        obtain ⟨_,_,call3⟩ := (bind_eq_ok ..).mp call2
        obtain ⟨_,_,call4⟩ := (bind_eq_ok ..).mp call3
        cases ok_injective call4
        rfl
      simp only [↓reduceIte,read,res.material,← res.fields.1,call,bind_ok,uncurry,query.astep.lists.allocated,spec_ok,
        fullCall,projection]
      exact WorldEnded.prepend (.granted (charge.layout layout.cells layout.start) ready passed rfl)
        space paid
    · simp only [↓reduceIte,read,res.material,← res.fields.1,call,bind_ok,uncurry,query.astep.lists.allocated,spec_ok]
      exact WorldEnded.prepend (.stopped pass (charge.layout layout.cells layout.start) stop rfl)
        space paid

/-- Only a finished operand can allocate an entry in the supplied table. -/
theorem RecordHost.checked_give (b : RecordHost host m live word entry place flag record row)
    {stride : Usize} (slots : SlotsAt Rep host m live stride)
    (here : live state prior) (paid : Passed m prior)
    (A : WorldEnsure.Open nodes c w R E W h ps) (hp : PlaceRep nodes h p ρ)
    (few : ps.length < bound) (layout : RecordLayout m place flag record row bound)
    (budget : ∀ i : Nat, ps[i]? = some ρ → W.finished.val[i]? = some true →
      ∀ src, W.table.records.val[i]? = some src → recSize src (R ρ) ≤ bound)
    {rr : ReadReps} {gs : List Place} (seen : ReadRepsRep nodes h rr gs R)
    (fresh : ρ ∉ gs) (len : gs.length < bound)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1)) :
    W.try_give_rep (ReadBuffer.Blanket host) p rr state ⦃ r =>
      ReadEnded m live prior (W.try_give_rep Lemma_irEvalQueryWorldReadBuffer p rr ()) r ⦄ := by
  rw [provide_eq]
  unfold eval.query.world.World.try_give_rep
  refine spec_bind (b.checked_operand here paid A hp few layout budget) ?_
  rintro ⟨result,next,out⟩ ⟨xs,space,answer⟩
  dsimp only at answer ⊢
  unfold ReadEnded
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,_⟩
  case inr =>
    simp only [uncurry,spec_ok]
    exact .stopped paid space stop rfl
  simp only [same,bind_ok,uncurry]
  cases result with
  | Err err =>
    cases err <;> simp only [bind_ok,
      uncurry,spec_ok] <;> exact .granted space active pass rfl
  | Ok src =>
    have hn : WfExprs nodes := by rw [← A.core.nodesEq]; exact A.core.wfCtx.1.1
    obtain ⟨ys,room,last,run⟩ := b.merge.give_read b.places slots b.width active pass hn A.wf
      seen hp fresh src len layout.room layout.cells layout.start layout.places bytes
    simp only [ReadBuffer.Blanket.provide]
    rcases run with ⟨dst,give,done,through,copy⟩ | ⟨reason,discard,give,stop⟩
    · simp only [give,bind_ok,uncurry,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
        copy,lift,spec_ok]
      exact .prepend (.granted room done through rfl) space paid
    · simp only [give,bind_ok,uncurry,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
        from_halt,spec_ok]
      exact .prepend (.stopped pass room stop rfl) space paid

end Lemma.Ir.Execution
