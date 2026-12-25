module
public import Proofs.Query.RequiredHold

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable RequiredLoop
open query.machine plan.occurrences.Direct.Insts WorldStorage
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.RequiredRule Lemma.Ir.Possible

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row stride : Usize}
    {bound : Nat} {ms : Requireds} {Z : Option Sizes} {nodes : List ir.program.Node}
    {c : Ctx} {dp : Option Nat} {S : Place → Set Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

def directGet (ms : Requireds) (W : eval.query.world.World) (p : eval.outcome.Place) :
    Result (core.result.Result KeySet Halt × Requireds) := do
  let (r,t,_) ← ms.try_get QueryTable.directIds (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) W p ()
  ok (r,t)

set_option maxHeartbeats 1400000 in
/-- A missing place requests its dependency without allocating. For a known
    place charge padding first and copy the key set only if it can be read. -/
theorem RecordHost.required_get (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (keys : SlotsAt KeySet host m live stride) (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (T : St Z nodes c dp S ms W heap ps)
    {p : eval.outcome.Place} {ρ : Place} (hp : PlaceRep nodes heap p ρ)
    (hw : Wait ms ps ρ → AtRow ρ) (places : ps.length ≤ bound)
    (cells : heap.cells.val.length ≤ bound) (active : live state prior) (pass : Passed m prior) :
    ms.try_get (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
      (plan.typing.Slot.Blanket _ host) W p state ⦃ r =>
        WorldEnded m live prior Halt.Stop (directGet ms W p) (r.1,r.2.1,r.2.2) ⦄ := by
  obtain ⟨index,get,_,yes⟩ := spec_imp_exists
    (placeTable_id_of_spec T.world.exprs T.world.wf T.world.table hp)
  unfold directGet Requireds.try_get
  rw [get,bind_ok,bind_ok]
  cases index with
  | none =>
    simp only [uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using active) (by simpa using pass) rfl
  | some i =>
  have hr := (yes i rfl).1
  have inside := (List.getElem?_eq_some_iff.mp hr).1
  have inv := T.requireds
  obtain ⟨⟨r,t,s⟩,call,xs,ax,out⟩ := spec_imp_exists
    (b.required_hold layout keys bytes inv.finishedLen inv.waitingLen inv.possibleLen inv.reliedLen
      (i := i) (inside.trans_le places) active pass)
  simp only [call,uncurry,bind_ok]
  rcases out with ⟨here,paid,direct⟩ | ⟨reason,err,stop,_⟩
  case inr =>
    change r = .Err reason at err
    subst r
    rw [spec_ok]
    exact .stopped pass ax stop rfl
  obtain ⟨⟨res,ms1,⟨⟩⟩,run,ok,M1,pad,lt⟩ :=
    spec_imp_exists (try_hold_spec inv T.world.room i inside)
  dsimp only at ok M1 pad lt here paid
  subst res
  simp only [directHold,run,uncurry,bind_ok,Result.ok.injEq,Prod.mk.injEq] at direct
  obtain ⟨rfl,rfl⟩ := direct
  simp only [run,uncurry,bind_ok]
  refine WorldEnded.after_writes ax pass ?_
  obtain ⟨done,hd⟩ : ∃ d, ms1.finished.val[i.val]? = some d :=
    ⟨_,List.getElem?_eq_getElem (by rw [M1.finishedLen]; exact lt)⟩
  obtain ⟨ks,hk⟩ : ∃ k, ms1.sets.val[i.val]? = some k := ⟨_,List.getElem?_eq_getElem lt⟩
  have tracked := M1.sets i.val ρ ks hr hk
  have copy := b.merge.required_copy b.width tracked cells layout.room here paid
  simp only [vec_index_ok hd,bind_ok]
  cases done
  case false =>
    obtain ⟨wait,hw1⟩ : ∃ w, ms1.waiting.val[i.val]? = some w :=
      ⟨_,List.getElem?_eq_getElem (by rw [M1.waitingLen]; exact lt)⟩
    simp only [Bool.false_eq_true,↓reduceIte,vec_index_ok hw1,bind_ok]
    cases wait
    case false =>
      simp only [Bool.false_eq_true,↓reduceIte,uncurry,bind_ok,spec_ok]
      exact .granted (writes := []) (by simp [Addressable]) (by simpa using here) (by simpa using paid) rfl
    have step : Stp nodes ms W heap ps ms1 W heap ps := ⟨hstep_refl T.world.wf,pad⟩
    have row := hw ((step.wait T ρ).mp ⟨i.val,hr,hw1⟩)
    obtain ⟨bit,hb⟩ : ∃ b, ms1.relied.val[i.val]? = some b :=
      ⟨_,List.getElem?_eq_getElem (by rw [M1.reliedLen]; exact lt)⟩
    simp only [↓reduceIte,vec_index_ok (M1.possible i.val ρ hr hw1 row),bind_ok,
      vec_index_mut_ok hb,uncurry]
    obtain ⟨ys,bill,next,answer⟩ := copy
    have fits := bill.layout layout.cells layout.start
    rcases answer with ⟨dst,write,last,pay,same⟩ | ⟨reason,write,stop⟩
    · simp only [vec_index_ok hk,write,same,uncurry,bind_ok,spec_ok]
      exact .granted fits last pay rfl
    · simp only [vec_index_ok hk,write,uncurry,bind_ok,spec_ok]
      exact .stopped paid fits stop rfl
  obtain ⟨ys,bill,next,answer⟩ := copy
  have fits := bill.layout layout.cells layout.start
  rcases answer with ⟨dst,write,last,pay,same⟩ | ⟨reason,write,stop⟩
  · simp only [↓reduceIte,vec_index_ok hk,write,same,uncurry,bind_ok,spec_ok]
    exact .granted fits last pay rfl
  · simp only [↓reduceIte,vec_index_ok hk,write,uncurry,bind_ok,spec_ok]
    exact .stopped paid fits stop rfl

end Lemma.Ir.Execution
