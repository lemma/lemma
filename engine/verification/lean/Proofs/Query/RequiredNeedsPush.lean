module

public import Proofs.Query.RequiredForm
public import Proofs.Query.DirectCompute
public import Proofs.Query.Contract
public import Proofs.Plan.OccParts
import all Aeneas.Data.List.List

/-! Pushing dependencies for the `required` solver. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.RequiredLoop
open plan.occurrences.Direct.Insts

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Link.Lists
open Lemma.Ir.RequiredRule Lemma.Ir.Possible
open Lemma.Link.QueryRequired (KSet)
open Lemma.Link.WorldId (from_err getElem?_rep_false)

variable {collect : Bool} {Z : Option Sizes} {nodes : List ir.program.Node} {c : Ctx} {dp : Option Nat} {S S0 : Place → Set Key}
  {ms ms' : eval.query.machine.Requireds} {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
  {ps ps' : List Place} {π₀ : Place}

/-! ## `push_needs` -/

/-- The ids `stack`, the top last, stand for the places `st`, the top first. -/
abbrev Ids (ps : List Place) (stack : alloc.vec.Vec Usize) (st : List Place) : Prop :=
  List.Forall₂ (fun (id : Usize) π => ps[id.val]? = some π) stack.val.reverse st

theorem Ids.mono {stack : alloc.vec.Vec Usize} {st : List Place} (h : Ids ps stack st)
    (hp : ps <+: ps') : Ids ps' stack st := h.imp fun _ _ h => QueryWays.pre_get hp h

theorem Ids.push {stack stack' : alloc.vec.Vec Usize} {st : List Place} (h : Ids ps stack st)
    {id : Usize} {π : Place} (hi : ps[id.val]? = some π) (hs : stack'.val = stack.val ++ [id]) :
    Ids ps stack' (π :: st) := by
  unfold Ids
  rw [hs, List.reverse_append]
  exact .cons hi h

/-- **`push_needs`**: the places needed are on top of the stack, `q` first. -/
theorem push_needs_spec (hW : WState Z nodes c dp W heap ps) {q : eval.outcome.Place}
    {more : Slice eval.outcome.Place} {σ : Place} {σs st : List Place}
    (hq : PlaceRep nodes heap q σ) (hm : List.Forall₂ (PlaceRep nodes heap) more.val σs)
    {stack : alloc.vec.Vec Usize} (hs : Ids ps stack st)
    (hroom : stack.val.length + more.val.length + 1 ≤ Usize.max) :
    eval.query.machine.try_push_needs Lemma_irEvalQueryMachineRequiredBuffer W q more stack () ⦃ r => match r.1 with
      | .Ok _ => ∃ ps', WState Z nodes c dp r.2.1 heap ps' ∧ HStep nodes W heap ps r.2.1 heap ps' ∧
          Ids ps' r.2.2.1 (σ :: (σs ++ st))
      | .Err s => s = .Index ⦄ := by
  have hlen : more.val.length = σs.length := hm.length_eq
  unfold eval.query.machine.try_push_needs eval.query.machine.try_push_needs_loop
  apply loop.spec_decr_nat (measure := fun x => x.2.2.2.val)
    (inv := fun x => x.2.2.2.val ≤ σs.length ∧
      x.2.1.val.length + x.2.2.2.val = stack.val.length + σs.length ∧
      ∃ ps', WState Z nodes c dp x.1 heap ps' ∧ HStep nodes W heap ps x.1 heap ps' ∧
        Ids ps' x.2.1 (σs.drop x.2.2.2.val ++ st))
  · rintro ⟨W1, st1, ⟨⟩, k⟩ ⟨hk, hl, ps1, hW1, hst1, hi1⟩
    dsimp only at hk hl hW1 hst1 hi1 ⊢
    unfold eval.query.machine.try_push_needs_loop.body
    by_cases hpos : k > 0#usize
    · simp only [hpos, ↓reduceIte]
      have hk0 : 0 < k.val := by scalar_tac
      obtain ⟨k1, hk1, hk1v⟩ := spec_imp_exists (Usize.sub_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1' : k1.val + 1 = k.val := by
        have : k1.val = k.val - 1 := by simpa using hk1v.1
        omega
      rw [hk1, bind_ok]
      have hj : k1.val < σs.length := by omega
      obtain ⟨p, hp, hpr⟩ := Lemma.Link.forall₂_getElem?' hm (List.getElem?_eq_getElem hj)
      rw [slice_index_ok hp, bind_ok]
      obtain ⟨⟨r, W2⟩, idcall, ps2, hW2, hst2, hr⟩ := spec_imp_exists (id_spec hW1 hpr)
      erw [WorldStorage.try_id_eq, idcall, bind_ok]
      dsimp only at hW2 hst2 hr
      simp only [uncurry, bind_ok]
      cases r with
      | Err s =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
        exact hr
      | Ok id =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨st2, push, hst2v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec st1 id (by omega))
        erw [Lemma_irPlanTypingSlot.store, push, bind_ok]
        simp only [uncurry, bind_ok]
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, by rw [hst2v, List.length_append]; simp; omega, ps2, hW2, hst1.trans hst2, ?_⟩,
          by omega⟩
        rw [List.drop_eq_getElem_cons hj, hk1']
        exact (hi1.mono hst2.places).push hr hst2v
    · simp only [hpos, ↓reduceIte]
      have hk0 : k.val = 0 := by scalar_tac
      obtain ⟨⟨r, W2⟩, idcall, ps2, hW2, hst2, hr⟩ := spec_imp_exists (id_spec hW1 hq)
      erw [WorldStorage.try_id_eq, idcall, bind_ok]
      dsimp only at hW2 hst2 hr
      simp only [uncurry, bind_ok]
      cases r with
      | Err s =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
        exact hr
      | Ok id =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨st2, push, hst2v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec st1 id (by omega))
        erw [Lemma_irPlanTypingSlot.store, push, bind_ok]
        simp only [uncurry, bind_ok]
        rw [spec_ok]
        rw [hk0, List.drop_zero] at hi1
        exact ⟨ps2, hW2, hst1.trans hst2, (hi1.mono hst2.places).push hr hst2v⟩
  · refine ⟨by simp [hlen], by simp [hlen], ps, hW, hstep_refl hW.wf, ?_⟩
    have : (Slice.len more).val = σs.length := by simp [hlen]
    rw [this, List.drop_length]
    exact hs

end Lemma.Link.RequiredLoop
