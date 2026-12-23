module

public import Proofs.Query.ComputeDefs
public import Proofs.Query.RuleFind
public import Proofs.Query.RuleLate
public import Proofs.Query.RecordSame

/-! **`World::elements`** (`world.rs`): the elements of the lists of the rep of a place, then the
elements and families of the places whose elements it takes on, rule by rule. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure
open plan.occurrences.Direct.Insts

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-- **`World::elements`**: the elements of the lists of the rep, and the elements and families of the
places whose value the place passes on (`elemSrcs`). -/
theorem elements_spec (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    (hfit : Fit heap 0) {rep : eval.query.table.Rep} {B : ARep} (hB : RepOf nodes heap rep B)
    (hex : Exact (Late.MayOut w π) B)
    {reads : eval.query.table.IdSet} {rd : List Place} (hr : PlacesOf ps reads (· ∈ rd))
    (hrd : ∀ ρ ∈ rd, Late.MayRead' w π ρ)
    (hpick : ¬ w.cut → ∀ l, π.expr.picksFrom? = some l → Late.MayBePresent w ⟨π.frame, l⟩ →
      ∀ e Ψ, Thunk.pending e Ψ ∈ (R ⟨π.frame, l⟩).elems →
        Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩))
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    eval.query.world.World.elements Lemma_irEvalQueryWorldProjectionBuffer Lemma_irEvalSteps_listsMapBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) W heap pi rep reads el () ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' => Fit r.2.2.1 64 ∧
        ElemsOf nodes r.2.2.1 ps' r.2.2.2.1
          (fun t => T0 t ∨ t ∈ elemsOfVals (listsOf B) ∨
            (∃ ρ ∈ elemSrcs w R π rd, t ∈ (R ρ).elems) ∨ t ∈ lateEls w R E π)
          (fun σ => F σ ∨ ∃ ρ ∈ elemSrcs w R π rd, σ ∈ (R ρ).families) ∧
        ElemUses w R π rd ∧
        (w.cut → ∀ ρ ∈ lateSrc w R π, InLater r.2.1 ps' ρ) ⦄ := by
  obtain ⟨D, hD, hDB⟩ := hB
  unfold eval.query.world.World.elements
  refine spec_bind (add_list_elements_spec A.known.wf hD hel.1) ?_
  rintro ⟨r1, heap1, el1, ⟨⟩⟩ hr1
  simp only [uncurry]
  cases r1 with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact (show h = .Stop .Index from hr1) ▸ rfl
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨hext, hwf1, hsm1, hfits, hfam, hels⟩ := hr1
  dsimp only at hext hwf1 hsm1 hfits hfam hels
  obtain ⟨M1, A1⟩ := A.grow hext hwf1 (hsm1 A.known.core.small)
  have hfit1 := hfits 1024 (by omega) (hfit.mono (by omega))
  have hel1 : ElemsOf nodes heap1 ps el1 (fun t => T0 t ∨ t ∈ elemsOfVals (listsOf B)) F :=
    ⟨hels.congr fun t => by rw [elemsOfVals_same hDB], hfam ▸ hel.2⟩
  -- the places passed on
  refine spec_bind (pass_elements_spec hS A1 hfit1 hr hrd hel1) ?_
  rintro ⟨r2, W2, heap2, el2, ⟨⟩⟩ ⟨hh, hr2⟩
  dsimp only at hh hr2
  subst hh
  simp only [uncurry]
  cases r2 with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    exact hr2.err.after M1
  | Ok _ =>
  simp only [bind_ok]
  obtain ⟨ps2, n2, M2, K2, hel2, hpass⟩ := hr2
  have A2 := A1.next M2 K2
  have M12 := M1.trans M2
  refine spec_bind (world_room_spec K2.core) ?_
  intro r3 hr3
  cases r3 with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    subst hr3
    rfl
  | Ok _ =>
  simp only [bind_ok]
  -- the members
  refine spec_bind (member_elements_spec hS A2 (hr3.1.mono (by omega)) (hr.mono M2.step.places) hrd
    hel2) ?_
  rintro ⟨r4, W4, heap4, el4, ⟨⟩⟩ hr4
  simp only [uncurry]
  cases r4 with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    exact hr4.err.after M12
  | Ok _ =>
  simp only [bind_ok]
  obtain ⟨ps4, n4, M4, K4, hfit4, hel4, hoper, hmember⟩ := hr4
  dsimp only at M4 K4 hfit4 hel4
  have A4 := A2.next M4 K4
  have M14 := M12.trans M4
  -- the picks
  refine spec_bind (picked_elements_spec hS A4 (hfit4.mono (by omega)) hpick hel4) ?_
  rintro ⟨r5, W5, heap5, el5, ⟨⟩⟩ ⟨hh, hr5⟩
  dsimp only at hh hr5
  subst hh
  simp only [uncurry]
  cases r5 with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    exact hr5.err.after M14
  | Ok _ =>
  simp only [bind_ok]
  obtain ⟨ps5, n5, M5, K5, hel5⟩ := hr5
  have A5 := A4.next M5 K5
  have M15 := M14.trans M5
  refine spec_bind (world_room_spec K5.core) ?_
  intro r6 hr6
  cases r6 with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    subst hr6
    rfl
  | Ok _ =>
  simp only [bind_ok]
  -- the first or the last element
  refine spec_bind (end_elements_spec hS A5 (hr6.1.mono (by omega)) hel5) ?_
  rintro ⟨r7, W7, heap7, el7, ⟨⟩⟩ hr7
  simp only [uncurry]
  cases r7 with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    exact hr7.err.after M15
  | Ok _ =>
  simp only [bind_ok]
  obtain ⟨ps7, n7, M7, K7, hfit7, hel7, hend⟩ := hr7
  dsimp only at M7 K7 hfit7 hel7
  have A7 := A5.next M7 K7
  have M17 := M15.trans M7
  -- the elements found
  refine spec_bind (find_elements_spec hS A7 hfit7 hel7) ?_
  rintro ⟨r8, W8, heap8, el8, ⟨⟩⟩ hr8
  simp only [uncurry]
  cases r8 with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    exact hr8.err.after M17
  | Ok _ =>
  simp only [bind_ok]
  obtain ⟨ps8, n8, M8, K8, hfit8, hel8, h3⟩ := hr8
  dsimp only at M8 K8 hfit8 hel8
  have hel8' := hel8.trans.trans.trans.trans.congr
    (src' := fun ρ => ρ ∈ elemSrcs w R π rd) fun ρ => by
      simp only [elemSrcs, List.mem_append, or_assoc]
  have A8 := A7.next M8 K8
  have M18 := M17.trans M8
  refine spec_bind (world_room_spec K8.core) ?_
  intro r9 hr9
  cases r9 with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    subst hr9
    rfl
  | Ok _ =>
  simp only [bind_ok]
  -- the elements read late
  refine spec_mono (late_elements_spec hS A8 hfit8 hel8') fun r h => (h.after M18).mono ?_
  rintro _ ps' ⟨h1, h2, hlate⟩
  refine ⟨h1, ?_, ?_, hlate⟩
  · exact ⟨h2.1.congr fun t => by simp only [or_assoc], h2.2⟩
  · refine ⟨hpass, hoper, hmember, hend, ?_, ?_⟩
    · intro l e v ts k t hx hn hm hts ht hpre
      obtain ⟨Φ, x⟩ := π
      dsimp only at hx
      subst hx
      exact (h3 l e v ts rfl hn hm hts k t ht hpre).1
    · intro l e v ts k x Ψ hx hn hm hts ht hpre hb
      obtain ⟨Φ, y⟩ := π
      dsimp only at hx
      subst hx
      exact (h3 l e v ts rfl hn hm hts k _ ht hpre).2 x Ψ rfl hb

end Lemma.Link.WorldEnsure
