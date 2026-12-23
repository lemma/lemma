module
public import Proofs.Query.WalkAppStep
public import Proofs.Query.WalkRowStep

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure WorldStorage
open plan.occurrences.Direct.Insts QuerySearch Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot stride pair way : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec}
    {id : Usize} {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Link.PathsSpec

set_option maxHeartbeats 1000000 in
theorem WalkHost.walk_step (b : WalkHost host m live word entry place flag record slot stride pair way)
    (layout : WalkLayout m place flag record slot stride pair way bound)
    (here : live state prior) (paid : Passed m prior)
    {C : Caps} {ctx : eval.context.Ctx} (hw : Held C ctx W heap)
    (space : held W heap + (rowChildren C + 10) ≤ bound) (budget : ReadBudget W ps R bound)
(hS : Setup c c.ann) (hrep : c.Fits)
    (A : WorldEnsure.At nodes c (wide c) R E id.val π pi W heap ps) (hfit : WorldEnsure.Fit heap 16)
    (hnl : ¬ LeafW (c.widening c.ann) π) {wps : List Usize}
    (HW : WalksRep nodes heap ps W.ways (c.widening c.ann) W.walk_index W.walks.val wps)
    {k before : Usize} {P : Key} (hb : PathRep heap before.val P) (hmem : before ∈ wps)
    {s : eval.heap.Seg} {g : Segment} (hs : SegRep s g) (hT : RowsTyped c (P ++ [g]))
    {wk : eval.query.world.Walk} (hk : W.walks.val[k.val]? = some wk)
    (h : WalkRep nodes heap ps W.ways (c.widening c.ann) P wk) :
    eval.query.world.World.walk_step (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
      (steps.ApplicationBuffer.Blanket host) (eval.cells.FrameBuffer.Blanket host)
      (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      W heap k before s state ⦃ r => ReadEnded m live prior
        (W.walk_step Lemma_irEvalQueryWorldRecordBuffer directIds
          Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
          (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) heap k before s ()) r ⦄ := by
  have noChild : (do
      let old ← W.no_instances k
      ok (core.result.Result.Ok old,W,heap,state)) ⦃ r => ReadEnded m live prior (do
        let old ← W.no_instances k
        ok (.Ok old,W,heap,())) r ⦄ := by
    unfold ReadEnded eval.query.world.World.no_instances
    simp only [vec_index_ok hk,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  unfold eval.query.world.World.walk_step
  cases s with
  | Label u => exact noChild
  | Application u =>
    cases g <;> simp only [SegRep] at hs
    exact b.app_step layout here paid hw (by omega) budget hS hrep A (hfit.mono (by omega)) hnl hs hk h
  | Position u =>
    cases g with
    | label _ => simp only [SegRep] at hs
    | application _ => simp only [SegRep] at hs
    | position g =>
    simp only [SegRep] at hs
    cases hb with
    | nil hc =>
      simp only [given_index_cell heap before _ hc,bind_ok]
      exact noChild
    | @push _ o s1 P0 g1 hc hp0 hs1 =>
      simp only [given_index_cell heap before _ hc,bind_ok]
      cases s1 with
      | Application v | Position v => exact noChild
      | Label l =>
        cases g1 with
        | application _ => simp only [SegRep] at hs1
        | position _ => simp only [SegRep] at hs1
        | label ln =>
        simp only [SegRep] at hs1
        obtain ⟨hix,hlen,hwalks,habove⟩ := HW
        have hom := habove before hmem _ _ hc
        obtain ⟨r,get,hr⟩ := spec_imp_exists (ix_get hix o)
        simp only [get,bind_ok]
        cases r with
        | none => exact absurd hom hr
        | some ko =>
        dsimp only at hr ⊢
        have hkl : ko.val < W.walks.val.length := by
          rw [hlen]; exact (List.getElem?_eq_some_iff.mp hr).1
        have hko := List.getElem?_eq_getElem hkl
        obtain ⟨Q,hQ,hwk⟩ := hwalks _ _ _ hr hko
        obtain rfl : Q = P0 := Lists.pathFun hQ _ hp0
        rw [List.append_assoc] at hT
        exact b.row_step layout here paid hw space budget hS A hfit hnl hs1
          (fun I rs D m hi hD hm => hT Q ln g rfl I rs D m hi hD hm) hko hwk

end Lemma.Ir.Execution
