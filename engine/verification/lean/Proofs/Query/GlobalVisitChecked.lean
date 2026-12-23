module
public import Proofs.Query.GlobalSizesChecked
public import Proofs.Query.GlobalAppLoop
public import Proofs.Query.GlobalRowLoop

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

open Globals

/-- The state after scanning a definition includes every successful row copy.
    The member count is taken from the very definition reached by this instance. -/
theorem WalkHost.row_scan (b : WalkHost host m live word entry place flag record slot stride pair way)
    (here : live state prior) (paid : Passed m prior)
    (hS : Setup c c.ann) (hrep : c.Fits)
    (A : WorldEnsure.At nodes c (wide c) R E id.val π pi W heap ps)
    (hnl : ¬ LeafW (c.widening c.ann) π) {P : Key} {I : Instance}
    {rs : List Place} (hi : AInstanceAt (c.widening c.ann) P I rs)
    {i sd : Usize} (hI : InstanceRep nodes heap i.val I) (hsd : sd.val = I.definition)
    {D : Definition} (hD : c.prog.definitions[I.definition]? = some D)
    {d l : Nat} {leads : Slice Bool} (hL : LeadsOk c d l leads.val)
    {mine : IdSet} {T : Place → Prop} (hm : PlacesOf ps mine T)
    {C : Caps} {ctx : context.Ctx} (hw : Held C ctx W heap)
    (budget : ReadBudget W ps R bound) (layout : WalkLayout m place flag record slot stride pair way bound)
    (space : held W heap + globalRows C ≤ bound) :
    W.global_member_rows (RoundBuffer.Blanket host) heap i sd leads mine state ⦃ r =>
      VisitEnded m live prior (W.global_member_rows Lemma_irEvalQueryWorldRoundBuffer
        heap i sd leads mine ()) r ⦄ := by
  obtain ⟨count,run,hc⟩ := spec_imp_exists (member_count_spec (A.env (stage_wide hS)).agree.prog
    sd (D := D) (by rwa [hsd]))
  have cap := post_iff.mp (eval_query_world_member_count hw.cap sd) _ run
  have cost : count.val * (rowChildren C + 8) ≤ globalRows C := Nat.mul_le_mul_right _ cap
  simp only [eval.query.world.World.global_member_rows,run,bind_ok]
  exact b.member_rows here paid hS hrep A hnl hi hI hD hL hm hw budget layout hc 0#usize
    (alloc.vec.Vec.new _) (by simp; omega) (by simp; omega)

/-- The application index belongs to the context used to initialise this world. -/
theorem WalkHost.app_scan (b : WalkHost host m live word entry place flag record slot stride pair way)
    (here : live state prior) (paid : Passed m prior)
    (hS : Setup c c.ann) (hrep : c.Fits)
    (A : WorldEnsure.At nodes c (wide c) R E id.val π pi W heap ps)
    (hnl : ¬ LeafW (c.widening c.ann) π) {P : Key} {I : Instance}
    {rs : List Place} (hi : AInstanceAt (c.widening c.ann) P I rs)
    {s : eval.query.world.Reached} (hs : InstanceRep nodes heap s.«instance».val I)
    (hr : PlacesOf ps s.reads fun _ => False) {sd : Usize} (hsd : sd.val = I.definition)
    {d l : Nat} {leads : Slice Bool} (hL : LeadsOk c d l leads.val)
    {C : Caps} {ctx : context.Ctx} (hw : Held C ctx W heap)
    (budget : ReadBudget W ps R bound) (layout : WalkLayout m place flag record slot stride pair way bound)
    (space : held W heap + globalApps C ≤ bound) :
    W.global_apps (RoundBuffer.Blanket host) heap sd s leads (alloc.vec.Vec.new _) state ⦃ r =>
      VisitEnded m live prior (W.global_apps Lemma_irEvalQueryWorldRoundBuffer
        heap sd s leads (alloc.vec.Vec.new _) ()) r ⦄ := by
  have eq := hw.same
  subst ctx
  have cost : W.ctx.tables.application_of.entries.val.length * (C.insts + 4) ≤ globalApps C :=
    Nat.mul_le_mul_right _ hw.cap.apps
  exact b.applications here paid hS hrep A hnl hi hs hr hsd hL hw budget layout 0#usize
    (alloc.vec.Vec.new _) (by simp; omega) (by simp; omega)

end Lemma.Ir.Execution
