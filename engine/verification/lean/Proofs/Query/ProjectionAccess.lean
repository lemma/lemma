module
public import Proofs.Query.ProjectionMember
public import Proofs.Query.SizeLate

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage QueryTable WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record Lemma.Link.Lists eval.query.astep

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {pi : outcome.Place} {π : Place}
    {R E : Place → ARec} {id : Usize}

/-- The extra cell is the possible row. Per visited instance, at most
    one frame and one place are added to the retained state. -/
structure ProjectionLayout (m : Machine) (place flag record slot : Usize)
    (w : Late.World) (c : Ctx) (π : Place) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (R E : Place → ARec) (bound : Nat) : Prop where
  arrays : RecordLayout m place flag record slot bound
  items : 65536 * 8 < 2 ^ (m.bits - 1)
  room : 6 * (Size.held W heap + 1 + 2 * heap.cells.val.length) ≤ bound
  copies : ReadBudget W ps R bound
  previous : LateBudget W E (Near w c.ann π) bound

def ProjectionReady (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (C : Size.Caps) (ctx : eval.context.Ctx) (initial : Nat)
    (t : eval.query.world.World) (h : eval.heap.Heap) (k : Nat) (s : M) : Prop :=
  ScanActive m live prior s ∧ Size.Held C ctx t h ∧ Size.held t h ≤ initial + 1 + 2 * k

theorem RecordHost.projection_access (b : RecordHost host m live word entry place flag record slot)
    (runtime : StrictHost host m live) (hS : Stage c w)
    (A : WorldEnsure.At nodes c w R E id.val π pi W heap ps)
    (layout : ProjectionLayout m place flag record slot w c π W heap ps R E bound)
    (C : Size.Caps) (ctx : eval.context.Ctx) (prior : List Event) :
    ProjectionAccess (ProjectionBuffer.Blanket host)
      (ProjectionReady m live prior C ctx (Size.held W heap)) (ScanActive m live prior)
      (ScanDenied m prior ()) nodes c w R E id π pi W heap ps := by
  refine ⟨fun ready => ready.1,?_⟩
  intro t h k state qs n j l row J ln a T S ready lt move atRow cut inst label path near below
    acc result out dst next direct
  obtain ⟨⟨xs,cx,active,pass⟩,held,size⟩ := ready
  have room := layout.room
  have qlen : t.table.places.val.length = qs.length := atRow.known.core.table.1.length_eq
  have sum : h.cells.val.length + qs.length ≤ Size.held t h := by
    unfold Size.held
    omega
  refine spec_mono (b.checked_project_member runtime hS atRow cut inst label path near below
    acc active pass (by omega) layout.arrays layout.items (by omega) (by omega)
    (layout.copies.move A.known.core move) (layout.previous.move move)) ?_
  rintro ⟨r,t1,h1,a1,s1⟩ ⟨ys,cy,ans⟩
  dsimp only at ans ⊢
  rcases ans with ⟨live1,pass1,same⟩ | ⟨reason,rfl,stop,-⟩
  · simp only [direct,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl,rfl,rfl⟩ := same
    have grow := (Size.eval_query_world_World_project_member held j l row a).out direct
    obtain ⟨⟨-,fit⟩,-⟩ := grow
    exact .inl ⟨rfl,rfl,rfl,rfl,ScanActive.extend cx ⟨ys,cy,live1,pass1⟩,
      fit.caps,by have cap := fit.size; dsimp only at cap; omega⟩
  · exact .inr ⟨reason,rfl,ScanDenied.extend cx ⟨ys,cy,stop⟩⟩

end Lemma.Ir.Execution
