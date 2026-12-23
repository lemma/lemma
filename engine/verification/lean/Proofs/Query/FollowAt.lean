module
public import Proofs.Query.NamedChecked
public import Proofs.Query.SizeNamed

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Size

open Lemma.eval Lemma.Machine Lemma.Ir Lemma.Ir.Execution PlanRoom WorldEnsure
open QueryDepthW QueryDepthW.Family RecordJoin

variable {M : Type} {host : storage.Storage M} {m : Ir.Execution.Machine}
    {live : M → List Event → Prop} {state : M} {prior : List Event}
    {c : Ctx} {w₀ : World} {S : Start} {P I N W L K bound : Nat}
    {nodes : List ir.program.Node} {R E : Place → ARec} {id : Usize}
    {pi : outcome.Place} {wd : eval.query.world.World} {h : heap.Heap} {ps : List Place}

/-- Charge only the memo entries still to be reached, using the same
place and width bounds as the direct computation. -/
theorem follow_at (b : PathStorage host m live (wide c) c.ann bound P)
    (hS : Stage c (wide c)) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hs : Seen (wide c) w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K)
    {Φ : Frame} {lu rvu : Usize} {fb : Option Expr} {D : Definition} {member : MemberDecl}
    {rv : ReqVal}
    (A : At nodes c (wide c) R E id.val ⟨Φ,.given lu.val fb⟩ pi wd h ps)
    (free : Φ.instance.argument lu.val = none)
    (rep : ReqValRep wd.ctx.request.values.val h rvu.val rv)
    (lookup : c.req (Φ.keyOf lu.val) = some rv)
    (defn : c.prog.definitions[Φ.instance.definition]? = some D)
    (decl : D.member lu.val = some member)
    (supply : rv.cost ≤ bound)
    (space : h.cells.val.length + 3 * c.requestPaths + 1 +
      (P + 1 - wd.met.entries.val.length) * metLen W K ≤ bound)
    (weight : W * (c.prog.maxKey + 1) ≤ bound)
    (active : ScanActive m live prior state) :
    paths.try_follow_alone (stacks.VisitBuffer.Blanket host) (paths.PathBuffer.Blanket host)
      (plan.typing.Slot.Blanket given.KnownPath host) (plan.typing.Slot.Blanket paths.Found host)
      (steps.ApplicationBuffer.Blanket host) (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket outcome.Place host) (context.DimensionBuffer.Blanket host)
      (plan.typing.Slot.Blanket Usize host) (context.SearchBuffer.Blanket host)
      wd.ctx h wd.named wd.met pi (lu,rvu) state ⦃ r =>
        (paths.follow_alone wd.ctx h wd.named wd.met pi (lu,rvu) =
          ok (r.1,r.2.1,r.2.2.1,r.2.2.2.1) ∧ ScanActive m live prior r.2.2.2.2) ∨
        ∃ reason, r.1 = .Err reason ∧ ScanDenied m prior r.2.2.2.2 reason ⦄ := by
  obtain ⟨-,env,input,es,met,inv⟩ := A.follow_input hS hrep hδ rfl free rep lookup defn decl
  refine checked_follow_alone b env met inv
    (QueryGraph.ctxAgree_of (A.ctxRep hS) A.known.core.wfCtx hS.setup)
    input (met_cost hs B) (met_max hs B) supply ?_ ?_ active
  · rw [← met.rep.1.length_eq]
    exact space
  · intro π o _ ho hg hr
    have hm := hs.made (rooted_made hs hg hr)
    have len := (B.width (es := []) (rs := []) (o := o) hm
      ⟨by simp, by simp, by simp, by simp⟩ (by rw [hs.ctx]; exact ho.2.2 _)).2
    exact (Nat.mul_le_mul_right _ len).trans weight

end Lemma.Size
