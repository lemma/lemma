module

public import Proofs.Query.BodyValue
public import Proofs.Query.SearchChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {h : heap.Heap} {a : ARep} {rs πs : List Place}
    {any : Bool} {v : Slice outcome.Place} {g : Gathered}

variable {post : BodyPostcondition} {more : MorePlaces} {rho : outcome.Place} {π : Place}

open WorldEnsure QueryDepthW

variable {w : Late.World} {A : Annotations} {look : Look} {target : outcome.Place}
    {seen : List Place} {R : Place → ARec} {τ : Place} {fixed : List outcome.Entry} {F : List Entry}

/-- A search for values starts with the list memoized. It cannot suspend on
    another missing input once the earlier body scan succeeded. -/
def bodyRun (host : storage.Storage M) (h : heap.Heap) (look : Look) (target rho : outcome.Place)
    (ps : Slice outcome.Place) (g : Gathered) (fin : Bool) (fixed : Slice outcome.Entry)
    (more : MorePlaces) (state : M) : Result (BodyReturn M) := do
  let (r,dst,_,t) ← try_search (SearchBuffer.Blanket host) (SearchStep.Blanket host)
    h look target .Values fixed (alloc.vec.Vec.new outcome.Place) state
  match r with
  | .Err (.Need _) => fail .panic
  | .Err (.Stop reason) => ok (.Err (.Stop reason),dst,g,more,t)
  | .Ok hits => bodyValue host dst rho ps g fin hits more t

def bodyAnswer (rho : outcome.Place) (ps : Slice outcome.Place) (g : Gathered) (fin : Bool)
    (more : MorePlaces) (r : core.result.Result Gathered query.table.Halt) (dst : heap.Heap) :
    Result (core.result.Result Unit query.table.Halt × heap.Heap × Gathered × MorePlaces) := do
  match r with
  | .Err (.Need _) => fail .panic
  | .Err (.Stop reason) => ok (.Err (.Stop reason),dst,g,more)
  | .Ok hits =>
    let (joined,gives) ← if hits.any then do
        let merged ← Lemma.Link.QueryLists.directJoinRep g hits.rep
        ok (merged,true)
      else ok (g,fin)
    if gives then
      let first ← Lemma.Link.QueryLists.directRead joined rho
      let out ← Lemma.Link.QueryLists.directReadPlaces first ps
      ok (.Ok (),dst,out,more)
    else ok (.Ok (),dst,joined,more)

theorem MergeHost.body_run (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (paid : Passed m prior)
    (hn : WfExprs nodes) (hr : PlaceRep nodes h rho π)
    (hp : List.Forall₂ (PlaceRep nodes h) v.val πs)
    (hg : GatheredRep nodes h g a rs any)
    (few : rs.length + πs.length + 1 ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1)) (fin : Bool)
    (S : SearchAt w A look h seen R target τ .Values fixed F)
    (same : nodes = look.ctx.program.exprs.nodes.val)
    (space : ∀ dst, (∀ κ, Lemma.Size.NodeGrow S.loop look target κ →
        Lemma.Size.Grew S.loop.heap0 (Lemma.Size.treeCost S.loop κ) dst) →
        6 * dst.cells.val.length ≤ bound)
    (src : Slice outcome.Entry)
    (search : try_search (SearchBuffer.Blanket host) (SearchStep.Blanket host)
        h look target .Values src (alloc.vec.Vec.new outcome.Place) state
        ⦃ MatchedSearch m live prior S.loop look target (alloc.vec.Vec.new outcome.Place) .Values src ⦄)
    (ordinary : ∀ r dst ms,
        directSearch h look target .Values src (alloc.vec.Vec.new outcome.Place) = ok (r,dst,ms) →
        SearchPost S.loop (alloc.vec.Vec.new outcome.Place) (r,dst,ms) →
        bodyAnswer rho v g fin more r dst ⦃ post ⦄) :
    bodyRun host h look target rho v g fin src more state ⦃ BodyEnded m live prior post ⦄ := by
  subst nodes
  unfold bodyRun
  refine spec_bind search ?_
  rintro ⟨r,dst,ms,t⟩ ⟨xs,ax,done⟩
  rcases done with ⟨active,grants,replay,grow,sem⟩ | ⟨reason,rfl,stop,_⟩
  · have call : directSearch h look target .Values src (alloc.vec.Vec.new outcome.Place) =
        ok (r,dst,ms) := by
      unfold directSearch
      change try_search _ _ h look target .Values src _ () = _ at replay
      rw [replay,bind_ok]
      rfl
    have answer := ordinary _ _ _ call sem
    refine spec_mono (P₀ := BodyEnded m live (prior ++ xs) post) ?_ fun _ result =>
      result.prepend ax paid
    cases r with
    | Err reason =>
      cases reason with
      | Need p =>
        simp only [bodyAnswer,spec_fail] at answer
      | Stop reason =>
        rw [bodyAnswer,spec_ok] at answer
        exact (spec_ok _).mpr (BodyEnded.now active grants answer)
    | Ok hits =>
      obtain ⟨kept,_,⟨_,B,_,rep,_⟩,_⟩ := S.ok sem
      have places := hp.imp fun _ _ pr => placeRep_mono (nodesMono_refl _) kept.1 pr
      exact b.body_value slots width active grants hn kept.2.1
        (placeRep_mono (nodesMono_refl _) kept.1 hr) places (gatheredRep_mono kept.1 hg)
        rep.1 (space dst (grow hits rfl)) few room cells start bytes fin answer
  · exact (spec_ok _).mpr (BodyEnded.refused ax paid stop)

end Lemma.Ir.Execution
