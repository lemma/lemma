module

public import Proofs.Query.BodyNext
public import Proofs.Query.RustLists1EwSpec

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

theorem MergeHost.body_flags (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (site : lists.At) (id : Usize) (hn : WfExprs nodes) (hr : PlaceRep nodes h site.rho π)
    (hp : List.Forall₂ (PlaceRep nodes h) v.val πs)
    (hg : GatheredRep nodes h g a rs any)
    (few : rs.length + πs.length + 1 ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1)) (empty top fin values : Bool)
    (hw : WfHeap nodes h)
    (space : 6 * h.cells.val.length ≤ bound)
    (none : empty = true → post (.Ok (),h,g,more))
    (all : empty = false → top = true → (do
      let rep ← Lemma.Link.QueryLists.directTop
      let dst ← Lemma.Link.QueryLists.directJoinRep g rep
      let first ← Lemma.Link.QueryLists.directRead dst site.rho
      let out ← Lemma.Link.QueryLists.directReadPlaces first v
      ok (core.result.Result.Ok (),h,out,more)) ⦃ post ⦄)
    (next : empty = false → top = false → ∀ dst t prior' A any',
      live t prior' → Passed m prior' → GatheredRep nodes h dst A rs any' →
      (if fin then do
          let rep ← Lemma.Link.QueryLists.directFinal
          Lemma.Link.QueryLists.directJoinRep g rep
        else ok g) = ok dst →
      bodyNext host h site id v dst more fin values t ⦃ BodyEnded m live prior' post ⦄) :
    bodyBranch host h site id v g more empty top fin values state
      ⦃ BodyEnded m live prior post ⦄ := by
  unfold bodyBranch
  cases empty
  case true => exact (spec_ok _).mpr (BodyEnded.now here paid (none rfl))
  cases top
  case true =>
    simp only [Bool.true_or,Bool.false_eq_true,↓reduceIte]
    refine b.body_flag (h := h) (g := g) (more := more) true width here paid start
      (by intros; rfl) ?_
    intro rep t xs active grants direct
    change Lemma.Link.QueryLists.directTop = ok rep at direct
    have hr' := top_rep_spec nodes h
    rw [direct,spec_ok] at hr'
    refine b.body_join (more := more) width active grants hw hg hr' space room cells start
      (by intros; rfl) ?_
    intro dst u ys A ready pass valid join
    have ordinary := all rfl rfl
    rw [direct,bind_ok,join,bind_ok] at ordinary
    exact b.body_finish slots width ready pass hn hw hr hp valid few room cells start bytes ordinary
  cases fin
  · exact next rfl rfl g state prior a any here paid hg rfl
  · simp only [Bool.false_or,Bool.false_eq_true,↓reduceIte]
    refine b.body_flag (h := h) (g := g) (more := more) false width here paid start
      (by intros; rfl) ?_
    intro rep t xs active grants direct
    change Lemma.Link.QueryLists.directFinal = ok rep at direct
    have hr' := final_rep_spec nodes h
    rw [direct,spec_ok] at hr'
    refine b.body_join (more := more) width active grants hw hg hr' space room cells start
      (by intros; rfl) ?_
    intro dst u ys A ready pass valid join
    exact next rfl rfl dst u _ A true ready pass valid (by simp only [↓reduceIte,direct,bind_ok,join])

end Lemma.Ir.Execution
