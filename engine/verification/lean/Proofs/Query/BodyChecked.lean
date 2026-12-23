module

public import Proofs.Query.BodyScan
public import Proofs.Query.RowFrameWrites
public import Proofs.Machine.Env

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.Lists
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {place word entry stride cell header thunk flag item : Usize}
    {bound : Nat} {h : heap.Heap} {w : Late.World} {A : Annotations} {a : lists.At}
    {R : Place → ARec} {seen rs : List Place} {Φ : Ir.Frame} {x l e : Expr} {vI eI : Usize}
    {v : Value} {ts : List Thunk} {g : Gathered} {Ag : ARep} {any : Bool}
    {T : Outcome → Prop}

set_option maxHeartbeats 800000 in
/-- Row slots, queued misses, optional search and result writes follow one host history. -/
theorem MergeHost.checked_elementwise (b : MergeHost host m live word entry)
    (rows : Collector Usize host m live heap.Heap.ids cell word header thunk 8)
    (fresh : FreshHost outcome.Place host m live place)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (P : ListAt w A a h seen R Φ x l vI v ts) (hX : EwX x l e)
    (he : ExprRep a.look.ctx.program.exprs.nodes.val eI.val e)
    (hg : GatheredRep a.look.ctx.program.exprs.nodes.val h g Ag rs any) (hAg : Exact (Clo T) Ag)
    (more : MorePlaces) (hmore : more.val.length + ts.length ≤ bound)
    (few : rs.length + ts.length + 1 ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1))
    (thunks : ts.length * thunk.val < 2 ^ (m.bits - 1))
    (space : 6 * (h.cells.val.length + 3 * ts.length) ≤ bound)
    (search : BodySpace host m live bound w A a h seen R Φ x l vI v eI) :
    lists.try_elementwise (steps_lists.MapBuffer.Blanket host) (SearchBuffer.Blanket host)
        (SearchStep.Blanket host) h a vI eI g more state ⦃ BodyEnded m live prior
        (fun r => Lemma.Size.directEw h a vI eI g more = ok r ∧
        OverPost a.look.ctx.program.exprs.nodes.val w A h seen ⟨Φ,x⟩ rs T more r) ⦄ := by
  have hn := P.reps.env.wf.1.1
  have hw := P.reps.env.wf.2.2.1
  have fit : ∀ n ≤ bound, n * place.val < 2 ^ (m.bits - 1) :=
    fun n le => Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ le) bytes
  rw [body_branch]
  refine spec_bind (rows.checked_element_places fresh width here paid hw hn P.room (p := a.place)
    P.place.rep.1 P.place.rep.2 he P.val P.elems
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 96 (by omega)) cells) items thunks (fit _ (by omega))) ?_
  rintro ⟨out,h1,t⟩ ⟨xs,ax,step⟩
  rcases step with ⟨active,grants,tv,pv,eq,hep,grow,_,positions⟩ | ⟨reason,eq,_,_,stop,_⟩
  case inr =>
    cases eq
    exact (spec_ok _).mpr (BodyEnded.refused ax paid stop)
  cases eq
  have len := elementPlaces_length (Φ := Φ) (cond := e) x ts
  have ps : List.Forall₂ (PlaceRep a.look.ctx.program.exprs.nodes.val h1)
      (alloc.vec.Vec.deref pv).val (elementPlaces x Φ ts e) := by rw [deref_val]; exact positions
  have read := readRepsRep_mono grow.1 P.reps.reps
  refine spec_bind (slots.body_order width active grants hn grow.2.1 read ps more (by omega)
    (fit _ (by omega))) ?_
  rintro ⟨res,m1,u⟩ ⟨ys,ay,ordered⟩
  refine spec_mono (P₀ := BodyEnded m live (prior ++ xs) _) ?_ fun _ done => done.prepend ax paid
  rcases ordered with ⟨ready,pass,hne⟩ | ⟨reason,eq,stop⟩
  case inr =>
    cases eq
    exact (spec_ok _).mpr (BodyEnded.refused ay grants stop)
  refine spec_mono (P₀ := BodyEnded m live (prior ++ xs ++ ys) _) ?_ fun _ done => done.prepend ay grants
  have direct := retain_answer <| elementwise_spec P hX he hg hAg (more := more) (by omega) (by omega)
  rw (occs := .pos [1]) [body_direct] at direct
  dsimp only at hep hne
  simp only [bodyAfter,hep,uncurry,hne,bind_ok] at direct
  rcases res with (flag|reason)
  · cases flag
    · simp only [spec_ok] at direct; exact (spec_ok _).mpr (BodyEnded.now ready pass direct)
    · have grown := grow.2.2.1
      dsimp only at grown
      exact b.body_scan slots width ready pass P hX he hg hAg more m1 (by omega) few room
        cells (by omega) bytes hep hne ⟨grow.1,grow.2.1,grow.2.2.2 P.room.2⟩ positions (by omega) search
  · simp only [spec_ok] at direct; exact (spec_ok _).mpr (BodyEnded.now ready pass direct)

end Lemma.Ir.Execution
