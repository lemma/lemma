module

public import Proofs.Query.BodyFlags
public import Proofs.Query.BodyOrder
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

theorem retain_answer {α : Type} {call : Result α} {post : α → Prop}
    (result : call ⦃ post ⦄) : call ⦃ r => call = ok r ∧ post r ⦄ := by
  obtain ⟨r,eq,valid⟩ := spec_imp_exists result
  rw [eq,spec_ok]
  exact ⟨rfl,valid⟩

/-- The value search starts in the heap left by actual row construction. -/
def BodySpace (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (bound : Nat) (w : Late.World) (A : Annotations) (a : lists.At) (h : heap.Heap)
    (seen : List Place) (R : Place → ARec) (Φ : Ir.Frame) (x l : Expr) (vI : Usize) (v : Value)
    (eI : Usize) : Prop :=
  ∀ tv pv h1, directElements h a.place vI eI = ok ((tv,pv),h1) →
    ∀ S : SearchAt w A a.look h1 seen R a.place ⟨Φ,x⟩ .Values
      [{place := a.rho, outcome := .Val vI}] (ewF ⟨Φ,l⟩ v),
    (∀ dst, (∀ κ, Lemma.Size.NodeGrow S.loop a.look a.place κ →
        Lemma.Size.Grew S.loop.heap0 (Lemma.Size.treeCost S.loop κ) dst) →
        6 * dst.cells.val.length ≤ bound) ∧
    ∀ t xs, live t xs → Passed m xs →
      try_search (SearchBuffer.Blanket host) (SearchStep.Blanket host)
        h1 a.look a.place .Values (bodyFixed a vI) (alloc.vec.Vec.new outcome.Place) t
        ⦃ MatchedSearch m live xs S.loop a.look a.place (alloc.vec.Vec.new outcome.Place) .Values (bodyFixed a vI) ⦄

set_option maxHeartbeats 800000 in
theorem MergeHost.body_scan (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (P : ListAt w A a h seen R Φ x l vI v ts) (hX : EwX x l e)
    (he : ExprRep a.look.ctx.program.exprs.nodes.val eI.val e)
    (hg : GatheredRep a.look.ctx.program.exprs.nodes.val h g Ag rs any) (hAg : Exact (Clo T) Ag)
    (more m1 : MorePlaces) (hmore : more.val.length + ts.length ≤ Usize.max)
    (few : rs.length + ts.length + 1 ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1))
    {tv : alloc.vec.Vec Usize} {pv : MorePlaces} {h1 : heap.Heap}
    (hep : directElements h a.place vI eI = ok ((tv,pv),h1))
    (hne : directNeed a.look.reps (alloc.vec.Vec.deref pv) more = ok (.Ok true,m1))
    (kept : Kept a.look.ctx.program.exprs.nodes.val h h1)
    (hp : List.Forall₂ (PlaceRep a.look.ctx.program.exprs.nodes.val h1) pv.val
      (elementPlaces x Φ ts e))
    (space : 6 * h1.cells.val.length ≤ bound) (search : BodySpace host m live bound w A a h seen R Φ x l vI v eI) :
    (do
      let (empty,top,fin,values) ← lists.try_elementwise_loop a.look.ctx.program
        a.look.ctx.annotations a.look.ctx.tables a.look.ctx.request a.look.reps pv
        false false false true 0#usize
      bodyBranch host h1 a vI (alloc.vec.Vec.deref pv) g m1 empty top fin values state)
      ⦃ BodyEnded m live prior (fun r => Lemma.Size.directEw h a vI eI g more = ok r ∧
        OverPost a.look.ctx.program.exprs.nodes.val w A h seen
        ⟨Φ,x⟩ rs T more r) ⦄ := by
  have hn := P.reps.env.wf.1.1
  have read := readRepsRep_mono kept.1 P.reps.reps
  have ps : List.Forall₂ (PlaceRep a.look.ctx.program.exprs.nodes.val h1)
      (alloc.vec.Vec.deref pv).val (elementPlaces x Φ ts e) := by rw [deref_val]; exact hp
  have len := elementPlaces_length (Φ := Φ) (cond := e) x ts
  have need := need_in_order_spec hn kept.2.1 read ps more (by omega)
  rw [hne,spec_ok] at need
  obtain ⟨_,_,_,_,_,all,_,_⟩ := need
  have hall := fun ρ hρ => (all rfl ρ hρ).1
  obtain ⟨_,flags,rfl⟩ := spec_imp_exists (ew_loop0_spec hn kept.2.1 a.look.ctx.program
    a.look.ctx.annotations a.look.ctx.tables a.look.ctx.request read hp hall)
  have readRoom : rs.length + ts.length + 3 ≤ Usize.max := by omega
  have direct := retain_answer <| elementwise_spec P hX he hg hAg hmore readRoom
  rw (occs := .pos [1]) [body_direct] at direct
  simp only [bodyAfter,hep,uncurry,hne,flags,bind_ok,foldFlags] at direct
  rw [flags,bind_ok]
  simp only [foldFlags,uncurry]
  refine b.body_flags slots width here paid a vI hn
    (placeRep_mono (nodesMono_refl _) kept.1 P.rho) ps (gatheredRep_mono kept.1 hg)
    (by rw [len]; exact few) room cells start bytes _ _ _ _ kept.2.1 space ?_ ?_ ?_
  · intro empty
    simpa only [empty,↓reduceIte,spec_ok] using direct
  · intro empty top
    simpa only [empty,top,Bool.false_eq_true,↓reduceIte] using direct
  intro empty top dst t xs B has active grants valid join
  have hnt : ∀ ρ ∈ elementPlaces x Φ ts e, ∀ q, (R ρ).rep ≠ .top q := by
    intro ρ hρ q hq
    have := fold_notTop top ρ hρ
    rw [hq] at this
    cases this
  have S := ew_search_after P hX hnt kept
  obtain ⟨budget,run⟩ := search tv pv h1 hep S
  refine b.body_next slots width active grants a vI hn
    (placeRep_mono (nodesMono_refl _) kept.1 P.rho) ps valid
    (by rw [len]; exact few) room cells start bytes _ _ kept.2.1 S rfl budget
    (fun _ => run t xs active grants) ?_ ?_
  · intro values r out ms call _
    unfold bodyFixed at call
    simp only [empty,top,values,Bool.false_eq_true,↓reduceIte,join,lift,bind_ok,call,uncurry] at direct
    exact direct
  · intro values
    simp only [empty,top,values,Bool.false_eq_true,↓reduceIte,join,bind_ok] at direct
    exact direct

end Lemma.Ir.Execution
