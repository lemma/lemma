module
public import Proofs.Query.DispatchFold
public import Proofs.Query.BodyAllowance
public import Proofs.Query.KeyBudget
public import Proofs.Query.LookupBudget
public import Proofs.Query.EndBudget
public import Proofs.Query.AndOrChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Link.QuerySearch Lemma.Ir Lemma.Ir.AbsStep Lemma.Machine
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Execution
open Lemma.Link.QueryTable Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.eval eval.query.astep Lemma.Link.PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Lemma.Ir.Execution.Machine}
    {live : M → List Event → Prop} {state : M} {prior : List Event}
    {word place dense witness entry : Usize}

variable {w : Late.World} {w₀ : World} {A : Annotations} {S : Start}
    {ctx : context.Ctx} {rr : ReadReps} {h : heap.Heap} {gv : List Place}
    {R : Place → ARec} {loc : outcome.Place} {π : Place} {N W L C U : Nat}
    {more : alloc.vec.Vec outcome.Place}

open Lemma.Link.HeapSpec Lemma.Link.Lists Lemma.Link.WorldEnsure Lemma.Ir.RecordJoin

/-- Buffer interfaces for the rows, decisions and pending places of one operator. -/
structure ListHost (host : storage.Storage M) (m : Lemma.Ir.Execution.Machine)
    (live : M → List Event → Prop) (word place dense witness : Usize) where
  cell : Usize
  header : Usize
  thunk : Usize
  stride : Usize
  flag : Usize
  item : Usize
  rows : Collector Usize host m live heap.Heap.ids cell word header thunk 8
  fresh : FreshHost outcome.Place host m live place
  slots : SlotsAt outcome.Place host m live place
  reps : SlotsAt query.table.Rep host m live stride
  flags : SlotsAt Bool host m live flag
  candidates : SlotsAt Candidate host m live item
  outcomes : SlotsAt outcome.Outcome host m live witness
  entries : SlotsAt outcome.Entry host m live dense
  limbs : FreshHost U32 host m live 4#usize

/-- The extra allowances depend on the selected operator. In particular a scalar
    operation need not reserve space for a list traversal or a key table. -/
structure ListLayout (b : ListHost host m live word place dense witness)
    (w : Late.World) (ctx : context.Ctx) (rr : ReadReps) (h : heap.Heap) (gv : List Place)
    (R : Place → ARec) (Φ : Ir.Frame) (x : Expr) (more : alloc.vec.Vec outcome.Place)
    (N L U : Nat) : Prop where
  body : ∀ l e, x.bodyOp? = some (l,e) →
    SearchLimits w.ctx ⟨Φ,x⟩ m.bits word place dense witness
      (h.cells.val.length + 3 * L) 1 0 N L U ∧
    ∃ bound : Nat, 6 * (U + 3) ≤ bound ∧ more.val.length + L ≤ bound ∧
      bound + 2 ≤ Usize.max ∧ (bound + 4) * 96 < 2 ^ (m.bits - 1) ∧
      max 65536 bound * 16 < 2 ^ (m.bits - 1) ∧ bound * place.val < 2 ^ (m.bits - 1) ∧
      L * b.thunk.val < 2 ^ (m.bits - 1) ∧ L * b.stride.val < 2 ^ (m.bits - 1) ∧
      L * b.flag.val < 2 ^ (m.bits - 1) ∧ L * b.item.val < 2 ^ (m.bits - 1)
  ends : ∀ first t, x = endX first t → ∃ bound : Nat, bound + 2 ≤ Usize.max ∧
    6 * (U + 6 * h.cells.val.length) ≤ bound ∧ gv.length + 6 * h.cells.val.length ≤ bound ∧
    (bound + 1) * 96 < 2 ^ (m.bits - 1) ∧ bound * place.val < 2 ^ (m.bits - 1)
  keyed : ∀ t, x = .unique t ∨ x = .index t → ∃ cost budget bound,
    KeyRoom m place b.stride dense witness w ⟨ctx,rr⟩ h gv R Φ t cost budget bound ∧
    more.val.length + budget + 1 ≤ bound ∧
    SearchLimits w.ctx ⟨Φ,x⟩ m.bits word place dense witness
      (h.cells.val.length + 6 * budget) budget more.val.length N L U
  lookup : ∀ t ks, x = .lookup t ks → (3 * U + 4) * b.stride.val < 2 ^ (m.bits - 1)
  junction : ∀ es, x = .and es ∨ x = .or es → ∃ bound : Nat,
    (∀ ρ ∈ gv, (R ρ).rep.size ≤ bound) ∧ es.length + 1 ≤ bound ∧ bound + 2 ≤ Usize.max ∧
    65536 * 4 < 2 ^ (m.bits - 1) ∧ (h.cells.val.length + 2) * 96 < 2 ^ (m.bits - 1) ∧
    (bound + 1) * 96 < 2 ^ (m.bits - 1) ∧ bound * place.val < 2 ^ (m.bits - 1) ∧
    bound * b.stride.val < 2 ^ (m.bits - 1)

variable {Φ : Ir.Frame} {x l e : Expr} {lI : Usize}
    (H : StepAt w w₀ A S ctx rr h gv R loc ⟨Φ,x⟩ N W L C)
    (b : DispatchHost host m live word place dense witness entry ⟨Φ,x⟩)
    (a : ListHost host m live word place dense witness)
    (layout : ListLayout a w ctx rr h gv R Φ x more N L U)
    (limits : SearchLimits w.ctx ⟨Φ,x⟩ m.bits word place dense witness
      h.cells.val.length 0 more.val.length N L U)
    (here : live state prior) (paid : Passed m prior)
    (cap : h.cells.val.length ≤ heapRoom) (hmore : more.val.length ≤ heapRoom)

include H b layout limits here paid cap hmore in
theorem StepAt.body_dispatch (hl : ExprRep ctx.program.exprs.nodes.val lI.val l)
    (hb : x.bodyOp? = some (l,e)) :
    lists.try_body_operator (steps_lists.FindBuffer.Blanket host) (SearchBuffer.Blanket host)
        (SearchStep.Blanket host) (plan.typing.Slot.Blanket query.table.Rep host)
        (plan.typing.Slot.Blanket Bool host) (plan.typing.Slot.Blanket Candidate host)
        ctx h ⟨ctx,rr⟩ loc lI more state ⦃ OperatorEnded m live prior
        (fun r => directBody ctx h ⟨ctx,rr⟩ loc lI more = ok r ∧
          AStepPost ctx.program.exprs.nodes.val w A h gv ⟨Φ,x⟩ more r) ⦄ := by
  obtain ⟨scan,_,space,pending,room,cells,items,bytes,thunks,payload,bf,bi⟩ := layout.body l e hb
  refine spec_mono (H.checked_body hl hb cap hmore scan limits space pending room cells
    items bytes thunks payload bf bi b.merge b.strict a.rows a.fresh a.slots a.reps a.flags
    a.candidates b.choices b.entries b.width here paid b.physical) ?_
  exact fun _ post => map_operator (fun _ q => ⟨q.1,astepPost_body (fun l' fb hx => by
    dsimp only at hx; subst hx; simp [Expr.bodyOp?] at hb) q.2⟩) post

include H b layout limits here paid hmore in
theorem StepAt.ends_dispatch (first : Bool) (xend : x = endX first l)
    (hl : ExprRep ctx.program.exprs.nodes.val lI.val l) :
    lists.try_end (SearchBuffer.Blanket host) (SearchStep.Blanket host)
        (eval.cells.RowBuffer.Blanket host) ctx h ⟨ctx,rr⟩ loc lI more state ⦃ OperatorEnded m live prior
        (fun z => directEnd ctx h ⟨ctx,rr⟩ loc lI more = ok z ∧
          AStepPost ctx.program.exprs.nodes.val w A h gv ⟨Φ,x⟩ more z) ⦄ := by
  obtain ⟨_,room,space,few,cells,bytes⟩ := layout.ends first l xend
  subst x
  refine spec_mono (H.checked_end hl limits room space few cells bytes b.merge a.rows
    a.slots b.choices b.strict b.entries b.width here paid hmore b.physical) ?_
  rintro ⟨r,dst,out,next⟩ ⟨xs,ax,⟨alive,grants,done⟩ | stop⟩
  · exact ⟨xs,ax,.inl ⟨alive,grants,done.1,astepPost_end (first := first) done.2⟩⟩
  · exact ⟨xs,ax,.inr stop⟩

include H b layout here paid cap hmore in
theorem StepAt.keyed_dispatch (hl : ExprRep ctx.program.exprs.nodes.val lI.val l)
    (hx : x = .unique l ∨ x = .index l) :
    lists.try_keyed (SearchBuffer.Blanket host) (SearchStep.Blanket host)
      (eval.cells.RowBuffer.Blanket host) (eval.cells.FrameBuffer.Blanket host)
      (plan.typing.Slot.Blanket query.table.Rep host) (plan.typing.Slot.Blanket outcome.Entry host)
      h ⟨ctx,rr⟩ loc lI more state ⦃ OperatorEnded m live prior
        (fun z => directKeyed h ⟨ctx,rr⟩ loc lI more = ok z ∧
          AStepPost ctx.program.exprs.nodes.val w A h gv ⟨Φ,x⟩ more z) ⦄ := by
  obtain ⟨_,_,_,room,pending,search⟩ := layout.keyed l hx
  obtain ⟨flag,choice⟩ : ∃ flag : Bool, (x = .unique l ∧ flag = false) ∨ (x = .index l ∧ flag = true) :=
    hx.elim (fun h => ⟨false,.inl ⟨h,rfl⟩⟩) (fun h => ⟨true,.inr ⟨h,rfl⟩⟩)
  refine spec_mono (H.checked_keyed choice hl cap hmore room pending search b.merge b.strict a.slots
    a.reps a.rows a.outcomes a.entries b.choices b.entries b.width here paid b.physical) ?_
  rintro ⟨r,dst,out,next⟩ ⟨xs,ax,⟨alive,grants,done⟩ | stop⟩
  · exact ⟨xs,ax,.inl ⟨alive,grants,done.1,astepPost_keyed hx done.2⟩⟩
  · exact ⟨xs,ax,.inr stop⟩

include H b layout limits here paid cap hmore in
theorem StepAt.lookup_dispatch {ks : List Expr} (hx : x = .lookup l ks) :
    lists.try_lookup (SearchBuffer.Blanket host) (SearchStep.Blanket host)
      (plan.typing.Slot.Blanket eval.query.table.Rep host) (plan.premises.TableBuffer.Blanket U32 host)
      ctx h ⟨ctx,rr⟩ loc more state ⦃ OperatorEnded m live prior
        (fun z => directLookup ctx h ⟨ctx,rr⟩ loc more = ok z ∧
          AStepPost ctx.program.exprs.nodes.val w A h gv ⟨Φ,x⟩ more z) ⦄ := by
  subst x
  refine spec_mono (H.checked_lookup limits (layout.lookup _ _ rfl) b.merge a.slots a.reps a.limbs
    b.choices b.strict b.entries b.width here paid cap hmore b.physical) ?_
  rintro ⟨r,dst,out,next⟩ ⟨xs,ax,⟨alive,grants,done⟩ | stop⟩
  · exact ⟨xs,ax,.inl ⟨alive,grants,done.1,astepPost_lookup done.2⟩⟩
  · exact ⟨xs,ax,.inr stop⟩

include H b layout here paid cap in
theorem StepAt.junction_dispatch {es : List Expr} {esV : alloc.vec.Vec Usize} {absorb : Bool}
    (hx : (x = .and es ∧ absorb = false) ∨ (x = .or es ∧ absorb = true))
    (he : List.Forall₂ (ExprRep ctx.program.exprs.nodes.val) (esV.val.map (·.val)) es) :
    (do
      let (r,dst,next) ← try_and_or (plan.premises.TableBuffer.Blanket outcome.Place host)
        (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket outcome.Place host)
        (plan.typing.Slot.Blanket query.table.Rep host) (eval.cells.OperandBuffer.Blanket host)
        h ⟨ctx,rr⟩ loc.frame (alloc.vec.Vec.deref esV) absorb state
      ok (r,dst,more,next) : Result (OperatorReturn M)) ⦃ OperatorEnded m live prior
        (fun z => junctionAnswer ctx h rr loc more esV absorb = ok z ∧
          AStepPost ctx.program.exprs.nodes.val w A h gv ⟨Φ,x⟩ more z) ⦄ := by
  obtain ⟨_,count,few,enough,items,cells,copies,bytes,payload⟩ :=
    layout.junction es (hx.imp And.left And.left)
  refine spec_bind (b.strict.checked_and_or b.merge a.fresh a.slots a.reps b.width here paid
    H.reps H.place hx he cap count few enough items cells copies bytes payload more) ?_
  rintro ⟨r,dst,next⟩ post
  simp only [Std.uncurry_apply_pair,spec_ok]
  exact keep_pending post fun done => ⟨done.1,astepPost_body (by
    rcases hx with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp) done.2⟩

end Lemma.Size
