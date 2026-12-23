module
public import Proofs.Query.DispatchLists
public import Proofs.Query.DispatchProject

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

/-- Byte limits for the particular step. Only a supplied input seeds the
    search with the memo of entries met by the unit walk. -/
structure DispatchLayout (a : ListHost host m live word place dense witness)
    (b : DispatchHost host m live word place dense witness entry π)
    (w : Late.World) (ctx : context.Ctx) (rr : ReadReps) (h : heap.Heap) (gv : List Place)
    (R : Place → ARec) (more : alloc.vec.Vec outcome.Place) (N L U : Nat) : Prop where
  search : SearchLimits w.ctx π m.bits word place dense witness
    h.cells.val.length 0 more.val.length N L U
  given : ∀ l fb, π.expr = .given l fb →
    SearchLimits w.ctx π m.bits word place dense witness
      h.cells.val.length rr.followed.met.val.length more.val.length N L U
  lists : ListLayout a w ctx rr h gv R π.frame π.expr more N L U
  project : ∀ e l ds ty, π.expr = .project e l ds ty → ∃ bound : Nat,
    12 * U ≤ bound ∧ gv.length + 2 * U ≤ bound ∧ bound + 2 ≤ Usize.max ∧
    (bound + 1) * 96 < 2 ^ (m.bits - 1) ∧ bound * place.val < 2 ^ (m.bits - 1) ∧
    (more.val.length + 2 * U) * b.strict.place.val < 2 ^ (m.bits - 1)

set_option maxHeartbeats 2600000 in
theorem StepAt.checked_dispatch (H : StepAt w w₀ A S ctx rr h gv R loc π N W L C)
    (b : DispatchHost host m live word place dense witness entry π)
    (a : ListHost host m live word place dense witness)
    (fresh : FreshHost outcome.Place host m live b.strict.place)
    (layout : DispatchLayout a b w ctx rr h gv R more N L U)
    (here : live state prior) (paid : Passed m prior)
    (cap : h.cells.val.length ≤ heapRoom) (hmore : more.val.length ≤ heapRoom)
    (hcut : ∀ e l ds ty, π.expr = .project e l ds ty → ¬ w.CutAt π.frame e)
    (hie : is_element ctx h loc = ok false) :
    hostDispatch host ctx h rr loc more state ⦃ OperatorEnded m live prior
      (fun r => abstract_step ctx h rr loc more = ok r ∧ AStepPost ctx.program.exprs.nodes.val w A h gv π more r) ⦄ := by
  obtain ⟨_,hx⟩ := H.place.rep
  have limits := layout.search
  have folds : SearchLimits w.ctx π m.bits word place dense witness h.cells.val.length 0 0 N L U :=
    { limits with pendingBytes := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) limits.pendingBytes }
  have fold : (∃ πs, foldOperands w.ctx π = some πs) →
      hostDispatch host ctx h rr loc more state ⦃ OperatorEnded m live prior
        (fun r => abstract_step ctx h rr loc more = ok r ∧ AStepPost ctx.program.exprs.nodes.val w A h gv π more r) ⦄ :=
    fun ⟨_,ops⟩ => H.dispatch_fold b a.fresh a.slots folds here paid hie ops
  obtain ⟨Φ,x⟩ := π
  dsimp only at hx
  cases hx with
  | isVeto h _ | boolean h | number h | text h | «self» h | «name» h | binder h
  | apply h | unit h | list h | append h | top h =>
    exact H.checked_plain b limits here paid hmore hie h rfl trivial (by simp) (by simp) rfl
      (fun h => nomatch h)
  | choose h =>
    exact H.checked_plain b limits here paid hmore hie h rfl trivial (by simp) (by simp) rfl
      (fun _ => ⟨_,_,_,rfl⟩)
  | givenNone h | givenSome h =>
    exact H.checked_given b (layout.given _ _ rfl) here paid hmore hie h
  | project h =>
    obtain ⟨_,space,reads,room,cells,bytes,pending⟩ := layout.project _ _ _ _ rfl
    exact H.dispatch_project b fresh a.slots limits here paid hmore space reads room cells
      bytes pending (hcut _ _ _ _ rfl) hie h
  | prim | range | lower | upper | member | violate => exact fold ⟨_,rfl⟩
  | sizeOf =>
    obtain ⟨-,D,e,hD,he⟩ := H.place.size _ _ rfl
    exact fold ⟨[⟨Φ,e⟩],by simp only [foldOperands,hD,he,Option.bind_some,Option.map_some]⟩
  | «and» hn he =>
    unfold hostDispatch try_abstract_step
    rw [hie,bind_ok]
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [s1_node_index ctx loc _ hn,bind_ok]
    simp only [dispatch_eq,stepView,hie,Bool.false_eq_true,↓reduceIte,s1_node_index ctx loc _ hn,
      try_fold_operands,Std.uncurry_apply_pair,bind_ok,lists.allocated,QueryWorld.branch_ok',
      plan.types.copied,nodeAnswer]
    exact H.junction_dispatch b a layout.lists here paid cap (Or.inl ⟨rfl,rfl⟩) he
  | «or» hn he =>
    unfold hostDispatch try_abstract_step
    rw [hie,bind_ok]
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [s1_node_index ctx loc _ hn,bind_ok]
    simp only [dispatch_eq,stepView,hie,Bool.false_eq_true,↓reduceIte,s1_node_index ctx loc _ hn,
      try_fold_operands,Std.uncurry_apply_pair,bind_ok,lists.allocated,QueryWorld.branch_ok',
      plan.types.copied,nodeAnswer]
    exact H.junction_dispatch b a layout.lists here paid cap (Or.inr ⟨rfl,rfl⟩) he
  | map hn hl | filter hn hl | sort hn hl | find hn hl
  | any hn hl | all hn hl | sum hn hl | product hn hl =>
    unfold hostDispatch try_abstract_step
    rw [hie,bind_ok]
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [s1_node_index ctx loc _ hn,bind_ok]
    simp only [dispatch_eq,stepView,hie,Bool.false_eq_true,↓reduceIte,s1_node_index ctx loc _ hn,
      try_fold_operands,Std.uncurry_apply_pair,bind_ok,lists.allocated,QueryWorld.branch_ok',
      plan.types.copied,nodeAnswer]
    exact H.body_dispatch b a layout.lists limits here paid cap hmore hl rfl
  | first hn hl =>
    unfold hostDispatch try_abstract_step
    rw [hie,bind_ok]
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [s1_node_index ctx loc _ hn,bind_ok]
    simp only [dispatch_eq,stepView,hie,Bool.false_eq_true,↓reduceIte,s1_node_index ctx loc _ hn,
      try_fold_operands,Std.uncurry_apply_pair,bind_ok,lists.allocated,QueryWorld.branch_ok',
      plan.types.copied,nodeAnswer]
    exact H.ends_dispatch b a layout.lists limits here paid hmore true rfl hl
  | last hn hl =>
    unfold hostDispatch try_abstract_step
    rw [hie,bind_ok]
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [s1_node_index ctx loc _ hn,bind_ok]
    simp only [dispatch_eq,stepView,hie,Bool.false_eq_true,↓reduceIte,s1_node_index ctx loc _ hn,
      try_fold_operands,Std.uncurry_apply_pair,bind_ok,lists.allocated,QueryWorld.branch_ok',
      plan.types.copied,nodeAnswer]
    exact H.ends_dispatch b a layout.lists limits here paid hmore false rfl hl
  | unique hn hl =>
    unfold hostDispatch try_abstract_step
    rw [hie,bind_ok]
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [s1_node_index ctx loc _ hn,bind_ok]
    simp only [dispatch_eq,stepView,hie,Bool.false_eq_true,↓reduceIte,s1_node_index ctx loc _ hn,
      try_fold_operands,Std.uncurry_apply_pair,bind_ok,lists.allocated,QueryWorld.branch_ok',
      plan.types.copied,nodeAnswer]
    exact H.keyed_dispatch b a layout.lists here paid cap hmore hl (Or.inl rfl)
  | index hn hl =>
    unfold hostDispatch try_abstract_step
    rw [hie,bind_ok]
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [s1_node_index ctx loc _ hn,bind_ok]
    simp only [dispatch_eq,stepView,hie,Bool.false_eq_true,↓reduceIte,s1_node_index ctx loc _ hn,
      try_fold_operands,Std.uncurry_apply_pair,bind_ok,lists.allocated,QueryWorld.branch_ok',
      plan.types.copied,nodeAnswer]
    exact H.keyed_dispatch b a layout.lists here paid cap hmore hl (Or.inr rfl)
  | lookup hn _ _ =>
    unfold hostDispatch try_abstract_step
    rw [hie,bind_ok]
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [s1_node_index ctx loc _ hn,bind_ok]
    simp only [dispatch_eq,stepView,hie,Bool.false_eq_true,↓reduceIte,s1_node_index ctx loc _ hn,
      try_fold_operands,Std.uncurry_apply_pair,bind_ok,lists.allocated,QueryWorld.branch_ok',
      plan.types.copied,nodeAnswer]
    exact H.lookup_dispatch b a layout.lists limits here paid cap hmore rfl

/-- Checked abstract evaluation at a caller with a known place. Element binders
    return an empty result without requiring the non-element rule premises. -/
theorem checked_abstract_step (world : QWorld w A) (P : RepsAt w A ⟨ctx,rr⟩ h gv R)
    (hp : PlaceRep ctx.program.exprs.nodes.val h loc π) (hg : Late.GoodP w A π)
    (known : KnownOk ctx.program.exprs.nodes.val h w π rr.followed)
    (seen : Seen w w₀ A S) (made : Late.MadeP w A S π)
    (sets : ∀ ρ ∈ gv, Late.MadeP w A S ρ) (bounds : RuleBounds w₀ A S N W L C)
    (b : DispatchHost host m live word place dense witness entry π)
    (a : ListHost host m live word place dense witness)
    (fresh : FreshHost outcome.Place host m live b.strict.place)
    (start : 16 * 8 < 2 ^ (m.bits - 1))
    (layout : StepAt w w₀ A S ctx rr h gv R loc π N W L C → DispatchLayout a b w ctx rr h gv R more N L U)
    (here : live state prior) (paid : Passed m prior)
    (cap : h.cells.val.length ≤ heapRoom) (hmore : more.val.length ≤ heapRoom)
    (hcut : ∀ e l ds ty, π.expr = .project e l ds ty → ¬ w.CutAt π.frame e) :
    hostDispatch host ctx h rr loc more state ⦃ OperatorEnded m live prior
      (fun r => abstract_step ctx h rr loc more = ok r ∧ AStepPost ctx.program.exprs.nodes.val w A h gv π more r) ⦄ := by
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  obtain ⟨element,hie,hb⟩ := spec_imp_exists
    (is_element_spec (ctx := ctx) rfl P.env.wf.2.2.1 hp)
  cases element with
  | true => exact checked_element P b.merge b.width here paid start (hb.mp rfl) hie
  | false =>
    have hel : ¬ π.IsElement := fun h => by simpa using hb.mpr h
    have H : StepAt w w₀ A S ctx rr h gv R loc π N W L C :=
      ⟨world,P,placeAt_of_good P.env.fam.hyp hp hg hel,known,seen,made,sets,bounds⟩
    exact H.checked_dispatch b a fresh (layout H) here paid cap hmore hcut hie

end Lemma.Size
