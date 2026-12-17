module
public import Proofs.Reasons.LengthsSecondary
public import Proofs.Query.SearchRangeGiven
public import Proofs.Query.SearchRangeDimensions
public import Proofs.Query.SearchRangeOutput
public import Proofs.Query.SearchRangeAppend

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room
open Lemma.Machine Lemma.Machine.GlobalBytes

namespace Lemma.Link.QuerySearch

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.TS Lemma.Ir.QueryDepthW.Family
open HeapSpec Lemma.Ir.AbsStep

variable {w : World} {A : Annotations} {N cells base : Nat} {π : Place}

/-- The direct step uses these four bounds independently of the size of the memo. -/
structure StepBuffers (P : Program) (A : Annotations) (N cells : Nat) : Prop where
  parts : partsmax P A N * bPlace ≤ AddressWidth.w32.roomLimit
  lists : Lmax P A N * bOutcome ≤ AddressWidth.w32.roomLimit
  dims : P.measures.length * dimBytes ≤ AddressWidth.w32.roomLimit
  supplied : 0 < Mg P → cells * idBytes ≤ AddressWidth.w32.roomLimit

theorem StepBuffers.prepared {P : Program}
    (plan : P.queryRoom A N cells base ≤ AddressWidth.w32.roomLimit) :
    StepBuffers P A N cells := by
  refine ⟨?_,?_,RangeWrites.measureRoom plan,?_⟩
  · apply le_trans _ plan
    unfold Program.queryRoom
    exact le_foldr_max_of_mem (by simp)
  · exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega : 0 < 1 + κ P))).trans
      ((keyedRaw_charge ..).trans plan)
  · intro mg
    apply Nat.le_trans _ (requestHeapCharge plan)
    apply Nat.mul_le_mul _ (show idBytes ≤ bCell by decide)
    unfold Hq Hsup
    rw [ite_eq_left mg]
    omega

theorem good_parts_room (admit : partsmax w.ctx.prog A N * bPlace ≤ AddressWidth.w32.roomLimit)
    (good : GoodP w A π) {nodes : List ir.program.Node} {i : Nat} {node : ir.program.Node}
    (rep : ExprRep nodes i π.expr) (get : nodes[i]? = some node) :
    (nodeParts node).length * idBytes ≤ AddressWidth.w32.roomLimit := by
  by_cases empty : π.expr.parts = []
  · rw [(rep.parts_rep get).length_eq, empty]
    simp
  obtain ⟨x, mem⟩ := List.exists_mem_of_ne_nil _ empty
  obtain ⟨o, site, eq, -⟩ := good_site good (RoomCount.not_sizeOf_of_part mem) N
  exact nodeParts_room admit site (eq.symm ▸ rep) get

theorem good_given_member {L : Limits} (hyp : Hyp w A L)
    (good : GoodP w A π) {l fb} (eq : π.expr = .given l fb) : 0 < Mg w.ctx.prog := by
  obtain ⟨⟨_, _, d, Γ, ns, ops, a, -, occ, -, -⟩, -⟩ := good
  have source := occ.toOcc
  rw [eq] at source
  obtain ⟨-, -, -, D, m, hd, hm, expr, -⟩ :=
    infra.occGivenRoot w.ctx A L d Γ ns l fb a hyp.setup source
  unfold Mg
  refine Nat.lt_of_lt_of_le ?_ (List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? hd)))
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hm, by simp [expr, Expr.IsGiven]⟩)

theorem step_ranges_using {ctx h m p s hv} {L : Limits} {es : List Entry}
    (hyp : Hyp w A L) (env : StepEnv ctx h w.ctx L m es)
    (good : GoodP w A π) (rep : PlaceRep ctx.program.exprs.nodes.val h p π)
    (work : RawWork ctx h m p s hv) (ranges : HeapRanges h)
    (small : CellsSmall hv) (used : hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit)
    (admit : StepBuffers w.ctx.prog A N cells)
    (request : w.ctx.RequestCostWithin cells)
    (prim : ∀ op args, ctx.program.exprs.nodes.val[p.expr.val]? = some (.Prim op args) →
      args.val.length * idBytes ≤ AddressWidth.w32.roomLimit → RangeWrites h hv)
    (append : ∀ a b, ctx.program.exprs.nodes.val[p.expr.val]? = some (.Append a b) →
      RangeWrites h hv) :
    RangeWrites h hv := by
  have done : ∀ rs o, s = .Done rs o → CellsSmall hv ∧ hv.cells.val.length * idBytes ≤
      AddressWidth.w32.roomLimit := fun _ _ _ => ⟨small,used⟩
  have raw := work
  refine step_ranges work ranges done ?_
  intro n get
  have cap := good_parts_room admit.parts good rep.2 get
  obtain ⟨_, _, node, slot, _, made⟩ := work
  cases Option.some.inj (slot.symm.trans get)
  cases n with
  | List | Violate => simpa [OperatorRanges,nodeParts,ids] using cap
  | Lookup =>
    simp [nodeParts, ids] at cap
    exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans cap
  | Unit => exact RangeWrites.unitAt admit.dims (by simpa [nodeParts, ids] using cap) env raw slot done
  | Prim =>
    exact prim _ _ slot
       (by simpa [nodeParts, ids] using cap)
  | Filter | «Sort» | Sum | Product => exact RangeWrites.elementwiseOfTrace made ranges done
  | Given =>
    obtain ⟨l, fb, eq, label⟩ := given_rep rep.2 slot
    exact RangeWrites.givenAt made env rep.1 label small used request admit.dims
      (admit.supplied (good_given_member hyp good eq))
  | Append => exact append _ _ slot
  | _ => exact True.intro

/-- The selected node uses the current search memo. Its operand lengths come
from the actual witnesses, and its storage limit comes from request admission. -/
theorem step_ranges_at {ctx h m p s hv} {L : Limits} {R : Place → ARec}
    {mode : Mode} {ps : List Place} {es : List Entry}
    (hyp : Hyp w A L) (env : StepEnv ctx h w.ctx L m es)
    (wits : WitMemo w.ctx R mode ps (Memo.ofEntries es))
    (domain : ∀ ρ x, Memo.ofEntries es ρ = some x → ρ ∈ ps)
    (records : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (sites : ∀ ρ ∈ ps, GoodP w A ρ)
    (good : GoodP w A π) (rep : PlaceRep ctx.program.exprs.nodes.val h p π)
    (work : RawWork ctx h m p s hv) (ranges : HeapRanges h)
    (small : CellsSmall hv) (used : hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit)
    (hst : TS.SearchStep mode π)
    (admit : StepBuffers w.ctx.prog A N cells)
    (request : w.ctx.RequestCostWithin cells) :
    RangeWrites h hv := by
  have done : ∀ rs o, s = .Done rs o → CellsSmall hv ∧ hv.cells.val.length * idBytes ≤
      AddressWidth.w32.roomLimit := fun _ _ _ => ⟨small,used⟩
  refine step_ranges_using hyp env good rep work ranges small used admit request ?_ ?_
  · intro op args slot cap
    exact RangeWrites.primAt hyp admit.dims env rep wits domain records sites good hst work slot done cap
  · intro a b slot
    exact RangeWrites.appendAt hyp admit.lists env rep wits domain records sites work slot done

theorem step_ranges_of_plan {ctx h m p s hv} {L : Limits} {R : Place → ARec}
    {mode : Mode} {ps : List Place} {es : List Entry}
    (hyp : Hyp w A L) (env : StepEnv ctx h w.ctx L m es)
    (wits : WitMemo w.ctx R mode ps (Memo.ofEntries es))
    (domain : ∀ ρ x, Memo.ofEntries es ρ = some x → ρ ∈ ps)
    (records : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (sites : ∀ ρ ∈ ps, GoodP w A ρ)
    (good : GoodP w A π) (rep : PlaceRep ctx.program.exprs.nodes.val h p π)
    (work : RawWork ctx h m p s hv) (ranges : HeapRanges h)
    (small : CellsSmall hv) (used : hv.cells.val.length ≤ base + Hq w.ctx.prog A N cells)
    (hst : TS.SearchStep mode π)
    (admit : w.ctx.prog.queryRoom A N cells base ≤ AddressWidth.w32.roomLimit)
    (request : w.ctx.RequestCostWithin cells) :
    RangeWrites h hv := by
  exact step_ranges_at hyp env wits domain records sites good rep work ranges small
    (outputRoom admit used small).2 hst (.prepared admit) request

end Lemma.Link.QuerySearch
