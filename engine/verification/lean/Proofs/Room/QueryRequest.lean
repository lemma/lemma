module
public import Proofs.Room.RequestBase
public import Proofs.Encode.SearchCount
public import Proofs.Room.Q52Query
public import Proofs.Plan.ReportsShared
public import Proofs.Plan.OccDef
public import Proofs.Plan.OccApps
public import Proofs.Plan.PremisesInstance
public import Proofs.Plan.PremisesRequest

/-! Request-specific room from the initial heap, the supplied value cost, and the planned program. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Machine Lemma.Proofs

namespace Lemma.Link

/-- Admitted programs pay for site edges and search entries from their expanded occurrences. -/
theorem PlanWorkspace.of_setup {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {c : Ctx} {A : Annotations} {L : Limits}
    (rep : ProgramRep rp c.prog) (hw : WfProgram rp) (hS : Setup c A L)
    (fuel : rp.definitions.val.length < Usize.max)
    (tables : (rp.definitions.val.map fun D => D.tables.val.length).sum + 1 ≤ Usize.max)
    (rows : (rp.definitions.val.map fun D => (D.tables.val.map fun t => t.rows.val.length).sum).sum + 1 ≤
      Usize.max)
    (annotations : ra.members.val.length + 1 ≤ Usize.max)
    (parts : 1 + TableSpec.partsTotal rp.exprs.nodes.val ≤ Usize.max) : PlanWorkspace rp ra := by
  have shape := hS.planned.haccepted.hshaped
  have size := hS.planned.hsmall
  have prefixBound := Encode.prefixCount_of_plan rep hw.1 shape size
  have memberBound := Encode.members_of_plan rep size
  have hword : 4294967295 ≤ Usize.max := by scalar_tac
  unfold largest at prefixBound memberBound
  exact ⟨by omega, annotations, fuel, tables, rows, Encode.searchRoom_of_plan rep hw.1 shape size parts,
    Or.inr (by omega)⟩

end Lemma.Link

namespace Lemma.Link.RoomQ

open Room

theorem requestBase_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence))
    (P : Program) (A : Annotations) (N : Nat) (D : Definition)
    (hp : ProgramRep rp P) (hd : P.definitions[P.root]? = some D)
    (initial cost : U64) (shape lists : U128)
    (hs : shape.val ≤ largest) (hl : lists.val ≤ longest)
    (hscan : plan.room.run_bounds rp ra occs = ok (shape, lists)) :
    BaseCharge rp ra occs (some (initial, cost)) P A N
      (requestBase P A N initial.val cost.val shape.val lists.val D.members.length) := by
  intro bound hq0 hpath hren hglob hb hq hp' hr hg
  unfold queryBase
  step with sat_add_cl _ _ _ _ hq hp' as ⟨i20, hi20⟩
  step with sat_add_cl _ _ _ _ hi20 hr as ⟨i21, hi21⟩
  step with sat_add_cl _ _ _ _ hi21 hg as ⟨must, hm⟩
  have hm' : must.val = cl (Hq P A N 0) := by
    simpa [Hq, Hsup, Hureq] using hm
  refine spec_mono (isolated_base_spec hp hd initial cost hs hl hscan hb hm') ?_
  intro r charge
  simpa only [requestBase,Nat.zero_mul,Nat.add_zero,Nat.add_assoc,Nat.add_comm 1 D.members.length]
    using charge

/-- The charge returned for an admitted input uses measured shape and list maxima.
Both are valid bounds for the total machine and the explanation replay. -/
theorem query_room_for_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {c : Ctx} {A : Annotations} {L : Limits} (hin : BudgetInputs rp ra c.prog A)
    (hS : Setup c A L) (rows : Usize) (hr : rows.val = L.rows) (hrows : rows.val < nameLimit)
    (initial cost : U64) :
    plan.query_room_for rp ra rows initial cost false ⦃ r =>
      ∃ (D : Definition) (shape lists : Nat), c.prog.definitions[c.prog.root]? = some D ∧
        shape ≤ largest ∧ lists ≤ longest ∧ ShapesWithin c.prog A shape ∧ RootListsWithin c.prog A lists ∧
        r.val = cl (c.prog.queryRoom A L.rows cost.val
          (requestBase c.prog A L.rows initial.val cost.val shape lists D.members.length +
           2 * (c.prog.bound A L.rows * c.prog.bound A L.rows))) ⦄ := by
  have hL : LimitsRep { steps := 0#usize, rows } ⟨0, rows.val⟩ :=
    ⟨⟨rfl, by unfold nameLimit; norm_num⟩, ⟨rfl, hrows⟩⟩
  obtain ⟨F, hF, hF1, hF2, hF3, hF4, hF5⟩ :=
    PremFacts_from_apps Produce.applications_budget hin hin.1
  have facts : PremFactsOk rp ra c.prog A F := ⟨hF1, hF2, hF3, hF4, hF5⟩
  have req : ∀ (d : Usize) (dl : Nat), NatRep d dl → dl < c.prog.definitions.length →
      Decides (plan.premises.Facts.request_rows F rp d) (c.prog.RequestRows A dl) := by
    intro d dl hd hdl
    refine PremDecides_of_spec (spec_mono (PremRequestRows_spec rp F hF4 d) ?_)
    intro b hb
    rw [hb, hd.1, PremRequestRows_lean hin.1 facts dl]
  obtain ⟨sh, hsh, -, hocc, hfr⟩ := shared_counts rp ra c.prog A ⟨0, rows.val⟩ _ hin hin hL
    Produce.definitionOccurrences_budget Decide.framesOfAll_budget F hF req
  have hd := hS.planned.haccepted.htyped.1
  obtain ⟨D, hD⟩ : ∃ D, c.prog.definitions[c.prog.root]? = some D :=
    ⟨c.prog.definitions[c.prog.root], List.getElem?_eq_getElem hd⟩
  obtain ⟨⟨shape, lists⟩, hscan, hs, hl, hs', hl'⟩ := spec_imp_exists
    (run_bounds_spec rp ra c.prog A hin (alloc.vec.Vec.deref sh.occs)
      (by simpa using occsRep_zipIdx hocc) (shapesWithin_plan hS) (rootListsWithin_plan hS)
      hS.planned.haccepted.hshaped)
  have hbase := requestBase_spec rp ra _ c.prog A rows.val D hin.1 hD initial cost shape lists hs hl hscan
  unfold plan.query_room_for
  rw [hsh, bind_ok]
  refine spec_mono (query_room_with_spec rp ra c.prog A _ (alloc.vec.Vec.deref sh.frames)
    rows hin (by simpa using occsRep_zipIdx hocc) (by simpa using hfr) _ _ hbase) ?_
  intro r h
  exact ⟨D, shape.val, lists.val, hD, hs, hl, hs', hl', by rw [← hr]; exact h⟩

end Lemma.Link.RoomQ
