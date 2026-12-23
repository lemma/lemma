module
public import Proofs.Query.SizeSelect

/-! The widening world supplies the closures and graphs. Only a root with a
possible present source starts the accepting solver, which sees an empty request
and can reach different places. The returned heap carries that work forward. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Link.QueryContract Lemma.Ir Lemma.Ir.AbsStep Classical
open Lemma.Link.QueryTable Lemma.Link.HeapSpec Lemma.Link.WorldEnsure

/-- What the rounds of `World::ensure` add together in the world `w`: for each place the three steps that
compute its record, for each path of the request that it meets its rows, and for each place that a rule
asks for a run of the rule. -/
noncomputable def roundsCost (c : Ctx) (w : World) (S : Start) : Nat :=
  roundAdds (capsOf c w S) c.prog.mostParts c.requestPaths c.valueCost (w.places c.ann S) (w.runs c.ann S)
    (w.width c.ann S) (w.cost c.ann S) (w.asks c.ann S)

/-- The widening traversal, parameterized by the pending call. -/
noncomputable def traversalCost (c : Ctx) (π : Place) (pending : Nat) : Nat :=
  let w := c.widening c.ann
  let S := π.frame.start
  let P := w.places c.ann S
  let U := c.prog.unitWork c.ann
  let D := c.prog.definitions.length
  let E := c.prog.memberCount + c.prog.applicationCount c.ann
  1 + roundsCost c w S + P * (1 + walkAdds (capsOf c w S) U) + c.prog.memberCount * readsAdds (capsOf c w S) U +
    pending + closeAdds P +
    (P + D + 3 * E * (D + 1) + E + 2 + c.valueCost + U)

/-- The two ordinary closures, before selecting viable pending roots. -/
noncomputable def wideningCost (c : Ctx) (π : Place) : Nat :=
  traversalCost c π (closeAdds ((c.widening c.ann).places c.ann π.frame.start))

/-- The pending call uses only its initial ID when the root cannot be pending. -/
noncomputable def queryCost (c : Ctx) (π : Place) : Nat :=
  traversalCost c π (pendingCost c π ((c.widening c.ann).places c.ann π.frame.start))

theorem queryCost_settled {c : Ctx} {π : Place}
    (h : ¬ MayBePresent (c.widening c.ann) π) :
    queryCost c π + (c.widening c.ann).places c.ann π.frame.start * 2 = wideningCost c π := by
  simp only [queryCost,wideningCost,traversalCost,pendingCost,ite_eq_right h,closeAdds]
  omega

/-- The two worlds have independent place counts. Each has one initial
way, and only the smaller reserve can be used in both phases. -/
noncomputable def sharedReserve (c : Ctx) (π : Place) : Nat :=
  selectionReserve c π ((c.widening c.ann).places c.ann π.frame.start)

theorem sharedReserve_lt (c : Ctx) (π : Place) : sharedReserve c π < mustCost c π := by
  have one : 1 ≤ mustEnsureCost c π.frame.start := by
    unfold mustEnsureCost ensureLen
    exact Nat.le_add_right _ _
  have paid := Nat.mul_le_mul_left ((c.possible c.ann).places c.ann π.frame.start) one
  rw [Nat.mul_one] at paid
  unfold sharedReserve selectionReserve mustCost mustAdds
  dsimp only
  omega

theorem queryCost_pending {c : Ctx} {π : Place}
    (h : MayBePresent (c.widening c.ann) π) :
    queryCost c π + sharedReserve c π = wideningCost c π + mustCost c π := by
  have lt := sharedReserve_lt c π
  unfold sharedReserve at lt ⊢
  simp only [queryCost,wideningCost,traversalCost,pendingCost,ite_eq_left h,closeAdds,selectionCharge]
  omega

/-- Exactly when the two ordinary closure allowances suffice for this bound. -/
theorem queryCost_le_widening_iff (c : Ctx) (π : Place) :
    queryCost c π ≤ wideningCost c π ↔ ¬ MayBePresent (c.widening c.ann) π := by
  constructor
  · intro le present
    have := sharedReserve_lt c π
    have eq := queryCost_pending present
    omega
  · intro settled
    exact Nat.le.intro (queryCost_settled settled)

/-- A pending root can share the two worlds' place and way allowances.
A settled root saves both visits charged for each pending place. -/
theorem query_room64_iff (c : Ctx) (π : Place) :
    64 * (totalWork c + queryCost c π) < 2 ^ 64 ↔
      if MayBePresent (c.widening c.ann) π then
        64 * (totalWork c + wideningCost c π + mustCost c π) <
          2 ^ 64 + 64 * sharedReserve c π
      else
        64 * (totalWork c + wideningCost c π) <
          2 ^ 64 + 64 * ((c.widening c.ann).places c.ann π.frame.start * 2) := by
  split
  · rename_i h
    have := queryCost_pending h
    omega
  · rename_i h
    rw [← queryCost_settled h]
    omega

variable {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {w₀ : World} {S : Start}

theorem due_new {W : eval.query.world.World} {e q t : Nat} {C : Caps} {P N K L Wd : Nat} {A : Annotations}
    (ht : W.table.places.val.length = 0) (hw : W.ways.ways.val.length = 1) (hg : W.global_sets.val = []) :
    due w₀ A S P (stepAdds C e q t P N Wd K) (metLen Wd K) L W heap [] [] ≤
      heap.cells.val.length + 1 + (3 * P * stepAdds C e q t P N Wd K + P * metLen Wd K + w₀.asks A S * L) := by
  have := spare_le (w₀ := w₀) (S := S) (P := P) (A := A) (K0 := stepAdds C e q t P N Wd K) (M := metLen Wd K)
    (J := L) W []
  unfold due held
  rw [ht, hw, hg, List.length_nil]
  omega

/-- What a stop of the graph of the known keys needs, when its cells and `given`s are below `n`. -/
theorem graph_stop_full (hctx : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hfin : {k | c.req k ≠ none}.Finite)
    {cells givens P : Nat} {s : eval.storage.Stop} (h : QueryGraph.GraphStop c ctx cells givens s)
    (hg : givens ≤ P) :
    Full (cells + (P + c.prog.definitions.length +
      3 * (c.prog.memberCount + c.prog.applicationCount c.ann) * (c.prog.definitions.length + 1) +
      (c.prog.memberCount + c.prog.applicationCount c.ann) + 2 + c.valueCost + c.prog.unitWork c.ann)) := by
  have h1 := h.2 c.valueCost fun k rv hk => Ctx.le_values hfin ReqVal.cost hk
  have hD : ctx.program.definitions.val.length = c.prog.definitions.length := hctx.1.1.length_eq
  have hM := members_le hctx.1 hwf.2.2.2.2
  have hA := apps_le (A := c.ann) hctx.1 hwf.2.2.2.2 (Encode.partsBelow_of_wf hwf.1.1)
  have hX := Nat.mul_le_mul_right (c.prog.definitions.length + 1)
    (Nat.mul_le_mul_left 3 (Nat.add_le_add hM hA))
  unfold QueryGraph.walkSize at h1
  rw [hD] at h1
  unfold Full
  omega

/-- **The work of `query`.** -/
theorem queryWork_holds : QueryWork fun c _ π => queryCost c π := by
  intro ctx heap1 c memo es place π hin hlt r heap2 heq
  have hno : ¬ Full (heap1.cells.val.length + queryCost c π) := usize_max_lt hlt
  have hS : Setup c c.ann := hin.setup
  have hfin := hS.intake.finite
  have hctx := hin.rep
  have hwf := hin.wf
  have hT := hin.total
  set S := π.frame.start with hSd
  set w₀ := c.widening c.ann with hw₀
  set C := capsOf c w₀ S with hCd
  set P := w₀.places c.ann S with hP
  set U := c.prog.unitWork c.ann with hUd
  set rt : Rate := ⟨stepAdds C c.prog.mostParts c.requestPaths c.valueCost P (w₀.runs c.ann S) (w₀.width c.ann S)
    (w₀.cost c.ann S), metLen (w₀.width c.ann S) (w₀.cost c.ann S), runLen C c.prog.mostParts P (w₀.runs c.ann S)⟩
    with hrt
  have hcost : queryCost c π = 1 + (3 * P * rt.step + P * rt.path + w₀.asks c.ann S * rt.ask) +
      P * (1 + walkAdds C U) + c.prog.memberCount * readsAdds C U + pendingCost c π P + closeAdds P + (P + c.prog.definitions.length +
      3 * (c.prog.memberCount + c.prog.applicationCount c.ann) * (c.prog.definitions.length + 1) +
      (c.prog.memberCount + c.prog.applicationCount c.ann) + 2 + c.valueCost + U) := rfl
  have hroom : ¬ Full c.valueCost := fun h => hno (h.mono (by rw [hcost]; omega))
  have V : WideEnv C ctx ctx.program.exprs.nodes.val c S P rt 1 :=
    wideEnv hS hin.representable hin.precision (seen_wide wide_table) (bounds (countable_wide hS π.frame))
      capsOf_caps (junctions_within _ _) fun k rv h => Ctx.le_values hfin ReqVal.cost h
  have hU : UnitsCap ctx U := fun d l =>
    nameable_units_size (RoomUnit.vEnv_of_rep hctx hwf hin.representable hS.planned.hshaped) d l
  have hm : Late.MadeP (wide c) c.ann S π := by
    obtain ⟨e, he, rfl⟩ := hin.entry
    exact ⟨wide_good (QueryDepthW.Rank.answer_good_widening hS _ hT e he),
      Works.hold_start (fun i h => .start h) fun Φ op t j h => .start h⟩
  obtain ⟨entry, hentry, hep⟩ := hin.entry
  have main : Post (eval.query ctx heap1 memo place) fun r => ∃ g, r.1 = .Ok g := by
    unfold eval.query
    refine post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ => ?_
    rw [Machine.run_room_ok hctx hin.representable, bind_ok]
    refine post_branch (fun _ _ => ?_) (fun e hr => by cases hr)
    refine post_bind (post_and (post_spec (Lemma.Link.QueryContract.world_new_proof (heap := heap1) (c := c) .Widening hctx hwf hin.small
      (fun h => by cases h))) (world_new_held .Widening)) ?_
    rintro W ⟨⟨hWc, hWk, hW⟩, hways, hglob, hprev, hkeys⟩
    have R : Rest C ctx ctx.program.exprs.nodes.val c S W heap1 [] :=
      rested_new hctx hwf hfin hroom hW hWc hprev (fun h => h.elim) wide_table
    have hK : Keyed c W := fun e he => by rw [hkeys] at he; cases he
    have hstart : owes c S P rt (1 + walkAdds C U) (readsAdds C U) W heap1 [] ≤ heap1.cells.val.length + 1 +
        (3 * P * rt.step + P * rt.path + w₀.asks c.ann S * rt.ask) + P * (1 + walkAdds C U) +
        c.prog.memberCount * readsAdds C U := by
      have h1 : due w₀ c.ann S P rt.step rt.path rt.ask W heap1 [] [] ≤ heap1.cells.val.length + 1 +
          (3 * P * rt.step + P * rt.path + w₀.asks c.ann S * rt.ask) := due_new (w₀ := w₀) (S := S) (A := c.ann) (heap := heap1) (W := W) (P := P) (C := C)
        (e := c.prog.mostParts) (q := c.requestPaths) (t := c.valueCost) (N := w₀.runs c.ann S)
        (K := w₀.cost c.ann S) (Wd := w₀.width c.ann S) (L := rt.ask)
        (by rw [hW.table.1.length_eq]; rfl) hways hglob
      have h2 := Nat.mul_le_mul_right (1 + walkAdds C U) (Nat.sub_le P (W.finished.val.count true))
      unfold owes owed wideDue
      rw [hkeys, List.length_nil, Nat.sub_zero, ← hw₀]
      omega
    have hp : PlaceRep ctx.program.exprs.nodes.val heap1 place entry.place := hep.symm ▸ hin.place
    have hm' : Late.MadeP (wide c) c.ann S entry.place := hep.symm ▸ hm
    refine post_bind (post_and (post_spec (CloseLoop.viable_pending_spec hS hT hentry hin.representable
      hin.precision hW hWk hwf.2.2.1 (vals := ctx.request.values.val) (by rw [hWc]) hp))
      (pending_goes hT hentry hU V R hWk hK hp hm')) ?_
    rintro ⟨r1, W1, heap2⟩ ⟨h1, e1, g1⟩
    dsimp only at h1 e1 g1 ⊢
    rw [hep] at h1 e1 g1
    unfold closeAdds at hcost
    refine post_branch (fun cl hr => ?_) (fun e hr => ?_) <;> subst hr
    swap
    · exact absurd (Full.mono e1 (by rw [hcost]; omega)) hno
    obtain ⟨hg1, ps1, G1⟩ := g1 cl rfl
    obtain ⟨ps1', ⟨hext1, hwf1, hctx1, hkind1, -, -, hW1⟩, hcl1⟩ := h1
    obtain rfl := places_unique G1.rest.rep.table hW1.table
    have s1 := G1.size
    have c1 : heap2.cells.val.length ≤ owes c S P rt (1 + walkAdds C U) (readsAdds C U) W1 heap2 ps1' :=
      le_trans (by unfold held; omega) (held_le_owes W1 heap2 ps1')
    refine post_bind (post_spec (viable_graph_spec hin hwf1 hcl1)) fun r2 h2 => ?_
    refine post_branch (fun kg hr => ?_) (fun e hr => ?_) <;> subst hr
    swap
    · refine absurd ?_ hno
      have := h2.2
      unfold Full
      omega
    refine post_bind (post_and (post_spec (close_spec hin hW1 (hctx1.trans hWc) (hkind1.trans hWk) hext1 hwf1
      (place := place) .Reaches)) (close_goes hU V G1.rest (hkind1.trans hWk) (G1.keyed hK) (heapExtends_place hext1 hin.place) hm
        .Reaches)) ?_
    rintro ⟨r3, W2, heap3⟩ ⟨h3, e3, g3⟩
    dsimp only at h3 e3 g3 ⊢
    refine post_branch (fun cl2 hr => ?_) (fun e hr => ?_) <;> subst hr
    swap
    · unfold closeAdds at e3
      exact absurd (Full.mono e3 (by rw [hcost]; omega)) hno
    obtain ⟨hg2, ps2, G2⟩ := g3 cl2 rfl
    obtain ⟨hext2, hwf2, hctx2, hkind2, ps2', -, hW2, hcl2⟩ := h3
    obtain rfl := places_unique G2.rest.rep.table hW2.table
    have s2 := G2.size
    unfold closeAdds at s2
    have c2 : heap3.cells.val.length ≤ owes c S P rt (1 + walkAdds C U) (readsAdds C U) W2 heap3 ps2' :=
      le_trans (by unfold held; omega) (held_le_owes W2 heap3 ps2')
    have hctx2' := hctx2.trans (hctx1.trans hWc)
    refine post_bind (post_spec (known_graph_spec hin hW2 hctx2' (hkind2.trans (hkind1.trans hWk)) hwf2 hcl2)) ?_
    rintro ⟨r4, W3⟩ h4
    dsimp only at h4 ⊢
    refine post_branch (fun kg2 hr => ?_) (fun e hr => ?_) <;> subst hr
    · exact post_ok.mpr ⟨_, rfl⟩
    · rw [hctx2'] at h4
      exact absurd ((graph_stop_full hctx hwf hfin h4 hg2).mono (by rw [hcost]; omega)) hno
  exact Post.out main heq

/-- The widening budget alone still proves completion for every root
that cannot have a present source, on either word width. -/
theorem queryWork_settled {memo : eval.outcome.Memo}
    {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (inputs : QueryInputs ctx heap c memo es place π)
    (settled : ¬ MayBePresent (c.widening c.ann) π)
    (room : 64 * (heap.cells.val.length + wideningCost c π) < 2 ^ Usize.numBits) :
    ∀ r heap2, eval.query ctx heap memo place = .ok (r, heap2) → ∃ g, r = .Ok g :=
  queryWork_holds ctx heap c memo es place π inputs
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      ((queryCost_le_widening_iff c π).mpr settled) _)) room)

/-- A pending query can finish when the two separate allowances would
exceed the index budget by up to the reserve they share. -/
theorem queryWork_pending {memo : eval.outcome.Memo}
    {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (inputs : QueryInputs ctx heap c memo es place π)
    (pending : MayBePresent (c.widening c.ann) π)
    (room : 64 * (heap.cells.val.length + wideningCost c π + mustCost c π) <
      2 ^ Usize.numBits + 64 * sharedReserve c π) :
    ∀ r heap2, eval.query ctx heap memo place = .ok (r, heap2) → ∃ g, r = .Ok g := by
  apply queryWork_holds ctx heap c memo es place π inputs
  dsimp only
  have := queryCost_pending pending
  omega

end Lemma.Size
