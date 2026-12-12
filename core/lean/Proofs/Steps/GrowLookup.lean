module
public import Proofs.Steps.StepLookup
public import Proofs.Steps.GrowPhase

/-! sl-run-17: the cells of `lookup` (`StepRefinesGrow.lookup`), relative to the objects of its
outcome. `step_lookup` makes the list of its expressions and places, gathers their outcomes and
applies `strict` (`F1Phase`); `lookup_out` reads the table through its index, which the heap keeps,
and interns at most the value of the instance of the row found (`value_inst`) or the raise of
`match` (`raise`): the objects of `lookupOut` (`kd_lookup_out_grow`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Link.Lists Lemma.Link.F1
open Lemma.Link.RoomLedger (SObj ObjRep)

/-- **`lookup_out` adds no cell besides the objects of `lookupOut`**: the value of the instance of
the row found, or the objects of the raise of `match`. -/
theorem kd_lookup_out_grow (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) (frame : Usize) (Φ : Frame) (vs : Slice Usize) (xs : List Value)
    (hpe : PureEnv ctx heap c)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) (hxl : xs.length ≤ 2 ^ 51)
    (hD : ∀ rows vs', xs = .keyed rows :: vs' → Distinct rows)
    (hlast : ∀ rows vs', xs = .keyed rows :: vs' → ∀ r ∈ rows, Lemma.Link.KeyRangeLast r.2) :
    eval.keyed.lookup_out ctx heap frame vs ⦃ r =>
      ∀ S : List SObj, (∀ x ∈ optObjs c Φ (lookupOut c Φ xs), x ∈ S) →
        Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  have hP : ProgramRep ctx.program c.prog := hpe.1
  have hWP : WfProgram ctx.program := hpe.2.1
  have hT : TablesRep ctx.program ctx.annotations ctx.tables := hpe.2.2.2.2.2.2
  have hwf : WfHeap ctx.program.exprs.nodes.val heap := hpe.2.2.1
  have hroomH : HeapRoom heap := hpe.2.2.2.2.1
  have hsm : CellsSmall heap := hpe.2.2.2.2.2.1
  have hlen : heap.cells.val.length + 2 < Usize.max := by unfold HeapRoom at hroomH; omega
  unfold eval.keyed.lookup_out
  step as ⟨b, hb⟩
  cases xs with
  | nil =>
    have h0 : vs.val = [] := by
      have := hvs.length_eq; simpa using this
    have hb' : b = true := by rw [hb]; simp [h0]
    simp only [hb', ↓reduceIte, spec_ok]
    exact fun S _ => grow_refl _ _ _
  | cons x xs' =>
    have hl1 : vs.val.length = xs'.length + 1 := by simpa using hvs.length_eq
    have hb' : b = false := by
      have : ¬ (vs.length = 0) := by
        show ¬ vs.val.length = 0
        omega
      simpa [this] using hb
    simp only [hb', Bool.false_eq_true, ↓reduceIte]
    step as ⟨i0, hi0⟩
    have hv0 : ValueRep ctx.program.exprs.nodes.val heap i0.val x := by
      obtain ⟨_, h⟩ := kd_forall₂_getElem hvs (j := 0) (by simp [hl1])
      simpa [hi0] using h
    have hbd : i0.val < heap.cells.val.length := by
      cases hv0 with
      | bool h | num h _ _ | amt h _ _ _ | text h _ _ | range h _ _ | list h _ _ | inst h _
        | keyed h _ _ _ =>
        exact (List.getElem?_eq_some_iff.mp h).1
    step as ⟨c0, hc0⟩
    cases hv0 with
    | bool h =>
      rw [(List.getElem?_eq_some_iff.mp h).2] at hc0
      subst hc0
      simp only [spec_ok, lookupOut]
      exact fun S _ => grow_refl _ _ _
    | num h _ _ =>
      rw [(List.getElem?_eq_some_iff.mp h).2] at hc0
      subst hc0
      simp only [spec_ok, lookupOut]
      exact fun S _ => grow_refl _ _ _
    | amt h _ _ _ =>
      rw [(List.getElem?_eq_some_iff.mp h).2] at hc0
      subst hc0
      simp only [spec_ok, lookupOut]
      exact fun S _ => grow_refl _ _ _
    | text h _ _ =>
      rw [(List.getElem?_eq_some_iff.mp h).2] at hc0
      subst hc0
      simp only [spec_ok, lookupOut]
      exact fun S _ => grow_refl _ _ _
    | range h _ _ =>
      rw [(List.getElem?_eq_some_iff.mp h).2] at hc0
      subst hc0
      simp only [spec_ok, lookupOut]
      exact fun S _ => grow_refl _ _ _
    | list h _ _ =>
      rw [(List.getElem?_eq_some_iff.mp h).2] at hc0
      subst hc0
      simp only [spec_ok, lookupOut]
      exact fun S _ => grow_refl _ _ _
    | inst h _ =>
      rw [(List.getElem?_eq_some_iff.mp h).2] at hc0
      subst hc0
      simp only [spec_ok, lookupOut]
      exact fun S _ => grow_refl _ _ _
    | @keyed _ sp sv rl h hs hsv hr =>
      have hcell := (List.getElem?_eq_some_iff.mp h).2
      rw [hcell] at hc0
      subst hc0
      dsimp only
      have hDl : Distinct rl := hD rl xs' rfl
      have hll : ∀ r ∈ rl, Lemma.Link.KeyRangeLast r.2 := hlast rl xs' rfl
      step with kd_slice_tail_spec vs (by omega) as ⟨keys, hkeys⟩
      have hkv : List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap)
          (keys.val.map (·.val)) xs' := by
        rw [hkeys]
        have := kd_forall₂_drop hvs 1
        simpa [List.map_drop] using this
      have hkmax := keys.property
      step with kd_scalars_of_loop_spec heap keys xs' hkv
        (alloc.vec.Vec.new primitives.Sc) [] .nil 0#usize (by simp)
        (by simp [alloc.vec.Vec.new]) as ⟨o, ho⟩
      cases o with
      | none =>
        simp only [spec_ok]
        simp only [List.drop_zero] at ho
        simp only [lookupOut, ho, Option.map_none]
        exact fun S _ => grow_refl _ _ _
      | some ks =>
        obtain ⟨t, ht, hks⟩ := ho
        simp only [List.drop_zero, List.nil_append] at ht hks
        dsimp only
        -- the index of the table
        have hLA : LookupsAgree heap := hwf.lookups
        obtain ⟨j, L, rs, ws, hkj, hLj, hrs, hws, hki⟩ := hLA.2.2 i0.val sp sv h
        step with TableSpec.get_spec heap.lookup_of (i0, 0#usize, 0#usize) hLA.1 as ⟨o1, ho1⟩
        rw [hkj] at ho1
        cases o1 with
        | none => simp at ho1
        | some at0 =>
          simp only [Option.map_some, Option.some.injEq] at ho1
          dsimp only
          have hjl : j < heap.lookups.val.length := (List.getElem?_eq_some_iff.mp hLj).1
          step as ⟨ki, hki'⟩
          have hkiL : ki = L := by
            have hL2 := hLj
            rw [← ho1, List.getElem?_eq_getElem (by omega)] at hL2
            rw [hki']
            exact Option.some.inj hL2
          subst hkiL
          rw [hrs, bind_ok, hws, bind_ok]
          obtain ⟨rs', hrs', hrsv⟩ := spec_imp_exists (rows_of_spec heap sp hs)
          rw [hrs] at hrs'
          obtain rfl := Result.ok_injective hrs'
          obtain ⟨ws', hws', hwsv⟩ := spec_imp_exists (ids_of_spec heap sv hsv)
          rw [hws] at hws'
          obtain rfl := Result.ok_injective hws'
          have hr1 : RowsRep ctx.program.exprs.nodes.val heap (ws.val.map (·.val)) rs.val rl := by
            rw [hrsv, hwsv]; exact hr
          have hsmall : rs.val.length ≤ 2 ^ 30 := by
            have := hsm _ (List.mem_of_getElem? h)
            simp only [CellSmall] at this
            rw [hrsv, HeapSpec.spanOf_length hs]
            exact this.1
          have hroom : rs.val.length + 2 ≤ Usize.max := by
            have : 2 ^ 30 + 2 ≤ Usize.max := by scalar_tac
            omega
          obtain ⟨L', hL', hidx⟩ := spec_imp_exists
            (kd_keyed_index_spec heap rs ws rl hr1 hll hroom)
          rw [hki] at hL'
          obtain rfl := Result.ok_injective hL'
          have hsc := kd_mapM_scOf ht
          step with kd_find_row_spec heap rs ws rl hr1 ki hidx keys xs' hkv
            (alloc.vec.Vec.deref ks) t (by simpa [s1_deref_val] using hks) hsc hDl
            as ⟨found, hf1, hf2⟩
          simp only [lookupOut, ht, Option.map_some]
          cases found with
          | none =>
            dsimp only
            step with kd_copy_ids_spec keys as ⟨v1, hv1⟩
            have hreq : Lists.RequirementRep ctx.program.exprs.nodes.val heap
                (eval.heap.Requirement.Match v1) (.match_ xs') := by
              show List.Forall₂ _ (ids v1) xs'
              unfold ids
              rw [hv1]
              exact hkv
            obtain ⟨o1, heap1, hr1', hg1⟩ := s1_spec_exists_pair
              (s1_raise_grow (c := c) hP hT rfl hwf hWP.1 (by unfold HeapRoom at hroomH; omega) hΦ
                hreq)
            rw [hr1']
            refine spec_bind (Pₘ := fun x => x = (o1, heap1)) ((spec_ok _).mpr rfl) ?_
            intro x hx
            subst hx
            apply (spec_ok _).mpr
            rw [dite_eq_right (kd_lookup_none rl t (hf2 rfl))]
            intro S hS
            exact hg1 S fun y hy => hS y (by simp only [optObjs, outObjs_raise]; exact hy)
          | some row =>
            obtain ⟨hrow, hmatch⟩ := hf1 row rfl
            dsimp only
            step as ⟨r1, hr1'⟩
            obtain ⟨I, ks0, hrl, hI, -, -⟩ := kd_rowsRep_get hr1 row.val hrow
            obtain ⟨i1, heap1, hvi, hint, hv1⟩ :=
              s1_value_inst hwf (by omega) r1.instance I (by rw [hr1']; exact hI)
            rw [hvi]
            simp only [bind_ok]
            obtain ⟨hh, hch⟩ := kd_lookup_choose rl hDl t row.val I ks0 hrl hmatch
            rw [dite_eq_left hh, hch]
            refine (spec_ok _).mpr ?_
            intro S hS
            exact grow_of_interned hint (o := .val (.inst I)) hv1
              (hS _ (by simp [optObjs, outObjs]))

/-- The rule of `lookup` is a phase rule (`F1Phase`): the places of its table and keys, `gather`,
`strict` and `lookup_out`. -/
theorem lookup_exec (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (place : eval.outcome.Place) (t : Usize) (ks : alloc.vec.Vec Usize)
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Lookup t ks))
    (exprs : alloc.vec.Vec Usize)
    (hex : (do
      let e ← alloc.vec.Vec.push (alloc.vec.Vec.new Usize) t
      eval.steps_lists.step_lookup_loop (alloc.vec.Vec.deref ks) e 0#usize) = ok exprs)
    (reads : alloc.vec.Vec eval.outcome.Place)
    (hreads : eval.reads.places_of place.frame (alloc.vec.Vec.deref exprs) = ok reads) :
    eval.steps.step ctx heap memo place 0#usize = F1Phase memo reads heap
      (fun h vs => eval.keyed.lookup_out ctx h place.frame (alloc.vec.Vec.deref vs)) := by
  rw [step_eq_lookup hn]
  unfold eval.steps_lists.step_lookup F1Phase
  rw [← Std.bind_assoc, hex]
  simp only [bind_ok, hreads]
  congr 1

/-- **`StepRefinesGrow.lookup`**: the rule of `lookup` adds no cell besides the objects of its
outcome. -/
theorem stepGrow_lookup : StepRefinesGrow.lookup := by
  rintro ctx heap c L memo es place ⟨Φ, e⟩ henv ⟨hfr, hex⟩ hfam - hHas' hE s heap' hstep S hS
  cases e with
  | lookup xt xks =>
    have hHas : c.prog.HasExpr (.lookup xt xks) := by
      rcases hHas' with h | ⟨m, u, h⟩
      · exact h
      · exact absurd h (by simp)
    cases hex with
    | @lookup _ t ks _ _ hn ht hks =>
      have hks' : List.Forall₂ (ExprRep ctx.program.exprs.nodes.val)
          ((alloc.vec.Vec.deref ks).val.map (·.val)) xks := by
        rw [deref_val]; simpa [ids] using hks
      have hkl' : (alloc.vec.Vec.deref ks).val.length < Usize.max := by
        rw [deref_val]
        exact lookup_keys_small henv.2.2.1 hHas hks
      obtain ⟨exprs, hexprs, hev⟩ := spec_imp_exists (lookup_exprs_spec t (alloc.vec.Vec.deref ks) hkl')
      have hx : List.Forall₂ (ExprRep ctx.program.exprs.nodes.val)
          ((alloc.vec.Vec.deref exprs).val.map (·.val)) (xt :: xks) := by
        rw [deref_val, hev]; exact .cons ht hks'
      obtain ⟨reads, hreads, hrd⟩ := spec_imp_exists
        (places_of_rep place.frame Φ (alloc.vec.Vec.deref exprs) (xt :: xks) hfr hx)
      have hD : ∀ rows, Memo.ofEntries es ⟨Φ, xt⟩ = some (.val (.keyed rows)) → Distinct rows :=
        fun rows hm => hE.lookupDistinct xt xks rfl _ (by simp) rows hm
      have hRL : ∀ rows, Memo.ofEntries es ⟨Φ, xt⟩ = some (.val (.keyed rows)) →
          ∀ r ∈ rows, Lemma.Link.KeyRangeLast r.2 :=
        fun rows hm => hE.lookupRangeLast xt xks rfl rows hm
      refine f1_phase_grow henv reads (ps' := lookupPlaces Φ xt xks) hrd
        (fun xs => xs.length ≤ 2 ^ 51 ∧ (∀ rows vs', xs = .keyed rows :: vs' → Distinct rows) ∧
          ∀ rows vs', xs = .keyed rows :: vs' → ∀ r ∈ rows, Lemma.Link.KeyRangeLast r.2)
        (lookupOut c Φ) ?_
        (fun h vs => eval.keyed.lookup_out ctx h place.frame (alloc.vec.Vec.deref vs))
        (lookup_exec ctx heap memo place t ks hn exprs hexprs reads hreads) ?_ ?_ s heap' hstep S hS
      · intro os' xs hg hxs
        exact ⟨lk_values_length (lookup_arity henv.2.2.1 hHas) hg hxs,
          lookup_distinct hD (rest := xks.map fun e => ⟨Φ, e⟩) hg hxs,
          lookup_distinct hRL (rest := xks.map fun e => ⟨Φ, e⟩) hg hxs⟩
      · intro vs xs hvs hside r heap2 hr S' hS'
        obtain ⟨⟨r1, h1⟩, hr1, hg⟩ := spec_imp_exists
          (kd_lookup_out_grow ctx heap c place.frame Φ (alloc.vec.Vec.deref vs) xs
            (pureEnv_self' henv) hfr (by rw [ValuesRep, deref_val]; exact hvs) hside.1 hside.2.1
            hside.2.2)
        rw [hr1] at hr
        obtain ⟨-, rfl⟩ := Prod.mk.inj (s1_ok_inj hr)
        exact hg S' hS'
      · intro M os o hgets ho
        exact Step.lookup hgets ho
  | _ => exact absurd hfam (by simp [Fam.lookup])

end Lemma.Link
