module
public import Proofs.F1.PrimOut
public import Proofs.Steps.StepRaise
public import Proofs.Steps.KeyedBasics
public import Proofs.Math.LinkExact
public import Proofs.Steps.GivenCells
public import Proofs.Steps.GivenAccess
public import Proofs.Encode.Exprs

/-! Package F1: `num_of`, `size_out`, `size_place` and `size_places` of `core/src/eval/units.rs`
(`Ir.numOf`, `Ir.sizeOut`, `Ir.sizePlaces`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.F1

open Lemma.Ir

/-- The number that a value is. -/
theorem num_of_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} {v : Usize} {x : Value}
    (hv : ValueRep nodes heap.cells.val v.val x) :
    eval.cells.num_of heap v ⦃ r =>
      match numOf x with
      | none => r = none
      | some q => ∃ r', r = some r' ∧ Rational.Valid r' ∧ Rational.toQ r' = q ⦄ := by
  unfold eval.cells.num_of
  cases hv with
  | num h hv hq =>
    rw [given_index_cell heap v _ h]
    step as ⟨r', hr'⟩
    subst hr'
    simp only [numOf]
    exact ⟨_, rfl, hv, hq⟩
  | amt h hv hq hm =>
    rw [given_index_cell heap v _ h]
    step as ⟨r', hr'⟩
    subst hr'
    simp only [numOf]
    exact ⟨_, rfl, hv, hq⟩
  | bool h => rw [given_index_cell heap v _ h]; simp [numOf]
  | text h hp => rw [given_index_cell heap v _ h]; simp [numOf]
  | range h hx hy => rw [given_index_cell heap v _ h]; simp [numOf]
  | list h ht => rw [given_index_cell heap v _ h]; simp [numOf]
  | inst h hj => rw [given_index_cell heap v _ h]; simp [numOf]
  | keyed h hr => rw [given_index_cell heap v _ h]; simp [numOf]

theorem size_out_loop_spec (sources : alloc.vec.Vec Usize) (copy : alloc.vec.Vec Usize) (i : Usize)
    (hi : i.val ≤ sources.val.length) (hc : copy.val = sources.val.take i.val) :
    eval.units.size_out_loop sources copy i ⦃ r => r.val = sources.val ⦄ := by
  unfold eval.units.size_out_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => sources.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ sources.val.length ∧ q.1.val = sources.val.take q.2.val)
  · rintro ⟨w, j⟩ ⟨hj, hq⟩
    simp only at hj hq ⊢
    unfold eval.units.size_out_loop.body
    have hl := alloc.vec.Vec.len_val sources
    by_cases hlt : j < alloc.vec.Vec.len sources
    · have hjl : j.val < sources.val.length := by scalar_tac
      obtain ⟨x, hx⟩ : ∃ x, sources.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hjl⟩
      have hid : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) sources j =
          ok x := by
        simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hx]
      simp only [hlt, ↓reduceIte, hid, bind_ok]
      have hwl : w.val.length = j.val := by
        have := congrArg List.length hq
        simpa [Nat.min_eq_left hj] using this
      have hdp : sources.val.length ≤ Usize.max := sources.property
      have hbd : w.val.length < Usize.max := by omega
      step as ⟨w1, hw1⟩
      step as ⟨j1, hj1⟩
      have hj1v : j1.val = j.val + 1 := by scalar_tac
      refine ⟨by omega, ?_, by omega⟩
      rw [hj1v, hw1, List.take_add_one, hx]
      simp [hq]
    · have hjv : j.val = sources.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte, spec_ok]
      rw [hjv, List.take_length] at hq
      exact hq
  · exact ⟨hi, hc⟩

/-- The size of a unit from the outcome of its row: at most two cells (the violation). -/
theorem size_out_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hp : ProgramRep ctx.program c.prog) (hW : WfProgram ctx.program)
    (hwf : WfHeap ctx.program.exprs.nodes.val heap.cells.val) (hsm : CellsSmall heap)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) {frame m u : Usize} {Φ : Frame} {ml ul : Nat}
    (hfr : FrameRep ctx.program.exprs.nodes.val heap.cells.val frame.val Φ) (hm : NatRep m ml)
    (hu : NatRep u ul) {o : eval.outcome.Outcome} {o' : Outcome}
    (ho : OutcomeRep ctx.program.exprs.nodes.val heap.cells.val o o') :
    eval.units.size_out ctx heap frame m u o ⦃ r => Lists.Grew ctx.program.exprs.nodes.val heap r.2 2 ∧
      OptOutcomeRep ctx.program.exprs.nodes.val r.2.cells.val r.1 (sizeOut c Φ ml ul o') ⦄ := by
  unfold eval.units.size_out
  cases ho with
  | @val v x hv =>
    simp only
    step with num_of_spec hv as ⟨r, hr⟩
    cases hn : numOf x with
    | none =>
      rw [hn] at hr
      subst hr
      simp only [sizeOut, hn, spec_ok]
      exact ⟨(Lists.Grew.refl hwf).mono (by omega), trivial⟩
    | some q =>
      rw [hn] at hr
      obtain ⟨r', rfl, hrv, hrq⟩ := hr
      obtain ⟨z, hz, hzb⟩ := rationals_is_zero_ok hrv.wf
      obtain ⟨ng, hng, hngb⟩ := rationals_is_negative_ok hrv.wf
      simp only [hz, bind_ok]
      have hraise : ∀ (e : Prop), (e ↔ q ≤ 0) → e → eval.outcomes.raise ctx heap frame
          (eval.heap.Req.ScalePositive m u r') ⦃ o2 heap2 => Lists.Grew ctx.program.exprs.nodes.val heap heap2 2 ∧
            OutcomeRep ctx.program.exprs.nodes.val heap2.cells.val o2 (c.raise Φ (.scalePositive ml ul q)) ⦄ := by
        intro e _ _
        have hreq : ReqRep ctx.program.exprs.nodes.val heap.cells.val
            (eval.heap.Req.ScalePositive m u r') (.scalePositive ml ul q) := ⟨hm, hu, hrv, hrq⟩
        have := s1_raise hp rfl hwf hW hroom hsm hfr hreq
        refine spec_mono this ?_
        intro ⟨o2, heap2⟩ ⟨h1, h2, h3, h4, h5⟩
        exact ⟨⟨h1, h2, h3, fun _ => h4⟩, h5⟩
      by_cases hz' : z = true
      · simp only [hz', ↓reduceIte]
        have hq0 : q ≤ 0 := by have := hzb.mp hz'; rw [← hrq]; exact le_of_eq this
        step with hraise (q ≤ 0) Iff.rfl hq0 as ⟨o2, heap2, hg, hrep⟩
        simp only [sizeOut, hn, hq0, ↓reduceIte]
        exact ⟨hg, hrep⟩
      · simp only [hz', Bool.false_eq_true, ↓reduceIte, hng, bind_ok]
        by_cases hng' : ng = true
        · simp only [hng', ↓reduceIte]
          have hq0 : q ≤ 0 := by have := hngb.mp hng'; rw [← hrq]; exact le_of_lt this
          step with hraise (q ≤ 0) Iff.rfl hq0 as ⟨o2, heap2, hg, hrep⟩
          simp only [sizeOut, hn, hq0, ↓reduceIte]
          exact ⟨hg, hrep⟩
        · simp only [hng', Bool.false_eq_true, ↓reduceIte]
          simp only [spec_ok]
          have hq0 : ¬ q ≤ 0 := by
            intro h
            rcases lt_or_eq_of_le h with h | h
            · exact hng' (hngb.mpr (by rw [hrq]; exact h))
            · exact hz' (hzb.mpr (by rw [hrq]; exact h))
          simp only [sizeOut, hn, hq0, ↓reduceIte]
          exact ⟨(Lists.Grew.refl hwf).mono (by omega), OutcomeRep.val hv⟩
  | @violation vv ss hne hss =>
    simp only
    have hl : vv.val.length ≤ Usize.max := vv.property
    step with size_out_loop_spec vv (alloc.vec.Vec.new Usize) 0#usize (by simp)
      (by simp [alloc.vec.Vec.new]) as ⟨cp, hcp⟩
    simp only [sizeOut]
    refine ⟨(Lists.Grew.refl hwf).mono (by omega), ?_⟩
    have : OutcomeRep ctx.program.exprs.nodes.val heap.cells.val (.Violation cp) (.violation ss hne) :=
      .violation hne (by simpa [ids, hcp] using hss)
    exact this

/-- The place of the size of a unit is one of the nodes of the table. -/
theorem size_of_expr_spec {ctx : eval.context.Ctx} (hwe : WfExprs ctx.program.exprs.nodes.val)
    {m u : Usize} {ml ul : Nat} (hm : NatRep m ml) (hu : NatRep u ul)
    (hex : ∃ i, ExprRep ctx.program.exprs.nodes.val i (.sizeOf ml ul)) :
    eval.context.Ctx.size_of_expr ctx m u ⦃ i => ExprRep ctx.program.exprs.nodes.val i.val (.sizeOf ml ul) ⦄ := by
  unfold eval.context.Ctx.size_of_expr
  have hnv : ∀ n ∈ ctx.program.exprs.nodes.val, NodeValid n := by
    intro n hn
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hn
    exact hwe.2.2 i n hi
  step with Encode.exprs_find_spec ctx.program.exprs (.SizeOf m u) hnv (by simp [NodeValid]) as ⟨o, ho⟩
  cases o with
  | none =>
    exfalso
    obtain ⟨i, hi⟩ := hex
    cases hi with
    | @sizeOf _ m' u' _ _ h hm' hu' =>
      have e1 : m' = m := UScalar.eq_of_val_eq (hm'.1.trans hm.1.symm)
      have e2 : u' = u := UScalar.eq_of_val_eq (hu'.1.trans hu.1.symm)
      subst e1 e2
      exact ho _ _ h rfl
  | some k =>
    simp only [spec_ok]
    exact ExprRep.sizeOf ho.1 hm hu

/-- The place that the Lean reads for the size of a unit in the instance that an outcome is. -/
def sizePlaceOf (n : Nat × Nat) (o : Outcome) : Option Place :=
  match o with
  | .val (.inst j) => some ⟨j.sizeFrame, .sizeOf n.1 n.2⟩
  | _ => none

theorem sizePlaces_eq (nl : List (Nat × Nat)) (os : List Outcome) :
    sizePlaces nl os = (nl.zip os).filterMap fun p => sizePlaceOf p.1 p.2 := by
  unfold sizePlaces sizePlaceOf
  rfl

/-- A place that may be none, and what the Lean reads. -/
def OptPlaceRep (nodes : List ir.program.Node) (cells : List eval.heap.Cell)
    (r : Option eval.outcome.Place) (l : Option Place) : Prop :=
  match r, l with
  | none, none => True
  | some p, some q => PlaceRep nodes cells p q
  | _, _ => False

theorem value_not_inst {nodes : List ir.program.Node} {cells : List eval.heap.Cell} {v : Nat}
    {x : Value} (hx : ∀ I, x ≠ .inst I) (hv : ValueRep nodes cells v x) :
    ∃ c, cells[v]? = some c ∧ ∀ i, c ≠ .Inst i := by
  cases hv with
  | bool h => exact ⟨_, h, by simp⟩
  | num h _ _ => exact ⟨_, h, by simp⟩
  | amt h _ _ _ => exact ⟨_, h, by simp⟩
  | text h _ => exact ⟨_, h, by simp⟩
  | range h _ _ => exact ⟨_, h, by simp⟩
  | list h _ => exact ⟨_, h, by simp⟩
  | inst h hj => exact absurd rfl (hx _)
  | keyed h _ => exact ⟨_, h, by simp⟩

theorem size_place_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    (hwf : WfHeap ctx.program.exprs.nodes.val heap.cells.val) (hwe : WfExprs ctx.program.exprs.nodes.val)
    (hroom : heap.cells.val.length + 1 ≤ Usize.max) {nm : Usize × Usize} {nl : Nat × Nat}
    (hn : NatRep nm.1 nl.1 ∧ NatRep nm.2 nl.2)
    (hex : ∃ i, ExprRep ctx.program.exprs.nodes.val i (.sizeOf nl.1 nl.2))
    {o : eval.outcome.Outcome} {o' : Outcome}
    (ho : OutcomeRep ctx.program.exprs.nodes.val heap.cells.val o o') :
    eval.units.size_place ctx heap nm o ⦃ r => Lists.Grew ctx.program.exprs.nodes.val heap r.2 1 ∧
      OptPlaceRep ctx.program.exprs.nodes.val r.2.cells.val r.1 (sizePlaceOf nl o') ⦄ := by
  obtain ⟨n1, n2⟩ := nm
  unfold eval.units.size_place
  cases ho with
  | @val v x hv =>
    simp only
    cases x with
    | inst I =>
      cases hv with
      | inst hc hj =>
        rw [given_instance_of_value heap v _ hc]
        simp only [bind_ok]
        obtain ⟨fr, heap1, hfr, hint, hrep⟩ := s1_make_frame hwf hwe hroom _ I hj none none trivial
        rw [hfr]
        simp only [bind_ok]
        have hg : Lists.Grew ctx.program.exprs.nodes.val heap heap1 1 :=
          ⟨hint.1, hint.2.1, hint.2.2.2.1, fun hs => s1_small_of_interned hs hint (by simp [S1CellSmall])⟩
        have hex' := size_of_expr_spec hwe hn.1 hn.2 hex
        step with hex' as ⟨e, he⟩
        simp only [sizePlaceOf, OptPlaceRep, Instance.sizeFrame]
        exact ⟨hg, hrep, he⟩
    | bool _ | num _ | amt _ _ | text _ | range _ _ | list _ | keyed _ =>
      obtain ⟨cc, hc, hnot⟩ := value_not_inst (by intro I h; cases h) hv
      rw [given_instance_of_value_other heap v cc hc hnot]
      simp only [bind_ok, spec_ok]
      exact ⟨(Lists.Grew.refl hwf).mono (by omega), by simp [sizePlaceOf, OptPlaceRep]⟩
  | violation hne hss =>
    simp only [spec_ok]
    exact ⟨(Lists.Grew.refl hwf).mono (by omega), by simp [sizePlaceOf, OptPlaceRep]⟩

theorem sizePlaces_prefix (nl : List (Nat × Nat)) (os : List Outcome) (i : Nat)
    (hi : i < (nl.zip os).length) :
    ((nl.zip os).take (i + 1)).filterMap (fun p => sizePlaceOf p.1 p.2) =
      ((nl.zip os).take i).filterMap (fun p => sizePlaceOf p.1 p.2) ++
        (sizePlaceOf (nl.zip os)[i].1 (nl.zip os)[i].2).toList := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.filterMap_append]
  generalize (nl.zip os)[i] = e
  cases h : sizePlaceOf e.1 e.2 <;> simp [h]

theorem f1_forall₂_snoc {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} {a : α} {b : β}
    (h : List.Forall₂ R l m) (hab : R a b) : List.Forall₂ R (l ++ [a]) (m ++ [b]) :=
  forall₂_snoc' h hab

/-- The loop of `size_places`. -/
theorem size_places_loop_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    (hwf : WfHeap ctx.program.exprs.nodes.val heap.cells.val) (hwe : WfExprs ctx.program.exprs.nodes.val)
    (names : Slice (Usize × Usize)) (os : Slice eval.outcome.Outcome) (nl : List (Nat × Nat))
    (os' : List Outcome)
    (hn : List.Forall₂ (fun (p : Usize × Usize) (q : Nat × Nat) => NatRep p.1 q.1 ∧ NatRep p.2 q.2)
      names.val nl)
    (hos : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap.cells.val) os.val os')
    (hex : ∀ q ∈ nl, ∃ i, ExprRep ctx.program.exprs.nodes.val i (.sizeOf q.1 q.2))
    (hroom : heap.cells.val.length + names.val.length + 1 ≤ Usize.max) :
    eval.units.size_places_loop ctx heap names os (alloc.vec.Vec.new eval.outcome.Place) 0#usize ⦃ r =>
      Lists.Grew ctx.program.exprs.nodes.val heap r.2 (nl.zip os').length ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.cells.val) r.1.val (sizePlaces nl os') ⦄ := by
  have hnl := hn.length_eq
  have hosl := hos.length_eq
  have hzl : (nl.zip os').length = min nl.length os'.length := List.length_zip
  unfold eval.units.size_places_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × Usize) =>
      (nl.zip os').length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ (nl.zip os').length ∧
      Lists.Grew ctx.program.exprs.nodes.val heap q.1 q.2.2.val ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val q.1.cells.val) q.2.1.val
        (((nl.zip os').take q.2.2.val).filterMap fun p => sizePlaceOf p.1 p.2))
  · rintro ⟨h, pl, j⟩ ⟨hj, hg, hpl⟩
    simp only at hj hg hpl ⊢
    unfold eval.units.size_places_loop.body
    have hl1 := Slice.len_val names
    have hl2 := Slice.len_val os
    by_cases hlt : j.val < (nl.zip os').length
    · have hjn : j < Slice.len names := by scalar_tac
      have hjo : j < Slice.len os := by scalar_tac
      simp only [hjn, hjo, ↓reduceIte]
      have hjnl : j.val < names.val.length := by omega
      have hjol : j.val < os.val.length := by omega
      obtain ⟨nj, hnj⟩ : ∃ x, names.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hjnl⟩
      obtain ⟨oj, hoj⟩ : ∃ x, os.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hjol⟩
      obtain ⟨nlj, hnlj⟩ : ∃ x, nl[j.val]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨osj, hosj⟩ : ∃ x, os'[j.val]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hrn := forall₂_getElem?' hn hnj hnlj
      have hro := forall₂_getElem?' hos hoj hosj
      have ixn : Slice.index_usize names j = ok nj := by simp [Slice.index_usize, hnj]
      have ixo : Slice.index_usize os j = ok oj := by simp [Slice.index_usize, hoj]
      simp only [ixn, ixo, bind_ok]
      have hroomj : h.cells.val.length + 1 ≤ Usize.max := by
        have := hg.2.2.1; omega
      have hro' := Lists.outcomeMono hg.1 hro
      have hexj := hex nlj (List.mem_of_getElem? hnlj)
      have hexj' : ∃ i, ExprRep ctx.program.exprs.nodes.val i (.sizeOf nlj.1 nlj.2) := hexj
      step with size_place_spec hg.2.1 hwe hroomj hrn hexj' hro' as ⟨o1, h1, hg1, hrep1⟩
      have hzj : (nl.zip os')[j.val]? = some (nlj, osj) := by simp [List.getElem?_zip_eq_some, hnlj, hosj]
      have hpre := sizePlaces_prefix nl os' j.val hlt
      have hz : (nl.zip os')[j.val] = (nlj, osj) := by
        have := List.getElem?_eq_getElem hlt
        rw [hzj] at this; exact (Option.some.inj this).symm
      rw [hz] at hpre
      simp only at hpre
      cases hso : sizePlaceOf nlj osj with
      | none =>
        cases o1 with
        | some _ => simp [hso, OptPlaceRep] at hrep1
        | none =>
          simp only
          step as ⟨j1, hj1⟩
          have hj1v : j1.val = j.val + 1 := by scalar_tac
          refine ⟨by omega, ?_, ?_, by omega⟩
          · rw [hj1v]; exact hg.trans hg1
          · rw [hj1v, hpre, hso]
            simpa using Lists.placesMono hg1.1 hpl
      | some p2 =>
        cases o1 with
        | none => simp [hso, OptPlaceRep] at hrep1
        | some p1 =>
          simp only [hso, OptPlaceRep] at hrep1
          simp only
          have hplen : pl.val.length < Usize.max := by
            have := hpl.length_eq
            have h3 : (List.filterMap (fun p => sizePlaceOf p.1 p.2) (List.take j.val (nl.zip os'))).length
              ≤ (List.take j.val (nl.zip os')).length := List.length_filterMap_le _ _
            have h4 : (List.take j.val (nl.zip os')).length ≤ j.val := by simp
            omega
          step as ⟨pl1, hpl1⟩
          step as ⟨j1, hj1⟩
          have hj1v : j1.val = j.val + 1 := by scalar_tac
          refine ⟨by omega, ?_, ?_, by omega⟩
          · rw [hj1v]; exact hg.trans hg1
          · rw [hj1v, hpre, hso, hpl1]
            simp only [Option.toList_some]
            exact f1_forall₂_snoc (Lists.placesMono hg1.1 hpl) hrep1
    · have hjv : j.val = (nl.zip os').length := by omega
      by_cases hjn : j < Slice.len names
      · have hjo : ¬ j < Slice.len os := by scalar_tac
        simp only [hjn, hjo, ↓reduceIte, spec_ok]
        rw [hjv, List.take_length] at hpl
        rw [hjv] at hg
        exact ⟨hg, hpl⟩
      · simp only [hjn, ↓reduceIte, spec_ok]
        rw [hjv, List.take_length] at hpl
        rw [hjv] at hg
        exact ⟨hg, hpl⟩
  · refine ⟨by simp, (Lists.Grew.refl hwf).mono (by simp), ?_⟩
    simp [alloc.vec.Vec.new]

end Lemma.Link.F1
