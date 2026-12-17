module
import Proofs.Machine.History
public import Proofs.Machine.PlacedAdd
public import Proofs.Machine.PlacedSem
public import Proofs.Machine.SweepPlace
public import Proofs.Machine.ScanCore
public import Proofs.Encode.IntakeReach
public import Proofs.Encode.IntakeParts
public import Proofs.Plan.OccRep

/-! `placed_from`, the run from a place of the request and the places that
it gives (`PlacedStep`): the places its rule reads, which the machine kept when it made the entry,
and the parts of its expression in its frame (`rule_places`), the body of a list operator in the
frame of each element of its list (`add_element_places`), and the places that its value gives and
the sizes of the units of the instances inside it (`add_value_places`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Link.Encode Lemma.Ir

/-- The places of the rule of a place: the places that its entry reads, and the parts of its
expression in its frame. -/
def RulePlaces (es : List Entry) (π0 π : Place) : Prop :=
  (∃ e ∈ es, e.place = π0 ∧ π ∈ e.reads) ∨ ∃ x ∈ π0.expr.framedParts, π = ⟨π0.frame, x⟩

/-- The parts outside the bodies of a node are the parts of its expression in its frame. -/
theorem framedParts_rep {nodes : List ir.program.Node} {i : Nat} {e : Expr} {n : ir.program.Node}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some n) :
    List.Forall₂ (fun j x => ExprRep nodes j x) (partsOutside n) e.framedParts := by
  obtain ⟨n', hn', hnone, hsome⟩ := exprRep_partsOutside h
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  unfold Expr.framedParts
  rcases hb : e.bodyOp? with _ | ⟨l, b⟩
  · exact hnone hb
  · obtain ⟨j, hj, hl⟩ := hsome l b hb
    rw [hj]
    exact List.Forall₂.cons hl .nil

theorem vec_index_usize_ok {T : Type} (v : alloc.vec.Vec T) (i : Usize) (x : T)
    (h : v.val[i.val]? = some x) : alloc.vec.Vec.index_usize v i = ok x := by
  simp [alloc.vec.Vec.index_usize, h]

theorem rule_places_spec {c : Ctx} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {es E : List Entry} {memo : eval.outcome.Memo}
    {kept : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)} {p : eval.outcome.Place} {π0 : Place}
    (hn : WfExprs ctx.program.exprs.nodes.val) (hw : WfHeap ctx.program.exprs.nodes.val heap)
    (hm : MemoRep c ctx.program.exprs.nodes.val heap memo es) (hdup : (es.map (·.place)).Nodup)
    (hk : KeptRep ctx.program.exprs.nodes.val heap kept es)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π0) (he : HasEntry es π0)
    (hparts : π0.expr.parts.length ≤ 2 ^ 28) (hmax : 2 ^ 28 < Usize.max) (hB : E.length < Usize.max)
    (hin : ∀ π, RulePlaces es π0 π → ∃ e ∈ E, e.place = π) :
    eval.machine.rule_places ctx memo (alloc.vec.Vec.deref kept) p ⦃ r =>
      ∃ ps, PlaceSetRep ctx.program.exprs.nodes.val heap r ps ∧ ps.Nodup ∧
        ∀ π, π ∈ ps ↔ RulePlaces es π0 π ⦄ := by
  unfold eval.machine.rule_places
  step with index_of_spec hn hw hm hp as ⟨o, ho⟩
  cases o with
  | none =>
    exfalso
    obtain ⟨e, he1, hep⟩ := he
    exact (ho.1.mp rfl) e he1 hep
  | some k =>
    obtain ⟨e, hek, hep⟩ := ho.2 k rfl
    simp only
    obtain ⟨rs, hrs, hrse⟩ := forall₂_getElem?_right hk hek
    have hkl : k.val < kept.val.length := (List.getElem?_eq_some_iff.mp hrs).1
    have hidx : Slice.index_usize (alloc.vec.Vec.deref kept) k = ok rs := by
      simp [Slice.index_usize, alloc.vec.Vec.deref, hrs]
    simp only [hidx, bind_ok]
    -- the places that the entry reads
    have hrd : ∀ π, π ∈ e.reads ↔ ∃ e' ∈ es, e'.place = π0 ∧ π ∈ e'.reads := by
      intro π
      constructor
      · intro h; exact ⟨e, List.mem_of_getElem? hek, hep, h⟩
      · rintro ⟨e', he', hp', hr'⟩
        have : e' = e :=
          List.inj_on_of_nodup_map hdup he' (List.mem_of_getElem? hek) (hp'.trans hep.symm)
        subst this
        exact hr'
    step with placeSet_new_spec ctx.program.exprs.nodes.val heap as ⟨s0, hs0, hs0e⟩
    have hadd := reads_loop_spec hn hw s0 rs (ps0 := []) (qs := e.reads) hs0 List.nodup_nil hrse hB
      (fun l hl hsub => nodup_places_length_le hl (fun π hπ => by
        rcases hsub π hπ with h | h
        · simp at h
        · exact hin π (Or.inl ((hrd π).mp h))))
    step with hadd as ⟨pl, ps1, hps1, hnd1, hmem1⟩
    obtain ⟨n, hn1, -, -⟩ := exprRep_partsOutside hp.2
    simp only [vec_index_usize_ok _ _ _ hn1, bind_ok]
    have hfr := framedParts_rep hp.2 hn1
    have hpl : (partsOutside n).length < Usize.max := by
      have h1 := hfr.length_eq
      have h2 : π0.expr.framedParts.length ≤ 2 ^ 28 := by
        unfold Expr.framedParts
        split <;> simp_all
      omega
    step with parts_outside_bodies_spec n hpl as ⟨parts, hparts'⟩
    have hxs : List.Forall₂ (fun (j : Usize) x => ExprRep ctx.program.exprs.nodes.val j.val x)
        parts.val π0.expr.framedParts := by
      unfold ids at hparts'
      rw [← hparts'] at hfr
      exact List.forall₂_map_left_iff.mp hfr
    refine spec_mono (parts_loop_spec hn hw p.frame hp.1 pl parts hps1 hnd1 hxs hB
      (fun l hl hsub => nodup_places_length_le hl (fun π hπ => by
        rcases hsub π hπ with h | h
        · rcases (hmem1 π).mp h with h | h
          · simp at h
          · exact hin π (Or.inl ((hrd π).mp h))
        · exact hin π (Or.inr h)))) ?_
    rintro r ⟨ps, hps, hnd, hmem⟩
    refine ⟨ps, hps, hnd, fun π => ?_⟩
    rw [hmem π, hmem1 π, RulePlaces, ← hrd π]
    simp

/-- The places of the body of a list operator in the frame of each element of its list, by the
outcomes of an answer (`MayRead.element`). -/
def ElemStep (es : List Entry) (π0 π : Place) : Prop :=
  ∃ l b v ts, π0.expr.bodyOp? = some (l, b) ∧ Memo.ofEntries es ⟨π0.frame, l⟩ = some (.val v) ∧
    v.asList? = some ts ∧ ElemPlaces π0.frame π0.expr b ts ts.length π

/-- The places of the body of a list operator in the frames of the elements of a list: as many as
the elements, each once. -/
theorem elem_list (Φ : Frame) (e b : Expr) (ts : List Thunk) :
    ∃ el : List Place, el.length = ts.length ∧ el.Nodup ∧
      ∀ x ∈ el, ElemPlaces Φ e b ts ts.length x := by
  let f : Fin ts.length → Place := fun k => ⟨Φ.extend e ts[k] (k.val + 1), b⟩
  have hinj : Function.Injective f := by
    intro k1 k2 h
    simp only [f, Place.mk.injEq, Frame.extend, Frame.mk.injEq, List.cons.injEq,
      Prod.mk.injEq] at h
    exact Fin.ext (by omega)
  refine ⟨List.ofFn f, by simp, List.nodup_ofFn.mpr hinj, fun x hx => ?_⟩
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
  exact ⟨k.val, ts[k], k.isLt, by simp, rfl⟩

/-- A place is in the frame of an element of the list of the list operator of a place. -/
def ElemOf (π0 x : Place) : Prop := ∃ t k, x.frame = π0.frame.extend π0.expr t k

/-- The frames of the elements of the lists of two places are distinct when the places are. -/
theorem elemOf_inj {π0 π1 x : Place} (h0 : ElemOf π0 x) (h1 : ElemOf π1 x) : π0 = π1 := by
  obtain ⟨t0, k0, h0⟩ := h0
  obtain ⟨t1, k1, h1⟩ := h1
  have h := h0.symm.trans h1
  rcases π0 with ⟨⟨i0, b0, o0⟩, e0⟩
  rcases π1 with ⟨⟨i1, b1, o1⟩, e1⟩
  simp only [Frame.extend, Frame.mk.injEq, List.cons.injEq, Prod.mk.injEq] at h
  obtain ⟨hi, ⟨⟨-, he⟩, hb⟩, ho⟩ := h
  subst hi hb ho he
  rfl

theorem add_element_places_spec (hS : StepRefines) (hC : StepCursor) {ctx : eval.context.Ctx}
    {c : Ctx} [RunLayout c] {L : Limits} {E es0 : List Entry} {π0 : Place} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {kept : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)}
    {places : eval.machine.PlaceSet} {p : eval.outcome.Place} {ps0 : List Place}
    (hdet : Determinism c) (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hEP : ∀ π, PlacedIn c E π → HasEntry E π)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E)
    (hB : E.length < Usize.max)
    (hbud : heap.cells.val.length + rates.entry * (E.length - es0.length) +
      rates.push * E.length + 3 * E.length + (rates.supplied - supSum c es0) + RunLayout.reserve c ≤ Usize.max)
    (henv : AnswerEnv ctx heap c L memo es0) (hsub : ∀ e ∈ es0, ∃ e' ∈ E, e'.place = e.place)
    (hcl : ClaimedPlaced c es0) (hπ0 : PlacedIn c es0 π0) (he0 : HasEntry es0 π0)
    (hk : KeptRep ctx.program.exprs.nodes.val heap kept es0)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π0)
    (hps : PlaceSetRep ctx.program.exprs.nodes.val heap places ps0)
    (hnd : ps0.Nodup) (hps0E : ∀ π ∈ ps0, ∃ e ∈ E, e.place = π) :
    eval.machine.add_element_places ctx heap memo kept places p ⦃ r =>
      ∃ es, (∃ new, es = es0 ++ new) ∧ HeapExtends heap r.1 ∧
        (∃ el : List Place, el.Nodup ∧ (∀ x ∈ el, ∃ e ∈ E, e.place = x) ∧ (∀ x ∈ el, ElemOf π0 x) ∧
        r.1.cells.val.length ≤ heap.cells.val.length +
          rates.entry * (es.length - es0.length) +
          (supSum c es - supSum c es0) + 3 * el.length) ∧
        AnswerEnv ctx r.1 c L r.2.1 es ∧ KeptRep ctx.program.exprs.nodes.val r.1 r.2.2.1 es ∧
        (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧ ClaimedPlaced c es ∧
        (∀ l b, π0.expr.bodyOp? = some (l, b) → HasEntry es ⟨π0.frame, l⟩) ∧
        ∃ ps, PlaceSetRep ctx.program.exprs.nodes.val r.1 r.2.2.2 ps ∧
          ps.Nodup ∧ ∀ π, π ∈ ps ↔ π ∈ ps0 ∨ ElemStep es π0 π ⦄ := by
  rcases π0 with ⟨Φ, e0⟩
  have hn : WfExprs ctx.program.exprs.nodes.val := henv.2.1.1.1
  have reserve := RunLayout.minimum c
  have hA0 : IsAnswer c es0 := henv.2.2.2.2.2.2.1
  have hle0 := ofEntries_le_ref hdet hA0 hE hsub
  unfold eval.machine.add_element_places
  obtain ⟨n, hn1, -, -⟩ := exprRep_partsOutside hp.2
  obtain ⟨o, ho, hmatch⟩ := ExprRep.body_op_rep hp.2 hn1
  simp only [scan_vec_index_ok _ _ _ hn1, ho, bind_ok]
  cases o with
  | none =>
    have hb : e0.bodyOp? = none := by
      cases h : e0.bodyOp? with
      | none => rfl
      | some _ => rw [h] at hmatch; simp at hmatch
    simp only [spec_ok]
    refine ⟨es0, ⟨[], by simp⟩, HeapSpec.heapExtends_refl _,
      ⟨[], List.nodup_nil, by simp, by simp, by simp⟩, henv, hk, hsub, hcl,
      fun l b h => by simp [hb] at h, ps0, hps, hnd, fun π => ?_⟩
    simp [ElemStep, hb]
  | some ab =>
    obtain ⟨a, b⟩ := ab
    obtain ⟨l, B, hb, ha, hbB⟩ : ∃ l B, e0.bodyOp? = some (l, B) ∧
        ExprRep ctx.program.exprs.nodes.val a.val l ∧ ExprRep ctx.program.exprs.nodes.val b.val B := by
      cases h : e0.bodyOp? with
      | none => rw [h] at hmatch; simp at hmatch
      | some lB =>
        obtain ⟨l, B⟩ := lB
        rw [h] at hmatch
        exact ⟨l, B, rfl, hmatch.2.1, hmatch.2.2⟩
    simp only
    -- the operand, a part of the expression in its frame
    have hpl : PlaceRep ctx.program.exprs.nodes.val heap { p with expr := a } ⟨Φ, l⟩ :=
      ⟨hp.1, ha⟩
    have hlP : PlacedIn c es0 ⟨Φ, l⟩ := .read hπ0 he0 (.part (by simp [Expr.framedParts, hb]))
    have hlE : ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = ⟨Φ, l⟩ := by
      obtain ⟨e, he, hep⟩ := hEP _ (hlP.mono (fun π o h => hle0 π o h))
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
      exact ⟨i, e, hi, hep⟩
    have hrun := run_place_keeping_spec hS hC hdet hE hEall hDB hNum hHas valid hB
      (by omega) henv hsub hpl hlE true kept (fun _ => hk)
    refine spec_bind hrun ?_
    rintro ⟨heap1, memo1, kept1⟩ ⟨es1, hext1, hlen1, henv1, hdone, hkept1⟩
    simp only at hext1 hlen1 henv1 hdone hkept1 ⊢
    have hk1 : KeptRep ctx.program.exprs.nodes.val heap1 kept1 es1 := hkept1.1 rfl
    have hw1 : WfHeap ctx.program.exprs.nodes.val heap1 := henv1.2.1.2.2.1
    have hm1 : MemoRep c ctx.program.exprs.nodes.val heap1 memo1 es1 := henv1.2.2.2.2.2.1
    have hA1 : IsAnswer c es1 := henv1.2.2.2.2.2.2.1
    obtain ⟨new1, hnew1⟩ := hdone.2.1
    have hπ01 : PlacedIn c es1 ⟨Φ, e0⟩ := by rw [hnew1]; exact hπ0.append
    have he01 : HasEntry es1 ⟨Φ, e0⟩ := by
      obtain ⟨e, he, hep⟩ := he0
      exact ⟨e, by rw [hnew1]; exact List.mem_append_left _ he, hep⟩
    have hcl1 : ClaimedPlaced c es1 := claimedPlaced_extend hlP hcl hdone
    have hsub1 := hdone.2.2.1
    have hle1 := ofEntries_le_ref hdet hA1 hE hsub1
    have hes1E : es1.length ≤ E.length := entries_le hE hA1 hsub1
    have hSes1 : supSum c es1 ≤ rates.supplied := supSum_le_of_ref hA1 hsub1 valid.values
    have hS01 : supSum c es0 ≤ supSum c es1 := supSum_ext hdone.2.1
    have hK : rates.entry * (es1.length - es0.length) ≤
        rates.entry * (E.length - es0.length) :=
      Nat.mul_le_mul_left _ (by omega)
    have hhasl : HasEntry es1 ⟨Φ, l⟩ := hdone.2.2.2.1
    have hopl : ∀ l' b', (⟨Φ, e0⟩ : Place).expr.bodyOp? = some (l', b') →
        HasEntry es1 ⟨(⟨Φ, e0⟩ : Place).frame, l'⟩ := by
      intro l' b' h
      simp only at h ⊢
      rw [hb] at h
      cases h
      exact hhasl
    have hpl1 := placeMono hext1 hpl
    have hps1 := placeSetRep_mono hext1 hps
    step with value_of_place_spec hn hw1 hm1 hA1.1 hpl1 as ⟨ov, hov⟩
    cases ov with
    | none =>
      simp only [spec_ok]
      refine ⟨es1, ⟨new1, hnew1⟩, hext1, ⟨[], List.nodup_nil, by simp, by simp, by simp; omega⟩,
        henv1, hk1, hsub1, hcl1, hopl, ps0, hps1, hnd, fun π => ?_⟩
      constructor
      · exact Or.inl
      · rintro (h | ⟨l', b', v, ts, h1, h2, -⟩)
        · exact h
        · simp only at h1 h2
          rw [hb] at h1
          cases h1
          exact absurd h2 (hov.2 rfl v)
    | some x =>
      obtain ⟨w, hw1v, hxw⟩ := hov.1 x rfl
      simp only
      step with list_len_spec heap1 x w hxw as ⟨on, hon⟩
      cases on with
      | none =>
        have hts : w.asList? = none := by
          cases h : w.asList? with
          | none => rfl
          | some _ => rw [h] at hon; simp at hon
        simp only [spec_ok]
        refine ⟨es1, ⟨new1, hnew1⟩, hext1, ⟨[], List.nodup_nil, by simp, by simp, by simp; omega⟩,
          henv1, hk1, hsub1, hcl1, hopl, ps0, hps1, hnd, fun π => ?_⟩
        constructor
        · exact Or.inl
        · rintro (h | ⟨l', b', v, ts, h1, h2, h3, -⟩)
          · exact h
          · simp only at h1 h2
            rw [hb] at h1
            cases h1
            rw [hw1v] at h2
            cases h2
            rw [hts] at h3
            cases h3
      | some n1 =>
        obtain ⟨ts, hts, hnl⟩ : ∃ ts, w.asList? = some ts ∧ n1.val = ts.length := by
          cases h : w.asList? with
          | none => rw [h] at hon; simp at hon
          | some ts => rw [h] at hon; exact ⟨ts, rfl, hon⟩
        simp only
        have hElemE : ∀ π, ElemPlaces Φ e0 B ts ts.length π → ∃ e ∈ E, e.place = π := by
          rintro π ⟨k, t, -, ht, rfl⟩
          have hP : PlacedIn c es1 ⟨Φ.extend e0 t (k + 1), B⟩ :=
            .read hπ01 he01 (.element hb hw1v hts ht)
          exact hEP _ (hP.mono (fun π o h => hle1 π o h))
        obtain ⟨el, hell, helnd, helm⟩ := elem_list Φ e0 B ts
        have htsE : ts.length ≤ E.length := by
          rw [← hell]
          exact nodup_places_length_le helnd (fun x hx => hElemE x (helm x hx))
        have hts30 : ts.length ≤ 2 ^ 30 := (listRoom_of_env henv1.step).asList_len hxw hts
        have hloop := element_loop_spec hn heap1 p.frame p.expr b x n1 (Φ := Φ) (e := e0) (B := B)
          (w := w) (ts := ts) places hw1 (placeMono hext1 hp).1 hp.2 hbB hxw
          hts hnl hts30 (by omega) hps1 hnd (Bc := E.length) hB
          (fun l hl hsub => nodup_places_length_le hl (fun π hπ => by
            rcases hsub π hπ with h | h
            · exact hps0E π h
            · exact hElemE π h))
        step with QueryWorld.with_call hloop as ⟨heap2, places1, call, hgrew, ps, hps', hnd', hmem⟩
        obtain ⟨hext2, hw2, hlen2, hcs2⟩ := hgrew
        have hcs2' := hcs2 henv1.2.2.2.2.2.2.2.2.1
        refine ⟨es1, ⟨new1, hnew1⟩, HeapSpec.heapExtends_trans hext1 hext2,
          ⟨el, helnd, fun x hx => hElemE x (helm x hx), fun x hx => ?_, by omega⟩,
          stepEnv_extend henv1 hext2 hw2 (memoRep_mono' hext2 hm1) hA1
            (RunLayout.room_of henv1.2.2.1 henv1.2.2.2.2.2.2.2.1 hw2 (by omega)
              (fun writes ranges => writes.elements hw1 ranges call)) hcs2' henv1.doubled,
          keptRep_mono hext2 hk1, hsub1, hcl1, hopl, ps, hps', hnd', fun π => ?_⟩
        · obtain ⟨k, t, -, -, rfl⟩ := helm x hx
          exact ⟨t, k + 1, rfl⟩
        rw [hmem π]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr ⟨l, B, w, ts, hb, hw1v, hts, h⟩
        · rintro (h | ⟨l', b', v, ts', h1, h2, h3, h4⟩)
          · exact Or.inl h
          · simp only at h1 h2 h4
            rw [hb] at h1
            cases h1
            rw [hw1v] at h2
            cases h2
            rw [hts] at h3
            cases h3
            exact Or.inr h4

/-- The places of the sizes of the units of the instances inside a value are the places of the
sizes of the instances that a scan of the value finds. -/
theorem sizedBy_iff {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {x : Usize}
    {w : Value} (hx : ValueRep ctx.program.exprs.nodes.val heap x.val w)
    {scan : eval.machine.Scan}
    (himemI : ∀ j, j ∈ scan.instances.val ↔
      ∃ y, ReadyReach heap x y ∧ j ∈ heldInstsOf heap y) (π : Place) :
    SizedBy c w π ↔ ∃ y ∈ scan.instances.val,
      InstSizes ctx.program.exprs.nodes.val heap c.prog y π := by
  constructor
  · rintro ⟨J, D, t, r, hin, hD, ht, hr, rfl⟩
    obtain ⟨y, j, hry, hj, hJ⟩ := inside_inst_found hx hin
    refine ⟨j, (himemI j).mpr ⟨y, hry, hj⟩, J, D, hJ, hD, ?_⟩
    unfold sizePlacesS rowPlacesS
    exact List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨r, hr, rfl⟩⟩
  · rintro ⟨y, hy, J, D, hJ, hD, hm⟩
    obtain ⟨y', hr, hj⟩ := (himemI y).mp hy
    obtain ⟨J', hJ', -⟩ := insts_rep (reach_inside hx hr).choose_spec.1 hj
    have hJJ : J' = J := instanceFun hJ' J hJ
    subst hJJ
    have hins : Inside w (.inst J') := reach_inst_inside hx hr hj hJ'
    unfold sizePlacesS rowPlacesS at hm
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hm
    exact ⟨J', D, t, r, hins, hD, ht, hr', rfl⟩

/-- The only value forms that can contribute a pending element or an instance. -/
def mayHoldPlaces : Value → Bool
  | .list _ | .inst _ | .keyed _ => true
  | _ => false

theorem inside_mayHoldPlaces {v w : Value} (h : Inside v w) :
    mayHoldPlaces w = true → mayHoldPlaces v = true := by
  induction h with
  | refl => exact id
  | ready _ _ _ ih => exact fun _ => ih rfl
  | row _ _ ih => exact fun _ => ih rfl

theorem value_places_possible {v : Value} {c : Ctx} {π : Place}
    (h : FoundBy c v π ∨ SizedBy c v π) : mayHoldPlaces v = true := by
  rcases h with (⟨ts, t, e, Φ, rfl, -⟩ | ⟨j, D, m, hi, -⟩) | ⟨j, D, t, r, hi, -⟩
  · rfl
  · exact inside_mayHoldPlaces hi rfl
  · exact inside_mayHoldPlaces hi rfl

theorem has_value_places_eq {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {x : Usize} {v : Value} (h : ValueRep nodes heap x.val v) :
    eval.machine.has_value_places heap x = ok (mayHoldPlaces v) := by
  unfold eval.machine.has_value_places
  cases h with
  | bool hc | num hc | amt hc | radical hc | pair hc | text hc | range hc | list hc | inst hc | keyed hc =>
    rw [scan_vec_index_ok _ _ _ hc, bind_ok]
    rfl

theorem add_value_places_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {E es : List Entry} {memo : eval.outcome.Memo} {places : eval.machine.PlaceSet}
    {p : eval.outcome.Place} {π0 : Place} {ps0 : List Place}
    (hwf : WfCtx ctx heap) (hrep : CtxRep ctx heap c) (hcs : CellsSmall heap)
    (hm : MemoRep c ctx.program.exprs.nodes.val heap memo es)
    (hdup : (es.map (·.place)).Nodup)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π0)
    (hps : PlaceSetRep ctx.program.exprs.nodes.val heap places ps0)
    (hnd : ps0.Nodup) (hps0E : ∀ π ∈ ps0, ∃ e ∈ E, e.place = π)
    (hid : ∀ w, Memo.ofEntries es π0 = some (.val w) → InstDefinedIn c w)
    (hin : ∀ w π, Memo.ofEntries es π0 = some (.val w) → (FoundBy c w π ∨ SizedBy c w π) →
      ∃ e ∈ E, e.place = π)
    (hroom : heap.cells.val.length + 2 * E.length + 1 < Usize.max) :
    eval.machine.add_value_places ctx heap memo places p ⦃ r =>
      HeapExtends heap r.1 ∧ r.1.cells.val.length ≤ heap.cells.val.length + 2 * E.length ∧
      WfHeap ctx.program.exprs.nodes.val r.1 ∧ CellsSmall r.1 ∧
      ∃ ps, PlaceSetRep ctx.program.exprs.nodes.val r.1 r.2 ps ∧
        ps.Nodup ∧ ∀ π, π ∈ ps ↔ π ∈ ps0 ∨
          ∃ w, Memo.ofEntries es π0 = some (.val w) ∧ (FoundBy c w π ∨ SizedBy c w π) ⦄ := by
  have hn : WfExprs ctx.program.exprs.nodes.val := hwf.1.1
  have hw : WfHeap ctx.program.exprs.nodes.val heap := hwf.2.2.1
  have hTs : TablesRep ctx.program ctx.annotations ctx.tables := hwf.2.2.2.2
  have hps0l : ps0.length ≤ E.length := nodup_places_length_le hnd hps0E
  unfold eval.machine.add_value_places
  step with value_of_place_spec hn hw hm hdup hp as ⟨ov, hov⟩
  cases ov with
  | none =>
    simp only [spec_ok]
    refine ⟨HeapSpec.heapExtends_refl _, by omega, hw, hcs, ps0, hps, hnd, fun π => ?_⟩
    constructor
    · exact Or.inl
    · rintro (h | ⟨w, hw', -⟩)
      · exact h
      · exact absurd hw' (hov.2 rfl w)
  | some x =>
    obtain ⟨w, hw1, hxw⟩ := hov.1 x rfl
    simp only
    rw [has_value_places_eq hxw, bind_ok]
    cases hmay : mayHoldPlaces w
    · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨HeapSpec.heapExtends_refl _, by omega, hw, hcs, ps0, hps, hnd, fun π => ?_⟩
      constructor
      · exact Or.inl
      · rintro (h | ⟨v, hv, h⟩)
        · exact h
        · rw [hw1] at hv
          cases hv
          exact absurd (value_places_possible h) (by simp [hmay])
    simp only [↓reduceIte]
    have hfound : ∀ π, FoundBy c w π → ∃ e ∈ E, e.place = π :=
      fun π h => hin w π hw1 (Or.inl h)
    step with swept_by_value_spec hwf hrep hcs hxw (hid w hw1) hfound (by omega) as
      ⟨swept, heap1, hext1, hlen1, hw1', hcs1, qs, hqs, hndq, hmemq⟩
    have hps1 := placeSetRep_mono hext1 hps
    have hqE : ∀ π, π ∈ ps0 ∨ π ∈ qs → ∃ e ∈ E, e.place = π := by
      rintro π (h | h)
      · exact hps0E π h
      · exact hfound π ((hmemq π).mp h)
    step with swept_add_loop_spec hn hw1' places swept hps1 hnd hqs (B := E.length) (by omega)
      (fun l hl hsub => nodup_places_length_le hl (fun π hπ => hqE π (hsub π hπ))) as
      ⟨places1, ps1, hps1', hnd1, hmem1⟩
    have hx1 : ValueRep ctx.program.exprs.nodes.val heap1 x.val w := repMono hext1 hxw
    step with scan_value_spec heap1 hn hw1' (by omega) hx1 as ⟨scan, _, _, _, _, _, himemI⟩
    have hinst : ∀ y ∈ scan.instances.val, ∃ (J : Instance) (D : Definition),
        InstanceRep ctx.program.exprs.nodes.val heap1 y.val J ∧
        c.prog.definitions[J.definition]? = some D := by
      intro y hy
      obtain ⟨y', hr, hj⟩ := (himemI y).mp hy
      obtain ⟨w', hv, -⟩ := reach_inside hx1 hr
      obtain ⟨J, hJ, -⟩ := insts_rep hv hj
      obtain ⟨D, hD⟩ := hid w hw1 J (reach_inst_inside hx1 hr hj hJ)
      exact ⟨J, D, hJ, hD⟩
    have hsz := sizedBy_iff (c := c) hx1 himemI
    have hallE : ∀ π, (π ∈ ps1 ∨ ∃ y ∈ scan.instances.val,
        InstSizes ctx.program.exprs.nodes.val heap1 c.prog y π) →
        ∃ e ∈ E, e.place = π := by
      rintro π (h | h)
      · exact hqE π ((hmem1 π).mp h)
      · exact hin w π hw1 (Or.inr ((hsz π).mpr h))
    have hps1l : ps1.length ≤ E.length :=
      nodup_places_length_le hnd1 (fun π hπ => hallE π (Or.inl hπ))
    have hloop := sizes_loop_spec hrep.1 hn hTs heap1 scan places1 hw1' hcs1 hinst hps1' hnd1
      (Bd := E.length) (by omega) (by omega)
      (fun l hl hsub => by
        have := nodup_places_length_le hl (fun π hπ => hallE π (hsub π hπ))
        omega)
    refine spec_mono hloop ?_
    rintro r ⟨ps, hps', hnd', hmem', hext2, hw2, hcs2, hlen2⟩
    have hpsl : ps.length ≤ E.length :=
      nodup_places_length_le hnd' (fun π hπ => hallE π ((hmem' π).mp hπ))
    refine ⟨HeapSpec.heapExtends_trans hext1 hext2, by omega, hw2, hcs2, ps, hps', hnd', fun π => ?_⟩
    rw [hmem' π, hmem1 π, hmemq π, ← hsz π]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr ⟨w, hw1, Or.inl h⟩
      · exact Or.inr ⟨w, hw1, Or.inr h⟩
    · rintro (h | ⟨w', hw', h⟩)
      · exact Or.inl (Or.inl h)
      · rw [hw1] at hw'
        cases hw'
        rcases h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

/-- What the rule of a place that has an entry may read, by the outcomes of a longer answer: the
places that its entry reads and the parts of its expression in its frame (`RulePlaces`), and the
body of a list operator in the frame of each element of its list (`ElemStep`). -/
theorem mayRead_iff {c : Ctx} {es1 es2 : List Entry} {π0 π : Place} (hA2 : IsAnswer c es2)
    (hext : ∃ new, es2 = es1 ++ new) (he1 : HasEntry es1 π0) :
    MayRead c (Memo.ofEntries es2) π0 π ↔ RulePlaces es1 π0 π ∨ ElemStep es2 π0 π := by
  obtain ⟨new, rfl⟩ := hext
  obtain ⟨e, he, hep⟩ := he1
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_append_left new he)
  have hs := step_full hA2 hi
  rw [hep] at hs
  rcases π0 with ⟨Φ, e0⟩
  constructor
  · intro h
    cases h with
    | part hp => exact Or.inl (Or.inr ⟨_, hp, rfl⟩)
    | @element _ _ l b v ts t j hb hl hv ht =>
      exact Or.inr ⟨l, b, v, ts, hb, hl, hv, j, t, (List.getElem?_eq_some_iff.mp ht).1, ht, rfl⟩
    | read hs' hr =>
      have hag : (Memo.ofEntries (es1 ++ new)).Agree (Memo.ofEntries (es1 ++ new)) := by
        intro ρ o1 o2 h1 h2
        rw [h1] at h2
        exact Option.some.inj h2
      have hrs := (Step.det hag hs' hs).1
      exact Or.inl (Or.inl ⟨e, he, hep, hrs ▸ hr⟩)
  · rintro ((⟨e', he', hep', hr⟩ | ⟨x, hx, rfl⟩) | ⟨l, b, v, ts, hb, hl, hv, j, t, -, ht, rfl⟩)
    · obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.mp (List.mem_append_left new he')
      have hs' := step_full hA2 hi'
      rw [hep'] at hs'
      exact .read hs' hr
    · exact .part hx
    · exact .element hb hl hv ht

theorem placed_from_spec (hS : StepRefines) (hC : StepCursor) {ctx : eval.context.Ctx} {c : Ctx} [RunLayout c] {L : Limits}
    {E es0 : List Entry} {π0 : Place} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {kept : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)}
    {p : eval.outcome.Place} (hdet : Determinism c) (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hEP : ∀ π, PlacedIn c E π → HasEntry E π)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E)
    (hB : E.length < Usize.max)
    (hbud : heap.cells.val.length + rates.entry * (E.length - es0.length) +
      rates.push * E.length + 5 * E.length + (rates.supplied - supSum c es0) + RunLayout.reserve c ≤ Usize.max)
    (hTF : ∀ es : List Entry, IsAnswer c es → ClaimedPlaced c es → ∀ e ∈ es, ∀ w,
      e.outcome = .val w → InstDefinedIn c w)
    (henv : AnswerEnv ctx heap c L memo es0) (hsub : ∀ e ∈ es0, ∃ e' ∈ E, e'.place = e.place)
    (hcl : ClaimedPlaced c es0) (hπ0 : PlacedIn c es0 π0)
    (hk : KeptRep ctx.program.exprs.nodes.val heap kept es0)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π0) :
    eval.machine.placed_from ctx heap memo kept p ⦃ r =>
      ∃ es, (∃ new, es = es0 ++ new) ∧ HeapExtends heap r.2.1 ∧
        (∃ el : List Place, el.Nodup ∧ (∀ x ∈ el, ∃ e ∈ E, e.place = x) ∧ (∀ x ∈ el, ElemOf π0 x) ∧
        r.2.1.cells.val.length ≤ heap.cells.val.length +
          rates.entry * (es.length - es0.length) +
          (supSum c es - supSum c es0) + 3 * el.length + 2 * E.length) ∧
        AnswerEnv ctx r.2.1 c L r.2.2.1 es ∧ KeptRep ctx.program.exprs.nodes.val r.2.1 r.2.2.2 es ∧
        (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧
        ClaimedPlaced c es ∧ HasEntry es π0 ∧
        (∀ l b, π0.expr.bodyOp? = some (l, b) → HasEntry es ⟨π0.frame, l⟩) ∧
        ∃ ps, List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) r.1.val ps ∧
          ps.Nodup ∧ (∀ π ∈ ps, ∃ e ∈ E, e.place = π) ∧ ∀ π, π ∈ ps ↔ PlacedStep c es π0 π ⦄ := by
  have reserve := RunLayout.minimum c
  have hA0 : IsAnswer c es0 := henv.2.2.2.2.2.2.1
  have hle0 := ofEntries_le_ref hdet hA0 hE hsub
  have hπE : ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π0 := by
    obtain ⟨e, he, hep⟩ := hEP _ (hπ0.mono (fun π o h => hle0 π o h))
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
    exact ⟨i, e, hi, hep⟩
  have hparts : π0.expr.parts.length ≤ 2 ^ 28 := by
    obtain ⟨i, e, hi, hep⟩ := hπE
    rcases hHas e (List.mem_of_getElem? hi) with h | ⟨m, u, h⟩
    · rw [hep] at h
      exact henv.step.2.2.1.1.2.1.2.2.2.2.2.2.2.1 _ h
    · rw [hep] at h
      rw [h]
      simp [Expr.parts]
  unfold eval.machine.placed_from
  -- the run from the place
  have hrun := run_place_keeping_spec hS hC hdet hE hEall hDB hNum hHas valid hB
    (by omega) henv hsub hp hπE true kept (fun _ => hk)
  refine spec_bind hrun ?_
  rintro ⟨heap1, memo1, kept1⟩ ⟨es1, hext1, hlen1, henv1, hdone1, hkept1⟩
  simp only at hext1 hlen1 henv1 hdone1 hkept1 ⊢
  have hk1 : KeptRep ctx.program.exprs.nodes.val heap1 kept1 es1 := hkept1.1 rfl
  have hn : WfExprs ctx.program.exprs.nodes.val := henv1.2.1.1.1
  have hw1 : WfHeap ctx.program.exprs.nodes.val heap1 := henv1.2.1.2.2.1
  have hm1 : MemoRep c ctx.program.exprs.nodes.val heap1 memo1 es1 := henv1.2.2.2.2.2.1
  have hA1 : IsAnswer c es1 := henv1.2.2.2.2.2.2.1
  obtain ⟨new1, hnew1⟩ := hdone1.2.1
  have hπ01 : PlacedIn c es1 π0 := by rw [hnew1]; exact hπ0.append
  have he1 : HasEntry es1 π0 := hdone1.2.2.2.1
  have hcl1 : ClaimedPlaced c es1 := claimedPlaced_extend hπ0 hcl hdone1
  have hsub1 := hdone1.2.2.1
  have hle1 := ofEntries_le_ref hdet hA1 hE hsub1
  have hes1E : es1.length ≤ E.length := entries_le hE hA1 hsub1
  have hSes1 : supSum c es1 ≤ rates.supplied := supSum_le_of_ref hA1 hsub1 valid.values
  have hS01 : supSum c es0 ≤ supSum c es1 := supSum_ext hdone1.2.1
  have hes01 : es0.length ≤ es1.length := by rw [hnew1]; simp
  have hp1 := placeMono hext1 hp
  -- the places of its rule
  have hin1 : ∀ π, RulePlaces es1 π0 π → ∃ e ∈ E, e.place = π := by
    intro π h
    have hmr : MayRead c (Memo.ofEntries es1) π0 π :=
      (mayRead_iff hA1 ⟨[], by simp⟩ he1).mpr (Or.inl h)
    exact hEP _ ((PlacedIn.read hπ01 he1 hmr).mono (fun π o h => hle1 π o h))
  step with rule_places_spec hn hw1 hm1 hA1.1 hk1 hp1 he1 hparts (by omega) hB hin1 as
    ⟨places, ps1, hps1, hnd1, hmem1⟩
  -- the body of a list operator in the frame of each element of its list
  have hK1 : rates.entry * (es1.length - es0.length) +
      rates.entry * (E.length - es1.length) =
      rates.entry * (E.length - es0.length) := by
    rw [← Nat.mul_add]; congr 1; omega
  have hel := add_element_places_spec hS hC hdet hE hEall hEP hDB hNum hHas valid hB
    (by omega) henv1 hsub1 hcl1 hπ01 he1 hk1 hp1 hps1 hnd1
    (fun π hπ => hin1 π ((hmem1 π).mp hπ))
  refine spec_bind hel ?_
  rintro ⟨heap2, memo2, kept2, places1⟩ ⟨es2, ⟨new2, hnew2⟩, hext2, ⟨el, helnd, helE, helO, hlen2⟩,
    henv2, hk2, hsub2, hcl2, hop2, ps2, hps2, hnd2, hmem2⟩
  simp only at hext2 hlen2 henv2 hk2 hps2 ⊢
  have hell : el.length ≤ E.length := nodup_places_length_le helnd helE
  have hm2 : MemoRep c ctx.program.exprs.nodes.val heap2 memo2 es2 := henv2.2.2.2.2.2.1
  have hA2 : IsAnswer c es2 := henv2.2.2.2.2.2.2.1
  have hπ02 : PlacedIn c es2 π0 := by rw [hnew2]; exact hπ01.append
  have he2 : HasEntry es2 π0 := by
    obtain ⟨e, he, hep⟩ := he1
    exact ⟨e, by rw [hnew2]; exact List.mem_append_left _ he, hep⟩
  have hle2 := ofEntries_le_ref hdet hA2 hE hsub2
  have hes2E : es2.length ≤ E.length := entries_le hE hA2 hsub2
  have hSes2 : supSum c es2 ≤ rates.supplied := supSum_le_of_ref hA2 hsub2 valid.values
  have hS12 : supSum c es1 ≤ supSum c es2 := supSum_ext ⟨new2, hnew2⟩
  have hes12 : es1.length ≤ es2.length := by rw [hnew2]; simp
  have hK2 : rates.entry * (es1.length - es0.length) +
      rates.entry * (es2.length - es1.length) =
      rates.entry * (es2.length - es0.length) := by
    rw [← Nat.mul_add]; congr 1; omega
  have hK3 : rates.entry * (es2.length - es0.length) ≤
      rates.entry * (E.length - es0.length) :=
    Nat.mul_le_mul_left _ (by omega)
  have hstep : ∀ π, PlacedStep c es2 π0 π → ∃ e ∈ E, e.place = π := fun π h =>
    hEP _ ((placedIn_of_step hπ02 he2 h).mono (fun π o h => hle2 π o h))
  have hmr : ∀ π, MayRead c (Memo.ofEntries es2) π0 π ↔
      RulePlaces es1 π0 π ∨ ElemStep es2 π0 π := fun π => mayRead_iff hA2 ⟨new2, hnew2⟩ he1
  have hps2E : ∀ π ∈ ps2, ∃ e ∈ E, e.place = π := by
    intro π hπ
    rcases (hmem2 π).mp hπ with h | h
    · exact hin1 π ((hmem1 π).mp h)
    · exact hstep π (Or.inl ((hmr π).mpr (Or.inr h)))
  -- the places that its value gives
  have hid : ∀ w, Memo.ofEntries es2 π0 = some (.val w) → InstDefinedIn c w := by
    intro w hw
    obtain ⟨e, he, -, heo⟩ := ofEntries_exists hw
    exact hTF es2 hA2 hcl2 e he w heo
  have hin2 : ∀ w π, Memo.ofEntries es2 π0 = some (.val w) →
      (FoundBy c w π ∨ SizedBy c w π) → ∃ e ∈ E, e.place = π :=
    fun w π hw h => hstep π (Or.inr ⟨w, hw, h⟩)
  have hp2 := placeMono hext2 hp1
  have valueCall := add_value_places_spec henv2.2.1 henv2.1 henv2.2.2.2.2.2.2.2.2.1 hm2 hA2.1 hp2 hps2
    hnd2 hps2E hid hin2 (by omega)
  step with QueryWorld.with_call valueCall as ⟨heap3, places2, call, hext3, hlen3, hw3, hcs3, ps, hps, hnd, hmem⟩
  refine ⟨es2, ⟨new1 ++ new2, by rw [hnew2, hnew1, List.append_assoc]⟩,
    HeapSpec.heapExtends_trans hext1 (HeapSpec.heapExtends_trans hext2 hext3),
    ⟨el, helnd, helE, helO, by omega⟩,
    stepEnv_extend henv2 hext3 hw3 (memoRep_mono' hext3 hm2) hA2
      (RunLayout.room_of henv2.2.2.1 henv2.2.2.2.2.2.2.2.1 hw3 (by omega)
        (fun writes ranges => writes.value henv2.2.1.2.2.1 ranges call)) hcs3
      henv2.doubled,
    keptRep_mono hext3 hk2, hsub2, hcl2, he2, hop2, ps, hps.1, hnd, ?_, ?_⟩
  · intro π hπ
    rcases (hmem π).mp hπ with h | h
    · exact hps2E π h
    · obtain ⟨w, hw, h⟩ := h
      exact hin2 w π hw h
  · intro π
    rw [hmem π, hmem2 π, hmem1 π, PlacedStep, hmr π]

end Lemma.Machine
