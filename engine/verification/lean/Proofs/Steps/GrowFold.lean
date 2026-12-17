module
public import Proofs.Steps.GrowElementwise
public import Proofs.Steps.GrowPrim

/-! The cells of `sum` and `product` (`StepRefinesGrow.sumProduct`), relative to the
objects they intern: the elements of the list and their frames (`ew_grow`), the zero of a sum
(`zero_of`), the accumulator of the fold at its failing step (`value_of_operand`), what the
requirement of that step interns (`cause_requirement`), and the objects of the outcome
(`value_of_operand`, `raise`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Link.F1 Lemma.Link.Lists Lemma.Link.Apply
open Lemma.Link.RoomLedger (SObj ObjRep)
open Lemma.Link.RoomCount (srcsOf)
open Lemma.Link.HeapSpec (numDraft MeasDraftRep number_draft_eq dimListRep_length)

theorem foldFault_ok {c : Ctx} {op : Op} {a x v : Value} {rest : List Value}
    (h : op.apply c.δ [a, x] = some (.ok v)) :
    GrowObjs.foldFault c op a (x :: rest) = GrowObjs.foldFault c op v rest := by
  simp [GrowObjs.foldFault, h]

theorem foldFault_error {c : Ctx} {op : Op} {a x : Value} {rest : List Value} {cc : Cause}
    (h : op.apply c.δ [a, x] = some (.error cc)) :
    GrowObjs.foldFault c op a (x :: rest) = operandObjs a := by
  simp [GrowObjs.foldFault, h]

theorem foldFault_none {c : Ctx} {op : Op} {a x : Value} {rest : List Value}
    (h : op.apply c.δ [a, x] = none) :
    GrowObjs.foldFault c op a (x :: rest) = [] := by
  simp [GrowObjs.foldFault, h]

/-- An intern of a number adds no cell besides that number. -/
theorem intern_num_grow {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (r : math.rationals.Rational) (q : ℚ) (hwf : WfHeap nodes heap)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) (hv : Rational.Valid r)
    (hq : Rational.toQ r = q) {S : List SObj} (hS : SObj.val (.num q) ∈ S) :
    eval.heap.Heap.intern heap (.Num (numDraft r)) ⦃ s => Grow nodes S 0 heap s.2 ⦄ := by
  apply spec_mono (intern_grew_case heap (.Num (numDraft r)) hwf (fun h => False.elim h) hroom
    (by simp [HeapSpec.draftParts]) ⟨r, rfl, hv⟩ trivial trivial trivial)
  rintro s ⟨hg, ⟨c, hc, hv'⟩, hcase⟩
  exact grow_of_one hg.2.1 hg.1 hcase (o := .val (.num q))
    ((HeapSpec.valueRep_iff_view hc hv').mpr ⟨r, rfl, hv, hq⟩) hS

/-- An intern of an amount adds no cell besides that amount. -/
theorem intern_amount_grow {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (r : math.rationals.Rational) (md : eval.heap.MeasDraft) (q : ℚ) (n : Meas)
    (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hv : Rational.Valid r) (hq : Rational.toQ r = q) (hm : MeasDraftRep md n) {S : List SObj}
    (hS : SObj.val (.amt q n) ∈ S) :
    eval.heap.Heap.intern heap (.Amount (numDraft r) md) ⦃ s => Grow nodes S 0 heap s.2 ⦄ := by
  have hs : HeapSpec.DraftSmall heap.cells.val.length (.Amount (numDraft r) md) := by
    cases md <;> cases n <;> simp only [MeasDraftRep] at hm
    · trivial
    · exact dimListRep_length hm
  apply spec_mono (intern_grew_case heap (.Amount (numDraft r) md) hwf (fun h => False.elim h)
    hroom (by simp [HeapSpec.draftParts]) ⟨r, rfl, hv⟩ trivial trivial hs)
  rintro s ⟨hg, ⟨c, hc, hv'⟩, hcase⟩
  exact grow_of_one hg.2.1 hg.1 hcase (o := .val (.amt q n))
    ((HeapSpec.valueRep_iff_view hc hv').mpr ⟨⟨r, rfl, hv, hq⟩, hm⟩) hS

/-- **`zero_of` adds no cell besides the zero of the type.** -/
theorem zero_of_grow {nodes : List ir.program.Node} (heap : eval.heap.Heap) (ty : ir.syntax.Elem)
    (T : Elem) (hwf : WfHeap nodes heap) (hlen : heap.cells.val.length + 2 ≤ Usize.max)
    (hT : ElemRep ty T) {S : List SObj} (hS : ∀ z, zeroOf T = some z → SObj.val z ∈ S) :
    eval.lists.zero_of heap ty ⦃ r => Grow nodes S 0 heap r.2 ⦄ := by
  obtain ⟨z, hz, hzv, hzq⟩ := rationals_zero_ok
  cases ty <;> cases T <;> simp only [ElemRep] at hT
  case Boolean.boolean =>
    simp only [eval.lists.zero_of, spec_ok]; exact grow_refl _ _ _
  case Text.text =>
    simp only [eval.lists.zero_of, spec_ok]; exact grow_refl _ _ _
  case Range.range =>
    simp only [eval.lists.zero_of, spec_ok]; exact grow_refl _ _ _
  case Inst.inst =>
    simp only [eval.lists.zero_of, spec_ok]; exact grow_refl _ _ _
  case Row.row =>
    simp only [eval.lists.zero_of, spec_ok]; exact grow_refl _ _ _
  case Number.number =>
    simp only [eval.lists.zero_of, hz, Std.bind_ok, number_draft_eq]
    step with intern_num_grow heap z 0 hwf hlen hzv hzq (hS _ (by simp [zeroOf])) as
      ⟨i, h1, hgr⟩
    exact hgr
  case Measure.measure m n =>
    cases m <;> cases n <;> simp only [MeasRep] at hT
    case Ratio.ratio =>
      simp only [eval.lists.zero_of, hz, Std.bind_ok, number_draft_eq]
      step with intern_amount_grow heap z .Ratio 0 .ratio hwf hlen hzv hzq trivial
        (hS _ (by simp [zeroOf])) as ⟨i, h1, hgr⟩
      exact hgr
    case Dimension.dimension v d =>
      simp only [eval.lists.zero_of, hz, Std.bind_ok, number_draft_eq]
      step with intern_amount_grow heap z (.Dimension (alloc.vec.Vec.deref v)) 0 (.dimension d)
        hwf hlen hzv hzq (by
          simp only [MeasDraftRep, DimRep] at hT ⊢
          rw [deref_val]; exact hT) (hS _ (by simp [zeroOf])) as ⟨i, h1, hgr⟩
      exact hgr

/-- **The loop of `fold_out` adds no cell besides the outcome of the fold and the accumulator at
its failing step.** -/
theorem fold_loop_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hpre : PurePre ctx heap c) (hroom : heap.cells.val.length + 16 < Usize.max)
    (frame : Usize) (Φ : Frame) (op : ir.syntax.Op) (vs : Slice Usize)
    (xs : List Value) (T : Elem) (hside : FoldSide (opIr op) T xs)
    (dims : ∀ x : Value, x.OfElem T → F1.DimensionRoom x)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs)
    (acc : Usize) (a : Value) (hacc : ValueRep ctx.program.exprs.nodes.val heap acc.val a)
    (made : Option primitives.Operand) (k : Usize) (ak : Value) (hk : k.val ≤ vs.val.length)
    (hmk : made.isSome → 1 ≤ k.val) (hm : MadeRep a made ak) (hakT : ak.OfElem T)
    {S : List SObj}
    (hS : ∀ y ∈ optObjs c Φ (foldOut c Φ (opIr op) ak (xs.drop k.val)) ++
      GrowObjs.foldFault c (opIr op) ak (xs.drop k.val), y ∈ S) :
    eval.lists.fold_out_loop ctx.program ctx.annotations ctx.tables ctx.request heap frame op acc
      vs made k ⦃ r => Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  have hlv : xs.length = vs.val.length := by simpa using hvs.length_eq.symm
  have hwf := hpre.2.2.1
  have hδ : c.δ = δRust := hpre.2.2.2.1
  have hopE : opIr op = op.toIr := F1.opIr_eq op
  have hsm := hpre.2.2.2.2.1
  unfold eval.lists.fold_out_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Option primitives.Operand × Usize) => vs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ vs.val.length ∧ (q.1.isSome → 1 ≤ q.2.val) ∧
      ∃ bk, MadeRep a q.1 bk ∧ bk.OfElem T ∧
        foldOut c Φ (opIr op) bk (xs.drop q.2.val) = foldOut c Φ (opIr op) ak (xs.drop k.val) ∧
        GrowObjs.foldFault c (opIr op) bk (xs.drop q.2.val) =
          GrowObjs.foldFault c (opIr op) ak (xs.drop k.val))
  · rintro ⟨md, j⟩ ⟨hj, hmj, bk, hbk, hbkT, hf, hff⟩
    simp only at hj hmj hbk hbkT hf hff ⊢
    have hS2 : ∀ y ∈ optObjs c Φ (foldOut c Φ (opIr op) bk (xs.drop j.val)) ++
        GrowObjs.foldFault c (opIr op) bk (xs.drop j.val), y ∈ S := by
      rw [hf, hff]; exact hS
    unfold eval.lists.fold_out_loop.body
    by_cases hlt : j < Slice.len vs
    · have hlt' : j.val < vs.val.length := by
        have := Slice.len_val vs
        scalar_tac
      rw [ite_eq_left hlt]
      have hjx : j.val < xs.length := by omega
      have hxj := lb_elem_rep hvs hjx hlt'
      have hxjT : xs[j.val].OfElem T := hside.2.2 _ (List.getElem_mem hjx)
      have h2 : ∀ y ∈ [bk, xs[j.val]], F1.DimensionRoom y := by
        intro y hy
        apply dims
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact hbkT
        · exact hxjT
      have hxb : ∀ y ∈ [bk, xs[j.val]], y.DimBounded := by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact hside.2.1.1 _ hbkT
        · exact hside.2.1.1 _ hxjT
      have hrb : ∀ v, Op.apply δRust op.toIr [bk, xs[j.val]] = some (.ok v) → v.DimBounded := by
        intro v hv
        apply hside.2.1.1
        apply lb_primOut_ofElem (c := c) (Φ := Φ) hside.1 hbkT hxjT
        simp [primOut, hδ, hopE, hv]
      have hdrop : xs.drop j.val = xs[j.val] :: xs.drop (j.val + 1) :=
        List.drop_eq_getElem_cons hjx
      rw [hdrop] at hS2
      have hroom1 : heap.cells.val.length + 8 ≤ Usize.max := by omega
      cases md with
      | none =>
        simp only [MadeRep] at hbk
        subst hbk
        simp only
        step as ⟨xj, hxj'⟩
        step with lb_two_ids acc xj as ⟨v2, hv2⟩
        have hvs2 : ValuesRep ctx.program.exprs.nodes.val heap (alloc.vec.Vec.deref v2)
            [bk, xs[j.val]] := by
          rw [ValuesRep, deref_val, hv2]
          exact .cons (by simpa using hacc) (.cons (by rw [hxj']; simpa using hxj) .nil)
        step with F1.applied_to_spec op (alloc.vec.Vec.deref v2) [bk, xs[j.val]] h2 hvs2 hsm hxb hrb
          as ⟨ap, hap⟩
        obtain ⟨hap, hka, hkf⟩ := hap
        cases ap with
        | Done r =>
          cases hR : Op.apply δRust op.toIr [bk, xs[j.val]] with
          | none => rw [hR] at hap; exact hap.elim
          | some r' =>
            cases r' with
            | error cc => rw [hR] at hap; exact hap.elim
            | ok v =>
              rw [hR] at hap
              obtain ⟨hxv, rfl⟩ := hap
              have hR' : (opIr op).apply c.δ [bk, xs[j.val]] = some (.ok r.toValue) := by
                rw [hδ, hopE]; exact hR
              simp only
              step as ⟨j', hj'⟩
              refine ⟨by omega, fun _ => by omega, ⟨r.toValue, ⟨hxv.1, hka r rfl, rfl⟩,
                lb_primOut_ofElem (c := c) (Φ := Φ) hside.1 hbkT hxjT (by simp [primOut, hR']),
                ?_, ?_⟩, by omega⟩
              · rw [hj', ← hf, hdrop]
                exact (lb_foldOut_ok hR').symm
              · rw [hj', ← hff, hdrop]
                exact (foldFault_ok hR').symm
        | Fault cause =>
          cases hR : Op.apply δRust op.toIr [bk, xs[j.val]] with
          | none => rw [hR] at hap; exact hap.elim
          | some r' =>
            cases r' with
            | ok v => rw [hR] at hap; exact hap.elim
            | error cc =>
              rw [hR] at hap
              have hR' : (opIr op).apply c.δ [bk, xs[j.val]] = some (.error cc) := by
                rw [hδ, hopE]; exact hR
              rw [lb_foldOut_error hR', foldFault_error hR'] at hS2
              simp only
              step as ⟨xj2, hxj2⟩
              step with lb_two_ids acc xj2 as ⟨v3, hv3⟩
              have hvs3 : ValuesRep ctx.program.exprs.nodes.val heap (alloc.vec.Vec.deref v3)
                  [bk, xs[j.val]] := by
                rw [ValuesRep, deref_val, hv3]
                exact .cons (by simpa using hacc) (.cons (by rw [hxj2]; simpa using hxj) .nil)
              obtain ⟨⟨req, heap1⟩, hcr, hg, hrq⟩ := spec_imp_exists
                (F1.cause_requirement_spec hwf hroom1 op (alloc.vec.Vec.deref v3)
                  [bk, xs[j.val]] hvs3 cause cc hap hR (fun o ho => hkf o (by rw [ho])))
              have hcg := cause_requirement_grow hwf hroom1 op (alloc.vec.Vec.deref v3)
                [bk, xs[j.val]] cause cc hap hR (fun o ho => hkf o (by rw [ho]))
              rw [hcr] at hcg
              have hgr1 := (spec_ok _).1 hcg
              simp only at hgr1 hg hrq
              simp only [hcr, Std.bind_ok]
              have hroom2 : heap1.cells.val.length + 4 ≤ Usize.max := by
                have := hg.2.2.1; omega
              step with s1_raise_grow hpre.1 hpre.2.2.2.2.2 rfl hg.2.1 hpre.2.1.1 hroom2
                (frameMono hg.1 hΦ) hrq as ⟨o, heap2, hgr2⟩
              have hobj : ∀ y ∈ raiseObjs c Φ (cc.requirement (opIr op) [bk, xs[j.val]]),
                  y ∈ S := fun y hy => hS2 y (List.mem_append_left _ (by
                    simp only [optObjs, outObjs_raise]; exact hy))
              exact grow_trans (hgr1 S fun y hy => hobj y (by
                simp only [raiseObjs]; exact List.mem_append_right _ hy)) (hgr2 S hobj)
        | Undefined =>
          cases hR : Op.apply δRust op.toIr [bk, xs[j.val]] with
          | none =>
            simp only [spec_ok]
            exact grow_refl _ _ _
          | some r' => rw [hR] at hap; cases r' <;> exact hap.elim
      | some m =>
        obtain ⟨hmo, hmk', rfl⟩ := hbk
        have hj1 : 1 ≤ j.val := hmj rfl
        simp only
        step as ⟨xj, hxj'⟩
        step with lb_fold_step_spec op m hmo hmk' xj xs[j.val] hsm (by rw [hxj']; simpa using hxj)
          h2 hxb hrb as ⟨ap, hap⟩
        obtain ⟨hap, hka, hkf⟩ := hap
        cases ap with
        | Done r =>
          cases hR : Op.apply δRust op.toIr [m.toValue, xs[j.val]] with
          | none => rw [hR] at hap; exact hap.elim
          | some r' =>
            cases r' with
            | error cc => rw [hR] at hap; exact hap.elim
            | ok v =>
              rw [hR] at hap
              obtain ⟨hxv, rfl⟩ := hap
              have hR' : (opIr op).apply c.δ [m.toValue, xs[j.val]] = some (.ok r.toValue) := by
                rw [hδ, hopE]; exact hR
              simp only
              step as ⟨j', hj'⟩
              refine ⟨by omega, fun _ => by omega, ⟨r.toValue, ⟨hxv.1, hka r rfl, rfl⟩,
                lb_primOut_ofElem (c := c) (Φ := Φ) hside.1 hbkT hxjT (by simp [primOut, hR']),
                ?_, ?_⟩, by omega⟩
              · rw [hj', ← hf, hdrop]
                exact (lb_foldOut_ok hR').symm
              · rw [hj', ← hff, hdrop]
                exact (foldFault_ok hR').symm
        | Fault cause =>
          cases hR : Op.apply δRust op.toIr [m.toValue, xs[j.val]] with
          | none => rw [hR] at hap; exact hap.elim
          | some r' =>
            cases r' with
            | ok v => rw [hR] at hap; exact hap.elim
            | error cc =>
              rw [hR] at hap
              have hR' : (opIr op).apply c.δ [m.toValue, xs[j.val]] = some (.error cc) := by
                rw [hδ, hopE]; exact hR
              rw [lb_foldOut_error hR', foldFault_error hR'] at hS2
              obtain ⟨⟨a2, heap1⟩, hvo, hg1, hrv⟩ :=
                spec_imp_exists (F1.value_of_operand_spec hwf hroom1 hmo hmk')
              have hvg := value_of_operand_grow hwf hroom1 hmo hmk'
              rw [hvo] at hvg
              have hgr0 := (spec_ok _).1 hvg
              simp only at hg1 hrv hgr0
              simp only [hvo, bind_ok]
              step as ⟨xj2, hxj2⟩
              step with lb_two_ids a2 xj2 as ⟨v3, hv3⟩
              have hvs3 : ValuesRep ctx.program.exprs.nodes.val heap1 (alloc.vec.Vec.deref v3)
                  [m.toValue, xs[j.val]] := by
                rw [ValuesRep, deref_val, hv3]
                exact .cons (by simpa using hrv)
                  (.cons (by rw [hxj2]; simpa using repMono hg1.1 hxj) .nil)
              have hroom1' : heap1.cells.val.length + 8 ≤ Usize.max := by
                have := hg1.2.2.1; omega
              obtain ⟨⟨req, heap2⟩, hcr, hg, hrq⟩ := spec_imp_exists
                (F1.cause_requirement_spec hg1.2.1 hroom1' op (alloc.vec.Vec.deref v3)
                  [m.toValue, xs[j.val]] hvs3 cause cc hap hR (fun o ho => hkf o (by rw [ho])))
              have hcg := cause_requirement_grow hg1.2.1 hroom1' op (alloc.vec.Vec.deref v3)
                [m.toValue, xs[j.val]] cause cc hap hR (fun o ho => hkf o (by rw [ho]))
              rw [hcr] at hcg
              have hgr1 := (spec_ok _).1 hcg
              simp only at hgr1 hg hrq
              simp only [hcr, Std.bind_ok]
              have hroom2 : heap2.cells.val.length + 4 ≤ Usize.max := by
                have := hg1.2.2.1; have := hg.2.2.1; omega
              step with s1_raise_grow hpre.1 hpre.2.2.2.2.2 rfl hg.2.1 hpre.2.1.1 hroom2
                (frameMono hg.1 (frameMono hg1.1 hΦ)) hrq as ⟨o, heap3, hgr2⟩
              have hobj : ∀ y ∈ raiseObjs c Φ (cc.requirement (opIr op) [m.toValue, xs[j.val]]),
                  y ∈ S := fun y hy => hS2 y (List.mem_append_left _ (by
                    simp only [optObjs, outObjs_raise]; exact hy))
              exact grow_trans (grow_trans (hgr0 S (fun x hx => hS2 x (List.mem_append_right _ hx)))
                (hgr1 S fun y hy => hobj y (by
                  simp only [raiseObjs]; exact List.mem_append_right _ hy))) (hgr2 S hobj)
        | Undefined =>
          cases hR : Op.apply δRust op.toIr [m.toValue, xs[j.val]] with
          | none =>
            simp only [spec_ok]
            exact grow_refl _ _ _
          | some r' => rw [hR] at hap; cases r' <;> exact hap.elim
    · rw [ite_eq_right hlt]
      have hjn : j.val = vs.val.length := by
        have := Slice.len_val vs
        have : ¬ j.val < vs.val.length := fun h => hlt (by scalar_tac)
        omega
      have hjx : xs.drop j.val = [] := List.drop_of_length_le (by omega)
      rw [hjx] at hS2
      simp only [foldOut, GrowObjs.foldFault, List.append_nil] at hS2
      cases md with
      | none =>
        simp only [spec_ok]
        exact grow_refl _ _ _
      | some m =>
        obtain ⟨hmo, hmk', rfl⟩ := hbk
        simp only
        step with value_of_operand_grow hwf (by omega) hmo hmk' as ⟨i2, heap1, hgr⟩
        exact hgr S hS2
  · exact ⟨hk, hmk, ak, hm, hakT, rfl, rfl⟩

/-- **`sum_out` adds no cell besides the outcome of the sum, its zero and the accumulator at its
failing step.** -/
theorem sum_out_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} (hpre : PurePre ctx heap c) (hroom : heap.cells.val.length + 18 ≤ Usize.max)
    (frame : Usize) (Φ : Frame) (ty : ir.syntax.Elem) (T : Elem) (vs : Slice Usize)
    (xs : List Value)
    (hside : FoldSide .add T xs) (dims : ∀ x : Value, x.OfElem T → F1.DimensionRoom x)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ) (hT : ElemRep ty T)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) {S : List SObj}
    (hS : ∀ y ∈ optObjs c Φ (sumOut c Φ T xs) ++ GrowObjs.sumObjs c T xs, y ∈ S) :
    eval.lists.sum_out ctx heap frame ty vs ⦃ r =>
      Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  unfold eval.lists.sum_out
  have hl1 : heap.cells.val.length + 2 ≤ Usize.max := by omega
  obtain ⟨⟨o, heap1⟩, hz, hg, hmatch⟩ := spec_imp_exists
    (zero_of_spec heap ty T hpre.2.2.1 hl1 hT)
  have hzg := zero_of_grow heap ty T hpre.2.2.1 hl1 hT (S := S) (fun z hz' =>
    hS _ (List.mem_append_right _ (by simp [GrowObjs.sumObjs, hz'])))
  rw [hz] at hzg
  have hgr1 := (spec_ok _).1 hzg
  simp only at hgr1 hg hmatch
  rw [hz]
  simp only [Std.bind_ok]
  cases o with
  | none =>
    change spec (ok (none, heap1)) _
    simp only [spec_ok]
    exact hgr1
  | some z =>
    obtain ⟨x0, hx0, hzr⟩ : ∃ x0, zeroOf T = some x0 ∧
        ValueRep ctx.program.exprs.nodes.val heap1 z.val x0 := by
      cases hzt : zeroOf T with
      | none => rw [hzt] at hmatch; exact hmatch.elim
      | some x => rw [hzt] at hmatch; exact ⟨x, rfl, hmatch⟩
    have hpre1 : PurePre ctx heap1 c := ⟨hpre.1, hpre.2.1, hg.2.1, hpre.2.2.2.1,
      hg.2.2.2 hpre.2.2.2.2.1, hpre.2.2.2.2.2⟩
    have hroom1 : heap1.cells.val.length + 16 < Usize.max := by
      have h1 : heap1.cells.val.length ≤ heap.cells.val.length + 1 := hg.2.2.1
      omega
    have hΦ1 := frameMono hg.1 hΦ
    have hvs1 : ValuesRep ctx.program.exprs.nodes.val heap1 vs xs :=
      List.Forall₂.imp (fun _ _ h => repMono hg.1 h) hvs
    have hS' : ∀ y ∈ optObjs c Φ (foldOut c Φ (opIr .Add) x0 (xs.drop (0#usize).val)) ++
        GrowObjs.foldFault c (opIr .Add) x0 (xs.drop (0#usize).val), y ∈ S := by
      intro y hy
      have h0 : (0#usize).val = 0 := rfl
      have hop : opIr .Add = .add := rfl
      rw [h0, List.drop_zero, hop] at hy
      apply hS
      rcases List.mem_append.mp hy with hy | hy
      · refine List.mem_append_left _ ?_
        simpa [sumOut, hx0] using hy
      · refine List.mem_append_right _ ?_
        simp only [GrowObjs.sumObjs, hx0]
        exact List.mem_cons_of_mem _ hy
    unfold eval.lists.fold_out
    apply spec_mono (fold_loop_grow hpre1 hroom1 frame Φ .Add vs xs T
      (by simpa [opIr] using hside) dims hΦ1 hvs1 z x0 hzr none 0#usize x0 (by simp) (by simp) rfl
      (FFold.zeroOf_ofElem hx0) hS')
    intro r hr
    exact grow_trans hgr1 hr

/-- **`product_out` adds no cell besides the outcome of the product and the accumulator at its
failing step.** -/
theorem product_out_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} (hpre : PurePre ctx heap c) (hroom : heap.cells.val.length + 18 ≤ Usize.max)
    (frame : Usize) (Φ : Frame) (vs : Slice Usize) (xs : List Value)
    (T : Elem) (hside : FoldSide .mul T xs)
    (dims : ∀ x : Value, x.OfElem T → F1.DimensionRoom x)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) {S : List SObj}
    (hS : ∀ y ∈ optObjs c Φ (productOut c Φ xs) ++ GrowObjs.productObjs c xs, y ∈ S) :
    eval.lists.product_out ctx heap frame vs ⦃ r =>
      Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  have hlv := hvs.length_eq
  simp only [List.length_map] at hlv
  unfold eval.lists.product_out
  step with core.slice.Slice.is_empty_spec as ⟨b, hb⟩
  by_cases hemp : b = true
  · simp only [hemp, ↓reduceIte]
    have hv0 : vs.val.length = 0 := by
      have : (vs.length = 0) = True := by simpa [hemp] using hb.symm
      simpa [Slice.length] using this
    have hxs : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst hxs
    have hl2 : heap.cells.val.length + 4 ≤ Usize.max := by omega
    step with s1_raise_grow (c := c) (Φ := Φ) (nodes := ctx.program.exprs.nodes.val) hpre.1
      hpre.2.2.2.2.2 rfl hpre.2.2.1 hpre.2.1.1 hl2 hΦ
      (req := eval.heap.Requirement.ListNotEmpty) (rr := Requirement.listNotEmpty) trivial as
      ⟨o, heap', hgr⟩
    refine hgr S fun y hy => hS y (List.mem_append_left _ ?_)
    have hp : productOut c Φ [] = some (c.raise Φ Requirement.listNotEmpty) := rfl
    rw [hp]
    simp only [optObjs, outObjs_raise]
    exact hy
  · have hbf : b = false := by simpa using hemp
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨x0, rest, hxs⟩ : ∃ x0 rest, xs = x0 :: rest := by
      cases xs with
      | nil =>
        exfalso
        have : vs.val.length = 0 := by omega
        have h2 : (vs.length = 0) = True := by simpa [Slice.length] using this
        rw [h2] at hb
        exact hemp (by simpa using hb)
      | cons x r => exact ⟨x, r, rfl⟩
    subst hxs
    have hpos : 0 < vs.val.length := by simp at hlv; omega
    step as ⟨i0, hi0⟩
    simp only [core.slice.index.SliceIndexRangeUsizeSlice.index]
    have hcond : (1#usize) ≤ Slice.len vs ∧ Slice.len vs ≤ Slice.length vs := by
      have := Slice.len_val vs
      constructor
      · scalar_tac
      · scalar_tac
    rw [ite_eq_left hcond, bind_ok]
    set s : Slice Usize := Slice.from (vs.val.slice (1#usize).val (Slice.len vs).val)
      (by scalar_tac) with hsdef
    have hsv : s.val = vs.val.drop 1 := by
      simp [hsdef, Slice.from_val, List.slice]
    have hx0 : ValueRep ctx.program.exprs.nodes.val heap i0.val x0 := by
      have h := lb_elem_rep hvs (j := 0) (by simp) hpos
      simp only [List.getElem_cons_zero] at h
      rw [hi0]
      simpa using h
    have hvr : ValuesRep ctx.program.exprs.nodes.val heap s rest := by
      unfold ValuesRep at hvs ⊢
      rw [hsv]
      cases hvl : vs.val with
      | nil => rw [hvl] at hpos; simp at hpos
      | cons y ys =>
        rw [hvl] at hvs
        simp only [List.map_cons] at hvs
        cases hvs with
        | cons _ h2 => simpa using h2
    have hroom1 : heap.cells.val.length + 16 < Usize.max := by omega
    have hside' : FoldSide (opIr .Mul) T rest :=
      ⟨hside.1, hside.2.1, fun x hx => hside.2.2 x (List.mem_cons_of_mem _ hx)⟩
    have hS' : ∀ y ∈ optObjs c Φ (foldOut c Φ (opIr .Mul) x0 (rest.drop (0#usize).val)) ++
        GrowObjs.foldFault c (opIr .Mul) x0 (rest.drop (0#usize).val), y ∈ S := by
      intro y hy
      have h0 : (0#usize).val = 0 := rfl
      have hop : opIr .Mul = .mul := rfl
      rw [h0, List.drop_zero, hop] at hy
      exact hS y hy
    unfold eval.lists.fold_out
    exact fold_loop_grow hpre hroom1 frame Φ .Mul s rest T hside' dims hΦ hvr
      i0 x0 hx0 none 0#usize x0 (by simp) (by simp) rfl (hside.2.2 x0 List.mem_cons_self) hS'

/-- The tail of `sum`. -/
theorem ewTailGrow_sum {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} (hP : PureEnv ctx heap c) (place : eval.outcome.Place) (Φ : Frame)
    (ty : ir.syntax.Elem) (T : Elem)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hT : ElemRep ty T) :
    EWTailGrow ctx heap place (eval.steps_lists.Kind.Sum ty) c Φ
      (fun _ vs => sumOut c Φ T vs) (fun _ xs => GrowObjs.sumObjs c T xs) (FoldSide .add T) := by
  intro ts vs reads1 ts' xs hts hvs hn hxl hside S hS
  unfold ewTail
  obtain ⟨⟨out, heap3⟩, hr, hg, hrep⟩ := spec_imp_exists
    (lb_sum_out_spec (lb_purePre hP) (fold_room hP) place.frame Φ ty T
      (alloc.vec.Vec.deref vs) xs hside (fold_dimensions hside) hΦ hT (lb_vals_rep hvs))
  have hgrow := sum_out_grow (lb_purePre hP) (fold_room hP) place.frame Φ ty T
    (alloc.vec.Vec.deref vs) xs hside (fold_dimensions hside) hΦ hT (lb_vals_rep hvs) hS
  rw [hr] at hgrow
  have hgr := (spec_ok _).1 hgrow
  simp only at hgr hrep
  dsimp only
  rw [hr]
  simp only [Std.bind_ok]
  cases out with
  | none =>
    left
    refine ⟨?_, .panic, rfl⟩
    cases hs : sumOut c Φ T xs with
    | none => rfl
    | some o' => rw [hs] at hrep; exact hrep.elim
  | some o =>
    right
    exact (spec_ok _).mpr hgr

/-- The tail of `product`. -/
theorem ewTailGrow_product {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} (hP : PureEnv ctx heap c) (place : eval.outcome.Place) (Φ : Frame)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ) :
    EWTailGrow ctx heap place eval.steps_lists.Kind.Product c Φ
      (fun _ vs => productOut c Φ vs) (fun _ xs => GrowObjs.productObjs c xs)
      (fun xs => ∃ T, FoldSide .mul T xs) := by
  intro ts vs reads1 ts' xs hts hvs hn hxl hside S hS
  obtain ⟨T, hside⟩ := hside
  unfold ewTail
  obtain ⟨⟨out, heap3⟩, hr, hg, hrep⟩ := spec_imp_exists
    (lb_product_out_spec (lb_purePre hP) (fold_room hP) place.frame Φ
      (alloc.vec.Vec.deref vs) xs T hside (fold_dimensions hside) hΦ (lb_vals_rep hvs))
  have hgrow := product_out_grow (lb_purePre hP) (fold_room hP) place.frame Φ
    (alloc.vec.Vec.deref vs) xs T hside (fold_dimensions hside) hΦ (lb_vals_rep hvs) hS
  rw [hr] at hgrow
  have hgr := (spec_ok _).1 hgrow
  simp only at hgr hrep
  dsimp only
  rw [hr]
  simp only [Std.bind_ok]
  cases out with
  | none =>
    left
    refine ⟨?_, .panic, rfl⟩
    cases hs : productOut c Φ xs with
    | none => rfl
    | some o' => rw [hs] at hrep; exact hrep.elim
  | some o =>
    right
    exact (spec_ok _).mpr hgr

/-- The values of places that all have values are the values that `Gets` reads. -/
theorem values_of_gets {M : Memo} :
    ∀ {ps : List Place} {os : List Outcome} {xs : List Value}, Gets M ps os →
      os.mapM Outcome.value? = some xs → GrowObjs.values M ps = xs := by
  intro ps os xs hg
  induction hg generalizing xs with
  | nil =>
    intro h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | cons hπ hr ih =>
    rename_i π ps o os
    intro h
    cases o with
    | violation ss hs => simp [Outcome.value?] at h
    | val v =>
      cases hm : os.mapM Outcome.value? with
      | none => simp [List.mapM_cons, Outcome.value?, hm] at h
      | some ys =>
        have hx : some xs = some (v :: ys) := by
          rw [← h]
          simp [List.mapM_cons, Outcome.value?, hm]
        rw [Option.some.inj hx]
        have hc : GrowObjs.values M (π :: ps) = v :: GrowObjs.values M ps := by
          simp [GrowObjs.values, hπ]
        rw [hc, ih hm]

/-- **`StepRefinesGrow.sumProduct`**: `sum` and `product` add no cell besides the elements of the
list, their frames, the objects of the fold and those of their outcome. -/
theorem stepGrow_sumProduct : StepRefinesGrow.sumProduct := by
  rintro ctx heap c L memo es place ⟨Φ, e⟩ henv hpl hfam - - hEx s heap' hstep S hS
  have hΦ := hpl.1
  simp only at hΦ
  cases e <;> simp only [Fam.sumProduct] at hfam
  case sum le be ty =>
    have hop := hpl.2
    simp only at hop
    have hin : ∀ y ∈ GrowObjs.sumProduct c (Memo.ofEntries es) ⟨Φ, .sum le be ty⟩, y ∈ S :=
      fun y hy => hS y (List.mem_append_left _ hy)
    simp only [GrowObjs.sumProduct] at hin
    cases hpl.2 with
    | sum hn hx hy ht =>
      rw [step_eq_sum hn] at hstep
      exact ew_grow henv place Φ (.sum le be ty) le be _ _ (eval.steps_lists.Kind.Sum _)
        (fun _ vs => sumOut c Φ ty vs) (fun _ xs => GrowObjs.sumObjs c ty xs) _
        hΦ hop hx hy (ewTailGrow_sum (lb_pureEnv_self henv) place Φ _ ty hΦ ht)
        (hEx.sum _ _ _ rfl) (fun M rs o => ew_sum_iff c M Φ le be ty rs o)
        (fun y hy => hin y (List.mem_append_left _ (List.mem_append_left _ hy)))
        (fun Φ' h => hin _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨Φ', h, rfl⟩))))
        (fun x ts' os' xs hm hts hgets hxs y hy => hin y (List.mem_append_right _ (by
          rw [listOf_of hm, asTs_of hts, values_of_gets hgets hxs]
          exact hy)))
        (fun y hy => hS y (List.mem_append_right _ hy)) s heap' hstep
  case product le be =>
    have hop := hpl.2
    simp only at hop
    have hin : ∀ y ∈ GrowObjs.sumProduct c (Memo.ofEntries es) ⟨Φ, .product le be⟩, y ∈ S :=
      fun y hy => hS y (List.mem_append_left _ hy)
    simp only [GrowObjs.sumProduct] at hin
    cases hpl.2 with
    | product hn hx hy =>
      rw [step_eq_product hn] at hstep
      exact ew_grow henv place Φ (.product le be) le be _ _ eval.steps_lists.Kind.Product
        (fun _ vs => productOut c Φ vs) (fun _ xs => GrowObjs.productObjs c xs) _
        hΦ hop hx hy (ewTailGrow_product (lb_pureEnv_self henv) place Φ hΦ)
        (hEx.product _ _ rfl) (fun M rs o => ew_product_iff c M Φ le be rs o)
        (fun y hy => hin y (List.mem_append_left _ (List.mem_append_left _ hy)))
        (fun Φ' h => hin _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨Φ', h, rfl⟩))))
        (fun x ts' os' xs hm hts hgets hxs y hy => hin y (List.mem_append_right _ (by
          rw [listOf_of hm, asTs_of hts, values_of_gets hgets hxs]
          exact hy)))
        (fun y hy => hS y (List.mem_append_right _ hy)) s heap' hstep

end Lemma.Link
