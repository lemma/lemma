module
public import Proofs.Steps.ListsCells
public import Proofs.Steps.ListsMemo
public import Proofs.Steps.PureGets
public import Proofs.Steps.ListsBKeep
public import Proofs.Steps.StepRaise
public import Proofs.Steps.KeyedBasics
public import Proofs.PrimitiveSound
public import Proofs.TypeSound.F_Fold

/-! Package S3 part B: `fold_out`, `sum_out` and `product_out` of `core/src/eval/lists.rs` against
`Ir.foldOut`, `Ir.sumOut` and `Ir.productOut`. A step of the fold is `prim_out` of two values, which
the proof of `Pure.primOutBounded` gives as the hypothesis `LbPrimOut` (the heap grows by at most
three cells, and needs room for only a few; the operands and the result are of bounded dimension,
`F1.LbPrimOutBounded`, which cannot be imported here: it is the same statement). A fold of values of
the type `T` of an operator that keeps it (`FoldSide`) has them: the values of a type are of the
dimensions of that type, which are within 1,024 (`Ty.WF`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

/-- What a pure function needs of its environment, without the room of the heap. -/
def PurePre (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) : Prop :=
  ProgramRep ctx.program c.prog ∧ WfProgram ctx.program ∧
    WfHeap ctx.program.exprs.nodes.val heap.cells.val ∧ c.δ = δRust ∧ CellsSmall heap

/-- `prim_out` of the values of two operands: what `Pure.primOutBounded` says, for a heap that has
room for a few cells, with the cells that it adds counted. Operands and result of bounded dimension
(`Pure.primOut` is false for exponents near 2^62), and a machine word that holds `2^45`. This is
`LbPrimOutBounded` of `Proofs/F1/PrimPure.lean`, which imports this file. -/
def LbPrimOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (op : ir.syntax.Op) (vs : Slice Usize) (xs : List Value), PurePre ctx heap c →
    heap.cells.val.length + 16 < Usize.max → 2 ^ 45 ≤ Usize.max →
    FrameRep ctx.program.exprs.nodes.val heap.cells.val frame.val Φ →
    ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs →
    (∀ x ∈ xs, x.DimBounded) →
    (∀ v, primOut c Φ (opIr op) xs = some (.val v) → v.DimBounded) →
    ∃ r heap', eval.outcomes.prim_out ctx heap frame op vs = .ok (r, heap') ∧
      Grew ctx.program.exprs.nodes.val heap heap' 3 ∧
      OptOutcomeRep ctx.program.exprs.nodes.val heap'.cells.val r (primOut c Φ (opIr op) xs)

/-- A primitive that keeps the type `T`, of two values of it, gives a value of it. -/
theorem lb_primOut_ofElem {c : Ctx} {Φ : Frame} {op : Op} {T : Elem} {a x v : Value}
    (hop : opType op [(T, none), (T, none)] = some T) (ha : a.OfElem T) (hx : x.OfElem T)
    (h : primOut c Φ op [a, x] = some (.val v)) : v.OfElem T := by
  have hops : Operands [a, x] [T, T] [none, none] := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro p hp
      simp at hp
      rcases hp with rfl | rfl <;> assumption
    · intro p hp q hq
      simp at hp
      rcases hp with rfl | rfl <;> simp at hq
  obtain ⟨res, hres, hok⟩ := primitiveSound c.δ op [a, x] [T, T] [none, none] T hops hop
  unfold primOut at h
  rw [hres] at h
  cases res with
  | ok r' =>
    simp only [Option.map_some, Option.some.injEq, Outcome.val.injEq] at h
    subst h
    exact hok _ rfl
  | error cause =>
    simp [Ctx.raise] at h

theorem lb_two_ids (a b : Usize) : eval.copies.two_ids a b ⦃ r => r.val = [a, b] ⦄ := by
  unfold eval.copies.two_ids
  step*

theorem lb_foldOut_val {c : Ctx} {Φ : Frame} {op : Op} {a x v : Value} {rest : List Value}
    (h : primOut c Φ op [a, x] = some (.val v)) :
    foldOut c Φ op a (x :: rest) = foldOut c Φ op v rest := by
  unfold primOut at h
  conv_lhs => rw [foldOut]
  cases hap : op.apply c.δ [a, x] with
  | none => simp [hap] at h
  | some r =>
    cases r with
    | ok w =>
      simp only [hap, Option.map_some] at h
      have := Outcome.val.inj (Option.some.inj h)
      subst this
      rfl
    | error cause =>
      simp only [hap, Option.map_some] at h
      have := Option.some.inj h
      simp [Ctx.raise] at this

theorem lb_foldOut_other {c : Ctx} {Φ : Frame} {op : Op} {a x : Value} {rest : List Value}
    {o : Outcome} (h : primOut c Φ op [a, x] = some o) (hn : ∀ v, o ≠ .val v) :
    foldOut c Φ op a (x :: rest) = some o := by
  unfold primOut at h
  conv_lhs => rw [foldOut]
  cases hap : op.apply c.δ [a, x] with
  | none => simp [hap] at h
  | some r =>
    cases r with
    | ok w =>
      simp only [hap, Option.map_some] at h
      have := Option.some.inj h
      exact absurd this.symm (hn w)
    | error cause =>
      simp only [hap, Option.map_some] at h
      simp [h]

theorem lb_foldOut_none {c : Ctx} {Φ : Frame} {op : Op} {a x : Value} {rest : List Value}
    (h : primOut c Φ op [a, x] = none) : foldOut c Φ op a (x :: rest) = none := by
  unfold primOut at h
  conv_lhs => rw [foldOut]
  cases hap : op.apply c.δ [a, x] with
  | none => rfl
  | some r => simp [hap] at h

theorem lb_bind_eq_ok {α β : Type} {x : Result α} {k : α → Result β} {b : β}
    (h : Std.bind x k = ok b) : ∃ a, x = ok a ∧ k a = ok b := by
  cases hx : x <;> simp_all

theorem lb_raise_viol {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap} {frame : Usize}
    {req : eval.heap.Req} {o : eval.outcome.Outcome}
    (h : eval.outcomes.raise ctx heap frame req = .ok (o, heap')) :
    ∃ v, o = eval.outcome.Outcome.Violation v := by
  unfold eval.outcomes.raise at h
  obtain ⟨⟨i, h1⟩, hs, h⟩ := lb_bind_eq_ok h
  obtain ⟨v, hv, h⟩ := lb_bind_eq_ok h
  simp only [ok.injEq, Prod.mk.injEq] at h
  exact ⟨v, h.1.symm⟩

theorem lb_fold_loop_spec (hprim : LbPrimOut) {ctx : eval.context.Ctx} {heap0 : eval.heap.Heap}
    {c : Ctx} (hpre : PurePre ctx heap0 c) (hroom : heap0.cells.val.length + 2 ^ 35 ≤ Usize.max)
    (frame : Usize) (Φ : Frame) (op : ir.syntax.Op) (vs : Slice Usize) (xs : List Value)
    (hn : xs.length ≤ 2 ^ 30) (h45 : 2 ^ 45 ≤ Usize.max) (T : Elem)
    (hside : FoldSide (opIr op) T xs)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap0.cells.val frame.val Φ)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap0.cells.val vs xs)
    (acc : Usize) (a : Value) (hacc : ValueRep ctx.program.exprs.nodes.val heap0.cells.val acc.val a)
    (haT : a.OfElem T) (i : Usize) (hi : i.val ≤ vs.val.length) :
    eval.lists.fold_out_loop ctx heap0 frame op vs acc i ⦃ r =>
      Grew ctx.program.exprs.nodes.val heap0 r.2 (3 * (vs.val.length - i.val)) ∧
      OptOutcomeRep ctx.program.exprs.nodes.val r.2.cells.val r.1
        (foldOut c Φ (opIr op) a (xs.drop i.val)) ⦄ := by
  have hlv := hvs.length_eq
  simp only [List.length_map] at hlv
  have hwf0 := hpre.2.2.1
  unfold eval.lists.fold_out_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × Usize × Usize) => vs.val.length - q.2.2.val)
    (inv := fun q => i.val ≤ q.2.2.val ∧ q.2.2.val ≤ vs.val.length ∧
      Grew ctx.program.exprs.nodes.val heap0 q.1 (3 * (q.2.2.val - i.val)) ∧
      ∃ ak, ValueRep ctx.program.exprs.nodes.val q.1.cells.val q.2.1.val ak ∧ ak.OfElem T ∧
        foldOut c Φ (opIr op) ak (xs.drop q.2.2.val) = foldOut c Φ (opIr op) a (xs.drop i.val))
  · rintro ⟨hk, ak, k⟩ ⟨hik, hk1, hg, ak', hak, hakT, hf⟩
    simp only at hik hk1 hg hak hakT hf ⊢
    unfold eval.lists.fold_out_loop.body
    by_cases hlt : k < Slice.len vs
    · have hlt' : k.val < vs.val.length := by
        have := Slice.len_val vs
        scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨xk, hxk⟩
      step with lb_two_ids ak xk as ⟨v2, hv2⟩
      have hxk' : ValueRep ctx.program.exprs.nodes.val hk.cells.val xk.val xs[k.val] := by
        have h1 := s1_forall₂_getElem hvs (i := k.val) (by simpa [ValuesRep] using hlt')
        obtain ⟨y, hy, hr⟩ := h1
        have hxs : xs[k.val]? = some xs[k.val] := List.getElem?_eq_getElem (by omega)
        rw [hxs] at hy
        have := Option.some.inj hy
        subst this
        rw [hxk]
        exact repMono hg.1 (by simpa using hr)
      have hvs2 : ValuesRep ctx.program.exprs.nodes.val hk.cells.val (alloc.vec.Vec.deref v2)
          [ak', xs[k.val]] := by
        rw [ValuesRep, deref_val, hv2]
        exact .cons (by simpa using hak) (.cons hxk' .nil)
      have hΦk := frameMono hg.1 hΦ
      have hprek : PurePre ctx hk c := ⟨hpre.1, hpre.2.1, hg.2.1, hpre.2.2.2.1, hg.2.2.2 hpre.2.2.2.2⟩
      have hroomk : hk.cells.val.length + 16 < Usize.max := by
        have h1 := hg.2.2.1
        have : 3 * (k.val - i.val) ≤ 3 * 2 ^ 30 := by omega
        have : Usize.max ≥ 2 ^ 35 := by omega
        omega
      have hxkT : xs[k.val].OfElem T := hside.2.2 _ (List.getElem_mem (by omega))
      obtain ⟨r0, h1, hpo, hg1, hrep⟩ := hprim ctx hk c frame Φ op (alloc.vec.Vec.deref v2)
        [ak', xs[k.val]] hprek hroomk h45 hΦk hvs2
        (by
          intro w hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact hside.2.1 _ hakT
          · exact hside.2.1 _ hxkT)
        (fun v hv => hside.2.1 _ (lb_primOut_ofElem hside.1 hakT hxkT hv))
      unfold eval.outcomes.prim_out at hpo
      obtain ⟨⟨p, heap1⟩, hap, hpo⟩ := lb_bind_eq_ok hpo
      rw [hap]
      simp only [Std.bind_ok]
      have hdrop : xs.drop k.val = xs[k.val] :: xs.drop (k.val + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hg2 : Grew ctx.program.exprs.nodes.val heap0 h1 (3 * (k.val - i.val) + 3) := hg.trans hg1
      cases p with
      | Value r =>
        simp at hpo
        obtain ⟨hr0, hh1⟩ := hpo
        subst hr0; subst hh1
        have hprim' : ∃ x, primOut c Φ (opIr op) [ak', xs[k.val]] = some (.val x) ∧
            ValueRep ctx.program.exprs.nodes.val heap1.cells.val r.val x := by
          cases hpo2 : primOut c Φ (opIr op) [ak', xs[k.val]] with
          | none => rw [hpo2] at hrep; exact hrep.elim
          | some o' =>
            rw [hpo2] at hrep
            cases hrep with
            | val hv => exact ⟨_, rfl, hv⟩
        obtain ⟨x, hx, hvr⟩ := hprim'
        step as ⟨k', hk'⟩
        refine ⟨by omega, by omega, ?_, ⟨x, hvr, lb_primOut_ofElem hside.1 hakT hxkT hx, ?_⟩, by omega⟩
        · have := hg2.mono (k := 3 * (k.val - i.val) + 3) (l := 3 * (k'.val - i.val)) (by omega)
          exact this
        · rw [hk', ← hf, hdrop]
          exact (lb_foldOut_val hx).symm
      | Fails req =>
        obtain ⟨⟨o, heap2⟩, hrs, hpo⟩ := lb_bind_eq_ok hpo
        simp at hpo
        obtain ⟨hr0, hh1⟩ := hpo
        subst hr0; subst hh1
        obtain ⟨vv, hov⟩ := lb_raise_viol hrs
        subst hov
        change spec (do
          let (o, heap2) ← eval.outcomes.raise ctx heap1 frame req
          ok (ControlFlow.done (some o, heap2))) _
        rw [hrs]
        simp only [Std.bind_ok]
        change spec (ok (ControlFlow.done (some (eval.outcome.Outcome.Violation vv), heap2))) _
        simp only [spec_ok]
        cases hpo2 : primOut c Φ (opIr op) [ak', xs[k.val]] with
        | none => rw [hpo2] at hrep; exact hrep.elim
        | some o' =>
          rw [hpo2] at hrep
          cases hrep with
          | violation hne hss =>
            refine ⟨?_, ?_⟩
            · have := hg2.mono (k := 3 * (k.val - i.val) + 3) (l := 3 * (vs.val.length - i.val))
                (by omega)
              exact this
            · have hfo := lb_foldOut_other (c := c) (Φ := Φ) (op := opIr op) (a := ak')
                (x := xs[k.val]) (rest := xs.drop (k.val + 1)) hpo2 (by intro v; simp)
              rw [← hf, hdrop, hfo]
              exact .violation hne hss
      | Undefined =>
        simp at hpo
        obtain ⟨hr0, hh1⟩ := hpo
        subst hr0; subst hh1
        have hpn : primOut c Φ (opIr op) [ak', xs[k.val]] = none := by
          cases hpo2 : primOut c Φ (opIr op) [ak', xs[k.val]] with
          | none => rfl
          | some o' => rw [hpo2] at hrep; exact hrep.elim
        have hfo := lb_foldOut_none (c := c) (Φ := Φ) (op := opIr op) (a := ak')
          (x := xs[k.val]) (rest := xs.drop (k.val + 1)) hpn
        change spec (ok (ControlFlow.done (none, heap1))) _
        simp only [spec_ok]
        refine ⟨?_, ?_⟩
        · have := hg2.mono (k := 3 * (k.val - i.val) + 3) (l := 3 * (vs.val.length - i.val))
            (by omega)
          exact this
        · rw [← hf, hdrop, hfo]
          trivial
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hkn : k.val = vs.val.length := by
        have := Slice.len_val vs
        scalar_tac
      have hkx : (xs.drop k.val) = [] := by
        apply List.drop_of_length_le; omega
      refine ⟨?_, ?_⟩
      · have := hg.mono (k := 3 * (k.val - i.val)) (l := 3 * (vs.val.length - i.val)) (by omega)
        exact this
      · rw [hkx] at hf
        simp only [foldOut] at hf
        rw [← hf]
        exact .val hak
  · exact ⟨le_refl _, hi, (Grew.refl hwf0).mono (by omega), a, hacc, haT, rfl⟩

theorem lb_sum_out_spec (hprim : LbPrimOut) {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} (hpre : PurePre ctx heap c) (hroom : heap.cells.val.length + 2 ^ 36 ≤ Usize.max)
    (frame : Usize) (Φ : Frame) (ty : ir.syntax.Elem) (T : Elem) (vs : Slice Usize)
    (xs : List Value) (hn : xs.length ≤ 2 ^ 30) (h45 : 2 ^ 45 ≤ Usize.max)
    (hside : FoldSide .add T xs)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap.cells.val frame.val Φ) (hT : ElemRep ty T)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs) :
    eval.lists.sum_out ctx heap frame ty vs ⦃ r =>
      Grew ctx.program.exprs.nodes.val heap r.2 (3 * xs.length + 1) ∧
      OptOutcomeRep ctx.program.exprs.nodes.val r.2.cells.val r.1 (sumOut c Φ T xs) ⦄ := by
  have hlv := hvs.length_eq
  simp only [List.length_map] at hlv
  unfold eval.lists.sum_out
  have hl1 : heap.cells.val.length < Usize.max := by omega
  obtain ⟨⟨o, heap1⟩, hz, hg, hmatch⟩ := spec_imp_exists
    (zero_of_spec heap ty T hpre.2.2.1 hl1 hT)
  rw [hz]
  simp only [Std.bind_ok]
  cases o with
  | none =>
    have hn' : zeroOf T = none := by
      cases hzt : zeroOf T with
      | none => rfl
      | some x => rw [hzt] at hmatch; exact hmatch.elim
    change spec (ok (none, heap1)) _
    simp only [spec_ok]
    refine ⟨hg.mono (by omega), ?_⟩
    have hs : sumOut c Φ T xs = none := by simp [sumOut, hn']
    rw [hs]
    trivial
  | some z =>
    obtain ⟨x0, hx0, hzr⟩ : ∃ x0, zeroOf T = some x0 ∧
        ValueRep ctx.program.exprs.nodes.val heap1.cells.val z.val x0 := by
      cases hzt : zeroOf T with
      | none => rw [hzt] at hmatch; exact hmatch.elim
      | some x => rw [hzt] at hmatch; exact ⟨x, rfl, hmatch⟩
    have hpre1 : PurePre ctx heap1 c := ⟨hpre.1, hpre.2.1, hg.2.1, hpre.2.2.2.1, hg.2.2.2 hpre.2.2.2.2⟩
    have hroom1 : heap1.cells.val.length + 2 ^ 35 ≤ Usize.max := by
      have h1 : heap1.cells.val.length ≤ heap.cells.val.length + 1 := hg.2.2.1
      omega
    have hΦ1 := frameMono hg.1 hΦ
    have hvs1 : ValuesRep ctx.program.exprs.nodes.val heap1.cells.val vs xs :=
      List.Forall₂.imp (fun _ _ h => repMono hg.1 h) hvs
    unfold eval.lists.fold_out
    apply spec_mono (lb_fold_loop_spec hprim hpre1 hroom1 frame Φ .Add vs xs hn h45 T
      (by simpa [opIr] using hside) hΦ1 hvs1 z x0 hzr (FFold.zeroOf_ofElem hx0) 0#usize (by simp))
    intro r ⟨hg2, hr⟩
    refine ⟨?_, ?_⟩
    · have := hg.trans hg2
      exact this.mono (by omega)
    · simp only [sumOut, hx0, Option.bind_some]
      simpa [opIr] using hr

theorem lb_product_out_spec (hprim : LbPrimOut) {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} (hpre : PurePre ctx heap c) (hroom : heap.cells.val.length + 2 ^ 36 ≤ Usize.max)
    (frame : Usize) (Φ : Frame) (vs : Slice Usize) (xs : List Value) (hn : xs.length ≤ 2 ^ 30)
    (h45 : 2 ^ 45 ≤ Usize.max) (T : Elem) (hside : FoldSide .mul T xs)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap.cells.val frame.val Φ)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs) :
    eval.lists.product_out ctx heap frame vs ⦃ r =>
      Grew ctx.program.exprs.nodes.val heap r.2 (3 * xs.length + 2) ∧
      OptOutcomeRep ctx.program.exprs.nodes.val r.2.cells.val r.1 (productOut c Φ xs) ⦄ := by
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
    have hl2 : heap.cells.val.length + 2 ≤ Usize.max := by omega
    have hsr := s1_raise (c := c) (Φ := Φ) (nodes := ctx.program.exprs.nodes.val) hpre.1 rfl
      hpre.2.2.1 hpre.2.1 hl2 hpre.2.2.2.2 hΦ (req := eval.heap.Req.ListNotEmpty)
      (rr := Requirement.listNotEmpty) (by simp [ReqRep])
    step with hsr as ⟨o, heap', hext, hwf', hl, hcs, hrep⟩
    refine ⟨⟨hext, hwf', by simp; omega, fun _ => hcs⟩, ?_⟩
    have hp : productOut c Φ [] = some (c.raise Φ Requirement.listNotEmpty) := rfl
    rw [hp]
    exact hrep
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
    step with Lemma.Proofs.kd_copy_tail_spec vs 1#usize as ⟨v, hv⟩
    have hx0 : ValueRep ctx.program.exprs.nodes.val heap.cells.val i0.val x0 := by
      obtain ⟨y, hy, hr⟩ := s1_forall₂_getElem hvs (i := 0) (by simpa [ValuesRep] using hpos)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
      subst hy
      rw [hi0]
      simpa using hr
    have hvr : ValuesRep ctx.program.exprs.nodes.val heap.cells.val (alloc.vec.Vec.deref v) rest := by
      have h1 := hvs
      unfold ValuesRep at h1 ⊢
      rw [deref_val, hv]
      cases hvl : vs.val with
      | nil => rw [hvl] at hpos; simp at hpos
      | cons y ys =>
        rw [hvl] at h1
        simp only [List.map_cons] at h1
        cases h1 with
        | cons _ h2 => simpa using h2
    have hn' : rest.length ≤ 2 ^ 30 := by simp at hn; omega
    have hlenv : (alloc.vec.Vec.deref v).val.length = rest.length := by
      have := hvr.length_eq; simpa using this
    have hroom1 : heap.cells.val.length + 2 ^ 35 ≤ Usize.max := by omega
    have hside' : FoldSide (opIr .Mul) T rest :=
      ⟨hside.1, hside.2.1, fun x hx => hside.2.2 x (List.mem_cons_of_mem _ hx)⟩
    apply spec_mono (lb_fold_loop_spec hprim hpre hroom1 frame Φ .Mul (alloc.vec.Vec.deref v) rest
      hn' h45 T hside' hΦ hvr i0 x0 hx0 (hside.2.2 x0 List.mem_cons_self) 0#usize (by simp))
    intro r ⟨hg2, hr⟩
    refine ⟨?_, ?_⟩
    · exact hg2.mono (by simp at hlenv ⊢; omega)
    · simpa [productOut, opIr] using hr

end Lemma.Link.Lists
