module
public import Proofs.Machine.BytesKeyed
public import Proofs.F1.UnitOut

/-! Package M (the machine): one statement of the bytes of the states of `step` (the K1 and K3
kinds of the classification in the notes): at every call of `step` (`StepEnv`) on a heap that fits
in bytes (`HeapBytes`), the chains of earlier cells (K1) fit, and the bounds that
the loops of `unique` and `index` (K3, `Proofs.Machine.BytesKeyed`) take hold, with the vectors of
their Lean lengths fitting. The heap of every call of `step` that the machine makes fits: those of
`run_place_keeping` (`RunFrom`, in `RunStatesBytes` and `TotalStatesBytes`) and of the walk of
`explain_place` (`ExplainStatesFit`) carry `StepStatesFit` with no premise (`runFits_steps`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.Lists

namespace Lemma.Machine

open Lemma.Link Lemma.Ir

/-- The vectors of the loops of `unique` and `index` for the values `xs` of a table: the values
(at most `2 ^ 51`, the premise of `parseRowsLoop_fits` and `keyCopy_fits`), and for the rows `rl`
the rows (`parse_rows`), the parts of the keys (the premise of `emptyPartsLoop_fits`,
`withEmptyPartsLoop_fits`), every vector of at most one item per row (the premise of
`sweepStartsLoop_fits`, `ofKindLoop_fits`, `keepLoop_fits`, `groupsLoop_fits`, `markedLoop_fits`,
`collectLoop_fits`), the requirements (`reqsLoop_fits`). -/
def KeyedFits (c : Ctx) (xs : List Value) : Prop :=
  xs.length ≤ 2 ^ 51 ∧ VecFits xs.length idBytes ∧
    ∀ rl, c.prog.parseRows xs.length xs = some rl →
      rl.length ≤ 2 ^ 51 ∧ (rl.flatMap (·.2)).length ≤ 2 ^ 51 ∧
      VecFits rl.length rowBytes ∧ VecFits (rl.flatMap (·.2)).length idBytes ∧
      (∀ n b, n ≤ rl.length → b ≤ cellBytes → VecFits n b) ∧
      ∀ index, VecFits (KdReqs index rl).length requirementBytes

/-- The states of a call of `step`: K1, the parts of every key and the binders, positions and
enclosings of every frame of the heap; K3, for every list operand of `unique` or `index` and the
outcomes the rule reads of its elements (`Keys`), the outcomes (`item_outcomes`, at most `2 ^ 51`,
the premise of `itemOutcomesLoop_fits`) and the vectors of `KeyedFits` of their values. -/
def StepStatesFit (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) : Prop :=
  (∀ i k, PathRep heap i k → VecFits k.length segBytes) ∧
  (∀ f Φ, FrameRep ctx.program.exprs.nodes.val heap f Φ → ∀ n, n ≤ Φ.bound.length →
    VecFits n bindBytes ∧ VecFits n enclosingBytes) ∧
  ∀ (nodes : List ir.program.Node) (vv : Nat) (x : Value) (ts : List Thunk) (M : Memo)
    (rs : List Place) (os : List Outcome), ValueRep nodes heap vv x → x.asList? = some ts →
    Keys c M ts rs os →
      os.length ≤ 2 ^ 51 ∧ VecFits os.length outcomeBytes ∧
      ∀ xs, os.mapM Outcome.value? = some xs → KeyedFits c xs

/-- **The states of `step`**: at every call (`StepEnv`) on a heap that fits in bytes. -/
def StepStatesBytes : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry),
    StepEnv ctx heap c L memo es → HeapBytes heap → StepStatesFit ctx heap c

theorem stepStatesBytes : StepStatesBytes := by
  intro ctx heap c L memo es hE hb
  obtain ⟨-, hwf, -⟩ := stepEnv_parts hE
  refine ⟨fun i k h => path_parts_fit hwf hb h, fun f Φ h n hn =>
    ⟨frame_binders_fit hwf hb h hn, frame_items_fit hwf hb h hn⟩, ?_⟩
  intro nodes vv x ts M rs os hx hts hk
  obtain ⟨-, hos, hxs⟩ := keyed_link hE hx hts hk
  refine ⟨hos, keyed_vec_fits (by omega) (by simp [outcomeBytes, cellBytes]), fun xs hv => ?_⟩
  obtain ⟨hxl, hrl⟩ := hxs xs hv
  refine ⟨by omega, keyed_vec_fits (by omega) (by simp [idBytes, cellBytes]), fun rl hp => ?_⟩
  obtain ⟨hrf, hreq⟩ := hrl rl hp
  refine ⟨by omega, by omega, keyed_vec_fits (by omega) (by simp [rowBytes, cellBytes]),
    keyed_vec_fits (by omega) (by simp [idBytes, cellBytes]),
    fun n b hn hb' => keyed_vec_fits (by omega) hb', fun index => ?_⟩
  have := hreq index
  exact keyed_vec_fits (by omega) (by simp [requirementBytes, cellBytes])

/-- The size in bytes of a `Rational` (Rust `size_of::<Rational>()`, pinned by the size test of the
heap). -/
def rationalBytes : Nat := 64

/-- **`sizes_of`** (units.rs:58): the sizes the loop pushes are at most the values read
(`sizes_of_loop_spec`: a size is pushed only with the read of its value, whether or not the loop goes
on), so at most the values of the slice; for at most `2 ^ 52` values they fit. -/
theorem sizesOfLoop_fits {nodes : List ir.program.Node} {heap : eval.heap.Heap} {vs : Slice Usize}
    {xs : List Value} (hvs : ValuesRep nodes heap vs xs) (count : Usize)
    (sizes : alloc.vec.Vec math.rationals.Rational) (ok1 : Bool) (i : Usize)
    (hi : i.val ≤ xs.length) (hsz : sizes.val.length ≤ i.val)
    (hok : ok1 = true → vs.val.length = count.val ∧ ∃ qs,
      List.Forall₂ (fun x q => numOf x = some q ∧ 0 < q) (xs.take i.val) qs ∧
      List.Forall₂ (fun (r : math.rationals.Rational) (q : ℚ) =>
        Rational.Valid r ∧ Rational.toQ r = q ∧ 0 < q) sizes.val qs)
    (hbad : ok1 = false → Lemma.Link.F1.qsOf xs count.val = none) (hxs : xs.length ≤ 2 ^ 52) :
    eval.units.sizes_of_loop heap vs sizes ok1 i ⦃ r => VecFits r.1.val.length rationalBytes ⦄ :=
  spec_mono (Lemma.Link.F1.sizes_of_loop_spec hvs count sizes ok1 i hi hsz hok hbad)
    (fun _ h => keyed_vec_fits (le_trans h.2.2 hxs) (by simp [rationalBytes, cellBytes]))

end Lemma.Machine
