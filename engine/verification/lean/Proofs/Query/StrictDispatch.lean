module
public import Proofs.Query.StrictReach
public import Proofs.Query.InspectionSwitch

@[expose] public section

open Aeneas Aeneas.Std Result WP ControlFlow Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Link.QueryContract

open Lemma.eval query.inspection Lemma.Ir Execution.Conditions

variable {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {memo : outcome.Memo}
    {es : List Entry} {place : outcome.Place} {π : Place} {i j : Usize}

private theorem scan_step {e : outcome.Entry} (read : memo.entries.val[i.val]? = some e)
    (rep : PlaceRep ctx.program.exprs.nodes.val heap e.place π)
    (inc : i + 1#usize = ok j) :
    use_scan_loop.body ctx.program memo i true = ok (cont (j, scanForm π.expr)) := by
  have lt : i < alloc.vec.Vec.len memo.entries := by
    have := (List.getElem?_eq_some_iff.mp read).1
    scalar_tac
  have expr := rep.2
  generalize π.expr = x at expr ⊢
  obtain ⟨node,cell⟩ : ∃ node, ctx.program.exprs.nodes.val[e.place.expr.val]? = some node := by
    cases expr <;> exact ⟨_,by assumption⟩
  simp only [use_scan_loop.body,lt,↓reduceIte,vec_index_ok read,vec_index_ok cell,bind_ok]
  cases expr <;> (simp_all only [Option.some.injEq]; subst node; simp only [bind_ok]; rfl)

private theorem scan_loop {i : Usize} (rep : MemoRep c ctx.program.exprs.nodes.val heap memo es)
    (flag : Bool)
    (prefixOk : flag = true → ∀ n e, n < i.val → es[n]? = some e → scanForm e.place.expr = true) :
    use_scan_loop ctx.program memo i flag ⦃ r => r = true → ScanMemo es ⦄ := by
  unfold use_scan_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  cases flag
  case false => simp [use_scan_loop.body]
  by_cases lt : i < alloc.vec.Vec.len memo.entries
  case neg =>
    simp only [use_scan_loop.body,lt,↓reduceIte,bind_ok,spec_ok]
    rintro _ _ ⟨e,mem,rfl⟩
    obtain ⟨n,get⟩ := List.mem_iff_getElem?.mp mem
    have := (List.getElem?_eq_some_iff.mp get).1
    have := rep.1.length_eq
    exact prefixOk rfl n e (by scalar_tac) get
  have idx : i.val < memo.entries.val.length := by scalar_tac
  have read := List.getElem?_eq_getElem idx
  obtain ⟨e,get,link⟩ := Lemma.Ir.forall₂_getElem? rep.1 read
  obtain ⟨j,inc,eq⟩ := ga_add_one i (by have := memo.entries.property; omega)
  rw [scan_step (ctx := ctx) read link.1 inc,bind_ok]
  refine scan_loop (i := j) rep (scanForm e.place.expr) ?_
  intro h n a prior pos
  by_cases same : n = i.val
  · subst n
    cases Option.some.inj (get.symm.trans pos)
    exact h
  exact prefixOk rfl n a (by omega) pos
termination_by memo.entries.val.length - i.val
decreasing_by omega

/-- Dispatch to the same scan for inspection and unconditional dependencies.
Both return exactly the refined mandatory keys of the requested place. -/
theorem use_scan_spec (hin : QueryInputs ctx heap c memo es place π) :
    use_scan ctx memo place.expr ⦃ r =>
      r = true → Required c c.ann π = InspectionRequired c.prog π ⦄ := by
  unfold use_scan
  rw [probe_spec hin.place,bind_ok]
  cases test : probe π.expr
  case true =>
    simp only [↓reduceIte,spec_ok]
    intro _
    rw [Required.probe hin.setup test,report_probe test]
  simp only [Bool.false_eq_true,↓reduceIte]
  refine spec_mono (scan_loop (ctx := ctx) (i := 0#usize) hin.memo true ?_) ?_
  · simp
  · exact fun _ h hit => (h hit).required hin.setup hin.total hin.entry

end Lemma.Link.QueryContract
