module
public import Proofs.Machine.StepTop
public import Proofs.Machine.Stops
public import Proofs.Machine.ExplainSub
public import Proofs.Machine.OrderKeys

/-! What the explanation of a place reads of the finished memo. The rule of an entry of the memo,
stepped on the memo with the cursor 0, is done and gives the reads of the entry again
(`explain_step`), since every place that it reads has an earlier entry; the cells it adds are at
most the cost of the entry (`explCost`) and the paths that it finds, and the costs of distinct
entries sum to at most those of all entries (`cost_sub_le`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir Classical

/-- The cells that the rule of an entry adds, at most (`NamedStepPost`). -/
noncomputable def explCost (c : Ctx) (e : Entry) : Nat :=
  18 + 4 * max e.reads.dedup.length e.outcome.listLen + suppliedCost c e.place +
    shapeCost e.place

/-- The rule of an entry of the memo of an answer for every place of the request, stepped on the
memo with the cursor 0 after `place_room`: it is done with the reads of the entry, or it stops
because one step cannot read the supplied value and hold the places read, or because the heap has
no room for the rule. -/
theorem explain_step (model : NamedModel) {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} {memo : eval.outcome.Memo} {es : List Entry} {named : eval.paths.NamedPaths}
    (hEall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i)
    (hDB : ∀ e ∈ es, e.outcome.DimBounded) (hNum : NumsFit es)
    (hHas : ∀ e ∈ es, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    (henv : AnswerEnv ctx heap c memo es) {k : Nat} {e : Entry} (hk : es[k]? = some e)
    (hroom : PlaceRoomOk c es e.place heap)
    (hinv : model.Inv ctx c heap (Memo.ofEntries es) named) {p : eval.outcome.Place}
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p e.place) :
    StepSide c (Memo.ofEntries es) e.place ∧
    ∃ r named' heap1, eval.paths.NamedPaths.step named ctx heap memo p 0#usize true =
        .ok (r, named', heap1) ∧
      HeapExtends heap heap1 ∧ WfHeap ctx.program.exprs.nodes.val heap1 ∧ CellsSmall heap1 ∧
      model.Ext named named' ∧ model.Inv ctx c heap1 (Memo.ofEntries es) named' ∧
      match r with
      | .Err s => s = .Index ∧ (stepRoom < e.reads.length + suppliedCost c e.place ∨
          (heapRoom < heap1.cells.val.length ∧
            heap1.cells.val.length + model.size named ≤
              heap.cells.val.length + model.size named'))
      | .Ok (.Done rs _) =>
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1) rs.val e.reads ∧
          heap1.cells.val.length + model.size named ≤
            heap.cells.val.length + model.size named' + explCost c e
      | .Ok (.Need _ _) => False := by
  have hA : IsAnswer c es := henv.2.2.2.2.2.2.1
  have he : e ∈ es := List.mem_of_getElem? hk
  have hstep := Lemma.Ir.step_full hA hk
  have hfits : ∀ q, e.place.expr = .number q → Fits q := fun q hq => hNum e he q hq
  have hhas : c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u := hHas e he
  have hans : StepSide c (Memo.ofEntries es) e.place :=
    stepSide_of_answer henv.2.2.2.2.1 (henv.step hroom.1).2.2.1 hA hA hEall
      ⟨e, he, rfl⟩ (cost_of_room henv hroom hhas) (raw_of_room hroom)
  obtain ⟨r, named', heap1, hrun, hext, hwf, hcs, hx, hinv', hpost⟩ :=
    model.step ctx heap c memo es named p e.place 0#usize true (Memo.ofEntries es) e.reads
      e.outcome henv hroom.1 hinv hp hfits hhas hans (model.cursor_start ctx c p heap memo named)
      (fun _ _ h => h) hstep (hDB e he)
  refine ⟨hans, r, named', heap1, hrun, hext, hwf, hcs, hx, hinv', ?_⟩
  unfold NamedStepPost at hpost
  match r, hpost with
  | .Err s, hpost => exact ⟨hpost.1, hpost.2.2.imp_right fun h => ⟨h, hpost.2.1⟩⟩
  | .Ok (.Done rs o), ⟨rs', o', _, hreads, hsd, hcells⟩ =>
    obtain ⟨hrs, ho⟩ := Step.det (Lemma.Ir.Memo.Agree.refl' _) hsd hstep
    subst hrs ho
    refine ⟨hreads rfl, ?_⟩
    unfold explCost
    omega
  | .Ok (.Need q k'), ⟨πq, _, hnone, hf, _, _⟩ =>
    have hmem : πq ∈ e.reads := hf _ (fun _ _ h => h) _ _ hstep
    obtain ⟨e0, he0, he0p⟩ := reads_have_entries hA hk πq hmem
    rw [← he0p, Memo.ofEntries_of_mem hA.1 (List.mem_of_mem_take he0)] at hnone
    cases hnone

/-- Two entries of the memo of an answer with one place are one entry. -/
theorem memo_index_unique {c : Ctx} {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {m : eval.outcome.Memo} {es : List Entry}
    (hm : MemoRep c nodes heap m es) (hnd : (es.map (·.place)).Nodup) {a b : Nat}
    {x y : eval.outcome.Entry} (ha : m.entries.val[a]? = some x) (hb : m.entries.val[b]? = some y)
    (h : x.place = y.place) : a = b := by
  obtain ⟨x', hx', hxr⟩ := Lemma.Ir.forall₂_getElem? hm.1 ha
  obtain ⟨y', hy', hyr⟩ := Lemma.Ir.forall₂_getElem? hm.1 hb
  exact index_eq_of_place hnd hx' hy' ((placeRep_eq_iff hw hn hxr.1 hyr.1).mp h)

/-- The costs of the entries at distinct indices are at most those of all entries. -/
theorem cost_sub_le (es : List Entry) (f : Entry → Nat) {D : List Nat} (hnd : D.Nodup)
    (hl : ∀ k ∈ D, k < es.length) :
    (D.map fun k => (es[k]?.map f).getD 0).sum ≤ (es.map f).sum := by
  have hall : (es.map f) = (List.range es.length).map fun k => (es[k]?.map f).getD 0 := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp at h1
    simp [List.getElem?_eq_getElem h1]
  rw [hall]
  have hsp : D.Subperm (List.range es.length) :=
    hnd.subperm (fun k hk => List.mem_range.mpr (hl k hk))
  obtain ⟨l, hp, hs⟩ := hsp
  rw [← (hp.map _).sum_eq]
  exact (hs.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

end Lemma.Machine
