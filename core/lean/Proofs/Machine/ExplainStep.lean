module
public import Proofs.Machine.Start
public import Proofs.Steps.SideAnswer
public import Proofs.Machine.ExplainSub
public import Proofs.Machine.OrderKeys
public import Proofs.Bytes.StepLookups

/-! Package M (the machine): what the explanation of a place reads of the finished memo. The rule of
an entry of the memo, stepped on the memo with the cursor 0, is done and gives the reads of the entry
again (`explain_step`), since every place that it reads has an earlier entry; the cells it adds are
at most the cost of the entry (`explCost`), and the costs of distinct entries sum to at most those of
all entries (`cost_sub_le`). `copy_places` copies a list of places (`copy_places_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir Classical

/-- The cells that the rule of an entry adds, at most (`StepAt`). -/
noncomputable def explCost (c : Ctx) (e : Entry) : Nat :=
  16 + 4 * max e.reads.dedup.length e.outcome.listLen + suppliedCost c e.place +
    shapeCost e.place

/-- The rule of an entry of the memo of an answer, stepped on the memo with the cursor 0, is done
with the reads of the entry. -/
theorem explain_step (hS : StepRefines) {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {L : Limits} {memo : eval.outcome.Memo} {es E : List Entry} (hdet : Determinism c)
    (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E) (hHas : PlacesInProgram c E)
    (hsub : ∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) (henv : AnswerEnv ctx heap c L memo es)
    {k : Nat} {e : Entry} (hk : es[k]? = some e) {p : eval.outcome.Place}
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p e.place) :
    ∃ rs o heap1, eval.steps.step ctx heap memo p 0#usize = .ok (.Done rs o, heap1) ∧
      HeapExtends heap heap1 ∧ WfHeap ctx.program.exprs.nodes.val heap1 ∧ CellsSmall heap1 ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1) rs.val e.reads ∧
      OutcomeRep ctx.program.exprs.nodes.val heap1 o e.outcome ∧
      heap1.cells.val.length ≤ heap.cells.val.length + explCost c e := by
  have hA : IsAnswer c es := henv.2.2.2.2.2.2.1
  have he : e ∈ es := List.mem_of_getElem? hk
  obtain ⟨e', he', hpe⟩ := hsub e he
  have hagree := hdet es E hA hE e he e' he' hpe.symm
  have hDBe : e.outcome.DimBounded := by rw [hagree.1]; exact hDB e' he'
  have hfits : ∀ q, e.place.expr = .number q → Fits q :=
    fun q hq => hNum e' he' q (by rw [hpe]; exact hq)
  have hhas : c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u := by
    rw [← hpe]; exact hHas e' he'
  have hans : StepSide c (Memo.ofEntries es) e.place :=
    stepSide_of_answer henv.2.2.2.2.1 henv.2.2.1 hA hE hEall ⟨e', he', hpe⟩
  obtain ⟨hsound, hcomp⟩ := stepAny hS ctx heap c L memo es p e.place henv.step hp trivial hfits hhas
    hans
  have hstep := step_of_answer hA hk
  have hall : ∀ r ∈ e.reads, Memo.ofEntries es r ≠ none := by
    intro r hr
    obtain ⟨e0, he0, he0p⟩ := reads_have_entries hA hk r hr
    rw [← he0p, Memo.ofEntries_of_mem hA.1 (List.mem_of_mem_take he0)]
    simp
  obtain ⟨rs, o, heap1, hst, hdone⟩ :=
    (hcomp (Memo.ofEntries es) e.reads e.outcome (fun _ _ h => h) hstep hDBe).1 hall
  obtain ⟨hext, hwf, hcs, hsd⟩ := hsound _ _ hst
  have hb := (hsd.2 _ _ hdone).2
  refine ⟨rs, o, heap1, hst, hext, hwf, hcs, hdone.1, hdone.2, ?_⟩
  unfold explCost
  omega

/-- An outcome that stands for a value is a cell that stands for it. -/
theorem outcomeRep_val_inv {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {o : eval.outcome.Outcome} {x : Value} (h : OutcomeRep nodes heap o (.val x)) :
    ∃ v : Usize, o = .Val v ∧ ValueRep nodes heap v.val x := by
  cases h with
  | val hv => exact ⟨_, rfl, hv⟩

/-- A cell that is an outcome stands for a value. -/
theorem outcomeRep_Val_inv {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {v : Usize} {o : Outcome} (h : OutcomeRep nodes heap (.Val v) o) :
    ∃ x : Value, o = .val x ∧ ValueRep nodes heap v.val x := by
  cases h with
  | val hv => exact ⟨_, rfl, hv⟩

/-- The rule of an entry of a memo, stepped again, adds no index of a table with keys: a rule adds
one only when it is done with a table that is a new cell (`step_lookups`), and the table it is done
with is the outcome of the entry, which the heap already holds (no two cells stand for one value). -/
theorem step_done_lookups {c : Ctx} {nodes : List ir.program.Node} {ctx : eval.context.Ctx}
    {heap heap1 : eval.heap.Heap} {memo : eval.outcome.Memo} {p : eval.outcome.Place}
    {rs : alloc.vec.Vec eval.outcome.Place} {o : eval.outcome.Outcome} {es : List Entry} {k : Nat}
    {e : Entry} (hst : eval.steps.step ctx heap memo p 0#usize = .ok (.Done rs o, heap1))
    (hext : HeapExtends heap heap1) (hw1 : WfHeap nodes heap1) (hm : MemoRep c nodes heap memo es)
    (hk : es[k]? = some e) (ho : OutcomeRep nodes heap1 o e.outcome) :
    heap1.lookups = heap.lookups := by
  rcases Lemma.Bytes.Lk.step_lookups hst with h | ⟨rs', v, hs, hv⟩
  · exact h
  · exfalso
    obtain ⟨-, rfl⟩ : rs = rs' ∧ o = .Val v := by simpa using hs
    obtain ⟨x, -, -, hxo⟩ := forall₂_getElem?_right hm.1 hk
    obtain ⟨y, hy, hv1⟩ := outcomeRep_Val_inv ho
    rw [hy] at hxo
    obtain ⟨u, -, hu⟩ := outcomeRep_val_inv hxo
    have hlt := hu.lt
    have e1 := hw1.inv.value _ _ _ (HeapSpec.valueRep_mono (HeapSpec.nodesMono_refl _) hext hu) hv1
    omega

/-- Two entries of the memo of an answer with one place are one entry. -/
theorem memo_index_unique {c : Ctx} {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {m : eval.outcome.Memo} {es : List Entry}
    (hm : MemoRep c nodes heap m es) (hnd : (es.map (·.place)).Nodup) {a b : Nat}
    {x y : eval.outcome.Entry} (ha : m.entries.val[a]? = some x) (hb : m.entries.val[b]? = some y)
    (h : x.place = y.place) : a = b := by
  obtain ⟨x', hx', hxr⟩ := forall₂_getElem?_left hm.1 ha
  obtain ⟨y', hy', hyr⟩ := forall₂_getElem?_left hm.1 hb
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

/-- `copy_places` gives the places it is given. -/
theorem copy_places_spec (places : Slice eval.outcome.Place) :
    eval.reads.copy_places places ⦃ r => r.val = places.val ⦄ := by
  unfold eval.reads.copy_places eval.reads.copy_places_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.outcome.Place × Usize => places.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ places.val.length ∧ q.1.val = places.val.take q.2.val)
  · rintro ⟨cp, i⟩ ⟨hi, hcp⟩
    dsimp only at hi hcp ⊢
    unfold eval.reads.copy_places_loop.body
    have hlen : (Slice.len places).val = places.val.length := Slice.len_val places
    by_cases hlt : i < Slice.len places
    · have hlt' : i.val < places.val.length := by rw [← hlen]; exact hlt
      simp only [hlt, ↓reduceIte]
      rw [HeapSpec.slice_index_ok (List.getElem?_eq_getElem hlt'), bind_ok]
      obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec cp
        places.val[i.val] (by rw [hcp]; simp; scalar_tac))
      rw [hv, bind_ok]
      obtain ⟨i1, hi1, hi1v⟩ := HeapSpec.usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
      rw [hi1, bind_ok, spec_ok]
      dsimp only
      have hi1' : i1.val = i.val + 1 := by simpa using hi1v
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hvv, hcp, hi1', List.take_add_one, List.getElem?_eq_getElem hlt']
      rfl
    · have hge : i.val = places.val.length := by
        have : ¬ i.val < (Slice.len places).val := hlt
        omega
      simp only [hlt, ↓reduceIte, spec_ok]
      rw [hcp, hge, List.take_length]
  · exact ⟨by simp, by simp⟩

end Lemma.Machine
