module
public import Proofs.Heap.InternIndex
public import Proofs.Heap.Lookups

/-! `Heap::intern` of a draft: the id of the cell that is the draft, an old one when there is one
(the heap is then unchanged), or a new cell at the end, placed and indexed, in a heap whose index
agrees and whose arrays have few chunks (`intern_light_spec`) and that keeps its invariant
(`HeapInv`, `intern_inv_spec`). `Proofs/Heap/Intern.lean` adds the well formed heap (`WfHeap`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir Lemma.Link

/-- The draft is not a table with keys: only `index` interns one, with its index
(`LookupsAgree`). -/
def KeysFit : eval.heap.Draft → Prop
  | .Keyed _ _ => False
  | _ => True

theorem draftFits_of {heap : eval.heap.Heap} {d : eval.heap.Draft} (hv : DraftValid heap d)
    (hk : KeysFit d) : DraftFits d := by
  cases d with
  | Num y => obtain ⟨r, rfl, hr⟩ := hv; exact numberFits_numDraft hr
  | Amount y m => obtain ⟨r, rfl, hr⟩ := hv; exact numberFits_numDraft hr
  | Source s q =>
    cases q with
    | ScalePositive m u y => obtain ⟨r, rfl, hr⟩ := hv; exact numberFits_numDraft hr
    | _ => trivial
  | _ => trivial

/-! ## Drafts in range, valid and small -/

/-- The expressions that a draft holds are nodes of a table of `n` nodes (`CellInRange` of the cell
it is: `cellInRange_view`). -/
def DraftInRange (n : Nat) : eval.heap.Draft → Prop
  | .Pending e _ => e.val < n
  | .Frame _ _ b _ => b.operator.val < n
  | .Subject _ _ en => ∀ e ∈ en.val, e.operator.val < n
  | _ => True

theorem cellInRange_view {heap : eval.heap.Heap} {c : eval.heap.Cell} {d : eval.heap.Draft}
    (hv : eval.heap.view heap c = ok d) (n : Nat) : CellInRange heap n c ↔ DraftInRange n d := by
  have hc := (view_eq_ok_iff _ _ _).mp hv
  cases c <;> cases d <;> simp only [CellDraft] at hc
  case Pending.Pending => obtain ⟨rfl, -⟩ := hc; exact Iff.rfl
  case Frame.Frame => obtain ⟨-, -, rfl, -⟩ := hc; exact Iff.rfl
  case Subject.Subject =>
    obtain ⟨-, -, -, he⟩ := hc
    show (∀ e ∈ spanOf _ _, _) ↔ (∀ e ∈ _, _)
    rw [← he]
  all_goals exact Iff.rfl

theorem draftValid_extend {h h' : eval.heap.Heap} (hh : HeapExtends h h') {d : eval.heap.Draft}
    (hd : DraftValid h d) : DraftValid h' d := by
  cases d with
  | Keyed rs vs => exact keyedLayout_extend hh _ _ _ hd
  | Source s r => cases r <;> exact hd
  | _ => exact hd

/-- The lengths of the lists of ids of a requirement draft (`reqIdLens` of the cell it is). -/
def reqDraftIdLens : eval.heap.ReqDraft → List Nat
  | .InsideDomain _ a => [a.val.length]
  | .PrecisionEnough _ a => [a.val.length]
  | .Match a => [a.val.length]
  | .KeysDistinct a => [a.val.length]
  | .Stated _ a => [a.val.length]
  | _ => []

/-- A draft interned in a heap of `n` cells is small (`CellSmall` of the cell it is). -/
def DraftSmall (n : Nat) : eval.heap.Draft → Prop
  | .List l => l.val.length ≤ Usize.max / 64
  | .Keyed rs vs => rs.val.length ≤ Usize.max / 64 ∧ vs.val.length ≤ Usize.max / 8
  | .Text w => w.val.length < nameLimit
  | .Amount _ (.Dimension d) => d.val.length ≤ nameLimit
  | .Radical _ d | .Pair _ d => d.val.length ≤ nameLimit
  | .Instance _ _ a => a.val.length ≤ 2 ^ 28
  | .Subject _ _ e => e.val.length ≤ n
  | .Source _ r => ∀ k ∈ reqDraftIdLens r, k ≤ Usize.max / 8
  | .Violation l => l.val.length ≤ n
  | _ => True

/-- A small cell stays small in a heap of more cells. -/
theorem CellSmall.mono {n m : Nat} {c : eval.heap.Cell} (h : CellSmall n c) (hnm : n ≤ m) :
    CellSmall m c := by
  cases c with
  | Subject p o s => exact le_trans h hnm
  | Violation s => exact le_trans h hnm
  | Amount x m => cases m <;> exact h
  | _ => exact h

/-- A heap that gains the cell of a small draft stays small. -/
theorem cellsSmall_push {h h' : eval.heap.Heap} {c : eval.heap.Cell} {d : eval.heap.Draft}
    (hs : CellsSmall h) (hcells : h'.cells.val = h.cells.val ++ [c])
    (hv : eval.heap.view h' c = ok d) (hd : DraftSmall h.cells.val.length d) : CellsSmall h' := by
  have hn : h.cells.val.length ≤ h'.cells.val.length := by rw [hcells]; simp
  intro c' hc'
  rw [hcells, List.mem_append, List.mem_singleton] at hc'
  rcases hc' with hc' | rfl
  · exact CellSmall.mono (hs c' hc') hn
  · have hc := (view_eq_ok_iff _ _ _).mp hv
    cases c' <;> cases d <;> simp only [CellDraft] at hc
    case List.List s l =>
      show s.len.val ≤ Usize.max / 64
      rw [← spanOf_length hc.1, ← hc.2]
      exact hd
    case Keyed.Keyed r v rs vs =>
      show r.len.val ≤ Usize.max / 64 ∧ v.len.val ≤ Usize.max / 8
      rw [← spanOf_length hc.1, ← hc.2.1, ← spanOf_length hc.2.2.1, ← hc.2.2.2]
      exact hd
    case Text.Text s w =>
      show s.len.val < nameLimit
      rw [← spanOf_length hc.1, ← hc.2]
      exact hd
    case Radical.Radical x s y d =>
      show s.len.val ≤ nameLimit
      rw [← spanOf_length hc.2.1, ← hc.2.2]
      exact hd
    case Pair.Pair x s y d =>
      show s.len.val ≤ nameLimit
      rw [← spanOf_length hc.2.1, ← hc.2.2]
      exact hd
    case Amount.Amount x m y md =>
      obtain ⟨-, hm⟩ := hc
      cases m <;> cases md <;> simp only [MeasDraftOf] at hm
      case Ratio.Ratio => trivial
      case Dimension.Dimension s dd =>
        show s.len.val ≤ nameLimit
        rw [← spanOf_length hm.1, ← hm.2]
        exact hd
    case Instance.Instance dl p s dl' p' a =>
      show s.len.val ≤ 2 ^ 28
      rw [← spanOf_length hc.2.2.1, ← hc.2.2.2]
      exact hd
    case Subject.Subject p o s p' o' e =>
      show s.len.val ≤ h'.cells.val.length
      rw [← spanOf_length hc.2.2.1, ← hc.2.2.2]
      exact le_trans hd hn
    case Source.Source s r t q =>
      show ∀ k ∈ reqIdLens r, k ≤ Usize.max / 8
      have hq := hc.2
      cases r <;> cases q <;> simp only [ReqDraftOf] at hq <;>
        simp only [DraftSmall, reqIdLens, reqDraftIdLens, List.mem_singleton, List.not_mem_nil, false_imp_iff,
          implies_true] at hd ⊢
      case InsideDomain.InsideDomain => rw [← spanOf_length hq.2.1, ← hq.2.2]; exact hd
      case PrecisionEnough.PrecisionEnough => rw [← spanOf_length hq.2.1, ← hq.2.2]; exact hd
      case Stated.Stated => rw [← spanOf_length hq.2.1, ← hq.2.2]; exact hd
      case Match.Match => rw [← spanOf_length hq.1, ← hq.2]; exact hd
      case KeysDistinct.KeysDistinct => rw [← spanOf_length hq.1, ← hq.2]; exact hd
    case Violation.Violation s l =>
      show s.len.val ≤ h'.cells.val.length
      rw [← spanOf_length hc.1, ← hc.2]
      exact le_trans hd hn
    all_goals trivial

/-! ## Keeping the invariant -/

section Push

variable {nodes : List ir.program.Node} {h h' : eval.heap.Heap}

/-- An old cell of a heap that keeps its invariant reads as one draft in an extension, with parts
below the old cells, and valid. -/
theorem HeapInv.old_view (hw : HeapInv nodes h) (hh : HeapExtends h h') {j : Nat}
    (hj : j < h.cells.val.length) :
    ∃ c' d', h.cells.val[j]? = some c' ∧ h'.cells.val[j]? = some c' ∧
      eval.heap.view h c' = ok d' ∧ eval.heap.view h' c' = ok d' ∧
      (∀ x ∈ draftParts d', x < h.cells.val.length) ∧ DraftValid h' d' := by
  obtain ⟨c', hc'⟩ : ∃ c', h.cells.val[j]? = some c' := ⟨_, List.getElem?_eq_getElem hj⟩
  obtain ⟨d', hv'⟩ := hw.index.view hc'
  refine ⟨c', d', hc', hh.cell hc', hv', view_extend hh hv', ?_, ?_⟩
  · intro x hx
    rw [← cellParts_view hv'] at hx
    have := hw.below j c' hc' x hx
    omega
  · exact draftValid_extend hh ((cellValid_iff_view hv').mp (hw.valid j c' hc'))

theorem uniq_push {X : Type} {R : Nat → X → Prop} {n : Nat} (hlt : ∀ i x, R i x → i < n + 1)
    (hold : ∀ i j x, R i x → R j x → i < n → j < n → i = j)
    (hnew : ∀ j x, R n x → R j x → j < n → False) : ∀ i j x, R i x → R j x → i = j := by
  intro i j x hi hj
  have := hlt i x hi
  have := hlt j x hj
  rcases Nat.lt_or_ge i n with h1 | h1 <;> rcases Nat.lt_or_ge j n with h2 | h2
  · exact hold i j x hi hj h1 h2
  · have e : j = n := by omega
    subst e
    exact (hnew i x hj hi h1).elim
  · have e : i = n := by omega
    subst e
    exact (hnew j x hi hj h2).elim
  · omega

/-- A heap that keeps its invariant keeps it when it gains, at its end, the cell of a draft that
no old cell is, with parts below the old cells, valid and in range, and with an index that agrees
and few chunks. -/
theorem heapInv_push (hw : HeapInv nodes h) {c : eval.heap.Cell} {d : eval.heap.Draft}
    (he : NeedsExprs d → ∀ i j e, ExprRep nodes i e → ExprRep nodes j e → i = j)
    (hh : HeapExtends h h') (hcells : h'.cells.val = h.cells.val ++ [c])
    (hv : eval.heap.view h' c = ok d) (hp : ∀ j ∈ draftParts d, j < h.cells.val.length)
    (hd : DraftValid h d) (hr : DraftInRange nodes.length d)
    (hnone : ∀ (i : Nat) (c' : eval.heap.Cell), h.cells.val[i]? = some c' →
      eval.heap.view h c' ≠ ok d)
    (hix : IndexAgrees h') (hfew : ChunksFew h') : HeapInv nodes h' := by
  have hu := hw.uniqBelow hh
  have hdn := hw.down hh
  have hd' := draftValid_extend hh hd
  have hlen : h'.cells.val.length = h.cells.val.length + 1 := by rw [hcells]; simp
  have hcn : h'.cells.val[h.cells.val.length]? = some c := by rw [hcells]; simp
  have hcases : ∀ (i : Nat) (c' : eval.heap.Cell), h'.cells.val[i]? = some c' →
      (i < h.cells.val.length ∧ h.cells.val[i]? = some c') ∨ (i = h.cells.val.length ∧ c' = c) := by
    intro i c' hc'
    have := lt_of_cell hc'
    rcases Nat.lt_or_ge i h.cells.val.length with hi | hi
    · exact Or.inl ⟨hi, getElem?_of_prefix hh.cells hc' hi⟩
    · have e : i = h.cells.val.length := by omega
      subst e
      rw [hcn] at hc'
      cases hc'
      exact Or.inr ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hix, hfew, ?_⟩
  · intro i c' hc' j hj
    rcases hcases i c' hc' with ⟨-, hc⟩ | ⟨rfl, rfl⟩
    · rw [cellParts_extend hh (hw.index.spans hc)] at hj
      exact hw.below i c' hc j hj
    · rw [cellParts_view hv] at hj
      exact hp j hj
  · refine uniq_push (fun i x hx => by have := hx.lt; omega)
      (fun i j x a b hi hj => hu.path i j x a b hi hj) (fun j x a b hj => ?_)
    obtain ⟨c', d', hc, hc', hv1, hv1', hp', hd''⟩ := hw.old_view hh hj
    refine hnone j c' hc ?_
    rw [hu.path_draft hp hp' ((pathRep_iff_view hcn hv).mp a) ((pathRep_iff_view hc' hv1').mp b)]
    exact hv1
  · refine uniq_push (fun i x hx => by have := hx.lt; omega)
      (fun i j x a b hi hj => hu.value i j x a b hi hj) (fun j x a b hj => ?_)
    obtain ⟨c', d', hc, hc', hv1, hv1', hp', hd''⟩ := hw.old_view hh hj
    refine hnone j c' hc ?_
    rw [hu.value_draft hp hp' hd' hd'' ((valueRep_iff_view hcn hv).mp a)
      ((valueRep_iff_view hc' hv1').mp b)]
    exact hv1
  · refine uniq_push (fun i x hx => by have := hx.lt; omega)
      (fun i j x a b hi hj => hu.thunk i j x a b hi hj) (fun j x a b hj => ?_)
    obtain ⟨c', d', hc, hc', hv1, hv1', hp', hd''⟩ := hw.old_view hh hj
    refine hnone j c' hc ?_
    rw [hu.thunk_draft he hp hp' ((thunkRep_iff_view hcn hv).mp a)
      ((thunkRep_iff_view hc' hv1').mp b)]
    exact hv1
  · refine uniq_push (fun i x hx => by have := hx.lt; omega)
      (fun i j x a b hi hj => hu.inst i j x a b hi hj) (fun j x a b hj => ?_)
    obtain ⟨c', d', hc, hc', hv1, hv1', hp', hd''⟩ := hw.old_view hh hj
    refine hnone j c' hc ?_
    rw [hu.instance_draft hp hp' ((instanceRep_iff_view hcn hv).mp a)
      ((instanceRep_iff_view hc' hv1').mp b)]
    exact hv1
  · refine uniq_push (fun i x hx => by have := hx.lt; omega)
      (fun i j x a b hi hj => hu.frame i j x a b hi hj) (fun j x a b hj => ?_)
    obtain ⟨c', d', hc, hc', hv1, hv1', hp', hd''⟩ := hw.old_view hh hj
    refine hnone j c' hc ?_
    rw [hu.frame_draft he hp hp' ((frameRep_iff_view hcn hv).mp a)
      ((frameRep_iff_view hc' hv1').mp b)]
    exact hv1
  · refine uniq_push (fun i x hx => by have := hx.lt; omega)
      (fun i j x a b hi hj => hu.subject i j x a b hi hj) (fun j x a b hj => ?_)
    obtain ⟨c', d', hc, hc', hv1, hv1', hp', hd''⟩ := hw.old_view hh hj
    refine hnone j c' hc ?_
    rw [hu.subject_draft he hp hp' ((subjectRep_iff_view hcn hv).mp a)
      ((subjectRep_iff_view hc' hv1').mp b)]
    exact hv1
  · refine uniq_push (fun i x hx => by have := hx.lt; omega)
      (fun i j x a b hi hj => hw.source i j x (hdn.source a hi) (hdn.source b hj))
      (fun j x a b hj => ?_)
    obtain ⟨c', d', hc, hc', hv1, hv1', hp', hd''⟩ := hw.old_view hh hj
    refine hnone j c' hc ?_
    rw [hu.source_draft hp hp' ((sourceRep_iff_view hcn hv).mp a)
      ((sourceRep_iff_view hc' hv1').mp b)]
    exact hv1
  · refine uniq_push (fun i x hx => by have := hx.lt; omega)
      (fun i j x a b hi hj => hw.sources i j x (hdn.sources a hi) (hdn.sources b hj))
      (fun j x a b hj => ?_)
    obtain ⟨c', d', hc, hc', hv1, hv1', hp', hd''⟩ := hw.old_view hh hj
    refine hnone j c' hc ?_
    rw [hu.sources_draft hp hp' ((sourcesRep_iff_view hcn hv).mp a)
      ((sourcesRep_iff_view hc' hv1').mp b)]
    exact hv1
  · intro i c' hc'
    rcases hcases i c' hc' with ⟨-, hc⟩ | ⟨rfl, rfl⟩
    · exact cellValid_extend hh (hw.index.spans hc) (hw.valid i c' hc)
    · exact (cellValid_iff_view hv).mpr hd'
  · intro i c' hc'
    rcases hcases i c' hc' with ⟨-, hc⟩ | ⟨rfl, rfl⟩
    · exact cellInRange_extend hh (hw.index.spans hc) (hw.inRange i c' hc)
    · exact (cellInRange_view hv _).mpr hr
  · have hold : ∀ (i : Nat) (c' : eval.heap.Cell), h.cells.val[i]? = some c' →
        ∃ d', eval.heap.view h c' = ok d' ∧ eval.heap.view h' c' = ok d' := by
      intro i c' hc
      obtain ⟨d', hd1⟩ := hw.index.view hc
      exact ⟨d', hd1, view_extend hh hd1⟩
    intro i j ci cj hci hcj hij
    rcases hcases i ci hci with ⟨hi, hci'⟩ | ⟨rfl, rfl⟩ <;>
      rcases hcases j cj hcj with ⟨hj, hcj'⟩ | ⟨rfl, rfl⟩
    · obtain ⟨di, hdi, hdi'⟩ := hold i ci hci'
      obtain ⟨dj, hdj, hdj'⟩ := hold j cj hcj'
      refine hw.views i j ci cj hci' hcj' ?_
      rw [hdi, hdj]
      rw [hdi', hdj'] at hij
      exact hij
    · obtain ⟨di, hdi, hdi'⟩ := hold i ci hci'
      rw [hdi', hv] at hij
      exact (hnone i ci hci' (by rw [hdi, hij])).elim
    · obtain ⟨dj, hdj, hdj'⟩ := hold j cj hcj'
      rw [hdj', hv] at hij
      exact (hnone j cj hcj' (by rw [hdj, ← hij])).elim
    · rfl

end Push

/-! ## `Heap::intern` -/

/-- What `Heap::intern` of the draft `d` gives: an extension that keeps the invariant, with at most
one more cell, whose cell at the id is the draft; the heap is unchanged when a cell of it is the
draft, and otherwise gains one cell at its end, whose id it gives. -/
def InternOk (nodes : List ir.program.Node) (heap : eval.heap.Heap) (d : eval.heap.Draft)
    (r : Usize × eval.heap.Heap) : Prop :=
  HeapExtends heap r.2 ∧ HeapInv nodes r.2 ∧ r.2.cells.val.length ≤ heap.cells.val.length + 1 ∧
    (∃ c, r.2.cells.val[r.1.val]? = some c ∧ eval.heap.view r.2 c = ok d) ∧
    ((∃ (i : Nat) (c : eval.heap.Cell), heap.cells.val[i]? = some c ∧
      eval.heap.view heap c = ok d) → r.2 = heap) ∧
    (r.2 = heap ∨ ∃ c, r.2.cells.val = heap.cells.val ++ [c] ∧ r.1.val = heap.cells.val.length) ∧
    r.2.lookups = heap.lookups ∧ r.2.lookup_of = heap.lookup_of

/-- `Heap::intern` of a draft whose parts are cells, valid, in range and that fits, in a heap that
keeps its invariant and has room. -/
theorem intern_inv_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (d : eval.heap.Draft) (hw : HeapInv nodes heap)
    (he : NeedsExprs d → ∀ i j e, ExprRep nodes i e → ExprRep nodes j e → i = j)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) (hd : DraftValid heap d)
    (hp : ∀ j ∈ draftParts d, j < heap.cells.val.length) (hr : DraftInRange nodes.length d)
    (hfit : DraftFits d) :
    eval.heap.Heap.intern heap d ⦃ r => InternOk nodes heap d r ⦄ := by
  refine spec_mono (intern_light_spec heap d hw.index hw.few hroom hfit) ?_
  rintro r ⟨hext, hix, hfew, hlen, hcell, hcase, hlk, hlo⟩
  rcases hcase with e | ⟨c, hcells, hid, hview, ho⟩
  · obtain ⟨id, h'⟩ := r
    dsimp only at e
    subst e
    exact ⟨hext, hw, hlen, hcell, fun _ => rfl, Or.inl rfl, rfl, rfl⟩
  · refine ⟨hext, heapInv_push hw he hext hcells hview hp hd hr ho hix hfew, hlen, hcell, ?_,
      Or.inr ⟨c, hcells, hid⟩, hlk, hlo⟩
    rintro ⟨i, c', hc', hv'⟩
    exact (ho i c' hc' hv').elim

end Lemma.Link.HeapSpec
