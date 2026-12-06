module
public import Proofs.Heap.Place
public import Proofs.Heap.Lookups

/-! `Heap::intern` of a draft: the id of the cell that is the draft, an old one when there is one
(the heap is then unchanged), or a new cell at the end, placed and indexed (`intern_spec`), in a
heap that keeps its invariant (`HeapInv`, `WfHeap`). `Heap::new` is the heap of the empty key
(`heap_new_spec`). What the id stands for is what the draft stands for (`valueRep_iff_view` and
the others of `Proofs/Heap/Draft.lean`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir Lemma.Link

/-! ## The numbers of a draft fit in one range -/

theorem limbs_le_of_size {a : math.naturals.Natural} (hw : Natural.Wf a)
    (hs : Nat.size (Natural.value a) ≤ 32768) : a.limbs.val.length ≤ 1024 := by
  by_contra hcon
  have hne : a.limbs.val ≠ [] := by
    intro h
    rw [h] at hcon
    simp at hcon
  have hle := NoZero.le hw hne
  have hbase : base = 2 ^ 32 := rfl
  rw [hbase, ← pow_mul] at hle
  have hlt : 32 * (a.limbs.val.length - 1) < Nat.size (Natural.value a) := Nat.lt_size.mpr hle
  omega

/-- The limbs of a valid number have at most 1024 limbs each. -/
theorem numberFits_numDraft {r : math.rationals.Rational} (hv : Rational.Valid r) :
    NumberFits (numDraft r) := by
  cases r with
  | Small s => trivial
  | Large p =>
    obtain ⟨hwf, hfit⟩ := hv
    obtain ⟨hwf, -⟩ := hwf
    obtain ⟨hn, hd⟩ := hfit
    have hval : Rational.value (.Large p) = Parts.value p := rfl
    rw [hval, hwf.num] at hn
    rw [hval, hwf.den] at hd
    have hn' : Nat.size (Natural.value p.numerator) ≤ 32768 := by
      split at hn <;> simpa using hn
    have h1 := limbs_le_of_size hwf.numerator hn'
    have h2 := limbs_le_of_size hwf.denominator hd
    show (alloc.vec.Vec.deref p.numerator.limbs).val.length +
      (alloc.vec.Vec.deref p.denominator.limbs).val.length ≤ Usize.max
    rw [deref_val, deref_val]
    have := chunk_le_max
    omega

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

/-- The lists and tables of a draft are not large (`CellsSmall` of the cell it is). -/
def DraftSmall : eval.heap.Draft → Prop
  | .List l => l.val.length ≤ 2 ^ 30
  | .Keyed rs _ => rs.val.length ≤ 2 ^ 30
  | _ => True

/-- A heap that gains the cell of a small draft stays small. -/
theorem cellsSmall_push {h h' : eval.heap.Heap} {c : eval.heap.Cell} {d : eval.heap.Draft}
    (hs : CellsSmall h) (hcells : h'.cells.val = h.cells.val ++ [c])
    (hv : eval.heap.view h' c = ok d) (hd : DraftSmall d) : CellsSmall h' := by
  intro c' hc'
  rw [hcells, List.mem_append, List.mem_singleton] at hc'
  rcases hc' with hc' | rfl
  · exact hs c' hc'
  · have hc := (view_eq_ok_iff _ _ _).mp hv
    cases c' <;> cases d <;> simp only [CellDraft] at hc
    case List.List s l =>
      show s.len.val ≤ 2 ^ 30
      rw [← spanOf_length hc.1, ← hc.2]
      exact hd
    case Keyed.Keyed r v rs vs =>
      show r.len.val ≤ 2 ^ 30
      rw [← spanOf_length hc.1, ← hc.2.1]
      exact hd
    all_goals trivial

/-! ## The index of slots -/

theorem _root_.Lemma.Link.IndexAgrees.slotsFor {heap : eval.heap.Heap} (hx : IndexAgrees heap) :
    SlotsFor heap heap.index.slots.val heap.cells.val.length :=
  ⟨hx.2.1, hx.2.2.1, fun j _ c hc => hx.2.2.2 j c hc⟩

theorem indexAgrees_of_slotsFor {heap : eval.heap.Heap}
    (hlt : heap.cells.val.length < heap.index.slots.val.length)
    (hs : SlotsFor heap heap.index.slots.val heap.cells.val.length) : IndexAgrees heap :=
  ⟨hlt, hs.1, hs.2.1, fun i c hc => hs.2.2 i (lt_of_cell hc) c hc⟩

theorem slotsFor_extend {h h' : eval.heap.Heap} (hh : HeapExtends h h') {slots : List Usize}
    {i : Nat} (hi : i ≤ h.cells.val.length) (hs : SlotsFor h slots i) : SlotsFor h' slots i := by
  refine ⟨hs.1, hs.2.1, fun j hj c hc => ?_⟩
  obtain ⟨H, hH, rest⟩ := hs.2.2 j hj c (getElem?_of_prefix hh.cells hc (by omega))
  exact ⟨H, hash_cell_extend hh hH, rest⟩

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

/-- What `Heap::intern` gives in a heap whose index agrees and whose arrays have few chunks: an
extension whose index agrees and whose arrays have few chunks, with at most one more cell, whose
cell at the id is the draft; it is the heap itself, or the heap with a new cell at its end, which
is the draft, when no old cell is. -/
def InternLight (heap : eval.heap.Heap) (d : eval.heap.Draft) (r : Usize × eval.heap.Heap) : Prop :=
  HeapExtends heap r.2 ∧ IndexAgrees r.2 ∧ ChunksFew r.2 ∧
    r.2.cells.val.length ≤ heap.cells.val.length + 1 ∧
    (∃ c, r.2.cells.val[r.1.val]? = some c ∧ eval.heap.view r.2 c = ok d) ∧
    (r.2 = heap ∨ ∃ c, r.2.cells.val = heap.cells.val ++ [c] ∧ r.1.val = heap.cells.val.length ∧
      eval.heap.view r.2 c = ok d ∧
      ∀ (i : Nat) (c' : eval.heap.Cell), heap.cells.val[i]? = some c' →
        eval.heap.view heap c' ≠ ok d) ∧
    r.2.lookups = heap.lookups ∧ r.2.lookup_of = heap.lookup_of

/-- `Heap::intern` of a draft that fits, in a heap whose index agrees, whose arrays have few chunks
and that has room. -/
theorem intern_light_spec (heap : eval.heap.Heap) (d : eval.heap.Draft) (hx : IndexAgrees heap)
    (hf : ChunksFew heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max) (hfit : DraftFits d) :
    eval.heap.Heap.intern heap d ⦃ r => InternLight heap d r ⦄ := by
  unfold eval.heap.Heap.intern
  refine spec_bind (find_spec heap d hx) ?_
  intro o ho
  cases o with
  | some id =>
    dsimp only
    rw [spec_ok]
    obtain ⟨c, hc, hv⟩ := ho
    exact ⟨heapExtends_refl heap, hx, hf, Nat.le_succ _, ⟨c, hc, hv⟩, Or.inl rfl, rfl, rfl⟩
  | none =>
    dsimp only
    have hcl : (alloc.vec.Vec.len heap.cells).val = heap.cells.val.length :=
      alloc.vec.Vec.len_val _
    have hsl : (alloc.vec.Vec.len heap.index.slots).val = heap.index.slots.val.length :=
      alloc.vec.Vec.len_val _
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := alloc.vec.Vec.len heap.cells) (y := 1#usize)
      (by simp; omega)
    obtain ⟨i3, hi3, hi3v⟩ := UScalar.div_spec (alloc.vec.Vec.len heap.index.slots)
      (y := 2#usize) (by simp)
    rw [hi1, bind_ok, hi3, bind_ok]
    refine spec_bind (Pₘ := fun s1 : eval.heap.Heap => ∃ ix : eval.heap.Index,
      s1 = { heap with index := ix } ∧ IndexAgrees s1 ∧
        heap.cells.val.length + 1 < ix.slots.val.length) ?_ ?_
    · split
      · refine spec_mono (grow_spec heap hx (by omega)) ?_
        rintro h' ⟨s, rfl, hlt, hix⟩
        exact ⟨{ slots := s }, rfl, hix, hlt⟩
      · rename_i hng
        rw [spec_ok]
        refine ⟨heap.index, rfl, hx, ?_⟩
        have hng' : ¬ (i3.val < i1.val) := hng
        have := hx.1
        have e1 : (1#usize : Usize).val = 1 := rfl
        have e2 : (2#usize : Usize).val = 2 := rfl
        rw [e1] at hi1v
        rw [e2] at hi3v
        omega
    rintro s1 ⟨ix, rfl, hix1, hlt1⟩
    have hfew : ChunksFew { heap with index := ix } := hf
    refine spec_bind (place_spec _ d hfit (ChunksFew.room hfew (by dsimp only; omega))) ?_
    rintro ⟨c, s2⟩ ⟨⟨hext2, hcells2, hindex2, hlk2, hlo2, hgrow2⟩, hv2⟩
    dsimp only at hext2 hcells2 hindex2 hlk2 hlo2 hgrow2 hv2
    obtain ⟨H, hH⟩ := hash_draft_ok d
    have hcl2 : s2.cells.val.length < Usize.max := by rw [hcells2]; omega
    obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec s2.cells c hcl2)
    have hvl : (alloc.vec.Vec.len v).val = heap.cells.val.length + 1 := by
      have e : (alloc.vec.Vec.len v).val = v.val.length := alloc.vec.Vec.len_val v
      rw [e, hvv, hcells2]
      simp
    obtain ⟨id, hid, hidv⟩ := usize_sub_ok (x := alloc.vec.Vec.len v) (y := 1#usize)
      (by rw [hvl]; simp)
    have hid' : id.val = heap.cells.val.length := by rw [hidv, hvl]; simp
    have hz : ∃ j : Nat, (alloc.vec.Vec.deref s2.index.slots).val[j]? = some 0#usize := by
      rw [deref_val, hindex2]
      exact exists_zero_slot ix.slots.val heap.cells.val.length (by omega) hix1.2.1 hix1.2.2.1
    obtain ⟨k, hk, hkp⟩ := spec_imp_exists (empty_slot_spec _ H hz)
    rw [deref_val, hindex2] at hkp
    obtain ⟨i5, hi5, hi5v⟩ := usize_add_ok (x := id) (y := 1#usize) (by simp; omega)
    have hi5v' : i5.val = heap.cells.val.length + 1 := by rw [hi5v, hid']; simp
    have hkl : k.val < ix.slots.val.length := by
      obtain ⟨D, -, e, -, -⟩ := hkp
      rw [e]
      exact Nat.mod_lt _ (by omega)
    obtain ⟨x0, hx0⟩ : ∃ x, s2.index.slots.val[k.val]? = some x := by
      rw [hindex2]
      exact ⟨_, List.getElem?_eq_getElem hkl⟩
    refine spec_bind (Pₘ := fun h => H = h) (by rw [hH, spec_ok]) ?_
    intro h0 e0
    subst e0
    refine spec_bind (Pₘ := fun w => v = w) (by rw [hv, spec_ok]) ?_
    intro w0 e0
    subst e0
    rw [hid, bind_ok, hk, bind_ok, hi5, bind_ok, vec_index_mut_ok hx0, bind_ok]
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    generalize hh' : ({ s2 with
        cells := v, index := { slots := alloc.vec.Vec.set s2.index.slots k i5 } } :
      eval.heap.Heap) = heap'
    have hs2 : HeapExtends s2 heap' := by
      rw [← hh']
      exact ⟨⟨[c], hvv.symm⟩, chunksExtend_refl _, chunksExtend_refl _, chunksExtend_refl _,
        chunksExtend_refl _, chunksExtend_refl _, chunksExtend_refl _, List.prefix_refl _⟩
    have hext : HeapExtends heap heap' :=
      heapExtends_trans (heapExtends_trans (heapExtends_refl heap) hext2) hs2
    have hcells : heap'.cells.val = heap.cells.val ++ [c] := by
      rw [← hh']
      exact hvv.trans (by rw [hcells2])
    have hview : eval.heap.view heap' c = ok d := view_extend hs2 hv2
    have hcn : heap'.cells.val[heap.cells.val.length]? = some c := by rw [hcells]; simp
    have hslots : heap'.index.slots.val = ix.slots.val.set k.val i5 := by
      rw [← hh']
      show (alloc.vec.Vec.set s2.index.slots k i5).val = _
      rw [alloc.vec.Vec.set_val_eq, hindex2]
    have hix : IndexAgrees heap' := by
      have hs1 : SlotsFor heap' ix.slots.val heap.cells.val.length :=
        slotsFor_extend (heapExtends_trans hext2 hs2) (le_refl _) hix1.slotsFor
      have hH' : eval.heap.hash_cell heap' c = ok H := by rw [hash_cell_eq hview, hH]
      have hs := slotsFor_insert heap' ix.slots.val heap.cells.val.length hs1 hcn hH' hkp i5 hi5v'
      refine indexAgrees_of_slotsFor ?_ ?_
      · rw [hslots, hcells, List.length_set]; simp; omega
      · rw [hslots, hcells]; simpa using hs
    have hfew' : ChunksFew heap' := by
      refine ChunksFew.grow hf ?_ (by rw [hcells]; simp)
      rw [← hh']
      exact hgrow2
    have hlk : heap'.lookups = heap.lookups := by rw [← hh']; exact hlk2
    have hlo : heap'.lookup_of = heap.lookup_of := by rw [← hh']; exact hlo2
    exact ⟨hext, hix, hfew', by rw [hcells]; simp, ⟨c, by rw [hid']; exact hcn, hview⟩,
      Or.inr ⟨c, hcells, hid', hview, ho⟩, hlk, hlo⟩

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

/-- THE MAIN SPEC of `Heap::intern`: the id of a cell that is the draft, in a well formed extension
of the heap with at most one more cell, which is the heap itself when a cell of it is the draft and
otherwise has the new cell at its end. -/
theorem heap_intern_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (d : eval.heap.Draft) (hw : WfHeap nodes heap) (hwe : NeedsExprs d → WfExprs nodes)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) (hd : DraftValid heap d)
    (hp : ∀ j ∈ draftParts d, j < heap.cells.val.length) (hr : DraftInRange nodes.length d)
    (hk : KeysFit d) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.heap.Heap.intern heap d = ok (id, heap') ∧
      HeapExtends heap heap' ∧ WfHeap nodes heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      (∃ c, heap'.cells.val[id.val]? = some c ∧ eval.heap.view heap' c = ok d) ∧
      ((∃ (i : Nat) (c : eval.heap.Cell), heap.cells.val[i]? = some c ∧
        eval.heap.view heap c = ok d) → heap' = heap) ∧
      (heap' = heap ∨ ∃ c, heap'.cells.val = heap.cells.val ++ [c] ∧ id.val = heap.cells.val.length) := by
  obtain ⟨r, hr', hok⟩ := spec_imp_exists (intern_inv_spec heap d hw.inv (fun h => (hwe h).2.1) hroom hd hp hr
    (draftFits_of hd hk))
  obtain ⟨hext, hinv, hlen, hcell, hsame, hcase, hlk, hlo⟩ := hok
  have hnew : ∀ (i : Nat) (r' v : eval.heap.Span), r.2.cells.val[i]? = some (.Keyed r' v) →
      heap.cells.val[i]? = some (.Keyed r' v) := by
    intro i r' v hi
    rcases hcase with e | ⟨c, hcells, hid⟩
    · rw [e] at hi; exact hi
    · rw [hcells] at hi
      by_cases hl : i < heap.cells.val.length
      · rwa [List.getElem?_append_left hl] at hi
      · exfalso
        have hi' : i = heap.cells.val.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1
          simp at this; omega
        subst hi'
        simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.some.injEq] at hi
        subst hi
        obtain ⟨c', hc', hv⟩ := hcell
        rw [hcells, hid] at hc'
        simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hc'
        subst hc'
        have hdv := (view_eq_ok_iff _ _ _).mp hv
        cases d <;> simp only [CellDraft] at hdv
        exact hk
  refine ⟨r.1, r.2, by rw [hr'], hext,
    WfHeap.mk (hext.cell hw.pathEnd) hinv (lookupsAgree_extend hw.lookups hext hlk hlo hnew), hlen,
    hcell, hsame, hcase⟩

/-- A heap that `Heap::intern` extends by the cell of a small draft stays small. -/
theorem cellsSmall_intern {heap heap' : eval.heap.Heap} {id : Usize} {d : eval.heap.Draft}
    (hs : CellsSmall heap) (hd : DraftSmall d)
    (hcell : ∃ c, heap'.cells.val[id.val]? = some c ∧ eval.heap.view heap' c = ok d)
    (hcase : heap' = heap ∨
      ∃ c, heap'.cells.val = heap.cells.val ++ [c] ∧ id.val = heap.cells.val.length) :
    CellsSmall heap' := by
  rcases hcase with rfl | ⟨c, hcells, hid⟩
  · exact hs
  · obtain ⟨c', hc', hv⟩ := hcell
    rw [hcells, hid] at hc'
    simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq] at hc'
    subst hc'
    exact cellsSmall_push hs hcells hv hd

/-! ## The violation of sources -/

/-- `Heap::intern` of `Draft::Violation` of ids of cells that stand for sources: the id of a
violation cell of those sources (`SourcesRep`), in a well formed extension of the heap with at most
one more cell, which is the heap itself when a cell of it is a violation of those sources. -/
theorem intern_violation_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (sl : Slice Usize) {ss : List Source} (hw : WfHeap nodes heap)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hs : List.Forall₂ (SourceRep nodes heap) (sl.val.map (·.val)) ss) :
    ∃ (id : Usize) (heap' : eval.heap.Heap),
      eval.heap.Heap.intern heap (.Violation sl) = ok (id, heap') ∧
      HeapExtends heap heap' ∧ WfHeap nodes heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      SourcesRep nodes heap' id.val ss ∧
      (CellsSmall heap → CellsSmall heap') ∧
      ((∃ i, SourcesRep nodes heap i ss) → heap' = heap) := by
  have hp : ∀ j ∈ draftParts (.Violation sl), j < heap.cells.val.length := by
    have hall : ∀ {a : List Nat} {b : List Source}, List.Forall₂ (SourceRep nodes heap) a b →
        ∀ j ∈ a, j < heap.cells.val.length := by
      intro a b h
      induction h with
      | nil => intro j hj; simp at hj
      | cons h1 _ ih =>
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact h1.lt
        · exact ih j hj
    intro j hj
    simp only [draftParts] at hj
    exact hall hs j hj
  obtain ⟨id, heap', hi, hext, hwf, hlen, hcell, hsame, hcase⟩ :=
    heap_intern_spec (nodes := nodes) heap (.Violation sl) hw (fun h => h.elim) hroom trivial hp
      trivial trivial
  refine ⟨id, heap', hi, hext, hwf, hlen, ?_, fun hsm => cellsSmall_intern (d := .Violation sl) hsm trivial hcell hcase,
    ?_⟩
  · obtain ⟨c, hc, hv⟩ := hcell
    exact (sourcesRep_iff_view hc hv).mpr (hs.imp fun _ _ h => heapExtends_source hext h)
  · rintro ⟨i, hsi⟩
    obtain ⟨c, hc⟩ : ∃ c, heap.cells.val[i]? = some c := ⟨_, List.getElem?_eq_getElem hsi.lt⟩
    obtain ⟨d, hv⟩ := hw.inv.index.view hc
    have hu := hw.inv.uniqBelow (heapExtends_refl heap)
    have hd : SourcesDraftRep nodes heap d ss := (sourcesRep_iff_view hc hv).mp hsi
    have hpd : ∀ j ∈ draftParts d, j < heap.cells.val.length := by
      intro j hj
      rw [← cellParts_view hv] at hj
      have := hw.inv.below i c hc j hj
      have := hsi.lt
      omega
    have e := hu.sources_draft hpd hp hd (show SourcesDraftRep nodes heap (.Violation sl) ss from hs)
    subst e
    exact hsame ⟨i, c, hc, hv⟩

/-! ## `Heap::new` -/

theorem exprRep_nil {i : Nat} {e : Expr} (h : ExprRep [] i e) : False := by
  cases h <;> simp_all

/-- `Heap::new` is the heap of the empty key alone, well formed for every table of the program. -/
theorem heap_new_spec : ∃ heap : eval.heap.Heap, eval.heap.Heap.new = ok heap ∧
    heap.cells.val = [.PathEnd] ∧ PathRep heap 0 [] ∧
    ∀ nodes : List ir.program.Node, WfHeap nodes heap := by
  unfold eval.heap.Heap.new
  obtain ⟨sl, hsl, hslv, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize 16#usize (by rfl))
  rw [hsl, bind_ok]
  obtain ⟨kt, hkt, hkte, hktw⟩ := spec_imp_exists TableSpec.new_spec
  rw [hkt, bind_ok]
  generalize he0 : ({ cells := alloc.vec.Vec.new eval.heap.Cell,
                       ids := alloc.vec.Vec.new (alloc.vec.Vec Usize),
                       words := alloc.vec.Vec.new (alloc.vec.Vec U32),
                       dims := alloc.vec.Vec.new (alloc.vec.Vec (Usize × I64)),
                       rows := alloc.vec.Vec.new (alloc.vec.Vec eval.heap.Row),
                       args := alloc.vec.Vec.new (alloc.vec.Vec eval.heap.Arg),
                       enclosings := alloc.vec.Vec.new (alloc.vec.Vec eval.heap.Enclosing),
                       types := alloc.vec.Vec.new ir.syntax.Ty, index := { slots := sl },
                       lookups := alloc.vec.Vec.new eval.keyed.KeyedIndex,
                       lookup_of := kt } :
    eval.heap.Heap) = e0
  have hc0 : e0.cells.val = [] := by rw [← he0]; rfl
  have hinv0 : HeapInv [] e0 := by
    have none : ∀ (i : Nat) (c : eval.heap.Cell), e0.cells.val[i]? = some c → False := by
      intro i c h; rw [hc0] at h; simp at h
    have hlt0 : ∀ i : Nat, i < e0.cells.val.length → False := by
      intro i h; rw [hc0] at h; simp at h
    refine ⟨fun i c h => (none i c h).elim, fun i _ _ a _ => (hlt0 i a.lt).elim,
      fun i _ _ a _ => (hlt0 i a.lt).elim, fun i _ _ a _ => (hlt0 i a.lt).elim,
      fun i _ _ a _ => (hlt0 i a.lt).elim, fun i _ _ a _ => (hlt0 i a.lt).elim,
      fun i _ _ a _ => (hlt0 i a.lt).elim, fun i _ _ a _ => (hlt0 i a.lt).elim,
      fun i _ _ a _ => (hlt0 i a.lt).elim, fun i c h => (none i c h).elim, fun i c h => (none i c h).elim,
      ⟨?_, ?_, ?_, fun i c h => (none i c h).elim⟩, ?_, fun i _ c _ h => (none i c h).elim⟩
    · rw [hc0, ← he0]; show 0 < sl.val.length; rw [hslv]; simp
    · intro k x hk
      rw [← he0] at hk
      have hk' : sl.val[k]? = some x := hk
      rw [hslv, List.getElem?_replicate] at hk'
      split at hk' <;> simp at hk'
      subst hk'
      simp
    · intro k k' x hk _ hx0
      rw [← he0] at hk
      have hk' : sl.val[k]? = some x := hk
      rw [hslv, List.getElem?_replicate] at hk'
      split at hk' <;> simp at hk'
      subst hk'
      simp at hx0
    · rw [← he0]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [alloc.vec.Vec.new]
  obtain ⟨r, hr, hok⟩ := spec_imp_exists (intern_inv_spec (nodes := []) e0 .PathEnd hinv0
    (fun _ _ _ _ a _ => (exprRep_nil a).elim) (by rw [hc0]; have := chunk_le_max; simp; omega)
    trivial (by simp [draftParts]) trivial trivial)
  obtain ⟨-, hinv, -, ⟨c, hc, hv⟩, -, hcase, hlk, hlo⟩ := hok
  have hcells : r.2.cells.val = [.PathEnd] := by
    rcases hcase with e | ⟨c', hcells, hid⟩
    · rw [e, hc0] at hc; simp at hc
    · rw [hcells, hc0] at hc ⊢
      rw [hid, hc0] at hc
      simp only [List.nil_append, List.length_nil, List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      have hd := (view_eq_ok_iff _ _ _).mp hv
      cases c' <;> simp only [CellDraft] at hd
      rfl
  refine ⟨r.2, by rw [hr, bind_ok]; obtain ⟨_, _⟩ := r; rfl, hcells, PathRep.nil (by rw [hcells]; rfl), fun nodes => ?_⟩
  have h0 : ∀ i c, r.2.cells.val[i]? = some c → i = 0 ∧ c = .PathEnd := by
    intro i c h
    rw [hcells] at h
    have := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.length_singleton, Nat.lt_one_iff] at this
    subst this
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  have hl : r.2.cells.val.length = 1 := by rw [hcells]; rfl
  have hla : LookupsAgree r.2 := by
    refine lookupsAgree_empty (by rw [hlk, ← he0]; rfl) (by rw [hlo, ← he0]; exact hkte)
      (by rw [hlo, ← he0]; exact hktw) fun i r v h => ?_
    obtain ⟨-, e⟩ := h0 i _ h
    cases e
  refine ⟨by rw [hcells]; rfl, fun i c h j hj => ?_, fun i j _ a b => ?_, fun i j _ a b => ?_,
    fun i j _ a b => ?_, fun i j _ a b => ?_, fun i j _ a b => ?_, fun i j _ a b => ?_,
    fun i j _ a b => ?_, fun i j _ a b => ?_, fun i c h => ?_, fun i c h => ?_, hinv.index,
    hinv.few,
    fun i j ci cj hi hj _ => by rw [(h0 i ci hi).1, (h0 j cj hj).1], hla⟩
  · obtain ⟨-, rfl⟩ := h0 i c h
    simp [cellParts] at hj
  all_goals first
    | (have := a.lt; have := b.lt; omega)
    | (obtain ⟨-, rfl⟩ := h0 i c h; trivial)

end Lemma.Link.HeapSpec
