module
public import Proofs.Query.RustWorldDemand

/-! Part HK of goal 5: the premise `KidsSpec` of the world (`RustWorldDemand.lean`) holds, with the
bound `kidsG`. The cells that a cell holds (`kidsAt`) are kept by an extension of a well formed heap,
for the ranges of its cells lie in their chunks (`kids_transfer`); so the cells held after a function
that adds cells are those held before and those held by the new cells, which the specs of the
functions bound (`NewPaths`, `NewKidsLe`): `path_of` and `zero_to_one` add cells of keys only, which
hold none; `make_instance` with no arguments adds at most one cell, which holds its key; and
`Renamer::cell` adds cells that each hold at most as many cells as the cells up to the cell hold. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir Lemma.Link.QueryCanon

/-- The bound on the cells held after one function that adds cells, of the cells and the cells held
before: `Renamer::cell` adds at most `n * 3 n` cells, each holding at most `n` cells. -/
def kidsG (n : Nat) : Nat := n + 1 + 3 * (n * n * n)

theorem grows_kidsG : Grows kidsG := by
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · have h2 : a * a ≤ b * b := Nat.mul_le_mul hab hab
    have h3 : a * a * a ≤ b * b * b := Nat.mul_le_mul h2 hab
    show a + 1 + 3 * (a * a * a) ≤ b + 1 + 3 * (b * b * b)
    omega
  · show n ≤ n + 1 + 3 * (n * n * n)
    omega

section Kids

variable {nodes : List ir.program.Node} {h h' : eval.heap.Heap}

/-- An old cell holds the same cells in an extension of a well formed heap. -/
theorem kidsAt_extend (hw : WfHeap nodes h) (he : HeapExtends h h') {p : Nat}
    (hp : p < h.cells.val.length) : kidsAt h' p = kidsAt h p := by
  obtain ⟨c, hc⟩ : ∃ c, h.cells.val[p]? = some c := ⟨_, List.getElem?_eq_getElem hp⟩
  obtain ⟨hc', e⟩ := kids_transfer hw he hc
  unfold kidsAt
  rw [hc']
  exact e

theorem kidsSum_extend (hw : WfHeap nodes h) (he : HeapExtends h h') :
    ∀ n, n ≤ h.cells.val.length → kidsSum h' n = kidsSum h n
  | 0, _ => rfl
  | n + 1, hn => by
    rw [kidsSum_succ, kidsSum_succ, kidsSum_extend hw he n (by omega),
      kidsAt_extend hw he (show n < h.cells.val.length by omega)]

/-- The cells held after an extension whose new cells each hold at most `m` cells. -/
theorem kidsSum_new (hw : WfHeap nodes h) (he : HeapExtends h h') {m : Nat}
    (hn : NewKidsLe h h' m) :
    ∀ k, kidsSum h' (h.cells.val.length + k) ≤ kidsSum h h.cells.val.length + k * m
  | 0 => by rw [Nat.add_zero, kidsSum_extend hw he _ (le_refl _)]; omega
  | k + 1 => by
    have ih := kidsSum_new hw he hn k
    have hk : (kidsAt h' (h.cells.val.length + k)).length ≤ m := by
      unfold kidsAt
      split
      · rename_i c hc
        exact hn _ c (by omega) hc
      · simp
    rw [← Nat.add_assoc, kidsSum_succ, Nat.succ_mul]
    omega

theorem kidsSum_bound (hw : WfHeap nodes h) (he : HeapExtends h h') {m : Nat}
    (hn : NewKidsLe h h' m) :
    kidsSum h' h'.cells.val.length ≤
      kidsSum h h.cells.val.length + (h'.cells.val.length - h.cells.val.length) * m := by
  have hl := he.1.length_le
  have := kidsSum_new hw he hn (h'.cells.val.length - h.cells.val.length)
  rwa [Nat.add_sub_cancel' hl] at this

end Kids

/-- **The premise `KidsSpec` holds**, with the bound `kidsG` (`grows_kidsG`). -/
theorem kidsSpec_holds (nodes : List ir.program.Node) : KidsSpec nodes kidsG := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heap segs k hw hs hroom
    refine spec_mono (path_of_kids_spec heap hw segs k hs hroom) ?_
    rintro r ⟨he, -, -, -, hn⟩
    have hb := kidsSum_bound hw he (newKidsLe_of_paths hn 0)
    rw [Nat.mul_zero, Nat.add_zero] at hb
    show _ ≤ _ + 1 + 3 * (_ * _ * _)
    omega
  · intro heap path k hw hp hroom
    refine spec_mono (zero_to_one_kids_spec heap hw path k hp hroom) ?_
    rintro r ⟨he, -, -, -, hn⟩
    have hb := kidsSum_bound hw he (newKidsLe_of_paths hn 0)
    rw [Nat.mul_zero, Nat.add_zero] at hb
    show _ ≤ _ + 1 + 3 * (_ * _ * _)
    omega
  · intro heap d p dl k hw hroom hd hp
    unfold eval.cells.make_instance
    obtain ⟨id, heap', hint, hext, -, hlen, ⟨c, hc, hv⟩, -, hcase⟩ := heap_intern_spec heap
      (.Instance d p (alloc.vec.Vec.new eval.heap.Arg).deref) hw
      (fun h => by simp [NeedsExprs] at h) hroom (by simp [DraftValid])
      (by simp [draftParts, alloc.vec.Vec.deref]; exact hp.lt) (by simp [DraftInRange])
      (by simp [KeysFit])
    rw [hint, spec_ok]
    have hb := kidsSum_bound hw hext (newKidsLe_intern hc hv hcase)
    have h1 : (draftParts (.Instance d p (alloc.vec.Vec.new eval.heap.Arg).deref)).length = 1 := by
      simp [draftParts, alloc.vec.Vec.deref, alloc.vec.Vec.new]
    rw [h1, Nat.mul_one] at hb
    show kidsSum heap' heap'.cells.val.length ≤ _ + 1 + 3 * (_ * _ * _)
    omega
  · intro r heap s id Ra Rb hw hwe hr ha hb hinc hs hroomS hroomC hroomM
    refine spec_mono (cell_kids_spec hw hwe hr ha hb hinc id hs
      (kidsFit_of_kidsSum (by omega)) hroomC hroomM) ?_
    rintro q ⟨he, -, -, -, -, hlen, -, hnk, -⟩
    have hbd := kidsSum_bound hw he hnk
    have hid : id.val < heap.cells.val.length := stands_lt hs
    have hRa : Ra.length < heap.cells.val.length :=
      lt_of_le_of_lt (QueryCanon.pathRep_length_le hw ha) ha.lt
    have hRb : Rb.length < heap.cells.val.length :=
      lt_of_le_of_lt (QueryCanon.pathRep_length_le hw hb) hb.lt
    have hK : kidsSum heap (id.val + 1) ≤ kidsSum heap heap.cells.val.length :=
      kidsSum_mono heap (by omega)
    generalize hC : heap.cells.val.length = C at *
    generalize hKs : kidsSum heap C = K at *
    have hnew : q.2.2.cells.val.length - C ≤ (C + K) * (3 * (C + K)) :=
      (show q.2.2.cells.val.length - C ≤ (id.val + 1) * (id.val + Ra.length + Rb.length + 1) by
        omega).trans (Nat.mul_le_mul (by omega) (by omega))
    have m2 : (q.2.2.cells.val.length - C) * kidsSum heap (id.val + 1) ≤
        (C + K) * (3 * (C + K)) * (C + K) := Nat.mul_le_mul hnew (by omega)
    have e : (C + K) * (3 * (C + K)) * (C + K) = 3 * ((C + K) * (C + K) * (C + K)) := by ring
    show _ ≤ C + K + 1 + 3 * ((C + K) * (C + K) * (C + K))
    omega

end Lemma.Link.QueryWorld
