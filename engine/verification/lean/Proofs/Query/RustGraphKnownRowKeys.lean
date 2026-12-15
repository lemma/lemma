module
public import Proofs.Query.RustGraphKnownFallback
public import Proofs.Query.RustWorldGlobalUnsettled
public import Proofs.Query.RustGraphKnownPrefix

/-! Part C6b of goal 5: `graph::row_keys`, the row keys of a request value (`ReqVal.RowKey`): for
every path of an amount (also in a range and in a list), every beginning `q ++ [label l]` of it
that a position follows (`row_keys_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryGraphKnown

open Lemma.Ir Lemma.Link Lemma.Link.QueryWorld

/-- A label at `j` of `p` and a position after it. -/
def PairAt (p : Key) (j : Nat) : Prop :=
  ∃ l n, p[j]? = some (.label l) ∧ p[j + 1]? = some (.position n)

/-- The row keys of an amount: the beginnings of its paths that a position follows. -/
theorem rowKey_amount_iff {n : ℚ} {fs : List (Key × Nat × Nat × Int)} {κ : Key} :
    ReqVal.RowKey (.amount n fs) κ ↔ ∃ f ∈ fs, ∃ j, PairAt f.1 j ∧ κ = f.1.take (j + 1) := by
  constructor
  · intro h
    cases h with
    | @amount _ _ f q rest l j hf hq =>
      refine ⟨f, hf, q.length, ⟨l, j, ?_, ?_⟩, ?_⟩
      · rw [hq]; simp
      · rw [hq]; simp
      · rw [hq, List.append_assoc, List.take_append]; simp
  · rintro ⟨f, hf, j, ⟨l, m, h1, h2⟩, rfl⟩
    have hj1 : j + 1 < f.1.length := (List.getElem?_eq_some_iff.mp h2).1
    have hj0 : j < f.1.length := by omega
    have hd : f.1.drop j = .label l :: .position m :: f.1.drop (j + 2) := by
      rw [List.drop_eq_getElem_cons hj0, List.drop_eq_getElem_cons hj1,
        (List.getElem?_eq_some_iff.mp h1).2, (List.getElem?_eq_some_iff.mp h2).2]
    have hsplit : f.1 = f.1.take j ++ [.label l, .position m] ++ f.1.drop (j + 2) := by
      calc f.1 = f.1.take j ++ f.1.drop j := (List.take_append_drop j f.1).symm
        _ = _ := by rw [hd]; simp
    have := ReqVal.RowKey.amount (n := n) (l := l) (j := m) (q := f.1.take j)
      (rest := f.1.drop (j + 2)) hf hsplit
    have htk : f.1.take (j + 1) = f.1.take j ++ [.label l] := by
      rw [List.take_add_one, h1]; rfl
    rw [htk]
    exact this

theorem forall₂_get {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {i : Nat} (hi : i < l₂.length) :
    ∃ x y, l₁[i]? = some x ∧ l₂[i]? = some y ∧ R x y := by
  have hg := given_forall₂_getElem? h i
  have hl := h.length_eq
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)] at hg
  exact ⟨_, _, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi, hg⟩

/-- What the loop over the parts of a path keeps. -/
def PairInv (nodes : List ir.program.Node) (p : Key) (heap : eval.heap.Heap)
    (out : alloc.vec.Vec Usize) (j : Nat)
    (q : eval.heap.Heap × alloc.vec.Vec Usize × Usize) : Prop :=
  j ≤ q.2.2.val ∧ q.2.2.val ≤ p.length ∧ HeapExtends heap q.1 ∧ WfHeap nodes q.1 ∧
    q.1 = heap ∧
    ∃ new, q.2.1.val = out.val ++ new ∧ new.length + (p.length - q.2.2.val) ≤ p.length - j ∧
      (∀ id ∈ new, ∃ j', j ≤ j' ∧ PairAt p j' ∧ PathRep q.1 id.val (p.take (j' + 1))) ∧
      (∀ j', j ≤ j' → j' < q.2.2.val → PairAt p j' →
        ∃ id ∈ new, PathRep q.1 id.val (p.take (j' + 1)))

/-- **The loop over the parts of a path**: the beginnings that a position follows, from `j` on. -/
theorem rk_pairs_spec {nodes : List ir.program.Node}
    (segs : alloc.vec.Vec eval.heap.Seg) {p : Key} (hs : List.Forall₂ SegRep segs.val p)
    (hpl : p.length < Usize.max) (heap : eval.heap.Heap) (hw : WfHeap nodes heap)
    (out : alloc.vec.Vec Usize) (j : Usize) (hj : j.val ≤ p.length)
    {path : Nat} (hpath : PathRep heap path p)
    (hout : out.val.length + (p.length - j.val) ≤ Usize.max) :
    eval.query.graph.row_keys_loop0_loop0_loop0 heap out segs j ⦃ r =>
      HeapExtends heap r.1 ∧ WfHeap nodes r.1 ∧
      r.1 = heap ∧
      ∃ new, r.2.val = out.val ++ new ∧ new.length ≤ p.length - j.val ∧
        (∀ id ∈ new, ∃ j', j.val ≤ j' ∧ PairAt p j' ∧ PathRep r.1 id.val (p.take (j' + 1))) ∧
        (∀ j', j.val ≤ j' → PairAt p j' → ∃ id ∈ new, PathRep r.1 id.val (p.take (j' + 1))) ⦄ := by
  have hsl : segs.val.length = p.length := hs.length_eq
  unfold eval.query.graph.row_keys_loop0_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun q : eval.heap.Heap × alloc.vec.Vec Usize × Usize => p.length - q.2.2.val)
    (inv := PairInv nodes p heap out j.val)
  · rintro ⟨h1, o1, k⟩ ⟨hjk, hkp, hx1, hw1, hc1, new, hnew, hnl, hsnd, hcmp⟩
    dsimp only at hjk hkp hx1 hw1 hc1 hnew hnl hsnd hcmp ⊢
    unfold eval.query.graph.row_keys_loop0_loop0_loop0.body
    obtain ⟨i, hie, hiv⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; omega)
    have hi' : i.val = k.val + 1 := by simpa using hiv
    rw [hie, bind_ok]
    by_cases hlt : i < alloc.vec.Vec.len segs
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val + 1 < p.length := by
        have : i.val < segs.val.length := by simpa using hlt
        omega
      obtain ⟨s0, t0, hs0, ht0, hr0⟩ := forall₂_get hs (i := k.val) (by omega)
      obtain ⟨s1, t1, hs1, ht1, hr1⟩ := forall₂_get hs (i := k.val + 1) hlt'
      rw [vec_index_ok hs0, bind_ok]
      -- no pair at `k`: nothing is pushed
      have hskip : ¬ PairAt p k.val →
          PairInv nodes p heap out j.val (h1, o1, i) ∧ p.length - i.val < p.length - k.val := by
        intro hnp
        unfold PairInv
        dsimp only
        refine ⟨⟨by omega, by omega, hx1, hw1, hc1, new, hnew, ?_, hsnd, fun j' h1' h2' hpa => ?_⟩,
          by omega⟩
        · rw [hi']; omega
        · rcases Nat.lt_or_ge j' k.val with h3 | h3
          · exact hcmp j' h1' h3 hpa
          · have : j' = k.val := by rw [hi'] at h2'; omega
            subst this
            exact absurd hpa hnp
      cases s0 with
      | Application u =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        show ok (cont (h1, o1, i)) ⦃ _ ⦄
        rw [spec_ok]
        refine hskip ?_
        rintro ⟨l, n, h3, -⟩
        rw [ht0] at h3; cases h3; exact hr0
      | Position u =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        show ok (cont (h1, o1, i)) ⦃ _ ⦄
        rw [spec_ok]
        refine hskip ?_
        rintro ⟨l, n, h3, -⟩
        rw [ht0] at h3; cases h3; exact hr0
      | Label u =>
        dsimp only
        rw [show k.val + 1 = i.val from hi'.symm] at hs1 ht1
        rw [vec_index_ok hs1, bind_ok]
        cases s1 with
        | Application u' =>
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
          show ok (cont (h1, o1, i)) ⦃ _ ⦄
          rw [spec_ok]
          refine hskip ?_
          rintro ⟨l, n, -, h4⟩
          rw [← hi', ht1] at h4; cases h4; exact hr1
        | Label u' =>
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
          show ok (cont (h1, o1, i)) ⦃ _ ⦄
          rw [spec_ok]
          refine hskip ?_
          rintro ⟨l, n, -, h4⟩
          rw [← hi', ht1] at h4; cases h4; exact hr1
        | Position u' =>
          simp only [bind_ok, ↓reduceIte]
          have hpair : PairAt p k.val := by
            cases t0 with
            | label l =>
              cases t1 with
              | position n => exact ⟨l, n, ht0, by rw [hi'] at ht1; exact ht1⟩
              | label _ => exact hr1.elim
              | application _ => exact hr1.elim
            | application _ => exact hr0.elim
            | position _ => exact hr0.elim
          refine spec_bind (Pₘ := fun r : eval.heap.Heap × alloc.vec.Vec Usize => ∃ i2 : Usize,
              r.2.val = o1.val ++ [i2] ∧ r.1 = h1 ∧ PathRep h1 i2.val (p.take i.val)) ?_ ?_
          · refine spec_bind (path_of_prefix_hit hw1 (alloc.vec.Vec.deref segs) p
              (by simpa [alloc.vec.Vec.deref] using hs) (heapExtends_path hx1 hpath) i (by omega)) ?_
            rintro ⟨i2, h2⟩ ⟨rfl, hp2⟩
            refine spec_bind (alloc.vec.Vec.push_spec o1 i2 (by rw [hnew]; simp; omega)) ?_
            intro o2 ho2
            rw [spec_ok]
            exact ⟨i2, ho2, rfl, hp2⟩
          rintro ⟨h2, o2⟩ ⟨i2, ho2, same, hp2⟩
          dsimp only at same
          subst h2
          show ok (cont (h1, o2, i)) ⦃ _ ⦄
          rw [spec_ok]
          unfold PairInv
          dsimp only
          refine ⟨⟨by omega, by omega, hx1, hw1, hc1, new ++ [i2], ?_, ?_, ?_, ?_⟩, by omega⟩
          · rw [ho2, hnew]; simp
          · simp only [List.length_append, List.length_singleton]; rw [hi']; omega
          · intro id hid
            rcases List.mem_append.mp hid with hid | hid
            · obtain ⟨j', h3, h4, h5⟩ := hsnd id hid
              exact ⟨j', h3, h4, h5⟩
            · rw [List.mem_singleton.mp hid]
              exact ⟨k.val, hjk, hpair, by rw [← hi']; exact hp2⟩
          · intro j' h3 h4 hpa
            rcases Nat.lt_or_ge j' k.val with h5 | h5
            · obtain ⟨id, hid, hr⟩ := hcmp j' h3 h5 hpa
              exact ⟨id, List.mem_append_left _ hid, hr⟩
            · have : j' = k.val := by rw [hi'] at h4; omega
              subst this
              exact ⟨i2, by simp, by rw [← hi']; exact hp2⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : p.length ≤ k.val + 1 := by
        have : ¬ i.val < segs.val.length := by simpa using hlt
        omega
      refine ⟨hx1, hw1, hc1, new, hnew, by omega, hsnd, fun j' h3 hpa => ?_⟩
      obtain ⟨l, n, h5, h4⟩ := hpa
      have := (List.getElem?_eq_some_iff.mp h4).1
      exact hcmp j' h3 (by omega) ⟨l, n, h5, h4⟩
  · exact ⟨le_rfl, hj, heapExtends_refl _, hw, rfl, [], by simp, by simp,
      by simp, fun j' h1 h2 => by dsimp only at h2; omega⟩

/-- The lengths of the paths of factors. -/
def fln (Fs : List (Key × Nat × Nat × Int)) : Nat := (Fs.map fun f => f.1.length).sum

theorem fln_drop {Fs : List (Key × Nat × Nat × Int)} {i : Nat} (hi : i < Fs.length) :
    fln (Fs.drop i) = Fs[i].1.length + fln (Fs.drop (i + 1)) := by
  unfold fln; rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons]

/-- What the loop over the factors of an amount keeps. -/
def FacInv (nodes : List ir.program.Node) (Fs : List (Key × Nat × Nat × Int))
    (heap : eval.heap.Heap) (out : alloc.vec.Vec Usize)
    (q : eval.heap.Heap × alloc.vec.Vec Usize × Usize) : Prop :=
  q.2.2.val ≤ Fs.length ∧ HeapExtends heap q.1 ∧ WfHeap nodes q.1 ∧
    q.1 = heap ∧
    ∃ new, q.2.1.val = out.val ++ new ∧ new.length + fln (Fs.drop q.2.2.val) ≤ fln Fs ∧
      (∀ id ∈ new, ∃ κ, PathRep q.1 id.val κ ∧ ∃ f ∈ Fs.take q.2.2.val, ∃ j, PairAt f.1 j ∧
        κ = f.1.take (j + 1)) ∧
      (∀ f ∈ Fs.take q.2.2.val, ∀ j, PairAt f.1 j →
        ∃ id ∈ new, PathRep q.1 id.val (f.1.take (j + 1)))

/-- **The loop over the factors of an amount**: the beginnings of their paths that a position
follows. -/
theorem rk_factors_spec {nodes : List ir.program.Node}
    (heap : eval.heap.Heap) (hw : WfHeap nodes heap) (fs : alloc.vec.Vec eval.request.ReqFactor)
    {Fs : List (Key × Nat × Nat × Int)} (hF : List.Forall₂ (ReqFactorRep heap) fs.val Fs)
    (out : alloc.vec.Vec Usize)
    (hroom : heap.cells.val.length < Usize.max)
    (hout : out.val.length + fln Fs ≤ Usize.max) :
    eval.query.graph.row_keys_loop0_loop0 heap out fs 0#usize ⦃ r =>
      HeapExtends heap r.1 ∧ WfHeap nodes r.1 ∧
      r.1 = heap ∧
      ∃ new, r.2.val = out.val ++ new ∧ new.length ≤ fln Fs ∧
        (∀ id ∈ new, ∃ κ, PathRep r.1 id.val κ ∧ ∃ f ∈ Fs, ∃ j, PairAt f.1 j ∧
          κ = f.1.take (j + 1)) ∧
        (∀ f ∈ Fs, ∀ j, PairAt f.1 j → ∃ id ∈ new, PathRep r.1 id.val (f.1.take (j + 1))) ⦄ := by
  have hFl : fs.val.length = Fs.length := hF.length_eq
  unfold eval.query.graph.row_keys_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun q : eval.heap.Heap × alloc.vec.Vec Usize × Usize => Fs.length - q.2.2.val)
    (inv := FacInv nodes Fs heap out)
  · rintro ⟨h1, o1, i⟩ ⟨hi, hx1, hw1, hc1, new, hnew, hnl, hsnd, hcmp⟩
    dsimp only at hi hx1 hw1 hc1 hnew hnl hsnd hcmp ⊢
    unfold eval.query.graph.row_keys_loop0_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len fs
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < Fs.length := by
        have : i.val < fs.val.length := by simpa using hlt
        omega
      obtain ⟨rf, F, hrf, hF', hr⟩ := forall₂_get hF (i := i.val) hlt'
      rw [vec_index_ok hrf, bind_ok]
      have hFi : Fs[i.val] = F := (List.getElem?_eq_some_iff.mp hF').2
      have hp1 : PathRep h1 rf.path.val F.1 := pathRep_mono hx1 hr.1
      have hln := fln_drop hlt'
      rw [hFi] at hln
      refine spec_bind (Encode.path_segments_spec h1 hw1 rf.path F.1 hp1) ?_
      rintro segs ⟨hsr, -⟩
      have hpl : F.1.length < Usize.max := by
        have small := lt_of_le_of_lt (QueryCanon.pathRep_length_le hw1 hp1) hp1.lt
        rw [hc1] at small
        omega
      refine spec_bind (rk_pairs_spec segs hsr hpl h1 hw1 o1 0#usize (by simp) hp1
        (by rw [hnew]; simp; omega)) ?_
      rintro ⟨h2, o2⟩ ⟨hx2, hw2, hc2, new2, hnew2, hnl2, hsnd2, hcmp2⟩
      dsimp only at hx2 hw2 hc2 hnew2 hnl2 hsnd2 hcmp2 ⊢
      have hz : (0#usize : Usize).val = 0 := rfl
      simp only [hz, Nat.sub_zero] at hc2 hnl2 hsnd2 hcmp2
      obtain ⟨i1, hie, hiv⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
      have hi' : i1.val = i.val + 1 := by simpa using hiv
      show (do let i2 ← i + 1#usize; ok (cont (h2, o2, i2))) ⦃ _ ⦄
      rw [hie, bind_ok, spec_ok]
      unfold FacInv
      dsimp only
      have htk : Fs.take i1.val = Fs.take i.val ++ [F] := by
        rw [hi', List.take_add_one, hF']; rfl
      refine ⟨⟨by omega, heapExtends_trans hx1 hx2, hw2, hc2.trans hc1, new ++ new2,
        by rw [hnew2, hnew, List.append_assoc], by simp; rw [hi']; omega, ?_, ?_⟩, by omega⟩
      · intro id hid
        rcases List.mem_append.mp hid with hid | hid
        · obtain ⟨κ, hκ, f, hf, j, hj, rfl⟩ := hsnd id hid
          exact ⟨_, pathRep_mono hx2 hκ, f, by rw [htk]; exact List.mem_append_left _ hf, j, hj,
            rfl⟩
        · obtain ⟨j, -, hj, hκ⟩ := hsnd2 id hid
          exact ⟨_, hκ, F, by rw [htk]; simp, j, hj, rfl⟩
      · intro f hf j hj
        rw [htk] at hf
        rcases List.mem_append.mp hf with hf | hf
        · obtain ⟨id, hid, hκ⟩ := hcmp f hf j hj
          exact ⟨id, List.mem_append_left _ hid, pathRep_mono hx2 hκ⟩
        · rw [List.mem_singleton.mp hf] at hj ⊢
          obtain ⟨id, hid, hκ⟩ := hcmp2 j (Nat.zero_le _) hj
          exact ⟨id, List.mem_append_right _ hid, hκ⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : i.val = Fs.length := by
        have : ¬ i.val < fs.val.length := by simpa using hlt
        omega
      rw [hie, List.take_length] at hsnd hcmp
      rw [hie, List.drop_length] at hnl
      exact ⟨hx1, hw1, hc1, new, hnew, by simpa [fln] using hnl, hsnd, hcmp⟩
  · exact ⟨by simp, heapExtends_refl _, hw, by simp, [], by simp, by simp, by simp, by simp⟩

theorem fln_le_cost (n : ℚ) (Fs : List (Key × Nat × Nat × Int)) :
    fln Fs ≤ (ReqVal.amount n Fs).cost := by
  have key : ∀ l : List (Key × Nat × Nat × Int),
      fln l ≤ (l.map fun f => 8 * (f.1.length + 3)).sum := by
    intro l
    induction l with
    | nil => simp [fln]
    | cons x xs ih => simp only [fln, List.map_cons, List.sum_cons] at ih ⊢; omega
  have := key Fs
  simp only [ReqVal.cost]
  omega

/-- The loop that pushes the items of a list, the last first. -/
theorem rk_items_spec (items : alloc.vec.Vec Usize) (stack : alloc.vec.Vec Usize) (i : Usize)
    (hi : i.val ≤ items.val.length) (hroom : stack.val.length + items.val.length ≤ Usize.max) :
    eval.query.graph.row_keys_loop0_loop1 stack items i ⦃ r =>
      r.val = stack.val ++ (items.val.take i.val).reverse ⦄ := by
  unfold eval.query.graph.row_keys_loop0_loop1
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × Usize => q.2.val)
    (inv := fun q => q.2.val ≤ i.val ∧ q.1.val.length + q.2.val ≤ stack.val.length + i.val ∧
      q.1.val ++ (items.val.take q.2.val).reverse = stack.val ++ (items.val.take i.val).reverse)
  · rintro ⟨s, j⟩ ⟨hj, hl, he⟩
    dsimp only at hj hl he ⊢
    unfold eval.query.graph.row_keys_loop0_loop1.body
    by_cases hpos : j > 0#usize
    · simp only [hpos, ↓reduceIte]
      have hpos' : 0 < j.val := by simpa using hpos
      obtain ⟨j1, hj1e, hj1v⟩ := usize_sub_ok (x := j) (y := 1#usize) (by simp; omega)
      have hj1' : j1.val = j.val - 1 := by simpa using hj1v
      rw [hj1e, bind_ok]
      have hlt : j1.val < items.val.length := by omega
      rw [vec_index_ok (List.getElem?_eq_getElem hlt), bind_ok]
      refine spec_bind (alloc.vec.Vec.push_spec s _ (by omega)) ?_
      intro s1 hs1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [hs1]; simp; omega
      · rw [hs1, ← he]
        have hj : j.val = j1.val + 1 := by omega
        rw [hj, List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
          List.reverse_append, List.reverse_singleton, List.append_assoc]
    · simp only [hpos, ↓reduceIte, spec_ok]
      have hj0 : j.val = 0 := by
        have : ¬ 0 < j.val := by simpa using hpos
        omega
      rw [← he, hj0]
      simp
  · exact ⟨le_refl _, le_refl _, rfl⟩

/-- What the loop of `row_keys` keeps: the values on the stack (`St`), every id out the key of a
row key, every row key out or of a value on the stack, the room of the heap and of the ids. -/
def RkInv (nodes : List ir.program.Node) (vals : List eval.request.ReqVal) (heap0 : eval.heap.Heap)
    (RV : ReqVal) (q : eval.heap.Heap × alloc.vec.Vec Usize × alloc.vec.Vec Usize) : Prop :=
  ∃ St : List ReqVal, List.Forall₂ (fun (x : Usize) y => ReqValRep vals heap0 x.val y) q.2.2.val St ∧
    HeapExtends heap0 q.1 ∧ WfHeap nodes q.1 ∧
    q.1 = heap0 ∧
    q.2.1.val.length + (St.map ReqVal.cost).sum ≤ RV.cost ∧
    (∀ id ∈ q.2.1.val, ∃ κ, PathRep q.1 id.val κ ∧ ReqVal.RowKey RV κ) ∧
    (∀ κ, ReqVal.RowKey RV κ → (∃ id ∈ q.2.1.val, PathRep q.1 id.val κ) ∨
      ∃ y ∈ St, ReqVal.RowKey y κ) ∧
    (∀ y ∈ St, ∀ κ, ReqVal.RowKey y κ → ReqVal.RowKey RV κ)

/-- One round of the loop of `row_keys`: the value `y` on top is replaced by the values `Z`, the
ids `E` are added and the heap grows. -/
theorem rkInv_step {nodes : List ir.program.Node} {vals : List eval.request.ReqVal}
    {heap0 h h' : eval.heap.Heap} {RV : ReqVal}
    {out out' st' : alloc.vec.Vec Usize} {St0 Z : List ReqVal} {y : ReqVal} {E : List Usize}
    (hSt' : List.Forall₂ (fun (x : Usize) y => ReqValRep vals heap0 x.val y) st'.val (St0 ++ Z))
    (hx0 : HeapExtends heap0 h) (hx : HeapExtends h h') (hw' : WfHeap nodes h')
    (hout' : out'.val = out.val ++ E)
    (hcells : h = heap0)
    (hcells' : h' = h)
    (hcost : out.val.length + ((St0 ++ [y]).map ReqVal.cost).sum ≤ RV.cost)
    (hEZ : E.length + (Z.map ReqVal.cost).sum ≤ y.cost)
    (hsound : ∀ id ∈ out.val, ∃ κ, PathRep h id.val κ ∧ ReqVal.RowKey RV κ)
    (hcomp : ∀ κ, ReqVal.RowKey RV κ → (∃ id ∈ out.val, PathRep h id.val κ) ∨
      ∃ y' ∈ St0 ++ [y], ReqVal.RowKey y' κ)
    (hsub : ∀ y' ∈ St0 ++ [y], ∀ κ, ReqVal.RowKey y' κ → ReqVal.RowKey RV κ)
    (hE : ∀ id ∈ E, ∃ κ, PathRep h' id.val κ ∧ ReqVal.RowKey y κ)
    (hY : ∀ κ, ReqVal.RowKey y κ → (∃ id ∈ E, PathRep h' id.val κ) ∨ ∃ z ∈ Z, ReqVal.RowKey z κ)
    (hZ : ∀ z ∈ Z, ∀ κ, ReqVal.RowKey z κ → ReqVal.RowKey y κ) :
    RkInv nodes vals heap0 RV (h', out', st') := by
  have hy : ∀ κ, ReqVal.RowKey y κ → ReqVal.RowKey RV κ := hsub y (by simp)
  refine ⟨St0 ++ Z, hSt', heapExtends_trans hx0 hx, hw', hcells'.trans hcells, ?_, ?_, ?_, ?_⟩
  · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at hcost ⊢
    rw [hout', List.length_append]
    omega
  · intro id hid
    dsimp only at hid
    rw [hout', List.mem_append] at hid
    rcases hid with hid | hid
    · obtain ⟨κ, hκ, hr⟩ := hsound id hid
      exact ⟨κ, pathRep_mono hx hκ, hr⟩
    · obtain ⟨κ, hκ, hr⟩ := hE id hid
      exact ⟨κ, hκ, hy κ hr⟩
  · intro κ hκ
    dsimp only
    rcases hcomp κ hκ with ⟨id, hid, hr⟩ | ⟨y', hy', hn⟩
    · exact .inl ⟨id, by rw [hout']; exact List.mem_append_left _ hid, pathRep_mono hx hr⟩
    · rw [List.mem_append] at hy'
      rcases hy' with hy' | hy'
      · exact .inr ⟨y', List.mem_append_left _ hy', hn⟩
      · rw [List.mem_singleton] at hy'
        subst hy'
        rcases hY κ hn with ⟨id, hid, hr⟩ | ⟨z, hz, hzn⟩
        · exact .inl ⟨id, by rw [hout']; exact List.mem_append_right _ hid, hr⟩
        · exact .inr ⟨z, List.mem_append_right _ hz, hzn⟩
  · intro z hz κ hκ
    rw [List.mem_append] at hz
    rcases hz with hz | hz
    · exact hsub z (List.mem_append_left _ hz) κ hκ
    · exact hy κ (hZ z hz κ hκ)

theorem rowKey_range_iff {a b : ReqVal} {κ : Key} :
    ReqVal.RowKey (.range a b) κ ↔ ReqVal.RowKey a κ ∨ ReqVal.RowKey b κ := by
  constructor
  · intro h; cases h with
    | rangeLo h => exact .inl h
    | rangeHi h => exact .inr h
  · rintro (h | h)
    · exact .rangeLo h
    · exact .rangeHi h

theorem rowKey_list_iff {items : List ReqVal} {κ : Key} :
    ReqVal.RowKey (.list items) κ ↔ ∃ x ∈ items, ReqVal.RowKey x κ := by
  constructor
  · intro h; cases h with
    | item hx h => exact ⟨_, hx, h⟩
  · rintro ⟨x, hx, h⟩
    exact .item hx h

/-- **`row_keys`**: the ids are exactly the keys of the row keys of the value. -/
theorem row_keys_spec {nodes : List ir.program.Node} (ctx : eval.context.Ctx)
    {heap : eval.heap.Heap} (hw : WfHeap nodes heap) (hwf : WfRequest heap ctx.request)
    {rv : Usize} {RV : ReqVal}
    (hrv : ReqValRep ctx.request.values.val heap rv.val RV) (hcost : RV.cost + 64 ≤ 2 ^ 32)
    (hroom : heap.cells.val.length < Usize.max) :
    eval.query.graph.row_keys ctx heap rv ⦃ r =>
      HeapExtends heap r.2 ∧ WfHeap nodes r.2 ∧
      r.2 = heap ∧ r.1.val.length ≤ RV.cost ∧
      (∀ id ∈ r.1.val, ∃ κ, PathRep r.2 id.val κ ∧ ReqVal.RowKey RV κ) ∧
      (∀ κ, ReqVal.RowKey RV κ → ∃ id ∈ r.1.val, PathRep r.2 id.val κ) ⦄ := by
  have hw1 := hwf.1
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  set vals := ctx.request.values.val with hvals
  unfold eval.query.graph.row_keys
  refine spec_bind (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) rv (by simp; omega)) ?_
  intro stk hstk
  unfold eval.query.graph.row_keys_loop0
  apply loop.spec_decr_nat
    (measure := fun q : eval.heap.Heap × alloc.vec.Vec Usize × alloc.vec.Vec Usize =>
      (q.2.2.val.map fun x => szOf vals heap x.val).sum)
    (inv := RkInv nodes vals heap RV)
  · rintro ⟨h1, out, st⟩ ⟨St, hSt, hx1, hw1', hcI, hcO, hsound, hcomp, hsub⟩
    dsimp only at hSt hx1 hw1' hcI hcO hsound hcomp hsub ⊢
    have hm0 : (st.val.map fun x => szOf vals heap x.val).sum = (St.map ReqVal.cost).sum :=
      szOf_sum hw1 hSt
    have hcp : ∀ y ∈ St, 4 ≤ y.cost := fun y _ => cost_pos y
    have hStl : 4 * St.length ≤ (St.map ReqVal.cost).sum := by
      clear hSt hcI hcO hsound hcomp hsub hm0
      induction St with
      | nil => simp
      | cons y St ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := ih (fun z hz => hcp z (by simp [hz]))
        have := hcp y (by simp)
        omega
    unfold eval.query.graph.row_keys_loop0.body
    have hemp : alloc.vec.Vec.is_empty st = ok (decide (st.length = 0)) := rfl
    rw [hemp, bind_ok]
    rcases List.eq_nil_or_concat st.val with hnil | ⟨S, x, hSx⟩
    · have h0 : st.length = 0 := by
        show st.val.length = 0
        rw [hnil]; rfl
      simp only [h0, decide_true, ↓reduceIte, spec_ok]
      rw [hnil] at hSt
      cases hSt
      refine ⟨hx1, hw1', by simpa using hcI, by simpa using hcO, hsound, fun κ hκ => ?_⟩
      rcases hcomp κ hκ with h | ⟨y, hy, -⟩
      · exact h
      · cases hy
    · rw [List.concat_eq_append] at hSx
      have h0 : ¬ st.length = 0 := by
        show ¬ st.val.length = 0
        rw [hSx]; simp
      simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨i, hie, hiv⟩ := usize_sub_ok (x := alloc.vec.Vec.len st) (y := 1#usize)
        (by simp [alloc.vec.Vec.len]; rw [hSx]; simp)
      have hi' : i.val = S.length := by
        simp [alloc.vec.Vec.len] at hiv; rw [hiv, hSx]; simp
      rw [hie, bind_ok]
      have hxi : st.val[i.val]? = some x := by rw [hSx, hi']; simp
      rw [vec_index_ok hxi, bind_ok]
      obtain ⟨st1, hst1, hst1v⟩ := spec_imp_exists
        (alloc.vec.Vec.resize_spec core.clone.CloneUsize st i 0#usize (by rfl))
      rw [hst1, bind_ok]
      have hst1' : st1.val = S := by
        rw [hst1v, hSx, hi', QueryTable.resize_take _ _ _ (by simp)]
        simp
      rw [hSx] at hSt
      obtain ⟨St0, y, rfl, hSt0, hy⟩ := forall₂_snoc hSt
      obtain ⟨v, hv⟩ := reqValRep_get hy
      rw [vec_index_ok hv, bind_ok]
      have hcy := cost_pos y
      have hsum : ((St0 ++ [y]).map ReqVal.cost).sum = (St0.map ReqVal.cost).sum + y.cost := by
        simp
      have hSt0' : List.Forall₂ (fun (x : Usize) y => ReqValRep vals heap x.val y) st1.val
          (St0 ++ []) := by rw [hst1', List.append_nil]; exact hSt0
      have hm1 : ∀ (st' : alloc.vec.Vec Usize) (Z : List ReqVal),
          List.Forall₂ (fun (x : Usize) y => ReqValRep vals heap x.val y) st'.val (St0 ++ Z) →
          (Z.map ReqVal.cost).sum < y.cost →
          (st'.val.map fun x => szOf vals heap x.val).sum <
            (st.val.map fun x => szOf vals heap x.val).sum := by
        intro st' Z h hz
        rw [szOf_sum hw1 h, hm0, hsum]
        simp only [List.map_append, List.sum_append]
        omega
      have hnone : ∀ (hn : ∀ κ, ¬ ReqVal.RowKey y κ),
          RkInv nodes vals heap RV (h1, out, st1) ∧
            (st1.val.map fun x => szOf vals heap x.val).sum <
              (st.val.map fun x => szOf vals heap x.val).sum := by
        intro hn
        refine ⟨rkInv_step (E := []) hSt0' hx1 (heapExtends_refl _) hw1' (by simp) hcI
          (by simp) hcO (by simp) hsound hcomp hsub
          (by simp) (fun κ h => absurd h (hn κ)) (by simp), hm1 st1 [] hSt0' (by simp; omega)⟩
      rcases gs_reqValRep_inv hy hv with ⟨b, rfl, rfl⟩ | ⟨q, r, rfl, rfl, -, -⟩ |
        ⟨ps, w, rfl, rfl, -⟩ | ⟨n, fs, r, fv, rfl, rfl, -, -, hf⟩ |
        ⟨n, u, r, ru, rfl, rfl, -, -, -⟩ | ⟨a, b, ia, ib, rfl, rfl, ha, hb⟩ |
        ⟨items, iv, rfl, rfl, hi⟩ | ⟨n, nl, rfl, rfl, -⟩
      · simp only [spec_ok]; exact hnone (fun κ h => by cases h)
      · simp only [spec_ok]; exact hnone (fun κ h => by cases h)
      · simp only [spec_ok]; exact hnone (fun κ h => by cases h)
      · dsimp only
        have hal := fln_le_cost n fs
        have hf1 : List.Forall₂ (ReqFactorRep h1) fv.val fs :=
          List.Forall₂.imp (fun _ _ hr => ⟨pathRep_mono hx1 hr.1, hr.2⟩) hf
        refine spec_bind (rk_factors_spec h1 hw1' fv hf1 out (hcI ▸ hroom) (by
          rw [hsum] at hcO; omega)) ?_
        rintro ⟨h2, out1⟩ ⟨hx2, hw2, hc2, new, hnew, hnl, hsnd, hcmp⟩
        dsimp only at hx2 hw2 hc2 hnew hnl hsnd hcmp
        show ok (cont (h2, out1, st1)) ⦃ _ ⦄
        rw [spec_ok]
        refine ⟨rkInv_step (Z := []) hSt0' hx1 hx2 hw2 hnew hcI hc2
          hcO (by simp; omega) hsound hcomp hsub ?_ ?_ (by simp), hm1 st1 [] hSt0' (by simp; omega)⟩
        · intro id hid
          obtain ⟨κ, hκ, f, hfm, j, hj, rfl⟩ := hsnd id hid
          exact ⟨_, hκ, rowKey_amount_iff.mpr ⟨f, hfm, j, hj, rfl⟩⟩
        · intro κ hκ
          obtain ⟨f, hfm, j, hj, rfl⟩ := rowKey_amount_iff.mp hκ
          exact .inl (hcmp f hfm j hj)
      · simp only [spec_ok]; exact hnone (fun κ h => by cases h)
      · dsimp only
        have hl1 : st1.val.length + 2 ≤ Usize.max := by
          rw [hst1']
          have := hSt0.length_eq
          simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, List.length_append, List.length_cons,
            List.length_nil] at hStl hcO
          omega
        refine spec_bind (alloc.vec.Vec.push_spec st1 ib (by omega)) ?_
        intro st2 hst2
        refine spec_bind (alloc.vec.Vec.push_spec st2 ia (by rw [hst2]; simp; omega)) ?_
        intro st3 hst3
        rw [spec_ok]
        have hF : List.Forall₂ (fun (x : Usize) y => ReqValRep vals heap x.val y) st3.val
            (St0 ++ [b, a]) := by
          rw [hst3, hst2, hst1', List.append_assoc]
          exact forall₂_append' hSt0 (.cons hb (.cons ha .nil))
        refine ⟨rkInv_step (E := []) hF hx1 (heapExtends_refl _) hw1' (by simp) hcI
          rfl hcO (by simp [ReqVal.cost]; omega) hsound hcomp hsub (by simp)
          ?_ ?_, hm1 st3 [b, a] hF (by simp [ReqVal.cost]; omega)⟩
        · intro κ hκ
          rcases rowKey_range_iff.mp hκ with h | h
          · exact .inr ⟨a, by simp, h⟩
          · exact .inr ⟨b, by simp, h⟩
        · intro z hz κ hκ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact rowKey_range_iff.mpr (.inr hκ)
          · exact rowKey_range_iff.mpr (.inl hκ)
      · dsimp only
        have hil : iv.val.length = items.length := by
          have := hi.length_eq; simpa [ids] using this
        have hcl : ReqVal.cost (.list items) = 16 + 2 * items.length +
            (items.map ReqVal.cost).sum := by
          simp only [ReqVal.cost, costs_eq]
        have hroom' : st1.val.length + iv.val.length ≤ Usize.max := by
          rw [hst1', hil]
          have := hSt0.length_eq
          simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, List.length_append, List.length_cons,
            List.length_nil] at hStl hcO
          omega
        refine spec_bind (rk_items_spec iv st1 (alloc.vec.Vec.len iv)
          (by simp [alloc.vec.Vec.len]) hroom') ?_
        intro st2 hst2
        rw [spec_ok]
        have hlen : (alloc.vec.Vec.len iv).val = iv.val.length := by simp [alloc.vec.Vec.len]
        rw [hlen, List.take_length] at hst2
        have hF : List.Forall₂ (fun (x : Usize) y => ReqValRep vals heap x.val y) st2.val
            (St0 ++ items.reverse) := by
          rw [hst2, hst1']
          refine forall₂_append' hSt0 (forall₂_reverse ?_)
          have h3 : List.Forall₂ (fun (x : Usize) y => ReqValRep vals heap x.val y) iv.val
              items := by
            have : ids iv = iv.val.map (·.val) := rfl
            rw [this] at hi
            exact List.forall₂_map_left_iff.mp hi
          exact h3
        have hsr : (items.reverse.map ReqVal.cost).sum = (items.map ReqVal.cost).sum := by
          rw [List.map_reverse, List.sum_reverse]
        refine ⟨rkInv_step (E := []) hF hx1 (heapExtends_refl _) hw1' (by simp) hcI
          rfl hcO (by rw [hsr, hcl]; simp) hsound hcomp hsub (by simp) ?_ ?_,
          hm1 st2 _ hF (by rw [hsr, hcl]; omega)⟩
        · intro κ hκ
          obtain ⟨x, hx, h⟩ := rowKey_list_iff.mp hκ
          exact .inr ⟨x, List.mem_reverse.mpr hx, h⟩
        · intro z hz κ hκ
          exact rowKey_list_iff.mpr ⟨z, List.mem_reverse.mp hz, hκ⟩
      · simp only [spec_ok]; exact hnone (fun κ h => by cases h)
  · refine ⟨[RV], ?_, heapExtends_refl _, hw, by simp, by simp, by simp,
      fun κ hκ => .inr ⟨RV, by simp, hκ⟩, by simp⟩
    rw [hstk]
    exact .cons hrv .nil

end Lemma.Link.QueryGraphKnown
