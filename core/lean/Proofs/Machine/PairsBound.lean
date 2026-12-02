module
public import Proofs.Machine.PairsNodes
public import Proofs.Machine.CostList
public import Proofs.Machine.Order
public import Proofs.Determinism
public import Proofs.Steps.PairsMade

/-! Package K3 (the pairs of an `index`): `PairsBound`. The pairs that the entries of an answer make
(`pairsSum`) are at most half of `Program.indexPairs`, which `Planned` keeps at or below `indexLimit`
(`2^40`): each `index` entry makes at most half the square of the length of its operand's list, the
entries have different places, every place is a place of an occurrence of the program, and the squares
over the frames of an occurrence add up to the length times the total of its operand's evidence. -/

@[expose] public section

namespace Lemma.Machine

open Lemma.Link Lemma.Ir Lemma.Ir.BoundProof

open Classical

theorem index_reads_mem {c : Ctx} {M : Memo} {Φ : Frame} {l : Expr} {rs : List Place} {o : Outcome}
    (h : Step c M ⟨Φ, .index l⟩ rs o) : (⟨Φ, l⟩ : Place) ∈ rs := by
  cases h with
  | indexNone => simp
  | index => simp

/-- Twice the pairs that an entry of an answer makes are at most the weight of its place at the
reference answer `E`, when the places of the answer are places of `E`. -/
theorem entry_pairs {c : Ctx} {es E : List Entry} (hes : IsAnswer c es) (hE : IsAnswer c E)
    (hsub : ∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) {e : Entry} (he : e ∈ es) :
    2 * pairsMade (Memo.ofEntries es) e.reads e.place e.outcome ≤
      gIdx (Memo.ofEntries E) e.place := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hst := step_of_answer hes hi
  obtain ⟨π, o, rs⟩ := e
  obtain ⟨Φ, x⟩ := π
  simp only at hst ⊢
  by_cases hidx : ∃ l, x = .index l
  · obtain ⟨l, rfl⟩ := hidx
    have h1 := index_pairs_le hst
    have hr := index_reads_mem hst
    obtain ⟨y, hy⟩ := Step.defd hst _ hr
    have hyE : Memo.ofEntries E ⟨Φ, l⟩ = some y :=
      ofEntries_le_ref (determinism c) hes hE hsub _ _ hy
    unfold gIdx
    simp only
    rw [hyE]
    rw [hy] at h1
    exact h1
  · rw [pairsMade_of_not_index (π := ⟨Φ, x⟩) _ _ (fun e h => hidx ⟨e, h⟩) _,
      gIdx_nonindex _ _ (fun e h => hidx ⟨e, h⟩)]

theorem sum_le_of_nodup {α : Type} (l R : List α) (g : α → Nat) (hnd : l.Nodup) (hs : l ⊆ R) :
    (l.map g).sum ≤ (R.map g).sum := by
  obtain ⟨l', hp, hsl⟩ := hnd.subperm hs
  rw [← (hp.map g).sum_eq]
  exact (hsl.map g).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem pairsSum_le {c : Ctx} {es E : List Entry} (hes : IsAnswer c es) (hE : IsAnswer c E)
    (hsub : ∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) :
    2 * pairsSum es ≤ ((es.map (·.place)).map (gIdx (Memo.ofEntries E))).sum := by
  unfold pairsSum
  rw [← List.sum_map_mul_left, List.map_map]
  exact List.sum_le_sum fun e he => entry_pairs hes hE hsub he

theorem sizeOfPlaces_pairs (P : Program) (M : Memo) (I : Nat → Finset Instance) :
    ((sizeOfPlaces P I).map (gIdx M)).sum = 0 := by
  rw [List.sum_eq_zero_iff]
  intro x hx
  obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hx
  obtain ⟨d, D, j, t, r, -, -, -, -, rfl⟩ := mem_sizeOfPlaces.mp hπ
  exact gIdx_nonindex _ _ (fun l h => by cases h)

/-- **The pairs of an `index`** (`Program.indexPairs`): for an accepted request, every answer whose
places are places of an answer in which every entry is swept or read by a later one makes at most
`2^41` pairs (at most `2^39` in fact). -/
theorem pairsBound_proof : PairsBound := by
  intro c L hS E hE hall es hes hsub
  have hT := tot_answer hS hE hall
  have hcount := count_answer hS hE hall
  have hnodes : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf c.ann d, ∀ n ∈ rootNodes (Memo.ofEntries E) (answerInstances E d)
        (c.prog.framesOf c.ann L.rows d) ro,
        ((n.2.2.2.2.toList.map fun Φ => (⟨Φ, n.1⟩ : Place)).map (gIdx (Memo.ofEntries E))).sum ≤
          fIdx n.1 n.2.2.2.1 :=
    fun d D hD ro hro n hn => node_pairs hT hcount hD hro hn
  have hroot := rootPlaces_pairs c.prog c.ann L.rows (Memo.ofEntries E) (answerInstances E) hnodes
  have hcov := answer_cover hS hE hall
  have hsub' : (es.map (·.place)) ⊆ rootPlaces c.prog c.ann L.rows (Memo.ofEntries E)
      (answerInstances E) ++ sizeOfPlaces c.prog (answerInstances E) := by
    intro π hπ
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hπ
    obtain ⟨e', he', hp⟩ := hsub e he
    rw [← hp]
    exact List.mem_append.mpr (hcov e' he')
  have h1 := pairsSum_le hes hE hsub
  have h2 := sum_le_of_nodup _ _ (gIdx (Memo.ofEntries E)) hes.1 hsub'
  rw [List.map_append, List.sum_append, sizeOfPlaces_pairs] at h2
  have hsmall := hS.planned.hsmall
  have h3 : c.prog.indexPairs c.ann ≤ indexLimit := by
    by_contra hlt
    exact hsmall (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (not_le.mp hlt))))))
  have h4 : indexLimit = 2 ^ 40 := by unfold indexLimit; norm_num
  omega

end Lemma.Machine
