module
public import Proofs.Machine.PairsLocal
public import Proofs.BoundTotalsOcc

/-! Package K3 (the pairs of an `index`), the occurrences: the squares of the lengths of the operand
of an `index` over the frames of its scope add up to at most the length times the total of the
operand's evidence (`node_pairs`), and the places of the occurrences of a program add up to at most
`Program.indexPairs` (`rootPlaces_pairs`). -/

@[expose] public section

namespace Lemma.Machine

open Lemma.Link Lemma.Ir Lemma.Ir.BoundProof

open Classical

/-- What a place weighs: the square of the length of the list that an `index` there takes. -/
noncomputable def gIdx (M : Memo) (π : Place) : Nat :=
  match π.expr with
  | .index l => lenOf (M ⟨π.frame, l⟩) * lenOf (M ⟨π.frame, l⟩)
  | _ => 0

/-- What an occurrence adds to `Program.indexPairs`. -/
def fIdx (e : Expr) (a : Ann) : Nat :=
  match e, a.parts with
  | .index _, [ax] => ax.length * ax.total
  | _, _ => 0

theorem gIdx_nonindex (M : Memo) (π : Place) (h : ∀ l, π.expr ≠ .index l) : gIdx M π = 0 := by
  unfold gIdx
  cases hx : π.expr with
  | index l => exact absurd hx (h l)
  | _ => rfl

theorem node_pairs {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {I : Nat → Finset Instance} (T : Tot c A L es I)
    (hc : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      (I d).card ≤ c.prog.framesOf A L.rows d) {d : Nat} {D : Definition}
    (hD : c.prog.definitions[d]? = some D) {ro : Option Nat × Expr × Ann} (hro : ro ∈ D.rootsOf A d)
    {n : Expr × Nat × Bool × Ann × Finset Frame}
    (hn : n ∈ rootNodes (Memo.ofEntries es) (I d) (c.prog.framesOf A L.rows d) ro) :
    ((n.2.2.2.2.toList.map fun Φ => (⟨Φ, n.1⟩ : Place)).map (gIdx (Memo.ofEntries es))).sum ≤
      fIdx n.1 n.2.2.2.1 := by
  obtain ⟨e, F, b, a, S⟩ := n
  by_cases hidx : ∃ l, e = .index l
  swap
  · have : ∀ Φ, gIdx (Memo.ofEntries es) ⟨Φ, e⟩ = 0 := fun Φ =>
      gIdx_nonindex _ _ (fun l h => hidx ⟨l, h⟩)
    simp [this]
  obtain ⟨l, rfl⟩ := hidx
  obtain ⟨bl, hLong⟩ := occS_long (Memo.ofEntries es) _ _ _ _ _ _ _ _ (root_long T.setup hD hro) hn
  have hl : a.parts.length = (Expr.index l).parts.length := by
    cases hLong with | node hl _ _ => exact hl
  obtain ⟨ax, hax⟩ := parts_one (a := a) (by rw [hl]; rfl)
  have hkid : (l, F, b, ax, S) ∈ rootNodes (Memo.ofEntries es) (I d) (c.prog.framesOf A L.rows d) ro :=
    occS_part (Memo.ofEntries es) (k := SizeOf.sizeOf ro.2.1 + 1) (by omega) hn hl
      (i := 0) (p := l) (pa := ax) (by rfl) (by simp [hax]) (Or.inr rfl)
  have hok := all_nodes T 0 (fun q D' hq _ => hc q D' hq) d D hD (Nat.zero_le _) ro hro _ hkid
  have hsum : vsum (Memo.ofEntries es) S l ≤ ax.total := hok.2
  have hw := fun Φ hΦ => T.within d D hD ro hro _ hkid Φ hΦ
  simp only [List.map_map]
  have h1 : ∀ Φ ∈ S, gIdx (Memo.ofEntries es) ⟨Φ, .index l⟩ ≤
      ax.length * lenOf (Memo.ofEntries es ⟨Φ, l⟩) := by
    intro Φ hΦ
    unfold gIdx
    exact Nat.mul_le_mul_right _ (hw Φ hΦ)
  have h2 : ((S.toList.map ((gIdx (Memo.ofEntries es)) ∘ fun Φ => (⟨Φ, Expr.index l⟩ : Place)))).sum =
      ∑ Φ ∈ S, gIdx (Memo.ofEntries es) ⟨Φ, .index l⟩ := by
    exact Finset.sum_map_toList S _
  rw [h2]
  have h3 : fIdx (.index l) a = ax.length * ax.total := by
    unfold fIdx
    rw [hax]
  show _ ≤ fIdx (.index l) a
  rw [h3]
  calc ∑ Φ ∈ S, gIdx (Memo.ofEntries es) ⟨Φ, .index l⟩
      ≤ ∑ Φ ∈ S, ax.length * lenOf (Memo.ofEntries es ⟨Φ, l⟩) := Finset.sum_le_sum h1
    _ = ax.length * vsum (Memo.ofEntries es) S l := by rw [← Finset.mul_sum]; rfl
    _ ≤ ax.length * ax.total := Nat.mul_le_mul_left _ hsum

/-- The occurrences of a root: what they add to `Program.indexPairs`. -/
theorem rootNodes_fIdx (M : Memo) (I : Finset Instance) (F0 : Nat) (ro : Option Nat × Expr × Ann) :
    ((rootNodes M I F0 ro).map fun n => fIdx n.1 n.2.2.2.1).sum =
      ((Expr.occ 0 ro.2.2 ro.2.1).map fun o => fIdx o.1 o.2.2.2).sum := by
  have h1 : ((rootNodes M I F0 ro).map fun n => fIdx n.1 n.2.2.2.1) =
      ((rootNodes M I F0 ro).map (fun n => (n.1, n.2.1, n.2.2.1, n.2.2.2.1))).map
        fun o => fIdx o.1 o.2.2.2 := by
    rw [List.map_map]
    rfl
  rw [h1]
  unfold rootNodes
  rw [occS_map]
  unfold Expr.occ
  exact occFuel_sum_indep fIdx _ _ _ _ _ _

theorem indexPairs_eq_fIdx (P : Program) (A : Annotations) :
    P.indexPairs A = ((P.definitions.zipIdx).map fun p => ((p.1.rootsOf A p.2).map fun ro =>
      ((Expr.occ 0 ro.2.2 ro.2.1).map fun o => fIdx o.1 o.2.2.2).sum).sum).sum := by
  unfold Program.indexPairs
  simp only [Definition.roots, List.map_map]
  rfl

/-- The weights of the places of the occurrences of a program add up to at most the pairs that the
program can find (`Program.indexPairs`), when every occurrence is as `node_pairs` says. -/
theorem rootPlaces_pairs (P : Program) (A : Annotations) (N : Nat) (M : Memo)
    (I : Nat → Finset Instance)
    (hn : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
      ∀ n ∈ rootNodes M (I d) (P.framesOf A N d) ro,
        ((n.2.2.2.2.toList.map fun Φ => (⟨Φ, n.1⟩ : Place)).map (gIdx M)).sum ≤ fIdx n.1 n.2.2.2.1) :
    ((rootPlaces P A N M I).map (gIdx M)).sum ≤ P.indexPairs A := by
  rw [indexPairs_eq_fIdx]
  unfold rootPlaces
  simp only [sum_flatMap_nat]
  apply list_sum_le
  rintro ⟨D, i⟩ hi
  have hD : P.definitions[i]? = some D := List.mem_zipIdx_iff_getElem?.mp hi
  apply list_sum_le
  intro ro hro
  rw [← rootNodes_fIdx]
  apply list_sum_le
  intro n hn'
  exact hn i D hD ro hro n hn'

end Lemma.Machine
