module
public import Proofs.QueryDemandRunLoop
public import Proofs.Bound

/-! The room of the query (proof plan G14, part B7), the counting: the canonical places that `query`
and `must` compute are at most `Program.bound` when they are covered by the places that the bound
counts.

The bound counts, for each occurrence of an expression, the frames of its scope (`rootPlaces`), with
the frames of a list operator's body made from the elements of its operand in a memo
(`bodyFrames`, at the positions `j + 1`). A place of the world may be in a body frame at the position
`0`, the unknown element of a list that may change (`MayRead'.body`). Such a list has no frame of the
body at another position, and a list that may not change has none at the position `0`. So the frames
are counted after moving the position `0` of every binder to `1` (`liftF`), with a memo whose list at
a place that may change is the one thunk the binder at `0` is bound to: one frame per frame of the
operator's scope, which the body's `al.total + F` frames hold (`Expr.children`).

The instances of a definition: the root, the applications of it in the frames of their scopes, and,
when a member open to the request is a list of its instances (`Program.RequestRows`), the rows of a
request and the representatives of the classes of the roots (`OneClass`). A class of roots of one
definition is told by the rows of its root and whether the root is reached, and a root has at least
one row and at most `World.rowLimit`: at most `2 * rowLimit` representatives, and at most `rowLimit`
when every one is reached (`reps_card_le`, `reps_card_le_reached`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Room

open Demand Ren BoundProof

/-! ## Moving the position `0` to `1` -/

/-- A binder with the position `0` moved to `1`. -/
def liftB (b : (Thunk × Nat) × Expr) : (Thunk × Nat) × Expr :=
  ((b.1.1, if b.1.2 = 0 then 1 else b.1.2), b.2)

/-- A frame with the position `0` of every binder moved to `1`. -/
def liftF : Frame → Frame
  | .mk i bs ow => .mk i (bs.map liftB) ow

/-- A place in the frame with the position `0` of every binder moved to `1`. -/
def liftP (π : Place) : Place := ⟨liftF π.frame, π.expr⟩

theorem liftF_instance (Φ : Frame) : (liftF Φ).instance = Φ.instance := by
  cases Φ; rfl

theorem liftF_extend (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) :
    liftF (Φ.extend op t j) = (liftF Φ).extend op t (if j = 0 then 1 else j) := by
  cases Φ; rfl

theorem liftF_frame (i : Instance) (l : Nat) : liftF (i.frame l) = i.frame l := rfl

theorem liftF_frameOf (i : Instance) (o : Option Nat) : liftF (i.frameOf o) = i.frameOf o := rfl

theorem liftF_sizeFrame (i : Instance) : liftF i.sizeFrame = i.sizeFrame := rfl

/-! ## The counting -/

/-- **The counting of the room**: a finite set of places that `liftP` keeps apart, whose lifted
places are places of the nodes of the roots or of the sizes, for instances and a memo whose scopes
have at most as many frames as their occurrences say, has at most as many places as the bound. -/
theorem room_le_bound (P : Program) (A : Annotations) (N : Nat) (M : Memo)
    (I : Nat → Finset Instance) (X : Set Place) (hfin : X.Finite) (hinj : Set.InjOn liftP X)
    (hI : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D →
      (I d).card ≤ P.framesOf A N d)
    (hn : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
      ∀ n ∈ rootNodes M (I d) (P.framesOf A N d) ro, n.2.2.2.2.card ≤ n.2.1)
    (hX : ∀ π ∈ X, liftP π ∈ BoundProof.rootPlaces P A N M I ∨ liftP π ∈ sizeOfPlaces P I) :
    X.ncard ≤ P.bound A N := by
  rw [← hinj.ncard_image]
  have hf' := hfin.image liftP
  rw [Set.ncard_eq_toFinset_card _ hf']
  refine card_le_bound P A N M I hf'.toFinset hI hn ?_
  intro π hπ
  obtain ⟨σ, hσ, rfl⟩ := (Set.Finite.mem_toFinset _).mp hπ
  exact hX σ hσ

/-! ## The representatives of the classes of roots -/

/-- A root has a row: its last parts are a label and the position `0`. -/
theorem isRoot_rows_pos {w : World} {R : Key} {dd : Nat} (h : IsRoot w R dd) : 1 ≤ Key.rows R := by
  obtain ⟨Φ, l, D, m, rfl, -⟩ := h
  have : Φ.keyOf l ++ [.position 0] = Φ.instance.path ++ [.label l, .position 0] := by
    simp [Frame.keyOf]
  rw [this, QueryDepthW.Rank.finC_rows_row]
  omega

/-- Two representatives of roots of one definition with as many rows, both reached or neither, are
one: they are of one class (`OneClass`), whose roots have one representative. -/
theorem rep_eq {w : World} {ch : Key → Key} (hch : ClassChoice w ch) {dd : Nat} {R R' : Key}
    (hR : IsRoot w R dd) (hR' : IsRoot w R' dd) (hc : ch R = R) (hc' : ch R' = R')
    (hrows : Key.rows R = Key.rows R') (hre : Ren.Reached w R dd ↔ Ren.Reached w R' dd) : R = R' := by
  have := hch.one R R' dd ⟨hR, hR', hrows, hre⟩
  rw [hc, hc'] at this
  exact this.symm

/-- The representatives of the roots of a definition, each at most `World.rowLimit` rows, are at most
`2 * rowLimit`: one per number of rows and per being reached or not. -/
theorem reps_card_le {w : World} {ch : Key → Key} (hch : ClassChoice w ch) {dd : Nat}
    (S : Finset Key) (hS : ∀ R ∈ S, IsRoot w R dd ∧ ch R = R ∧ Key.rows R ≤ w.rowLimit) :
    S.card ≤ 2 * w.rowLimit := by
  let f : Key → Nat × Bool := fun R => (Key.rows R, decide (Ren.Reached w R dd))
  have hinj : Set.InjOn f S := by
    intro R hR R' hR' hf
    simp only [f, Prod.mk.injEq] at hf
    exact rep_eq hch (hS R hR).1 (hS R' hR').1 (hS R hR).2.1 (hS R' hR').2.1 hf.1 (by simpa using hf.2)
  have hsub : S.image f ⊆ Finset.Icc 1 w.rowLimit ×ˢ (Finset.univ : Finset Bool) := by
    intro x hx
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true, f]
    exact ⟨isRoot_rows_pos (hS R hR).1, (hS R hR).2.2⟩
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 w.rowLimit ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_le_card hsub
    _ = 2 * w.rowLimit := by simp [Finset.card_product]; omega

/-- The representatives of the roots of a definition that are reached, each at most
`World.rowLimit` rows, are at most `rowLimit`: one per number of rows. -/
theorem reps_card_le_reached {w : World} {ch : Key → Key} (hch : ClassChoice w ch) {dd : Nat}
    (S : Finset Key)
    (hS : ∀ R ∈ S, IsRoot w R dd ∧ ch R = R ∧ Key.rows R ≤ w.rowLimit ∧ Ren.Reached w R dd) :
    S.card ≤ w.rowLimit := by
  have hinj : Set.InjOn Key.rows S := by
    intro R hR R' hR' hf
    exact rep_eq hch (hS R hR).1 (hS R' hR').1 (hS R hR).2.1 (hS R' hR').2.1 hf
      (iff_of_true (hS R hR).2.2.2 (hS R' hR').2.2.2)
  have hsub : S.image Key.rows ⊆ Finset.Icc 1 w.rowLimit := by
    intro x hx
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨isRoot_rows_pos (hS R hR).1, (hS R hR).2.2.1⟩
  calc S.card = (S.image Key.rows).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 w.rowLimit).card := Finset.card_le_card hsub
    _ = w.rowLimit := by simp

end Room

end Lemma.Ir
