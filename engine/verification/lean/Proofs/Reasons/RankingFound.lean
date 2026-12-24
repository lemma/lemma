module
public import Proofs.Reasons.RankingNames

/-! What the walk of `rank_paths` finds, from the queue of positions: the innermost failures, each at
the path of its position with the flag of `Ranked.SecondaryAt`. -/

@[expose] public section

namespace Lemma.Link

open Lemma.Ir Lemma.Ir.Typing Lemma.Proofs

open Classical

/-- The failure that a position gives: its path and its flag, when the ranking fails at it and holds
at each of its children. -/
noncomputable def rkFound (P : Program) (A : Annotations) (q : RPos) : Option (List Nat × Bool) :=
  if RkInner P A q then some (q.path, decide (rkSec P A q)) else none

/-- What `rank_paths` gives for the expression `e` of the definition `dl` with the evidence `x`: every
innermost failure at its path, in the order of the paths, with the flag of `Ranked.SecondaryAt`. -/
def RankOut (P : Program) (A : Annotations) (dl : Nat) (e : Expr) (x : Ann)
    (fs : List (List Nat × Bool)) : Prop :=
  fs.Pairwise (fun a b => PathBefore a.1 b.1) ∧
    (∀ f ∈ fs, Ranked.FailsAt P A ⟨dl, []⟩ e x f.1 ∧
      (f.2 = true ↔ Ranked.SecondaryAt P A ⟨dl, []⟩ e x f.1)) ∧
    (∀ ns, Ranked.FailsAt P A ⟨dl, []⟩ e x ns → ∃ b, (ns, b) ∈ fs)

theorem pairwise_path_unique {L : List RPos} (h : L.Pairwise (fun a b => a.path ≠ b.path))
    {x y : RPos} (hx : x ∈ L) (hy : y ∈ L) (hp : x.path = y.path) : x = y := by
  induction L with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact absurd hp (h.1 y hy')
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd hp.symm (h.1 x hx')
      · exact ih h.2 hx' hy'

theorem rankOut_of_queue {P : Program} {A : Annotations} {dl : Nat} {e : Expr} {x t : Ann}
    {L : List RPos} (hr : RItemOk P (rkRoot dl e x t))
    (hroot : ¬ Ranked P A ⟨dl, []⟩ [] e x) (h : RBInv P (rkRoot dl e x t) L L.length) :
    RankOut P A dl e x (L.filterMap (rkFound P A)) := by
  have hsound := rbinv_sound h
  have hclosed : ∀ {q : RPos}, RReach P (rkRoot dl e x t) q → q ∈ L := fun hq => rbinv_closed h hq
  refine ⟨?_, ?_, ?_⟩
  · -- the paths of the failures are in order
    have hp := h.paths
    suffices key : ∀ l : List RPos, l.Pairwise (fun a b => PathBefore a.path b.path) →
        (l.filterMap (rkFound P A)).Pairwise (fun a b => PathBefore a.1 b.1) from key L hp
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hl
      rw [List.pairwise_cons] at hl
      rw [List.filterMap_cons]
      cases hfa : rkFound P A a with
      | none => exact ih hl.2
      | some fa =>
        rw [List.pairwise_cons]
        refine ⟨fun b hb => ?_, ih hl.2⟩
        obtain ⟨y, hy, hyb⟩ := List.mem_filterMap.mp hb
        unfold rkFound at hfa hyb
        split at hfa
        · split at hyb
          · simp only [Option.some.injEq] at hfa hyb
            subst hfa; subst hyb
            exact hl.1 y hy
          · simp at hyb
        · simp at hfa
  · intro f hf
    obtain ⟨q, hq, hqf⟩ := List.mem_filterMap.mp hf
    unfold rkFound at hqf
    split at hqf
    · next hin =>
      simp only [Option.some.injEq] at hqf
      subst hqf
      have hreach := hsound q hq
      refine ⟨(failsAt_iff hr q.path).mpr ⟨hroot, q, hreach, rfl, hin⟩, ?_⟩
      have hu : ∀ q', RReach P (rkRoot dl e x t) q' → q'.path = q.path → q' = q :=
        fun q' h' hp => pairwise_path_unique (h.paths.imp fun before => before.ne) (hclosed h') hq hp
      rw [secondaryAt_iff hr hroot hreach hin hu]
      simp
    · simp at hqf
  · intro ns hns
    obtain ⟨-, q, hq, hp, hin⟩ := (failsAt_iff hr ns).mp hns
    refine ⟨decide (rkSec P A q), List.mem_filterMap.mpr ⟨q, hclosed hq, ?_⟩⟩
    unfold rkFound
    simp [hin, hp]

end Lemma.Link
