module
public import Proofs.Room.Q40RegFr

/-! `plan::room` (`query_room`), the frames of a region are linear in the frames of a root: the
applications of `p` with `F` frames give `F` times what they give with one frame (`occD_appW`), so
`Room.regionF` and `Room.ownF` are iterates of the form of `regIt_cl`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) (A : Annotations) (N : Nat)

/-- What an occurrence gives the definition `g` in a round of the region frames. -/
def appW (g : Nat) (o : Occ) : Nat :=
  match o.e with
  | .apply f _ _ => if f = g then o.F else 0
  | _ => 0

/-- What an occurrence gives the entries of a region: its frames, when its places are products. -/
def prodW (o : Occ) : Nat := if o.prod then o.F else 0

/-- The occurrences of the roots of `p` with one frame. -/
noncomputable def occ1 (p : Nat) : List Occ :=
  match P.definitions[p]? with
  | some D => (D.roots A p).flatMap fun x => occO P A N true (rootO (rootEnv P A N p) p 1 x)
  | none => []

theorem sum_flatMap' {α : Type} (l : List α) (f : α → List Nat) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, List.sum_append, ih]; rfl

theorem rootO_scale (E : Env) (p F : Nat) (x : Expr × Ann) :
    ScaleRel F (rootO E p F x) (rootO E p 1 x) := by
  unfold ScaleRel rootO
  simp

/-- A function of the expression, the frames and the product flag scales with the frames. -/
theorem occO_sum_scale (E : Env) (p F : Nat) (x : Expr × Ann) (h : Occ → Nat)
    (h' : Expr × Nat × Bool → Nat) (hh : ∀ o, h o = h' (efp o))
    (hlin : ∀ e G b, h' (e, F * G, b) = F * h' (e, G, b)) :
    ((occO P A N true (rootO E p F x)).map h).sum =
      F * ((occO P A N true (rootO E p 1 x)).map h).sum := by
  have hs := occO_scale P A N F _ _ (rootO_scale E p F x)
  have e1 : (occO P A N true (rootO E p F x)).map h =
      ((occO P A N true (rootO E p F x)).map efp).map h' := by
    rw [List.map_map]; exact List.map_congr_left fun o _ => hh o
  rw [e1, hs, List.map_map]
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro o _
  simp only [Function.comp]
  rw [hlin, hh]
  rfl

theorem appW_lin (g : Nat) :
    ∃ h' : Expr × Nat × Bool → Nat, (∀ o, appW g o = h' (efp o)) ∧
      ∀ F e G b, h' (e, F * G, b) = F * h' (e, G, b) := by
  refine ⟨fun t => match t.1 with
    | .apply f _ _ => if f = g then t.2.1 else 0
    | _ => 0, fun o => rfl, fun F e G b => ?_⟩
  cases e <;> simp

theorem prodW_lin :
    ∃ h' : Expr × Nat × Bool → Nat, (∀ o, prodW o = h' (efp o)) ∧
      ∀ F e G b, h' (e, F * G, b) = F * h' (e, G, b) := by
  refine ⟨fun t => if t.2.2 then t.2.1 else 0, fun o => rfl, fun F e G b => ?_⟩
  cases b <;> simp

/-- The occurrences of `p` with `F` frames give `F` times what they give with one frame. -/
theorem occD_scale (h : Occ → Nat)
    (hl : ∃ h' : Expr × Nat × Bool → Nat, (∀ o, h o = h' (efp o)) ∧
      ∀ F e G b, h' (e, F * G, b) = F * h' (e, G, b)) (p F : Nat) :
    ((occD P A N true p F).map h).sum = F * ((occ1 P A N p).map h).sum := by
  obtain ⟨h', hh, hlin⟩ := hl
  rw [occD_eq]
  unfold occDG occ1
  cases P.definitions[p]? with
  | none => simp
  | some D =>
    simp only
    rw [List.map_flatMap, List.map_flatMap, sum_flatMap', sum_flatMap',
      ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro x _
    exact occO_sum_scale P A N (rootEnv P A N p) p F x h h' hh (hlin F)

/-- What the applications of `p` give `g` with one frame. -/
noncomputable def W1 (p g : Nat) : Nat := ((occ1 P A N p).map (appW g)).sum

theorem regionF_succ (dd k g : Nat) :
    regionF P A N dd (k + 1) g = (if g = dd then 1 else 0) +
      ((List.range P.definitions.length).map fun p => regionF P A N dd k p * W1 P A N p g +
        (if true then regionF P A N dd k p * rowMembers P p g else 0)).sum := by
  show regionStep P A N dd (regionF P A N dd k) g = _
  unfold regionStep
  congr 1
  apply congrArg
  apply List.map_congr_left
  intro p _
  have := occD_scale P A N (appW g) (appW_lin g) p (regionF P A N dd k p)
  simp only [↓reduceIte]
  unfold W1
  rw [← this]
  rfl

theorem ownF_succ (dd k g : Nat) :
    ownF P A N dd (k + 1) g = (if g = dd then 1 else 0) +
      ((List.range P.definitions.length).map fun p => ownF P A N dd k p * W1 P A N p g +
        (if false then ownF P A N dd k p * 0 else 0)).sum := by
  show ownStep P A N dd (ownF P A N dd k) g = _
  unfold ownStep
  congr 1
  apply congrArg
  apply List.map_congr_left
  intro p _
  have := occD_scale P A N (appW g) (appW_lin g) p (ownF P A N dd k p)
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  unfold W1
  rw [← this]
  rfl

end Lemma.Link.RoomQ
