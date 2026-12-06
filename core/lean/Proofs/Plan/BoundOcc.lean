module
public import Specification.Link.Plan
public import Proofs.Plan.BoundArith

/-! The frames of an occurrence are those of the scope `F` of the expression and the totals of the
operands of the list operators' bodies that hold it (`Expr.children`). So the occurrences with `0`
frames, which the Rust makes once, give those with any `F`: add `F` to each. -/

@[expose] public section

namespace Lemma.Link

open Lemma.Ir

/-- The occurrence with the frames of its scope `F`, from the one with no frames. -/
def occSubst (F : Nat) (o : Expr × Nat × Bool × Ann) : Expr × Nat × Bool × Ann :=
  (o.1, o.2.1 + F, o.2.2)

theorem children_subst (F : Nat) (b : Bool) (a : Ann) (e : Expr) :
    Expr.children F b a e =
      (Expr.children 0 b a e).map fun c => (c.1, c.2.1, c.2.2.1 + F, c.2.2.2) := by
  unfold Expr.children
  cases hb : e.bodyOp? with
  | none => simp [List.map_map, Function.comp_def]
  | some _ =>
    simp only
    split
    · simp
    · simp [List.map_map, Function.comp_def]

theorem occSubst_occSubst (F G : Nat) (o : Expr × Nat × Bool × Ann) :
    occSubst F (occSubst G o) = occSubst (G + F) o := by
  simp [occSubst, Nat.add_assoc]

theorem occFuel_subst (n : Nat) : ∀ (F : Nat) (b : Bool) (a : Ann) (e : Expr),
    Expr.occFuel n F b a e = (Expr.occFuel n 0 b a e).map (occSubst F) := by
  induction n with
  | zero => intro F b a e; simp [Expr.occFuel]
  | succ n ih =>
    intro F b a e
    simp only [Expr.occFuel, List.map_cons, List.map_flatMap]
    rw [children_subst F b a e, List.flatMap_map]
    congr 1
    · simp [occSubst]
    · apply List.flatMap_congr
      intro c _
      simp only
      rw [ih (c.2.2.1 + F), ih c.2.2.1, List.map_map]
      congr 1
      funext o
      simp only [Function.comp_apply, occSubst_occSubst]
end Lemma.Link

namespace Lemma.Link

open Lemma.Ir Classical

/-- The frames of an occurrence with no frames in a scope with `F` frames. -/
def occFrames (F : Nat) (o : Expr × Nat × Bool × Ann) : Nat := o.2.1 + F

/-- Whether an occurrence is an application of the definition `d`. -/
def appliesTo (d : Nat) (o : Expr × Nat × Bool × Ann) : Bool :=
  match o.1 with
  | .apply f _ _ => decide (f = d)
  | _ => false

theorem occ_subst (F : Nat) (a : Ann) (e : Expr) :
    Expr.occ F a e = (Expr.occ 0 a e).map (occSubst F) := by
  unfold Expr.occ
  exact occFuel_subst _ _ _ _ _

theorem occs_subst (A : Annotations) (d : Nat) (D : Definition) (F : Nat) :
    D.occs A d F = (D.occs A d 0).map (occSubst F) := by
  unfold Definition.occs
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro r _
  exact occ_subst _ _ _

theorem occSubst_frames (F : Nat) (o : Expr × Nat × Bool × Ann) : (occSubst F o).2.1 = occFrames F o :=
  rfl

theorem occSubst_apply (d F : Nat) (o : Expr × Nat × Bool × Ann) :
    appliesTo d (occSubst F o) = appliesTo d o := rfl

theorem sum_roots_occ (A : Annotations) (d : Nat) (D : Definition) (F : Nat) :
    ((D.roots A d).map fun r => (((Expr.occ F r.2 r.1).map (·.2.1)).sum)).sum =
      ((D.occs A d 0).map (occFrames F)).sum := by
  unfold Definition.occs
  induction D.roots A d with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih]
    rw [occ_subst F]
    simp [List.map_map, Function.comp_def, occSubst_frames]

/-- The frames of a definition from one iteration to the next, with the occurrences that have no
frames. -/
theorem frames_succ (P : Program) (A : Annotations) (N k d : Nat) :
    P.frames A N (k + 1) d =
      (if d = P.root then 1 else 0) +
      ((P.definitions.zipIdx).map fun p =>
        (((p.1.occs A p.2 0).filter (appliesTo d)).map (occFrames (P.frames A N k p.2))).sum).sum +
      (if P.RequestRows A d then 2 * N else 0) := by
  rw [Program.frames]
  congr 2
  apply congrArg
  apply List.map_congr_left
  intro p _
  have h : ∀ (l : List (Expr × Ann)) (F : Nat),
      (l.map fun r => (((Expr.occ F r.2 r.1).filter fun o => match o.1 with
          | .apply f _ _ => f = d
          | _ => false).map (·.2.1))).flatten.sum =
        ((((l.flatMap fun r => Expr.occ 0 r.2 r.1)).filter (appliesTo d)).map (occFrames F)).sum := by
    intro l F
    induction l with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.flatten_cons, List.sum_append, List.flatMap_cons, ih]
      rw [List.filter_append, List.map_append, List.sum_append, occ_subst F, List.filter_map,
        List.map_map]
      congr 1
  exact h _ _

/-- The bound from the occurrences that have no frames. -/
theorem bound_eq (P : Program) (A : Annotations) (N : Nat) :
    P.bound A N = ((P.definitions.zipIdx).map fun p =>
      (((p.1.occs A p.2 0).map (occFrames (P.framesOf A N p.2))).sum +
        P.framesOf A N p.2 * (p.1.tables.map fun t => t.rows.length).sum)).sum := by
  unfold Program.bound
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro p _
  rw [sum_roots_occ]

end Lemma.Link
