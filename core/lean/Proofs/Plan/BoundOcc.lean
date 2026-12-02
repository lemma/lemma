module
public import Specification.Link.Plan
public import Proofs.Plan.BoundArith

/-! The frames of an occurrence do not depend on the number of frames `F` of the scope but when
the occurrence is outside the body of a list operator: then they are `F` (`Expr.occ`). So the
occurrences with `0` frames, which the Rust makes once, give those with any `F`. -/

@[expose] public section

namespace Lemma.Link

open Lemma.Ir

/-- The occurrence with the frames of its scope `F`, from the one with no frames. -/
def occSubst (F : Nat) (o : Expr × Nat × Bool × Ann) : Expr × Nat × Bool × Ann :=
  if o.2.2.1 then o else (o.1, F, o.2.2)

theorem children_subst (F : Nat) (a : Ann) (e : Expr) :
    Expr.children F false a e =
      (Expr.children 0 false a e).map fun c => if c.2.2.2 then c else (c.1, c.2.1, F, false) := by
  unfold Expr.children
  cases hb : e.bodyOp? with
  | none => simp [List.map_map, Function.comp_def]
  | some _ =>
    simp only
    split
    · simp
    · simp [List.map_map, Function.comp_def]

theorem children_zero (a : Ann) (e : Expr) :
    ∀ c ∈ Expr.children 0 false a e, c.2.2.2 = false → c.2.2.1 = 0 := by
  intro c hc hf
  unfold Expr.children at hc
  cases hb : e.bodyOp? with
  | none => rw [hb] at hc; simp at hc; obtain ⟨_, _, _, rfl⟩ := hc; rfl
  | some _ =>
    rw [hb] at hc
    simp only at hc
    split at hc
    · simp at hc; rcases hc with rfl | rfl
      · rfl
      · simp at hf
    · simp at hc; obtain ⟨_, _, _, rfl⟩ := hc; rfl

theorem occFuel_flag (n : Nat) : ∀ (F : Nat) (a : Ann) (e : Expr),
    ∀ o ∈ Expr.occFuel n F true a e, o.2.2.1 = true := by
  induction n with
  | zero => intro F a e o ho; simp [Expr.occFuel] at ho
  | succ n ih =>
    intro F a e o ho
    simp only [Expr.occFuel, List.mem_cons, List.mem_flatMap] at ho
    rcases ho with rfl | ⟨c, hc, ho⟩
    · rfl
    · have hcb : c.2.2.2 = true := by
        unfold Expr.children at hc
        cases hb : e.bodyOp? with
        | none => rw [hb] at hc; simp at hc; obtain ⟨_, _, _, rfl⟩ := hc; rfl
        | some _ =>
          rw [hb] at hc
          simp only at hc
          split at hc
          · simp at hc; rcases hc with rfl | rfl <;> rfl
          · simp at hc; obtain ⟨_, _, _, rfl⟩ := hc; rfl
      exact ih _ _ _ o (by rw [hcb] at ho; exact ho)

theorem occFuel_subst (n : Nat) : ∀ (F : Nat) (a : Ann) (e : Expr),
    Expr.occFuel n F false a e = (Expr.occFuel n 0 false a e).map (occSubst F) := by
  induction n with
  | zero => intro F a e; simp [Expr.occFuel]
  | succ n ih =>
    intro F a e
    simp only [Expr.occFuel, List.map_cons, List.map_flatMap]
    rw [children_subst F a e, List.flatMap_map]
    simp only [occSubst, Bool.false_eq_true, ↓reduceIte]
    congr 1
    apply List.flatMap_congr
    intro c hc
    by_cases hb : c.2.2.2 = true
    · simp only [hb, ↓reduceIte]
      symm
      refine (List.map_congr_left fun o ho => ?_).trans (List.map_id _)
      simp [occSubst, occFuel_flag n _ _ _ o ho]
    · have hb' : c.2.2.2 = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, ↓reduceIte]
      rw [ih, children_zero a e c hc hb']
end Lemma.Link

namespace Lemma.Link

open Lemma.Ir Classical

/-- The frames of an occurrence: its own in the body of a list operator, those of its scope
outside. -/
def occFrames (F : Nat) (o : Expr × Nat × Bool × Ann) : Nat := if o.2.2.1 then o.2.1 else F

/-- Whether an occurrence is an application of the definition `d`. -/
def appliesTo (d : Nat) (o : Expr × Nat × Bool × Ann) : Bool :=
  match o.1 with
  | .apply f _ _ => decide (f = d)
  | _ => false

theorem occ_subst (F : Nat) (a : Ann) (e : Expr) :
    Expr.occ F a e = (Expr.occ 0 a e).map (occSubst F) := by
  unfold Expr.occ
  exact occFuel_subst _ _ _ _

theorem occs_subst (A : Annotations) (d : Nat) (D : Definition) (F : Nat) :
    D.occs A d F = (D.occs A d 0).map (occSubst F) := by
  unfold Definition.occs
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro r _
  exact occ_subst _ _ _

theorem occSubst_frames (F : Nat) (o : Expr × Nat × Bool × Ann) : (occSubst F o).2.1 = occFrames F o := by
  unfold occSubst occFrames
  split <;> rfl

theorem occSubst_apply (d F : Nat) (o : Expr × Nat × Bool × Ann) :
    appliesTo d (occSubst F o) = appliesTo d o := by
  unfold occSubst
  split <;> rfl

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
      (if P.RequestRows A d then N else 0) := by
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
      have h1 : ((fun o : Expr × Nat × Bool × Ann => match o.1 with
          | .apply f _ _ => decide (f = d)
          | _ => false) ∘ occSubst F) = appliesTo d := by
        funext o; exact occSubst_apply d F o
      rw [h1]
      have h2 : ((fun x : Expr × Nat × Bool × Ann => x.2.1) ∘ occSubst F) = occFrames F := by
        funext o; exact occSubst_frames F o
      rw [h2]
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
