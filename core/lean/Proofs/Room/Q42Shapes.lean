module
public import Proofs.Room.Q41RegSpec

/-! `plan::room` (`query_room`), the shapes of `regions` against the Lean: the weights of the
applications (`wSum_cl`) and the products (`prods_cl`) of the occurrences of a definition with one
frame, and the walk of a region skips only definitions whose places are all empty
(`occWG_skip_sum`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) (A : Annotations) (N : Nat)

theorem range_idx_map {α β : Type} (l : List α) (K : Option α → β) :
    (List.range l.length).map (fun i => K l[i]?) = l.map fun x => K (some x) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [List.getElem?_eq_getElem h1]

/-- The weights of the Rust: its saturated values. -/
def wtR (sh : List plan.room.Shape) (p i : Nat) : Nat := (((appsAt sh p)[i]?).map (·.2.val)).getD 0

theorem appF_sum (g : Nat) (V : List Occ) :
    ((V.filterMap appF).map fun x => if x.1 = g then x.2 else 0).sum = (V.map (appW g)).sum := by
  induction V with
  | nil => rfl
  | cons o V ih =>
    rw [List.filterMap_cons, List.map_cons, List.sum_cons, ← ih]
    unfold appF appW
    cases o.e <;> simp

theorem prodF_sum (V : List Occ) : (V.filterMap prodF).sum = (V.map prodW).sum := by
  induction V with
  | nil => rfl
  | cons o V ih =>
    rw [List.filterMap_cons, List.map_cons, List.sum_cons, ← ih]
    unfold prodF prodW
    cases o.prod <;> simp

theorem cl_sum_map_cl {α : Type} (l : List α) (f : α → Nat) :
    cl (l.map fun x => cl (f x)).sum = cl (l.map f).sum :=
  cl_sum_congr l _ _ fun x _ => cl_cl (f x)

/-- The weights of the applications of a shape saturate as those of the occurrences. -/
theorem wSum_cl (sh : List plan.room.Shape) (p : Nat) (T : List Occ)
    (apps : alloc.vec.Vec (Usize × U128)) (prods : alloc.vec.Vec U128)
    (h : ShPost T (apps, prods)) (hap : appsAt sh p = apps.val) (g : Nat) :
    cl (wSum sh (wtR sh) p g) = cl ((T.map (appW g)).sum) := by
  obtain ⟨V, hV, ha, -⟩ := h
  unfold wSum wtR
  rw [hap]
  have e1 := range_idx_map apps.val
    (fun o => if (o.map (·.1.val)) = some g then (o.map (·.2.val)).getD 0 else 0)
  rw [e1]
  have e2 : (apps.val.map fun x =>
      if (some x).map (·.1.val) = some g then ((some x).map (·.2.val)).getD 0 else 0) =
      ((apps.val.map fun x => (x.1.val, x.2.val)).map fun y => if y.1 = g then y.2 else 0) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    simp
  rw [e2, ha, List.map_map]
  have e3 := cl_sum_map_cl (V.filterMap appF) (fun x => if x.1 = g then x.2 else 0)
  rw [show ((fun y : Nat × Nat => if y.1 = g then y.2 else 0) ∘ fun x : Nat × Nat => (x.1, cl x.2)) =
      fun x => cl (if x.1 = g then x.2 else 0) by
    funext x; simp only [Function.comp]; split_ifs <;> simp [cl_zero]]
  rw [e3, appF_sum, (hV.map (appW g)).sum_eq]

/-- The products of a shape saturate as those of the occurrences. -/
theorem prods_cl (T : List Occ) (apps : alloc.vec.Vec (Usize × U128))
    (prods : alloc.vec.Vec U128) (h : ShPost T (apps, prods)) :
    cl (prods.val.map (·.val)).sum = cl ((T.map prodW).sum) := by
  obtain ⟨V, hV, -, hp⟩ := h
  rw [show prods.val.map (·.val) = (V.filterMap prodF).map cl from hp]
  have e := cl_sum_map_cl (V.filterMap prodF) id
  rw [List.map_id] at e
  rw [show (V.filterMap prodF).map cl = (V.filterMap prodF).map (fun x => cl (id x)) from rfl, e,
    prodF_sum, (hV.map prodW).sum_eq]

theorem wtR_rep (sh : List plan.room.Shape) (hcl : ∀ p (x : Usize × U128), x ∈ appsAt sh p →
    x.2.val ≤ planCap) : WtRep sh (wtR sh) := by
  intro p i x hx
  unfold wtR
  rw [hx]
  simp only [Option.map_some, Option.getD_some]
  exact (cl_of_le (hcl p x (List.mem_of_getElem? hx))).symm

theorem rootO_noFrames (E : Env) (d : Nat) (x : Expr × Ann) : NoFrames (rootO E d 0 x) := by
  unfold NoFrames rootO
  simp

/-- The walk of a region skips only definitions whose places are all empty. -/
theorem occWG_skip_sum (E : Nat → Env) (Fr : Nat → Nat) (f : Occ → Nat)
    (hf : ∀ o, NoFrames o → f o = 0) :
    ((occWG P A N true E true Fr).map f).sum = ((occWG P A N true E false Fr).map f).sum := by
  unfold occWG
  rw [List.map_flatMap, List.map_flatMap, sum_flatMap', sum_flatMap']
  congr 1
  apply List.map_congr_left
  intro d _
  by_cases hz : Fr d = 0
  · simp only [Bool.true_and, hz, beq_self_eq_true, ↓reduceIte, Bool.false_and,
      Bool.false_eq_true, List.map_nil, List.sum_nil]
    unfold occDG
    cases P.definitions[d]? with
    | none => rfl
    | some D =>
      simp only
      rw [List.map_flatMap, sum_flatMap']
      symm
      apply List.sum_eq_zero
      intro s hs
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hs
      apply List.sum_eq_zero
      intro t ht
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ht
      apply hf
      unfold occO at ho
      exact occK_noFrames P A N _ _ (rootO_noFrames (E d) d x) o ho
  · have : (Fr d == 0) = false := by simp [hz]
    simp [this]

end Lemma.Link.RoomQ
