module
public import Specification.Ir.Room

/-! The room of the query, obligation O1 (t2.md R2.3): the frames of the occurrences of `Room.occs`
and the size places are those of `Program.bound`. The walk `occWF` without regions (`reg = false`)
gives a body `al.total + F` frames, as `Expr.children` does. -/

@[expose] public section

namespace Lemma.Ir

namespace Room

theorem sum_flatMap_nat {α : Type} (l : List α) (f : α → List Nat) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- The frames of the occurrences of the walk without regions are those of `Expr.occFuel`. -/
theorem occWF_frames (P : Program) (A : Annotations) (N : Nat) :
    ∀ (k d : Nat) (W C : Env) (xs : List Abs) (pr : Bool) (F : Nat) (e : Expr) (a : Ann) (b : Bool),
      ((occWF P A N false k d W C xs pr F e a).map (·.F)).sum =
        ((Expr.occFuel k F b a e).map (·.2.1)).sum := by
  intro k
  induction k with
  | zero => intro d W C xs pr F e a b; simp [occWF, Expr.occFuel]
  | succ k ih =>
    intro d W C xs pr F e a b
    have key : ∀ (pr' : Bool) (ps : List Expr) (as : List Ann),
        (((ps.zip as).flatMap fun p => occWF P A N false k d W C xs pr' F p.1 p.2).map
            (·.F)).sum =
          ((((ps.zip as).map fun p => (p.1, p.2, F, b)).flatMap fun c =>
            Expr.occFuel k c.2.2.1 c.2.2.2 c.2.1 c.1).map (·.2.1)).sum := by
      intro pr' ps as
      simp only [List.map_flatMap, sum_flatMap_nat, List.flatMap_map]
      congr 1
      apply List.map_congr_left
      intro p _
      exact ih d W C xs _ F p.1 p.2 b
    simp only [occWF, Expr.occFuel, List.map_cons, List.sum_cons, Expr.children]
    congr 1
    cases hbo : e.bodyOp? with
    | none => exact key _ _ _
    | some x =>
      simp only
      rcases hp : e.parts with _ | ⟨l, _ | ⟨body, _ | ⟨_, _⟩⟩⟩ <;>
        rcases ha : a.parts with _ | ⟨al, _ | ⟨ab, _ | ⟨_, _⟩⟩⟩ <;>
        first
        | exact key _ _ _
        | (simp only [List.map_append, List.sum_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
           rw [ih d W C xs false F l al b, ih d _ _ _ _ _ body ab true]
           simp)

/-- The frames of the occurrences of a definition's roots with `F` frames each. -/
theorem occD_frames (P : Program) (A : Annotations) (N d F : Nat) (D : Definition)
    (hD : P.definitions[d]? = some D) :
    ((occD P A N false d F).map (·.F)).sum =
      ((D.roots A d).map fun r => ((Expr.occ F r.2 r.1).map (·.2.1)).sum).sum := by
  simp only [occD, hD, List.map_flatMap, sum_flatMap_nat, Expr.occ]
  congr 1
  apply List.map_congr_left
  intro r _
  exact occWF_frames P A N _ d _ _ [] false F r.1 r.2 false

theorem sum_range_zipIdx {α : Type} (L : List α) (g : Nat → Nat) (f : α → Nat → Nat)
    (hg : ∀ d (h : d < L.length), g d = f L[d] d) :
    ((List.range L.length).map g).sum = (L.zipIdx.map fun p => f p.1 p.2).sum := by
  congr 1
  apply List.ext_getElem?
  intro i
  by_cases h : i < L.length
  · simp [h, hg i h]
  · simp [h]

/-- **O1** (t2.md R2.3): the frames of the walk are those of the bound. -/
theorem occs_frames (P : Program) (A : Annotations) (N : Nat) :
    ((Room.occs P A N).map (·.F)).sum + Room.sized P (P.framesOf A N) = P.bound A N := by
  simp only [Room.occs, occW, Room.sized, Program.bound, List.map_flatMap, sum_flatMap_nat]
  congr 1
  refine sum_range_zipIdx _ _
    (fun (D : Definition) d => ((D.roots A d).map fun r => ((Expr.occ (P.framesOf A N d) r.2 r.1).map (·.2.1)).sum).sum) ?_
  intro d h
  exact occD_frames P A N d _ _ (List.getElem?_eq_getElem h)

end Room

end Lemma.Ir
