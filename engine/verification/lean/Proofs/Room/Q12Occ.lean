module
public import Proofs.Room.Q11Fold

/-! `plan::room` (`query_room`), the occurrences that `walk_root` folds: the children of an
occurrence of `Room.occWF` (`kidOccs`), the occurrences of an occurrence at enough fuel (`occO`),
and the fold of `FoldsN.step` over a list, which does not depend on the order of the list: the Rust
folds the occurrences after their children, `occWF` lists them before. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) (A : Annotations) (N : Nat) (reg : Bool)

/-- The body of a list operator has its operand pushed: the expression has an operand and a body,
and the evidence two parts (`pushes`). -/
def pushesL (e : Expr) (a : Ann) : Bool := e.bodyOp?.isSome && a.parts.length == 2

/-- The children of an occurrence, as `Room.occWF` makes them. -/
noncomputable def kidOccs (o : Occ) : List Occ :=
  match o.e.bodyOp?, o.e.parts, o.a.parts with
  | some _, [l, body], [al, ab] =>
    let m := len al + 1
    let el := (cnt P A N o.W l al).el
    let t := o.F * el
    let Fb := if reg then o.F * m else al.total + o.F
    let xs' := (⟨o.F, t⟩ : Abs) :: o.abs.map fun x => (⟨x.a * m, x.t * m⟩ : Abs)
    [⟨o.d, o.W, o.C, l, al, o.F, o.abs, false⟩,
      ⟨o.d, o.W.push (cnt P A N o.W l al), o.C.push (cntB P A N true o.C l al), body, ab, Fb, xs',
        (o.e matches .map _ _)⟩]
  | _, ps, qs => (ps.zip qs).map fun p => ⟨o.d, o.W, o.C, p.1, p.2, o.F, o.abs, (o.e matches .list _ _)⟩

/-- `Room.occWF` at the fuel `k` of an occurrence. -/
noncomputable def occK (k : Nat) (o : Occ) : List Occ :=
  occWF P A N reg k o.d o.W o.C o.abs o.prod o.F o.e o.a

theorem kidOccs_plain (o : Occ)
    (h : ∀ val l body al ab, o.e.bodyOp? = some val → o.e.parts = [l, body] → o.a.parts = [al, ab] →
      False) :
    kidOccs P A N reg o = (o.e.parts.zip o.a.parts).map fun p =>
      ⟨o.d, o.W, o.C, p.1, p.2, o.F, o.abs, (o.e matches .list _ _)⟩ := by
  unfold kidOccs
  split
  · rename_i h1 h2 h3
    exact (h _ _ _ _ _ h1 h2 h3).elim
  · rfl

theorem kidOccs_body (o : Occ) {val : Expr × Expr} {l body : Expr} {al ab : Ann}
    (h1 : o.e.bodyOp? = some val) (h2 : o.e.parts = [l, body]) (h3 : o.a.parts = [al, ab]) :
    kidOccs P A N reg o =
      [⟨o.d, o.W, o.C, l, al, o.F, o.abs, false⟩,
        ⟨o.d, o.W.push (cnt P A N o.W l al), o.C.push (cntB P A N true o.C l al), body, ab,
          if reg then o.F * (len al + 1) else al.total + o.F,
          (⟨o.F, o.F * (cnt P A N o.W l al).el⟩ : Abs) ::
            o.abs.map fun x => (⟨x.a * (len al + 1), x.t * (len al + 1)⟩ : Abs),
          (o.e matches .map _ _)⟩] := by
  unfold kidOccs
  split
  · rename_i h1' h2' h3'
    rw [h2] at h2'
    rw [h3] at h3'
    simp only [List.cons.injEq, and_true] at h2' h3'
    obtain ⟨rfl, rfl⟩ := h2'
    obtain ⟨rfl, rfl⟩ := h3'
    rfl
  · rename_i hne
    exact (hne _ _ _ _ _ h1 h2 h3).elim

theorem occK_succ (k : Nat) (o : Occ) :
    occK P A N reg (k + 1) o = o :: (kidOccs P A N reg o).flatMap (occK P A N reg k) := by
  obtain ⟨d, W, C, e, a, F, xs, pr⟩ := o
  unfold occK
  simp only [occWF]
  congr 1
  split
  · rename_i h1 h2 h3
    rw [kidOccs_body P A N reg _ h1 h2 h3]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    cases e <;> rfl
  · rename_i hne
    rw [kidOccs_plain P A N reg _ hne, List.flatMap_map]
    cases e <;> rfl

theorem kidOccs_mem {o c : Occ} (h : c ∈ kidOccs P A N reg o) : c.e ∈ o.e.parts := by
  unfold kidOccs at h
  split at h
  · rename_i l body al ab _ hp _
    rw [hp]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact (List.of_mem_zip hp).1

theorem occK_fuel : ∀ (k k' : Nat) (o : Occ), SizeOf.sizeOf o.e < k → SizeOf.sizeOf o.e < k' →
    occK P A N reg k o = occK P A N reg k' o := by
  intro k
  induction k with
  | zero => intro k' o h; omega
  | succ k ih =>
    intro k' o _ h'
    obtain ⟨k', rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
    rw [occK_succ, occK_succ]
    congr 1
    apply List.flatMap_congr
    intro c hc
    have := Expr.sizeOf_lt_of_mem_parts (kidOccs_mem P A N reg hc)
    exact ih k' c (by omega) (by omega)

/-- The occurrences of an occurrence and of its parts (`Room.occWF` at the fuel of its size). -/
noncomputable def occO (o : Occ) : List Occ := occK P A N reg (SizeOf.sizeOf o.e + 1) o

theorem occO_eq (o : Occ) :
    occO P A N reg o = o :: (kidOccs P A N reg o).flatMap (occO P A N reg) := by
  unfold occO
  rw [occK_succ]
  congr 1
  apply List.flatMap_congr
  intro c hc
  have := Expr.sizeOf_lt_of_mem_parts (kidOccs_mem P A N reg hc)
  exact occK_fuel P A N reg _ _ c (by omega) (by omega)

/-! ## The fold does not depend on the order -/

theorem cnt_sup_comm (x y : Cnt) : Cnt.sup x y = Cnt.sup y x := by
  simp only [Cnt.sup, max_comm]

theorem cnt_sup_assoc (x y z : Cnt) : Cnt.sup (Cnt.sup x y) z = Cnt.sup x (Cnt.sup y z) := by
  simp only [Cnt.sup, max_assoc]

theorem supAt_comm (f : Nat → Nat → Cnt) (d l d' l' : Nat) (C C' : Cnt) :
    supAt (supAt f d l C) d' l' C' = supAt (supAt f d' l' C') d l C := by
  funext dd ll
  simp only [supAt]
  by_cases h1 : dd = d ∧ ll = l <;> by_cases h2 : dd = d' ∧ ll = l'
  · obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨h3, h4⟩ := h2
    subst h3 h4
    simp only [and_self, ↓reduceIte]
    cases f dd ll; cases C; cases C'
    simp only [Cnt.sup, Cnt.mk.injEq]
    omega
  · obtain ⟨rfl, rfl⟩ := h1
    simp [h2]
  · obtain ⟨rfl, rfl⟩ := h2
    simp [h1]
  · simp [h1, h2]

theorem supAt_argsFold (f : Nat → Nat → Cnt) (g : Nat) (L : List (Nat × Cnt)) (d l : Nat) (C : Cnt) :
    supAt (argsFold f g L) d l C = argsFold (supAt f d l C) g L := by
  induction L generalizing f with
  | nil => rfl
  | cons p L ih =>
    simp only [argsFold, List.foldl_cons] at ih ⊢
    rw [ih, supAt_comm]

theorem argsFold_comm (f : Nat → Nat → Cnt) (g g' : Nat) (L L' : List (Nat × Cnt)) :
    argsFold (argsFold f g L) g' L' = argsFold (argsFold f g' L') g L := by
  induction L' generalizing f with
  | nil => rfl
  | cons p L' ih =>
    show argsFold (supAt (argsFold f g L) g' p.1 p.2) g' L' =
      argsFold (argsFold (supAt f g' p.1 p.2) g' L') g L
    rw [supAt_argsFold, ih]

/-- The arguments that `FoldsN.step` raises for an occurrence. -/
noncomputable def argsStep (n : Nat) (o : Occ) (f : Nat → Nat → Cnt) : Nat → Nat → Cnt :=
  match o.e with
  | .apply g _ args => if g < n then argsFold f g (argList P A N o args) else f
  | _ => f

theorem argsStep_comm (n : Nat) (o o' : Occ) (f : Nat → Nat → Cnt) :
    argsStep P A N n o (argsStep P A N n o' f) = argsStep P A N n o' (argsStep P A N n o f) := by
  unfold argsStep
  split <;> split <;> (try split) <;> (try split) <;> first | rfl | exact argsFold_comm _ _ _ _ _

variable [policy : ReadPolicy P]

theorem step_args (n : Nat) (M : Nat → Nat → Nat) (e1 mm : Nat) (X : FoldsN) (o : Occ) :
    (X.step P A N reg n M e1 mm o).args = argsStep P A N n o X.args := by
  unfold FoldsN.step argsStep
  rfl

theorem step_comm (n : Nat) (M : Nat → Nat → Nat) (e1 mm : Nat) (X : FoldsN) (o o' : Occ) :
    (X.step P A N reg n M e1 mm o).step P A N reg n M e1 mm o' =
      (X.step P A N reg n M e1 mm o').step P A N reg n M e1 mm o := by
  have hargs := argsStep_comm P A N n o' o X.args
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := X
  unfold FoldsN.step
  dsimp only at hargs ⊢
  congr 1
  all_goals (cases reg <;> (try simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true,
    Bool.not_false, Bool.true_and, Bool.false_and]) <;> (try split) <;> (try split) <;> omega)

/-- The fold of the steps over a list of occurrences. -/
noncomputable def stepL (n : Nat) (M : Nat → Nat → Nat) (e1 mm : Nat) (X : FoldsN) (L : List Occ) :
    FoldsN :=
  L.foldl (fun Y o => Y.step P A N reg n M e1 mm o) X

theorem stepL_perm (n : Nat) (M : Nat → Nat → Nat) (e1 mm : Nat) (X : FoldsN) {L L' : List Occ}
    (h : L.Perm L') : stepL P A N reg n M e1 mm X L = stepL P A N reg n M e1 mm X L' := by
  unfold stepL
  have : RightCommutative (fun (Y : FoldsN) (o : Occ) => Y.step P A N reg n M e1 mm o) :=
    ⟨fun Y o o' => step_comm P A N reg n M e1 mm Y o o'⟩
  exact h.foldl_eq X

theorem stepL_append (n : Nat) (M : Nat → Nat → Nat) (e1 mm : Nat) (X : FoldsN) (L L' : List Occ) :
    stepL P A N reg n M e1 mm X (L ++ L') =
      stepL P A N reg n M e1 mm (stepL P A N reg n M e1 mm X L) L' := by
  unfold stepL
  rw [List.foldl_append]

theorem stepL_concat (n : Nat) (M : Nat → Nat → Nat) (e1 mm : Nat) (X : FoldsN) (L : List Occ)
    (o : Occ) : stepL P A N reg n M e1 mm X (L ++ [o]) =
      (stepL P A N reg n M e1 mm X L).step P A N reg n M e1 mm o := by
  rw [stepL_append]
  rfl

end Lemma.Link.RoomQ
