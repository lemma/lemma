module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q24Args

/-! `plan::room` (`query_room`), `argument_counts` is `Room.argCnt`: the arguments that the walk of
every root folds (`FoldsN.step`) are the greatest counts of the arguments of the applications of
each definition, over the occurrences of `Room.occE` (the abstract environments of `Room.occWF`
are those of `Room.occEF`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) (A : Annotations) (N : Nat)

/-! ## Greatest counts -/

theorem cnt_sup_zero (x : Cnt) : Cnt.sup x Cnt.zero = x := by
  obtain ⟨_, _, _, _, _, _⟩ := x
  simp [Cnt.sup, Cnt.zero]

theorem cnt_zero_sup (x : Cnt) : Cnt.sup Cnt.zero x = x := by
  rw [cnt_sup_comm, cnt_sup_zero]

theorem supL_cons (x : Cnt) (xs : List Cnt) : Cnt.supL (x :: xs) = Cnt.sup x (Cnt.supL xs) := rfl

theorem supL_append (xs ys : List Cnt) :
    Cnt.supL (xs ++ ys) = Cnt.sup (Cnt.supL xs) (Cnt.supL ys) := by
  induction xs with
  | nil => simp [Cnt.supL, cnt_zero_sup]
  | cons x xs ih => rw [List.cons_append, supL_cons, supL_cons, ih, cnt_sup_assoc]

theorem supL_flatMap {α : Type} (L : List α) (h : α → List Cnt) :
    Cnt.supL (L.flatMap h) = Cnt.supL (L.map fun x => Cnt.supL (h x)) := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [List.flatMap_cons, supL_append, ih, List.map_cons, supL_cons]

/-! ## The arguments of one step -/

theorem argsFold_at (f : Nat → Nat → Cnt) (g : Nat) (Ls : List (Nat × Cnt)) (d l : Nat) :
    argsFold f g Ls d l =
      if g = d then Cnt.sup (f d l) (Cnt.supL ((Ls.filter fun p => p.1 = l).map (·.2)))
      else f d l := by
  induction Ls generalizing f with
  | nil =>
    show f d l = _
    by_cases h : g = d <;> simp [h, Cnt.supL, cnt_sup_zero]
  | cons p Ls ih =>
    show argsFold (supAt f g p.1 p.2) g Ls d l = _
    rw [ih]
    simp only [supAt]
    by_cases hgd : g = d
    · subst hgd
      by_cases hl : p.1 = l
      · subst hl
        simp [supL_cons, cnt_sup_assoc]
      · have hl' : ¬ l = p.1 := fun h => hl h.symm
        simp [hl, hl']
    · have hdg : ¬ d = g := fun h => hgd h.symm
      simp [hgd, hdg]

/-- An occurrence as `Room.occEF` lists it: its environment, its expression, its evidence. -/
def tri (o : Occ) : Env × Expr × Ann := (o.W, o.e, o.a)

/-- What an occurrence gives the argument `l` of `d` (the summand of `Room.argCnt`). -/
noncomputable def contrib (d l : Nat) (o : Env × Expr × Ann) : Cnt :=
  match o.2.1 with
  | .apply f _ args =>
    if f = d then
      Cnt.supL (((args.zip o.2.2.parts).filter fun x => x.1.1 = l).map fun x =>
        cnt P A N o.1 x.1.2 x.2)
    else Cnt.zero
  | _ => Cnt.zero

theorem step_args_at [policy : ReadPolicy P] (reg : Bool) (n : Nat) (M : Nat → Nat → Nat) (e1 mm : Nat) (X : FoldsN)
    (o : Occ) (d l : Nat) (hd : d < n) :
    (X.step P A N reg n M e1 mm o).args d l = Cnt.sup (X.args d l) (contrib P A N d l (tri o)) := by
  rw [step_args]
  unfold argsStep contrib tri
  cases he : o.e
  case apply g nm args =>
    simp only
    by_cases hg : g < n
    · simp only [hg, ↓reduceIte, argsFold_at, argList]
      by_cases hgd : g = d
      · subst hgd
        simp [List.filter_map, List.map_map, Function.comp_def]
      · simp [hgd, cnt_sup_zero]
    · have : ¬ g = d := by omega
      simp [hg, this, cnt_sup_zero]
  all_goals simp [cnt_sup_zero]

theorem stepL_args_at [policy : ReadPolicy P] (reg : Bool) (n : Nat) (M : Nat → Nat → Nat) (e1 mm : Nat) (d l : Nat)
    (hd : d < n) (L : List Occ) (X : FoldsN) :
    (stepL P A N reg n M e1 mm X L).args d l =
      Cnt.sup (X.args d l) (Cnt.supL (L.map fun o => contrib P A N d l (tri o))) := by
  induction L generalizing X with
  | nil => simp [stepL, Cnt.supL, cnt_sup_zero]
  | cons o L ih =>
    show (stepL P A N reg n M e1 mm (X.step P A N reg n M e1 mm o) L).args d l = _
    rw [ih, step_args_at P A N reg n M e1 mm X o d l hd, List.map_cons, supL_cons, cnt_sup_assoc]

/-! ## The occurrences of `occWF` are those of `occEF` -/

theorem occEF_body (k : Nat) (E : Env) (e : Expr) (a : Ann) {v : Expr × Expr} {l body : Expr}
    {al ab : Ann} (hb : e.bodyOp? = some v) (hp : e.parts = [l, body]) (ha : a.parts = [al, ab]) :
    occEF P A N (k + 1) E e a =
      (E, e, a) :: (occEF P A N k E l al ++ occEF P A N k (E.push (cnt P A N E l al)) body ab) := by
  simp only [occEF, hb, hp, ha]

theorem occEF_plain (k : Nat) (E : Env) (e : Expr) (a : Ann)
    (hne : ∀ v l body al ab, e.bodyOp? = some v → e.parts = [l, body] → a.parts = [al, ab] → False) :
    occEF P A N (k + 1) E e a =
      (E, e, a) :: (e.parts.zip a.parts).flatMap fun p => occEF P A N k E p.1 p.2 := by
  cases hb : e.bodyOp? with
  | none => simp only [occEF, hb]
  | some v =>
    simp only [occEF, hb]
    split
    · exfalso
      exact hne v _ _ _ _ hb ‹_› ‹_›
    · rfl

theorem occK_tri (reg : Bool) : ∀ (k : Nat) (o : Occ),
    (occK P A N reg k o).map tri = occEF P A N k o.W o.e o.a := by
  intro k
  induction k with
  | zero => intro o; rfl
  | succ k ih =>
    intro o
    rw [occK_succ, List.map_cons, List.map_flatMap]
    by_cases h : ∃ v l body al ab, o.e.bodyOp? = some v ∧ o.e.parts = [l, body] ∧
        o.a.parts = [al, ab]
    · obtain ⟨v, l, body, al, ab, hb, hp, ha⟩ := h
      rw [occEF_body P A N k o.W o.e o.a hb hp ha, kidOccs_body P A N reg o hb hp ha]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ih]
      rfl
    · have hne : ∀ v l body al ab, o.e.bodyOp? = some v → o.e.parts = [l, body] →
          o.a.parts = [al, ab] → False :=
        fun v l body al ab hb hp ha => h ⟨v, l, body, al, ab, hb, hp, ha⟩
      rw [occEF_plain P A N k o.W o.e o.a hne, kidOccs_plain P A N reg o hne, List.flatMap_map]
      simp only [ih]
      rfl

theorem occO_tri (reg : Bool) (E : Env) (d F : Nat) (x : Expr × Ann) :
    (occO P A N reg (rootO E d F x)).map tri = occE P A N E x.1 x.2 := by
  unfold occO occE
  exact occK_tri P A N reg _ _

theorem zipIdx_map_range {α β : Type} (l : List α) (f : α → Nat → β) (g : Nat → β)
    (h : ∀ i (hi : i < l.length), g i = f l[i] i) :
    l.zipIdx.map (fun p => f p.1 p.2) = (List.range l.length).map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range]
  rw [h i (by simpa using h1)]
  simp

/-- `Room.argCnt` is the greatest of what the occurrences of every root give. -/
theorem argCnt_eq (reg : Bool) (Mf : Nat → Nat → Cnt) (Fr : Nat → Nat) (d l : Nat) :
    argCnt P A N Mf d l = Cnt.supL ((occWG P A N reg (envG Mf Mf Mf) false Fr).map
      fun o => contrib P A N d l (tri o)) := by
  unfold occWG argCnt
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.map_flatMap, supL_flatMap]
  congr 1
  refine zipIdx_map_range P.definitions (fun D i => Cnt.supL ((D.roots A i).map fun r =>
    Cnt.supL ((occE P A N (envG Mf Mf Mf i) r.1 r.2).map (contrib P A N d l)))) _ ?_
  intro i hi
  unfold occDG
  rw [List.getElem?_eq_getElem hi]
  simp only [List.map_flatMap, supL_flatMap]
  congr 1
  apply List.map_congr_left
  intro x _
  have h := occO_tri P A N reg (envG Mf Mf Mf i) i (Fr i) x
  rw [show (fun o => contrib P A N d l (tri o)) = (contrib P A N d l) ∘ tri from rfl,
    ← List.map_map, h]

/-- `argument_counts`: `Room.argCnt` of the members `Mf` that `m` holds, at every definition (a
definition that is not one of the program has no row). -/
theorem argument_counts_spec [policy : ReadPolicy P] (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hin : BudgetInputs rp ra P A) (rows : U128) (hrows : rows.val = cl N)
    (m : Slice (alloc.vec.Vec (Usize × plan.room.Cnt))) (Mf : Nat → Nat → Cnt) (hm : TabRep m.val Mf)
    (hz : ∀ dd l, ((P.definitions[dd]?).bind (·.member l)).isSome ∨ Mf dd l = Cnt.zero)
    (sup : Slice (alloc.vec.Vec (Usize × U128)))
    (hsup : ∀ dd l, (mgetU sup.val dd l).val = cl (readSupply P A N dd l)) :
    plan.room.argument_counts rp ra rows m sup ⦃ r =>
      (∀ d < P.definitions.length, ∀ l, CntRep (tget r.val d l) (argCnt P A N Mf d l)) ∧
      r.val.length = P.definitions.length ∧ ArgsOk P r.val ⦄ := by
  have hdl : rp.definitions.val.length = P.definitions.length := hin.1.1.length_eq
  unfold plan.room.argument_counts
  step with most_keys_spec P rp hin.1 as ⟨keys, hkeys⟩
  step with new_folds_spec P (alloc.vec.Vec.len rp.definitions) as ⟨folds, hfolds⟩
  step with zeros_spec (alloc.vec.Vec.len rp.definitions) as ⟨v, hv⟩
  have hlen : (alloc.vec.Vec.len rp.definitions).val = P.definitions.length := by simp [hdl]
  rw [hlen] at hfolds hv
  let w : plan.room.Walk := ⟨rp, ra, rows, m, m, m, false, keys, 0#u128,
    alloc.vec.Vec.deref (alloc.vec.Vec.new (alloc.vec.Vec (Usize × U128))), 0#u128, sup⟩
  have hw : WalkRep ra P A N false (fun _ _ => 0) 0 0 w :=
    ⟨rfl, rfl, hkeys, by simp [w, cl_zero], by simp [w, cl_zero],
      fun dd l => by simp [w, mgetU, trow, rfind, alloc.vec.Vec.new, cl_zero], hsup⟩
  apply spec_bind (walk_all_spec P A N P.definitions.length (fun _ _ => 0) 0 0 w hin hw Mf Mf Mf hm hm
    (fun d _ l => hm d l) hrows (fun d dd l => (hz dd l).imp_right fun h => ⟨h, h⟩)
    (alloc.vec.Vec.deref v) (fun _ => 0) ?_ false folds FoldsN.zero hfolds)
  · rintro ⟨mem, folds1⟩ ⟨hF, -, -⟩
    refine (spec_ok _).mpr ⟨fun d hd l => ?_, hF.len, hF.ok⟩
    have h := hF.args d l
    rw [stepL_args_at P A N false _ _ _ _ d l hd] at h
    simp only [FoldsN.zero, cnt_zero_sup] at h
    rw [argCnt_eq P A N false Mf (fun _ => 0) d l]
    exact h
  · intro p hp
    refine ⟨0#u128, ?_, by simp [cl_zero]⟩
    simp [hv, hp]

end Lemma.Link.RoomQ
