module
public import Proofs.BoundNodes

/-! The totals of the length bound (`CORE.md` 6.3), the part about the program only: the totals of the
arguments of the applications (`Program.argTotal`) as a sum over the occurrences of the roots, and that
a sum over occurrences of what depends on the expression and its evidence does not depend on the
number of frames. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

theorem sum_flatMap_nat {α β : Type} (l : List α) (f : α → List β) (g : β → Nat) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem sum_flatMap_id {α : Type} (l : List α) (f : α → List Nat) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem children_proj (b : Bool) (a : Ann) (e : Expr) (F F' : Nat) :
    (Expr.children F b a e).map (fun c => (c.1, c.2.1, c.2.2.2)) =
      (Expr.children F' b a e).map (fun c => (c.1, c.2.1, c.2.2.2)) := by
  unfold Expr.children
  split
  · split <;> simp_all
  · simp

/-- A sum over the occurrences of what depends on the expression and its evidence only does not
depend on the number of frames. -/
theorem occFuel_sum_indep (f : Expr → Ann → Nat) : ∀ (k : Nat) (e : Expr) (F F' : Nat) (b : Bool)
    (a : Ann), ((Expr.occFuel k F b a e).map fun o => f o.1 o.2.2.2).sum =
      ((Expr.occFuel k F' b a e).map fun o => f o.1 o.2.2.2).sum
  | 0, e, F, F', b, a => by simp [Expr.occFuel]
  | k + 1, e, F, F', b, a => by
    rw [Expr.occFuel_succ, Expr.occFuel_succ]
    simp only [List.map_cons, List.sum_cons]
    congr 1
    have h : ∀ (G : Nat), (((Expr.children G b a e).flatMap fun c =>
        Expr.occFuel k c.2.2.1 c.2.2.2 c.2.1 c.1).map (fun o => f o.1 o.2.2.2)).sum =
        ((Expr.children G b a e).map fun c => ((Expr.occFuel k 0 c.2.2.2 c.2.1 c.1).map
          fun o => f o.1 o.2.2.2).sum).sum := by
      intro G
      rw [sum_flatMap_nat]
      congr 1
      apply List.map_congr_left
      intro c _
      exact occFuel_sum_indep f k c.1 c.2.2.1 0 c.2.2.2 c.2.1
    rw [h F, h F']
    have hp := children_proj b a e F F'
    have h2 : ∀ (G : Nat), ((Expr.children G b a e).map fun c => ((Expr.occFuel k 0 c.2.2.2 c.2.1 c.1).map
          fun o => f o.1 o.2.2.2).sum) =
        ((Expr.children G b a e).map (fun c => (c.1, c.2.1, c.2.2.2))).map
          (fun q => ((Expr.occFuel k 0 q.2.2 q.2.1 q.1).map fun o => f o.1 o.2.2.2).sum) := by
      intro G
      simp [List.map_map, Function.comp_def]
    rw [h2 F, h2 F', hp]

/-- The sum, over the applications of `d`, of the totals of the arguments that bind `l`. -/
def appTe (d l : Nat) (e : Expr) (a : Ann) : Nat :=
  match e with
  | .apply f _ args =>
    if f = d then (((args.zip a.parts).filter fun q => q.1.1 = l).map (·.2.total)).sum else 0
  | _ => 0

theorem argTotal_filterMap (dd d l : Nat) (g : Expr × Nat × Bool × Ann →
      Option (Nat × Nat × List (Nat × Expr) × Bool × Ann))
    (hg : ∀ (o : Expr × Nat × Bool × Ann) f n args, o.1 = .apply f n args →
      g o = some (dd, f, args, o.2.2.1, o.2.2.2))
    (hg' : ∀ (o : Expr × Nat × Bool × Ann), (∀ f n args, o.1 ≠ .apply f n args) → g o = none)
    (L : List (Expr × Nat × Bool × Ann)) :
    ((((L.filterMap g).filter fun a => a.2.1 = d).map fun a =>
      (((a.2.2.1.zip a.2.2.2.2.parts).filter fun p => p.1.1 = l).map (·.2.total)).sum).sum) =
      (L.map fun o => appTe d l o.1 o.2.2.2).sum := by
  induction L with
  | nil => simp
  | cons o os ih =>
    rw [List.filterMap_cons]
    cases ho : o.1 with
    | apply f n args =>
      rw [hg o f n args ho]
      rw [List.filter_cons]
      by_cases hf : f = d
      · simp [hf, appTe, ho, ih]
      · simp [hf, appTe, ho, ih]
    | _ =>
      rw [hg' o (by intro f n args h; rw [ho] at h; cases h)]
      simp [appTe, ho, ih]

theorem argTotal_eq (P : Program) (A : Annotations) (d l : Nat) :
    P.argTotal A d l = ((P.definitions.zipIdx).map fun p => ((p.1.rootsOf A p.2).map fun ro =>
      ((Expr.occ 0 ro.2.2 ro.2.1).map fun o => appTe d l o.1 o.2.2.2).sum).sum).sum := by
  unfold Program.argTotal Program.applications
  rw [List.filter_flatMap, List.map_flatMap]
  generalize P.definitions.zipIdx = xs
  induction xs with
  | nil => simp
  | cons p ps ih =>
    rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
    congr 1
    rw [argTotal_filterMap p.2 d l _ (fun o f n args h => by simp [h]) (fun o h => by
      cases ho : o.1 with
      | apply f n args => exact absurd ho (h f n args)
      | _ => simp)]
    unfold Definition.occs Definition.roots
    rw [List.flatMap_map, List.map_flatMap, sum_flatMap_id]

end BoundProof

end Lemma.Ir
