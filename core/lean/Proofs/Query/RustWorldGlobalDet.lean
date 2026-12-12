module
public import Proofs.Encode.ExprFun
public import Specification.Link.Heap

/-! Part C9d of goal 5: a cell of the heap stands for one thing. `ValueRep`, `ThunkRep`,
`InstanceRep`, `FrameRep`, `InstArgsRep` and `RowsRep` are functional (`instanceRep_functional`):
the global walk names an instance by its cell, and two facts about one cell are about one
instance. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.QueryWorld

open Lemma.Ir Lemma.Link.Encode

theorem segRep_fun {s : eval.heap.Seg} {g g' : Segment} (h : SegRep s g) (h' : SegRep s g') :
    g = g' := by
  cases s <;> cases g <;> cases g' <;> simp only [SegRep] at h h' <;>
    exact congrArg _ (natRep_fun' h h')

theorem pathRep_fun {heap : eval.heap.Heap} {i : Nat} {k : Key} (h : PathRep heap i k) :
    ∀ {k'}, PathRep heap i k' → k = k' := by
  induction h with
  | nil hc =>
    intro k' h'
    cases h' with
    | nil => rfl
    | push hc' => rw [hc] at hc'; cases hc'
  | push hc hp hs ih =>
    intro k' h'
    cases h' with
    | nil hc' => rw [hc] at hc'; cases hc'
    | push hc' hp' hs' =>
      rw [hc] at hc'
      simp only [Option.some.injEq, eval.heap.Cell.PathPush.injEq] at hc'
      obtain ⟨rfl, rfl⟩ := hc'
      rw [ih hp', segRep_fun hs hs']

theorem numberRep_fun {heap : eval.heap.Heap} {x : eval.heap.Number}
    {r r' : math.rationals.Rational} (h : NumberRep heap x r) (h' : NumberRep heap x r') :
    r = r' := by
  cases x with
  | Small a => simp only [NumberRep] at h h'; rw [h, h']
  | Large neg s n =>
    obtain ⟨p, rfl, h1, -, -, h4, h5⟩ := h
    obtain ⟨p', rfl, h1', -, -, h4', h5'⟩ := h'
    obtain ⟨ng, ⟨nl⟩, ⟨dl⟩⟩ := p
    obtain ⟨ng', ⟨nl'⟩, ⟨dl'⟩⟩ := p'
    simp only at h1 h4 h5 h1' h4' h5'
    have e1 : nl = nl' := alloc.vec.Vec.ext _ _ (h4.trans h4'.symm)
    have e2 : dl = dl' := alloc.vec.Vec.ext _ _ (h5.trans h5'.symm)
    rw [e1, e2, h1, h1']

theorem cellMeasRep_fun {heap : eval.heap.Heap} {m : eval.heap.Measure} {n n' : Meas}
    (h : CellMeasRep heap m n) (h' : CellMeasRep heap m n') : n = n' := by
  cases m <;> cases n <;> cases n' <;> simp only [CellMeasRep] at h h' <;> try rfl
  · rename_i d d'
    congr 1
    ext x
    rw [h.2.2.2 x, h'.2.2.2 x]

theorem optNatRep_fun {o : Option Usize} {a b : Option Nat} (h : OptNatRep o a)
    (h' : OptNatRep o b) : a = b := by
  cases o <;> cases a <;> cases b <;> simp only [OptNatRep] at h h' <;> try rfl
  · exact congrArg _ (natRep_fun' h h')

open Lean Elab Tactic Meta in
macro "hfun_close" : tactic => `(tactic| (
  repeat (any_goals (refine And.intro ?_ ?_))
  all_goals first
    | rfl
    | assumption
    | (apply natRep_fun' <;> assumption)
    | (apply optNatRep_fun <;> assumption)
    | (apply pathRep_fun <;> assumption)
    | (apply cellMeasRep_fun <;> assumption)
    | (apply exprRep_functional <;> assumption)
    | (subst_vars; rfl)
    | (subst_vars; congr 1; apply numberRep_fun <;> assumption)
    | (apply_assumption; assumption)
    | (apply_assumption; apply_assumption; assumption)
    | (exact (Frame.mk.inj (by apply_assumption; assumption)).2.1)))

open Lean Elab Tactic Meta in
/-- Case analysis on the last hypothesis. -/
elab "cases_lastH" : tactic => do
  let g ← getMainGoal
  let decl := (← g.getDecl).lctx.lastDecl.get!
  let subgoals ← g.cases decl.fvarId
  replaceMainGoal (subgoals.map (·.mvarId)).toList

/-- **A cell stands for one instance** (and one value, thunk, frame: the motives of the mutual
induction). -/
theorem instanceRep_functional (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    ∀ i I, InstanceRep nodes heap i I → ∀ I', InstanceRep nodes heap i I' → I = I' := by
  intro i I h
  refine InstanceRep.rec
    (motive_1 := fun i v _ => ∀ v', ValueRep nodes heap i v' → v = v')
    (motive_2 := fun i t _ => ∀ t', ThunkRep nodes heap i t' → t = t')
    (motive_3 := fun i I _ => ∀ I', InstanceRep nodes heap i I' → I = I')
    (motive_4 := fun i Φ _ => ∀ Φ', FrameRep nodes heap i Φ' → Φ = Φ')
    (motive_5 := fun a b _ => ∀ b', InstArgsRep nodes heap a b' → b = b')
    (motive_6 := fun vs a b _ => ∀ b', RowsRep nodes heap vs a b' → b = b')
    (motive_7 := fun a b _ => ∀ b', List.Forall₂ (ThunkRep nodes heap) a b' → b = b')
    (motive_8 := fun a b _ => ∀ b', List.Forall₂ (ValueRep nodes heap) a b' → b = b')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;>
    intros <;> cases_lastH <;> simp_all <;> hfun_close

end Lemma.Link.QueryWorld
