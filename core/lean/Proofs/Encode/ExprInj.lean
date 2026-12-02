module
public import Proofs.Encode.ExprFun

/-! `ExprRep` is injective on a table whose nodes are distinct: no two ids stand for one
expression. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

theorem opIr_inj {a b : ir.syntax.Op} (h : opIr a = opIr b) : a = b := by
  cases a <;> cases b <;> simp [opIr] at h ⊢

theorem directionIr_inj {a b : ir.syntax.Direction} (h : directionIr a = directionIr b) : a = b := by
  cases a <;> cases b <;> simp [directionIr] at h ⊢

theorem ids_inj {v w : alloc.vec.Vec Usize} (h : ids v = ids w) : v = w := by
  rw [vec_eq_iff]
  unfold ids at h
  exact List.map_injective_iff.mpr (fun x y h => (scalar_eq_iff x y).mpr h) h

theorem words_inj {v w : alloc.vec.Vec U32} (h : v.val.map (·.val) = w.val.map (·.val)) : v = w := by
  rw [vec_eq_iff]
  exact List.map_injective_iff.mpr (fun x y h => (scalar_eq_iff x y).mpr h) h

theorem usize_of_val {a b : Usize} (h : a.val = b.val) : a = b := (scalar_eq_iff a b).mpr h

theorem prim_inv {N : List ir.program.Node} {j : Nat} {op : Op} {es : List Expr}
    (h : ExprRep N j (.prim op es)) :
    ∃ (o : ir.syntax.Op) (v : alloc.vec.Vec Usize), opIr o = op ∧
      N[j]? = some (ir.program.Node.Prim o v) ∧ List.Forall₂ (ExprRep N) (ids v) es := by
  cases h
  exact ⟨_, _, rfl, ‹_›, ‹_›⟩

theorem sort_inv {N : List ir.program.Node} {j : Nat} {x y : Expr} {d : Direction}
    (h : ExprRep N j (.sort x y d)) :
    ∃ (o : ir.syntax.Direction) (a b : Usize), directionIr o = d ∧
      N[j]? = some (ir.program.Node.Sort a b o) ∧ ExprRep N a.val x ∧ ExprRep N b.val y := by
  cases h
  exact ⟨_, _, _, rfl, ‹_›, ‹_›, ‹_›⟩

theorem prim_step (N : List ir.program.Node) (hd : ∀ (i j : Nat) (n : ir.program.Node),
    N[i]? = some n → N[j]? = some n → i = j) {i : Nat} {o : ir.syntax.Op} {v : alloc.vec.Vec Usize}
    {es : List Expr} (h : N[i]? = some (ir.program.Node.Prim o v))
    (ihe : ∀ a', List.Forall₂ (ExprRep N) a' es → ids v = a') {j : Nat}
    (hj : ExprRep N j (.prim (opIr o) es)) : i = j := by
  obtain ⟨o', v', hop, hj', he'⟩ := prim_inv hj
  have h1 := ihe _ he'
  have h2 := opIr_inj hop
  subst h2
  have h3 := ids_inj h1
  subst h3
  exact hd i j _ h hj'

theorem sort_step (N : List ir.program.Node) (hd : ∀ (i j : Nat) (n : ir.program.Node),
    N[i]? = some n → N[j]? = some n → i = j) {i : Nat} {o : ir.syntax.Direction} {a b : Usize}
    {x y : Expr} (h : N[i]? = some (ir.program.Node.Sort a b o))
    (ihx : ∀ j, ExprRep N j x → a.val = j) (ihy : ∀ j, ExprRep N j y → b.val = j) {j : Nat}
    (hj : ExprRep N j (.sort x y (directionIr o))) : i = j := by
  obtain ⟨o', a', b', hop, hj', hx, hy⟩ := sort_inv hj
  have h2 := directionIr_inj hop
  subst h2
  have e1 := usize_of_val ((ihx _ hx))
  have e2 := usize_of_val ((ihy _ hy))
  subst e1 e2
  exact hd i j _ h hj'

theorem arg_eq {a b : ir.program.Argument} (h1 : a.label = b.label) (h2 : a.expr = b.expr) : a = b := by
  cases a; cases b; simp_all

theorem factor_eq {a b : ir.program.Factor} (h1 : a.instance = b.instance) (h2 : a.measure = b.measure)
    (h3 : a.unit = b.unit) (h4 : a.exponent = b.exponent) : a = b := by
  cases a; cases b; simp_all

theorem branch_eq {a b : ir.program.Branch} (h1 : a.condition = b.condition) (h2 : a.value = b.value) :
    a = b := by
  cases a; cases b; simp_all

macro "usz_close" : tactic => `(tactic| first
  | (apply usize_of_val; simp only [NatRep] at *; omega)
  | (apply usize_of_val; symm; apply_assumption; assumption)
  | (apply usize_of_val; apply_assumption; assumption)
  | (apply (iscalar_eq_iff _ _).mpr; simp only [IntRep] at *; omega))

macro "einj_close" : tactic => `(tactic| (
  all_goals try apply And.intro
  all_goals try apply And.intro
  all_goals try apply And.intro
  all_goals try apply And.intro
  all_goals try first
    | assumption
    | (apply usize_of_val; simp only [NatRep] at *; omega)
    | (apply usize_of_val; apply_assumption; assumption)
    | (apply usize_of_val; symm; apply_assumption; assumption)
    | (apply (iscalar_eq_iff _ _).mpr; simp only [IntRep] at *; omega)
    | (apply TyRep.inj <;> assumption)
    | (apply ElemRep.inj <;> assumption)
    | (apply SetRep.inj <;> assumption)
    | (apply words_inj; simp_all)
    | (apply Rational.Valid.unique <;> first | assumption | simp_all)
    | (apply Rational.Wf.unique <;> first | assumption | simp_all)
    | (apply (vec_eq_iff _ _).mpr; apply_assumption; assumption)
    | (apply ids_inj; apply_assumption; assumption)
    | (apply (vec_eq_iff _ _).mpr; symm; apply_assumption; assumption)
    | (apply ids_inj; symm; apply_assumption; assumption)
    | (symm; apply_assumption; assumption)
    | (apply_assumption; assumption)
    | ((first | apply arg_eq | apply factor_eq | apply branch_eq) <;> usz_close)
    | (congr 1 <;> first | apply_assumption | (symm; apply_assumption)) <;> assumption))

theorem exprRep_inj (N : List ir.program.Node) (hd : ∀ (i j : Nat) (n : ir.program.Node),
    N[i]? = some n → N[j]? = some n → i = j) :
    ∀ i e, ExprRep N i e → ∀ j, ExprRep N j e → i = j := by
  intro i e h
  refine ExprRep.rec
    (motive_1 := fun i e _ => ∀ j, ExprRep N j e → i = j)
    (motive_2 := fun a b _ => ∀ a', ArgsRep N a' b → a = a')
    (motive_3 := fun a b _ => ∀ a', FactorsRep N a' b → a = a')
    (motive_4 := fun a b _ => ∀ a', BranchesRep N a' b → a = a')
    (motive_5 := fun a b _ => ∀ a', List.Forall₂ (ExprRep N) a' b → a = a')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;>
    first
    | (intros; exact prim_step N hd (by assumption) (by assumption) (by assumption))
    | (intros; exact sort_step N hd (by assumption) (by assumption) (by assumption) (by assumption))
    | (intros; cases_lastE; (try (show @Eq ℕ _ _; refine hd _ _ _ (by assumption) ?_)); clear hd; simp_all; einj_close)

end Lemma.Link.Encode
