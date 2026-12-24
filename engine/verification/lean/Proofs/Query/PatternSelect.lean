module
public import Proofs.Query.PatternBudget

@[expose] public section

namespace Lemma.Ir.PatternWitness.Work

def edgesPerPass (places : List Place) :=
  (places.map fun π => max 1 π.expr.parts.length).sum

theorem requires_size (f : Facts) (P : Program) (g : Place) (b : Bool)
    (has : Place → Bool) (π : Place) :
    (edges (f.requires P g b has π)).length ≤ max 1 π.expr.parts.length := by
  rcases π with ⟨Φ,e⟩
  unfold Facts.requires
  dsimp only
  split
  · simp [edges]
  · split
    · simp [edges,Expr.parts]
    · rename_i l _
      cases (P.definitions[Φ.instance.definition]?.bind (·.member l)) <;> simp [edges,Expr.parts]
    · split_ifs <;> simp [edges,Expr.parts]
    · simp [edges]

theorem edge_limit (f : Facts) (P : Program) (g : Place) (b : Bool)
    (has : Place → Bool) (places : List Place) :
    edgeCount (f.requires P g b has) places ≤ edgesPerPass places := by
  induction places with
  | nil => simp [edgeCount,edgesPerPass]
  | cons y ys ih =>
    simp only [edgeCount,List.flatMap_cons,List.length_append,edgesPerPass,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (requires_size _ _ _ _ _ _) ih

variable [DecidableEq Place]

def select (facts : Facts) (P : Program) (places guards : List Place) (π : Place) (p : Key) :
    Bool :=
  facts.viable π (facts.hits p) && (π :: guards).all fun g =>
    decide (π ∉ run (facts.requires P g false (facts.hits p)) places) ||
    decide (π ∉ run (facts.requires P g true (facts.hits p)) places)

variable {c : Ctx} {A : Annotations} {π g : Place} {es : List Entry}
  {guards : List Place} {facts : Facts} {p : Key}

theorem select_spec (ok : facts.Correct c A es (π :: guards))
    (law : TotalLaw c es) (entry : HasEntry es π) :
    select facts c.prog (es.map Entry.place) guards π p = true ↔
      PathActive c A π {g | g ∈ guards} p := by
  rw [← ok.retain law entry]
  simp only [select,Facts.retain,Bool.and_eq_true,List.all_eq_true]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro g
  apply forall_congr'
  intro active
  simp only [Bool.or_eq_true,decide_eq_true_eq,run_spec ok law active entry]

def traffic (f : Facts) (P : Program) (places : List Place) (p : Key) (pass : Place × Bool) :=
  let needs := f.requires P pass.1 pass.2 (f.hits p)
  notifications (reverseIndex needs places) places.length (start needs (fun _ => 0) places)

theorem traffic_bound (law : TotalLaw c es) (guards : List Place) :
    ((DecisionSchedule.passes π guards).map
      (traffic facts c.prog (es.map Entry.place) p)).sum ≤
      2 * (guards.length + 1) * edgesPerPass (es.map Entry.place) := by
  have bound : ∀ passes : List (Place × Bool),
      (passes.map (traffic facts c.prog (es.map Entry.place) p)).sum ≤
        passes.length * edgesPerPass (es.map Entry.place) := by
    intro passes
    induction passes with
    | nil => simp
    | cons h t ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih ((notifications_bound _ _ law.1.1).trans (edge_limit _ _ _ _ _ _))
  exact (bound _).trans (by rw [DecisionSchedule.pass_count])

end Lemma.Ir.PatternWitness.Work
