module
public import Proofs.Encode.IntakeStack
public import Proofs.Encode.IntakeOcc

/-! The nodes reachable outside bodies are the expressions reachable outside bodies. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

theorem argsRep_forall₂ {nodes : List ir.program.Node} {args : List ir.program.Argument}
    {ars : List (Nat × Expr)} (h : ArgsRep nodes args ars) :
    List.Forall₂ (fun j p => ExprRep nodes j p) (args.map (·.expr.val)) (ars.map (·.2)) := by
  induction args generalizing ars with
  | nil => cases h; exact .nil
  | cons a xs ih => cases h with
    | cons hl he hr => exact .cons he (ih hr)

theorem factorsRep_forall₂ {nodes : List ir.program.Node} {fs : List ir.program.Factor}
    {fl : List (Expr × Nat × Nat × Int)} (h : FactorsRep nodes fs fl) :
    List.Forall₂ (fun j p => ExprRep nodes j p) (fs.map (·.instance.val)) (fl.map (·.1)) := by
  induction fs generalizing fl with
  | nil => cases h; exact .nil
  | cons a xs ih => cases h with
    | cons he _ _ _ hr => exact .cons he (ih hr)

theorem branchesRep_forall₂ {nodes : List ir.program.Node} {bs : List ir.program.Branch}
    {bl : List (Expr × Expr)} (h : BranchesRep nodes bs bl) :
    List.Forall₂ (fun j p => ExprRep nodes j p)
      (bs.flatMap fun b => [b.condition.val, b.value.val]) (bl.flatMap fun b => [b.1, b.2]) := by
  induction bs generalizing bl with
  | nil => cases h; exact .nil
  | cons a xs ih => cases h with
    | cons hc hv hr => exact .cons hc (.cons hv (ih hr))

/-- What `partsOutside` of the node of an expression is. -/
theorem exprRep_partsOutside {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (h : ExprRep nodes i e) : ∃ n, nodes[i]? = some n ∧
    (e.bodyOp? = none → List.Forall₂ (fun j p => ExprRep nodes j p) (partsOutside n) e.parts) ∧
    (∀ l b, e.bodyOp? = some (l, b) → ∃ j, partsOutside n = [j] ∧ ExprRep nodes j l) := by
  cases h with
  | boolean hn | number hn _ _ | text hn _ | givenNone hn _ | self hn | «name» hn _ | binder hn _
  | sizeOf hn _ _ =>
    refine ⟨_, hn, fun _ => ?_, fun l b hb => ?_⟩ <;> simp_all [partsOutside, Expr.parts, Expr.bodyOp?]
  | givenSome hn _ he =>
    refine ⟨_, hn, fun _ => ?_, fun l b hb => ?_⟩
    · simpa [partsOutside, Expr.parts] using List.Forall₂.cons he .nil
    · simp [Expr.bodyOp?] at hb
  | project hn he _ _ _ =>
    refine ⟨_, hn, fun _ => ?_, fun l b hb => ?_⟩
    · simpa [partsOutside, Expr.parts] using List.Forall₂.cons he .nil
    · simp [Expr.bodyOp?] at hb
  | apply hn _ _ ha =>
    refine ⟨_, hn, fun _ => ?_, fun l b hb => ?_⟩
    · simpa [partsOutside, Expr.parts] using argsRep_forall₂ ha
    · simp [Expr.bodyOp?] at hb
  | unit hn hf =>
    refine ⟨_, hn, fun _ => ?_, fun l b hb => ?_⟩
    · simpa [partsOutside, Expr.parts] using factorsRep_forall₂ hf
    · simp [Expr.bodyOp?] at hb
  | prim hn he | and hn he | or hn he | violate hn _ he _ | list hn he _ =>
    refine ⟨_, hn, fun _ => ?_, fun l b hb => ?_⟩
    · simpa [partsOutside, Expr.parts, ids] using he
    · simp [Expr.bodyOp?] at hb
  | range hn hx hy | member hn hx hy | append hn hx hy | top hn hx hy =>
    refine ⟨_, hn, fun _ => ?_, fun l b hb => ?_⟩
    · simpa [partsOutside, Expr.parts] using List.Forall₂.cons hx (.cons hy .nil)
    · simp [Expr.bodyOp?] at hb
  | lower hn hx | upper hn hx | first hn hx | last hn hx | unique hn hx | index hn hx =>
    refine ⟨_, hn, fun _ => ?_, fun l b hb => ?_⟩
    · simpa [partsOutside, Expr.parts] using List.Forall₂.cons hx .nil
    · simp [Expr.bodyOp?] at hb
  | choose hn hd hb _ =>
    refine ⟨_, hn, fun _ => ?_, fun l b hb' => ?_⟩
    · simpa [partsOutside, Expr.parts] using List.Forall₂.cons hd (branchesRep_forall₂ hb)
    · simp [Expr.bodyOp?] at hb'
  | lookup hn hx he =>
    refine ⟨_, hn, fun _ => ?_, fun l b hb => ?_⟩
    · simpa [partsOutside, Expr.parts, ids] using List.Forall₂.cons hx he
    · simp [Expr.bodyOp?] at hb
  | map hn hx _ | filter hn hx _ | «sort» hn hx _ | find hn hx _ | any hn hx _ | all hn hx _
  | sum hn hx _ _ | product hn hx _ =>
    refine ⟨_, hn, fun h0 => ?_, fun l b hb => ?_⟩
    · simp [Expr.bodyOp?] at h0
    · simp [Expr.bodyOp?] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨_, by simp [partsOutside], hx⟩

theorem List.Forall₂.exists_of_mem_right' {α β : Type} {R : α → β → Prop} {l₁ : List α}
    {l₂ : List β} (h : List.Forall₂ R l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hr⟩ := ih hb'
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

theorem List.Forall₂.exists_of_mem_left' {α β : Type} {R : α → β → Prop} {l₁ : List α}
    {l₂ : List β} (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr⟩ := ih ha'
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem nodeReach_outreach {nodes : List ir.program.Node} {i j : Nat} {e : Expr}
    (h : ExprRep nodes i e) (hr : ReachesOutside nodes i j) : ∃ x, ExprRep nodes j x ∧ OutReach e x := by
  induction hr generalizing e with
  | refl => exact ⟨e, h, OutReach.refl e⟩
  | @step i j' k n hn hj hr ih =>
    obtain ⟨n', hn', hnone, hsome⟩ := exprRep_partsOutside h
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    cases hb : e.bodyOp? with
    | none =>
      obtain ⟨p, hp, hrep⟩ := List.Forall₂.exists_of_mem_left' (hnone hb) hj
      obtain ⟨x, hx, hox⟩ := ih hrep
      exact ⟨x, hx, OutReach.part hb hp hox⟩
    | some lb =>
      obtain ⟨l, b⟩ := lb
      obtain ⟨j0, hj0, hrep⟩ := hsome l b hb
      rw [hj0] at hj
      have : j' = j0 := by simpa using hj
      subst this
      obtain ⟨x, hx, hox⟩ := ih hrep
      exact ⟨x, hx, OutReach.operand hb hox⟩

theorem outreach_nodeReach {nodes : List ir.program.Node} {e x : Expr} (hr : OutReach e x) :
    ∀ {i : Nat}, ExprRep nodes i e → ∃ j, ExprRep nodes j x ∧ ReachesOutside nodes i j := by
  induction hr with
  | refl => intro i h; exact ⟨i, h, ReachesOutside.refl i⟩
  | @part e p x hn hp _ ih =>
    intro i h
    obtain ⟨n, hnn, hnone, _⟩ := exprRep_partsOutside h
    obtain ⟨j', hj', hrep⟩ := List.Forall₂.exists_of_mem_right' (hnone hn) hp
    obtain ⟨j, hj, hreach⟩ := ih hrep
    exact ⟨j, hj, ReachesOutside.step hnn hj' hreach⟩
  | @operand e l b x hb _ ih =>
    intro i h
    obtain ⟨n, hnn, _, hsome⟩ := exprRep_partsOutside h
    obtain ⟨j0, hj0, hrep⟩ := hsome l b hb
    obtain ⟨j, hj, hreach⟩ := ih hrep
    exact ⟨j, hj, ReachesOutside.step hnn (by rw [hj0]; simp) hreach⟩

end Lemma.Link.Encode
