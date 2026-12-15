module
public import Proofs.Plan.RankingUnit

/-! The items of the walk of `ranked` (`engine/src/core/plan/ranking.rs`): an expression with its scope, its
operand ranks and its evidence, and what one step of the walk is. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- An item of the walk, in the Lean: an expression, its scope, the ranks and layers of the operands
around it, its evidence, and a tree of the shape of the expression (it counts the nodes of the tree
of the expression: its size). -/
structure RkI where
  e : Expr
  Γ : Scope
  ops : List (Nat × Nat)
  a : Ann
  t : Ann

/-- The item of the Rust stands for the item of the Lean. -/
def RkItemRep (P : Program) (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (it : plan.ranking.Item) (L : RkI) : Prop :=
  ExprRep rp.exprs.nodes.val it.expr.val L.e ∧ ScopeRep it.scope L.Γ ∧
    it.ops.val.map (fun p => (p.1.val, p.2.val)) = L.ops ∧ AnnRefRep ra it.ann L.a ∧
    L.Γ.WF P ∧ Ann.Fits L.t L.e ∧ L.t.size < nameLimit

/-- The items that a step pushes for the parts `es` of an expression, each with its evidence and
the number of nodes of its tree. -/
def rkNew (L : RkI) (es : List Expr) (ts : List Ann) (aps : List Ann) : List RkI :=
  ((es.zip ts).zip aps).map fun q => ⟨q.1.1, L.Γ, L.ops, q.2, q.1.2⟩

/-- What a step of the walk gives for an item: when it says no, the item is not ranked; when it says
yes, it has pushed the items that must be ranked too, and the item is ranked when they are. -/
def RkStep (P : Program) (A : Annotations) (rp : ir.program.Program)
    (ra : ir.annotations.Annotations) (it : plan.ranking.Item) (L : RkI)
    (stack0 : alloc.vec.Vec plan.ranking.Item) (r : Bool × alloc.vec.Vec plan.ranking.Item) :
    Prop :=
  (r.1 = false → ¬ Ranked P A L.Γ L.ops L.e L.a) ∧
  (r.1 = true → ∃ (pushed : List plan.ranking.Item) (newL : List RkI),
    r.2.val = stack0.val ++ pushed ∧ List.Forall₂ (RkItemRep P rp ra) pushed newL ∧
    (newL.map (·.t.size)).sum + 1 ≤ L.t.size ∧
    (∀ p ∈ newL, p.Γ.binders.length + p.t.size ≤ L.Γ.binders.length + L.t.size ∧
      p.ops.length + p.t.size ≤ L.ops.length + L.t.size) ∧
    (pushed.map (fun q => wt q.expr.val)).sum < wt it.expr.val ∧
    (Ranked P A L.Γ L.ops L.e L.a ↔ ∀ p ∈ newL, Ranked P A p.Γ p.ops p.e p.a))

theorem rkNew_length (L : RkI) :
    ∀ (es : List Expr) (ts : List Ann) (aps : List Ann), es.length = ts.length →
      es.length = aps.length → (rkNew L es ts aps).length = es.length
  | [], [], [], _, _ => by simp [rkNew]
  | e :: es, n :: ns, a :: aps, h1, h2 => by
    have := rkNew_length L es ns aps (by simpa using h1) (by simpa using h2)
    simpa [rkNew] using this
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | [], [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h

theorem rkNew_map_size (L : RkI) :
    ∀ (es : List Expr) (ts : List Ann) (aps : List Ann), es.length = ts.length →
      es.length = aps.length → (rkNew L es ts aps).map (·.t.size) = ts.map Ann.size
  | [], [], [], _, _ => by simp [rkNew]
  | e :: es, n :: ns, a :: aps, h1, h2 => by
    have := rkNew_map_size L es ns aps (by simpa using h1) (by simpa using h2)
    simpa [rkNew] using this
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | [], [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h

theorem rkNew_mem (L : RkI) (es : List Expr) (ts : List Ann) (aps : List Ann) {p : RkI}
    (hp : p ∈ rkNew L es ts aps) : p.Γ = L.Γ ∧ p.ops = L.ops := by
  unfold rkNew at hp
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
  exact ⟨rfl, rfl⟩

theorem rkNew_ranked (P : Program) (A : Annotations) (L : RkI) :
    ∀ (es : List Expr) (ts : List Ann) (aps : List Ann), es.length = ts.length →
      es.length = aps.length →
      ((∀ p ∈ rkNew L es ts aps, Ranked P A p.Γ p.ops p.e p.a) ↔
        ∀ q ∈ es.zip aps, Ranked P A L.Γ L.ops q.1 q.2)
  | [], [], [], _, _ => by simp [rkNew]
  | e :: es, n :: ns, a :: aps, h1, h2 => by
    have := rkNew_ranked P A L es ns aps (by simpa using h1) (by simpa using h2)
    simp only [rkNew, List.zip_cons_cons, List.map_cons, List.forall_mem_cons] at this ⊢
    rw [this]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | [], [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h

theorem rkNew_rep {P : Program} {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    (it : plan.ranking.Item) (L : RkI) (hit : RkItemRep P rp ra it L)
    {ps : List Usize} {es : List Expr}
    (hws : List.Forall₂ (fun (w : Usize) (e : Expr) => ExprRep rp.exprs.nodes.val w.val e) ps es) :
    ∀ (ts : List Ann) (refs : List plan.AnnRef) (aps : List Ann),
      List.Forall₂ (fun (e : Expr) (t : Ann) => Ann.Fits t e ∧ t.size < nameLimit) es ts →
      List.Forall₂ (AnnRefRep ra) refs aps →
      List.Forall₂ (RkItemRep P rp ra) ((ps.zip refs).map (rkMk it)) (rkNew L es ts aps) := by
  induction hws with
  | nil =>
    intro ts refs aps hcs hrs
    cases hcs
    cases hrs <;> simp [rkNew]
  | cons hw _ ih =>
    intro ts refs aps hcs hrs
    cases hcs with
    | cons hc hcs' =>
      cases hrs with
      | nil => simp [rkNew]
      | cons hr hrs' =>
        simp only [List.zip_cons_cons, List.map_cons, rkNew]
        refine .cons ⟨hw, hit.2.1, hit.2.2.1, hr, hit.2.2.2.2.1, hc.1, hc.2⟩ ?_
        exact ih _ _ _ hcs' hrs'

/-- The shape tree of an expression gives one for each part, smaller than it. -/
theorem rk_fits_forall₂ {t : Ann} {e : Expr} (h : Ann.Fits t e) :
    List.Forall₂ (fun (p : Expr) (u : Ann) => Ann.Fits u p) e.parts t.parts := by
  obtain ⟨hl, hf⟩ := rkB_fits_parts h
  refine List.forall₂_iff_get.mpr ⟨hl.symm, fun i h1 h2 => ?_⟩
  have hm : (t.parts[i], e.parts[i]) ∈ t.parts.zip e.parts :=
    List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
  exact hf _ hm

theorem rk_fits_forall₂' {t : Ann} {e : Expr} (h : Ann.Fits t e) (hs : t.size < nameLimit) :
    List.Forall₂ (fun (p : Expr) (u : Ann) => Ann.Fits u p ∧ u.size < nameLimit) e.parts t.parts := by
  have h1 := rk_fits_forall₂ h
  have h2 : ∀ u ∈ t.parts, u.size < nameLimit := by
    intro u hu
    have h3 := rkB_size_eq t
    have h4 := List.le_sum_of_mem (List.mem_map_of_mem (f := Ann.size) hu)
    omega
  generalize e.parts = es at h1
  generalize t.parts = ts at h1 h2
  induction h1 with
  | nil => exact .nil
  | cons hr _ ih =>
    exact .cons ⟨hr, h2 _ List.mem_cons_self⟩ (ih (fun u hu => h2 u (List.mem_cons_of_mem _ hu)))

end Lemma.Link
