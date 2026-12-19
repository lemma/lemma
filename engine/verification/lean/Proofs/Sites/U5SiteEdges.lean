module
public import Proofs.Sites.U4RowEdge

/-! `graph::site_edges`: for every definition, the site edges of `Hnf.SiteEdge`. Each edge of the
Rust is an application of the evidence of the plan or a row edge of a member (`EdgeOk`), and every
site edge of the Lean has an edge of the Rust to the same definition (`EdgesRep`).

That `Ctx::applied_definition` gives the application of the evidence of the plan is a premise here
(`AppAgree`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link Lemma.Proofs

namespace Lemma.Link.RoomUnit

open Lemma.Link.TableSpec Lemma.Link.Encode Lemma.Link.RoomSpan Lemma.Link.HeapSpec Lemma.Ir.Hnf

/-- `Ctx::applied_definition` gives the definition that the application of the evidence of the plan
applies, and every application of the evidence has an entry in the table of applications. -/
structure AppAgree (ctx : eval.context.Ctx) (P : Program) (A : Annotations) : Prop where
  agree : ∀ d nm : Usize, eval.context.Ctx.applied_definition ctx d nm ⦃ r =>
    (r = none → ∀ l x, (Evidence.ofPlan P A).application d.val nm.val ≠ some (l, x)) ∧
    (∀ f, r = some f → ∃ l args,
      (Evidence.ofPlan P A).application d.val nm.val = some (l, .apply f.val nm.val args)) ⦄
  entry : ∀ (d n : Nat) (l : Option Nat) (x : Expr),
    (Evidence.ofPlan P A).application d n = some (l, x) →
    ∃ e ∈ ctx.tables.application_of.entries.val, e.key.1.val = d ∧ e.key.2.1.val = n

/-- An edge of the Rust at the definition `d` is a site edge: an application with its name, or the
label of a member that is a `given` list of rows. -/
def EdgeOk (P : Program) (A : Annotations) (d : Nat) (x : eval.heap.Seg × Usize) : Prop :=
  (∃ nm : Usize, x.1 = .Application nm ∧ ∃ l args,
      (Evidence.ofPlan P A).application d nm.val = some (l, .apply x.2.val nm.val args)) ∨
    ∃ (lab : Usize) (D : Definition) (m : MemberDecl), x.1 = .Label lab ∧
      P.definitions[d]? = some D ∧ D.member lab.val = some m ∧ m.expr.IsGiven ∧
      (m.ty = .list (.inst {x.2.val}) ∨ m.ty = .list (.row x.2.val))

/-- The edges while `site_edges` runs: every edge is a site edge, the applications of the first
`apps` entries of the table have their edges, and so have the first `rows d` members of each
definition `d`. -/
def EInv (P : Program) (A : Annotations) (entries : List eval.table.KeyEntry)
    (out : List (alloc.vec.Vec (eval.heap.Seg × Usize))) (apps : Nat) (rows : Nat → Nat) : Prop :=
  out.length = P.definitions.length ∧ ∀ d v, out[d]? = some v →
    (∀ x ∈ v.val, EdgeOk P A d x) ∧
    (∀ k < apps, ∀ e, entries[k]? = some e → e.key.1.val = d → ∀ l f args,
      (Evidence.ofPlan P A).application d e.key.2.1.val = some (l, .apply f e.key.2.1.val args) →
      ∃ x ∈ v.val, x.2.val = f) ∧
    ∀ D, P.definitions[d]? = some D → ∀ j < rows d, ∀ f, RowEdgeAt D j f → ∃ x ∈ v.val, x.2.val = f

/-- The edges of `site_edges`: `EInv` of all the entries and all the members. -/
def EdgesRep (P : Program) (A : Annotations) (entries : List eval.table.KeyEntry)
    (out : List (alloc.vec.Vec (eval.heap.Seg × Usize))) : Prop :=
  EInv P A entries out entries.length (memLen P)

theorem sum_set_succ {α : Type} (f : α → Nat) :
    ∀ (l : List α) (d : Nat) (v v' : α), l[d]? = some v → f v' = f v + 1 →
      ((l.set d v').map f).sum = (l.map f).sum + 1
  | [], d, v, v', h, _ => by simp at h
  | a :: l, 0, v, v', h, hf => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.set_cons_zero, List.map_cons, List.sum_cons, hf]
    omega
  | a :: l, d + 1, v, v', h, hf => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons, sum_set_succ f l d v v' h hf]
    omega

theorem le_sum_of_getElem? {α : Type} (f : α → Nat) :
    ∀ (l : List α) (d : Nat) (v : α), l[d]? = some v → f v ≤ (l.map f).sum
  | [], d, v, h => by simp at h
  | a :: l, 0, v, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp
  | a :: l, d + 1, v, h => by
    simp only [List.getElem?_cons_succ] at h
    have := le_sum_of_getElem? f l d v h
    simp only [List.map_cons, List.sum_cons]
    omega

/-- One more edge at a definition keeps the invariant. -/
theorem einv_push {P : Program} {A : Annotations} {entries : List eval.table.KeyEntry}
    {out : List (alloc.vec.Vec (eval.heap.Seg × Usize))} {apps : Nat} {rows : Nat → Nat}
    (h : EInv P A entries out apps rows) {d : Nat} {v v' : alloc.vec.Vec (eval.heap.Seg × Usize)}
    {x : eval.heap.Seg × Usize} (hv : out[d]? = some v) (hv' : v'.val = v.val ++ [x])
    (hx : EdgeOk P A d x) : EInv P A entries (out.set d v') apps rows := by
  obtain ⟨hl, hall⟩ := h
  refine ⟨by rw [List.length_set]; exact hl, fun d' w hw => ?_⟩
  by_cases hd : d' = d
  · subst hd
    have hdl : d' < out.length := (List.getElem?_eq_some_iff.mp hv).1
    rw [List.getElem?_set_self hdl] at hw
    obtain rfl := Option.some.inj hw
    obtain ⟨h1, h2, h3⟩ := hall d' v hv
    refine ⟨fun y hy => ?_, fun k hk e he hed l f args ha => ?_, fun D hD j hj f hf => ?_⟩
    · rw [hv'] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact h1 y hy
      · simp only [List.mem_singleton] at hy
        rw [hy]; exact hx
    · obtain ⟨y, hy, hyf⟩ := h2 k hk e he hed l f args ha
      exact ⟨y, by rw [hv']; exact List.mem_append_left _ hy, hyf⟩
    · obtain ⟨y, hy, hyf⟩ := h3 D hD j hj f hf
      exact ⟨y, by rw [hv']; exact List.mem_append_left _ hy, hyf⟩
  · rw [List.getElem?_set_ne (Ne.symm hd)] at hw
    exact hall d' w hw

/-- The next entry of the table of applications is done. -/
theorem einv_apps_succ {P : Program} {A : Annotations} {entries : List eval.table.KeyEntry}
    {out : List (alloc.vec.Vec (eval.heap.Seg × Usize))} {apps : Nat} {rows : Nat → Nat}
    (h : EInv P A entries out apps rows)
    (hnew : ∀ e, entries[apps]? = some e → ∀ v, out[e.key.1.val]? = some v → ∀ l f args,
      (Evidence.ofPlan P A).application e.key.1.val e.key.2.1.val =
        some (l, .apply f e.key.2.1.val args) → ∃ x ∈ v.val, x.2.val = f) :
    EInv P A entries out (apps + 1) rows := by
  obtain ⟨hl, hall⟩ := h
  refine ⟨hl, fun d v hv => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hall d v hv
  refine ⟨h1, fun k hk e he hed l f args ha => ?_, h3⟩
  by_cases hka : k < apps
  · exact h2 k hka e he hed l f args ha
  · have : k = apps := by omega
    subst this
    subst hed
    exact hnew e he v hv l f args ha

/-- The next member of a definition is done. -/
theorem einv_rows_succ {P : Program} {A : Annotations} {entries : List eval.table.KeyEntry}
    {out : List (alloc.vec.Vec (eval.heap.Seg × Usize))} {apps : Nat} {rows : Nat → Nat}
    (h : EInv P A entries out apps rows) (d : Nat)
    (hnew : ∀ D v, P.definitions[d]? = some D → out[d]? = some v → ∀ f,
      RowEdgeAt D (rows d) f → ∃ x ∈ v.val, x.2.val = f) :
    EInv P A entries out apps (Function.update rows d (rows d + 1)) := by
  obtain ⟨hl, hall⟩ := h
  refine ⟨hl, fun d' v hv => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hall d' v hv
  refine ⟨h1, h2, fun D hD j hj f hf => ?_⟩
  by_cases hd : d' = d
  · subst hd
    rw [Function.update_self] at hj
    by_cases hjr : j < rows d'
    · exact h3 D hD j hjr f hf
    · have : j = rows d' := by omega
      subst this
      exact hnew D v hD hv f hf
  · rw [Function.update_of_ne hd] at hj
    exact h3 D hD j hj f hf

end Lemma.Link.RoomUnit
