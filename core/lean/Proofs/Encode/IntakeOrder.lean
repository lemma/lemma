module
public import Proofs.Encode.IntakeLink
public import Proofs.Table.AppsOrder
public import Proofs.ApplicationFirst

/-! The order of the search for the applications of the Rust (`outsideOrder` of a root) against the
order of the expressions outside bodies of the Lean (`Expr.outside`): the same expressions in the
same order (`order_outside`). So the first application with a name of the Rust (`ApplicationsRep`)
is the application of the Lean (`Program.application`, the first of `Program.applicationsAt`), with
no premise on the names or on the evidence (`application_of_first`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir Lemma.Link.TableSpec

theorem forall₂_flatMap {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {f : α → List γ} {g : β → List δ} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      (∀ x ∈ l₁, ∀ y ∈ l₂, R x y → List.Forall₂ S (f x) (g y)) →
      List.Forall₂ S (l₁.flatMap f) (l₂.flatMap g)
  | _, _, .nil, _ => .nil
  | _, _, .cons hab h, hfg => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.rel_append (hfg _ List.mem_cons_self _ List.mem_cons_self hab)
      (forall₂_flatMap h fun x hx y hy hr =>
        hfg x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hr)

theorem forall₂_zip {α β γ : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} {l₃ : List γ}, List.Forall₂ R l₁ l₂ → l₃.length = l₂.length →
      List.Forall₂ (fun x (yz : β × γ) => R x yz.1) l₁ (l₂.zip l₃)
  | _, _, [], .nil, _ => .nil
  | _, _, _ :: _, .nil, h => by simp at h
  | _, _, [], .cons _ _, h => by simp at h
  | _, _, _ :: _, .cons hab h, hl => by
    simp only [List.zip_cons_cons]
    exact .cons hab (forall₂_zip h (by simpa using hl))

theorem forall₂_at {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ (i : Nat),
      match l₁[i]?, l₂[i]? with
      | none, none => True
      | some x, some y => R x y
      | _, _ => False
  | _, _, .nil, i => by simp
  | _, _, .cons hab _, 0 => by simpa using hab
  | _, _, .cons _ h, i + 1 => by simpa using forall₂_at h i

/-- The expressions outside bodies of an expression (`Expr.outsideFuel`), in their order, are the
nodes of the search from its node, in theirs. -/
theorem order_outside {nodes : List ir.program.Node} (hb : PartsBelow nodes) :
    ∀ (fuel fuel' : Nat) (e : Expr) (j : Nat), ExprRep nodes j e →
      sizeOf e + 1 ≤ fuel → j < fuel' →
      List.Forall₂ (fun i (x : Expr) => ExprRep nodes i x)
        (outsideOrderF nodes fuel' j) (Expr.outsideFuel fuel e)
  | 0, _, _, _, _, hs, _ => by omega
  | _, 0, _, _, _, _, hj => by omega
  | fuel + 1, fuel' + 1, e, j, hx, hs, hj => by
    rw [outsideOrderF_succ]
    simp only [Expr.outsideFuel]
    refine .cons hx ?_
    obtain ⟨n, hn, hnone, hsome⟩ := exprRep_partsOutside hx
    have hpat : partsAt nodes j = partsOutside n := by simp [partsAt, hn]
    rw [hpat]
    unfold Expr.outsideParts
    cases hbo : e.bodyOp? with
    | none =>
      refine forall₂_flatMap (hnone hbo) fun i hi p hp hr => ?_
      have hil := hb j n hn i hi
      exact order_outside hb fuel fuel' p i hr
        (by have := parts_sizeOf_lt e p hp; omega) (by omega)
    | some lb =>
      obtain ⟨l, b'⟩ := lb
      obtain ⟨jl, hjl, hrl⟩ := hsome l b' hbo
      have hparts := Expr.bodyOp_parts hbo
      have hl : l ∈ e.parts := by rw [hparts]; simp
      rw [hjl]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hil := hb j n hn jl (by rw [hjl]; simp)
      exact order_outside hb fuel fuel' l jl hrl
        (by have := parts_sizeOf_lt e l hl; omega) (by omega)

/-- The application with the name `n` that an expression outside bodies is, with the member `lab`
of its root. -/
def appOf (n : Nat) (lab : Option Nat) (x : Expr) : Option (Option Nat × Expr) :=
  match x with
  | .apply f n' args => if n' = n then some (lab, .apply f n' args) else none
  | _ => none

/-- The applications with the name `n` of a root, with the member of the root, in the order of the
search (one root of `Program.applicationsAt`). -/
noncomputable def rootApps (n : Nat) (r : Option Nat × Expr × Ann) : List (Option Nat × Expr) :=
  r.2.1.outside.filterMap (appOf n r.1)

theorem applicationsAt_eq {P : Program} {A : Annotations} {d n : Nat} {Dl : Definition}
    (h : P.definitions[d]? = some Dl) :
    P.applicationsAt A d n = (Dl.rootsOf A d).flatMap (rootApps n) := by
  unfold Program.applicationsAt rootApps
  simp only [h]
  congr 1

/-- An application of the Lean with a name is an application of the Rust with that name. -/
theorem exprRep_isApp {nodes : List ir.program.Node} {i : Nat} {x : Expr} (h : ExprRep nodes i x)
    (n : Nat) : isApplicationNamed nodes n i = true ↔ ∃ f args, x = .apply f n args := by
  constructor
  · intro hi
    obtain ⟨f, n', args, hn, hnm⟩ := isAppNamed_iff_bool.mpr hi
    exact exprRep_named h hn hnm
  · rintro ⟨f, args, rfl⟩
    obtain ⟨f', n', args', hn, hnm⟩ := exprRep_apply_named h
    exact isAppNamed_iff_bool.mp ⟨f', n', args', hn, hnm⟩

/-- The applications of a root with a name: the first is that of the first application with the
name in the order of the search of the Rust from the node of the root. -/
theorem rootApps_head {nodes : List ir.program.Node} {n : Nat} (lab : Option Nat) :
    ∀ {L : List Nat} {O : List Expr},
      List.Forall₂ (fun i (x : Expr) => ExprRep nodes i x) L O →
      match L.find? (isApplicationNamed nodes n) with
      | some x => ∃ X, ExprRep nodes x X ∧ (O.filterMap (appOf n lab)).head? = some (lab, X)
      | none => O.filterMap (appOf n lab) = []
  | _, _, .nil => by simp
  | i :: L, o :: O, .cons hio h => by
    have ih := rootApps_head (n := n) lab h
    rw [List.find?_cons]
    by_cases hi : isApplicationNamed nodes n i = true
    · rw [hi]
      obtain ⟨f, args, hx⟩ := (exprRep_isApp hio n).mp hi
      refine ⟨o, hio, ?_⟩
      have hsome : appOf n lab o = some (lab, o) := by
        subst hx
        simp [appOf]
      rw [List.filterMap_cons_some hsome]
      rfl
    · have hi' : isApplicationNamed nodes n i = false := by simpa using hi
      rw [hi']
      have hnot : appOf n lab o = none := by
        cases o with
        | apply f n' args =>
          have hn : n' ≠ n := fun hn => hi (hn ▸ (exprRep_isApp hio n').mpr ⟨f, args, rfl⟩)
          simp [appOf, hn]
        | _ => rfl
      rw [List.filterMap_cons_none hnot]
      exact ih

/-- The first application with a name of a root, against the order of the Rust. -/
theorem rootApps_of_order {nodes : List ir.program.Node} (hb : PartsBelow nodes) {n j : Nat}
    {r : Option Nat × Expr × Ann} (hx : ExprRep nodes j r.2.1) :
    match (outsideOrder nodes j).find? (isApplicationNamed nodes n) with
    | some x => ∃ X, ExprRep nodes x X ∧ (rootApps n r).head? = some (r.1, X)
    | none => rootApps n r = [] := by
  have hord := order_outside hb (sizeOf r.2.1 + 1) (j + 1) r.2.1 j hx (le_refl _) (by omega)
  exact rootApps_head (n := n) r.1 hord

/-- The head of a list of lists joined, when the lists before the one at `i` are empty. -/
theorem head_flatMap_of {α β : Type} (f : α → List β) {y : β} :
    ∀ (l : List α) (i : Nat) (x : α), l[i]? = some x → (f x).head? = some y →
      (∀ j < i, ∀ z, l[j]? = some z → f z = []) → (l.flatMap f).head? = some y
  | [], _, _, h, _, _ => by simp at h
  | a :: l, 0, x, h, hy, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [List.flatMap_cons, List.head?_append, hy]
    rfl
  | a :: l, i + 1, x, h, hy, hb => by
    simp only [List.getElem?_cons_succ] at h
    rw [List.flatMap_cons, hb 0 (by omega) a rfl, List.nil_append]
    exact head_flatMap_of f l i x h hy fun j hj z hz => hb (j + 1) (by omega) z (by simpa using hz)

/-- The roots of the Rust stand for those of the Lean, in their order. -/
theorem defRoots_forall₂ {nodes : List ir.program.Node} {d : Nat} {A : Annotations}
    {D : ir.program.Definition} {Dl : Definition} (hD : DefRep nodes D Dl) :
    List.Forall₂ (fun (r : Option Usize × Usize) (rl : Option Nat × Expr × Ann) =>
      ExprRep nodes r.2.val rl.2.1 ∧ r.1.map (·.val) = rl.1) (defRoots D) (Dl.rootsOf A d) := by
  unfold defRoots Definition.rootsOf
  refine List.rel_append ?_ ?_
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine hD.1.imp fun m dm hm => ⟨hm.2.2.2, by simp [hm.1.1]⟩
  · refine forall₂_flatMap hD.2.2 fun t _ tl _ ht => ?_
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact ht.2.imp fun row rl hr => ⟨hr.2, rfl⟩

/-- The first application with a name that the Rust finds (`AppFirst`) is the application of the
Lean, whatever the evidence and the names of the applications. -/
theorem application_of_first {nodes : List ir.program.Node} (hb : PartsBelow nodes) {d n : Nat}
    {P : Program} {A : Annotations} {D : ir.program.Definition} {Dl : Definition}
    (hD : DefRep nodes D Dl) (hDl : P.definitions[d]? = some Dl) {i : Nat} {r : Option Usize × Usize} {e : Nat}
    (hr : (defRoots D)[i]? = some r)
    (hne : ∀ (j : Nat) (r' : Option Usize × Usize), j < i → (defRoots D)[j]? = some r' →
      ∀ e', ¬ ApplicationFrom nodes n r'.2.val e')
    (hfind : (outsideOrder nodes r.2.val).find? (isApplicationNamed nodes n) = some e) :
    ∃ X, ExprRep nodes e X ∧ P.application A d n = some (r.1.map (·.val), X) := by
  have hF := defRoots_forall₂ (d := d) (A := A) hD
  obtain ⟨rl, hrl, hrr⟩ : ∃ rl, (Dl.rootsOf A d)[i]? = some rl ∧
      ExprRep nodes r.2.val rl.2.1 ∧ r.1.map (·.val) = rl.1 := by
    have := forall₂_at hF i
    rw [hr] at this
    cases h : (Dl.rootsOf A d)[i]? with
    | none => rw [h] at this; exact this.elim
    | some rl => rw [h] at this; exact ⟨rl, rfl, this⟩
  have hmain := rootApps_of_order (n := n) hb hrr.1
  rw [hfind] at hmain
  obtain ⟨X, hX, hhead⟩ := hmain
  refine ⟨X, hX, ?_⟩
  unfold Program.application
  rw [applicationsAt_eq hDl, hrr.2]
  refine head_flatMap_of (rootApps n) _ i rl hrl hhead ?_
  intro j hj rl' hrl'
  obtain ⟨r', hr', hrr'⟩ : ∃ r', (defRoots D)[j]? = some r' ∧
      ExprRep nodes r'.2.val rl'.2.1 ∧ r'.1.map (·.val) = rl'.1 := by
    have := forall₂_at hF j
    rw [hrl'] at this
    cases h : (defRoots D)[j]? with
    | none => rw [h] at this; exact this.elim
    | some r' => rw [h] at this; exact ⟨r', rfl, this⟩
  have hm := rootApps_of_order (n := n) hb hrr'.1
  cases hf : (outsideOrder nodes r'.2.val).find? (isApplicationNamed nodes n) with
  | none => rw [hf] at hm; exact hm
  | some x =>
    exfalso
    have hxm := List.mem_of_find?_eq_some hf
    have hxp := List.find?_some hf
    exact hne j r' hj hr' x ⟨reach_of_mem_order _ _ _ hxm, isAppNamed_iff_bool.mpr hxp⟩

end Lemma.Link.Encode
