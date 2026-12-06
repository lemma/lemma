module
public import Proofs.Encode.IntakeLink
public import Proofs.Table.AppsOrder
public import Proofs.ApplicationFirst

/-! The order of the search for the applications of the Rust (`outsideOrder` of a root) against the
order of the occurrences of the Lean (`Expr.occ`, outside bodies), for evidence of the shape of the
expressions: the same expressions in the same order (`order_occ`). So the first application with a
name of the Rust (`ApplicationsRep`) is the application of the Lean (`Program.application`, the first
of `Program.applicationsAt`), with no premise on the names (`application_of_first`). -/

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

/-- The occurrences outside bodies of an expression, in their order, are the nodes of the search
from its node, in theirs. -/
theorem order_occ {nodes : List ir.program.Node} (hb : PartsBelow nodes) :
    ∀ (fuel fuel' F : Nat) (a : Ann) (e : Expr) (j : Nat), ExprRep nodes j e → Ann.Fits a e →
      sizeOf e + 1 ≤ fuel → j < fuel' →
      List.Forall₂ (fun i (o : Expr × Nat × Bool × Ann) => ExprRep nodes i o.1)
        (outsideOrderF nodes fuel' j)
        ((Expr.occFuel fuel F false a e).filter fun o => !o.2.2.1)
  | 0, _, _, _, _, _, _, _, hs, _ => by omega
  | _, 0, _, _, _, _, _, _, _, hj => by omega
  | fuel + 1, fuel' + 1, F, a, e, j, hx, hfit, hs, hj => by
    rw [outsideOrderF_succ]
    simp only [Expr.occFuel, List.filter_cons, Bool.not_false, ↓reduceIte, List.filter_flatMap]
    refine .cons hx ?_
    obtain ⟨n, hn, hnone, hsome⟩ := exprRep_partsOutside hx
    have hpat : partsAt nodes j = partsOutside n := by simp [partsAt, hn]
    rw [hpat]
    obtain ⟨hlen, hfp⟩ := fits_parts hfit
    cases hbo : e.bodyOp? with
    | none =>
      rw [children_none hbo, List.flatMap_map]
      have hz := forall₂_zip (hnone hbo) (l₃ := a.parts) hlen
      refine forall₂_flatMap hz fun i hi pp hpp hr => ?_
      have hp : pp.1 ∈ e.parts := (List.of_mem_zip hpp).1
      have hfit' := hfp (pp.2, pp.1) (mem_zip_swap hpp)
      have hil := hb j n hn i hi
      exact order_occ hb fuel fuel' F pp.2 pp.1 i hr hfit'
        (by have := parts_sizeOf_lt e pp.1 hp; omega) (by omega)
    | some lb =>
      obtain ⟨l, b'⟩ := lb
      obtain ⟨jl, hjl, hrl⟩ := hsome l b' hbo
      have hparts := Expr.bodyOp_parts hbo
      have hal : a.parts.length = 2 := by rw [hlen, hparts]; rfl
      obtain ⟨al, ab, hab⟩ : ∃ al ab, a.parts = [al, ab] := by
        match h : a.parts, hal with
        | [x, y], _ => exact ⟨x, y, rfl⟩
      rw [children_some hbo hab, hjl]
      have hfl : Ann.Fits al l := by
        have := hfp (al, l) (by rw [hparts, hab]; simp)
        simpa using this
      have hl : l ∈ e.parts := by rw [hparts]; simp
      have htrue : (Expr.occFuel fuel (al.total + F) true ab b').filter (fun o => !o.2.2.1) = [] :=
        List.filter_eq_nil_iff.mpr fun o ho => by
          simp [occFuel_true fuel _ ab b' o ho]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, htrue]
      have hil := hb j n hn jl (by rw [hjl]; simp)
      exact order_occ hb fuel fuel' F al l jl hrl hfl
        (by have := parts_sizeOf_lt e l hl; omega) (by omega)

/-- The application with the name `n` that an occurrence outside bodies is, with the member `lab`
of its root. -/
def appOf (n : Nat) (lab : Option Nat) (o : Expr × Nat × Bool × Ann) : Option (Option Nat × Expr) :=
  match o.2.2.1, o.1 with
  | false, .apply f n' args => if n' = n then some (lab, .apply f n' args) else none
  | _, _ => none

/-- The applications with the name `n` of a root, with the member of the root, in the order of the
search (one root of `Program.applicationsAt`). -/
noncomputable def rootApps (n : Nat) (r : Option Nat × Expr × Ann) : List (Option Nat × Expr) :=
  (Expr.occ 0 r.2.2 r.2.1).filterMap (appOf n r.1)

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
    ∀ {L : List Nat} {O : List (Expr × Nat × Bool × Ann)},
      List.Forall₂ (fun i (o : Expr × Nat × Bool × Ann) => ExprRep nodes i o.1) L O →
      (∀ o ∈ O, o.2.2.1 = false) →
      match L.find? (isApplicationNamed nodes n) with
      | some x => ∃ X, ExprRep nodes x X ∧ (O.filterMap (appOf n lab)).head? = some (lab, X)
      | none => O.filterMap (appOf n lab) = []
  | _, _, .nil, _ => by simp
  | i :: L, o :: O, .cons hio h, hfl => by
    have hf : o.2.2.1 = false := hfl o List.mem_cons_self
    have ih := rootApps_head (n := n) lab h fun o' ho' => hfl o' (List.mem_cons_of_mem _ ho')
    rw [List.find?_cons]
    by_cases hi : isApplicationNamed nodes n i = true
    · rw [hi]
      obtain ⟨f, args, hx⟩ := (exprRep_isApp hio n).mp hi
      refine ⟨o.1, hio, ?_⟩
      have hsome : appOf n lab o = some (lab, o.1) := by
        obtain ⟨x, F, b, an⟩ := o
        simp only at hf hx ⊢
        subst hf hx
        simp [appOf]
      rw [List.filterMap_cons_some hsome]
      rfl
    · have hi' : isApplicationNamed nodes n i = false := by simpa using hi
      rw [hi']
      have hnot : appOf n lab o = none := by
        obtain ⟨x, F, b, an⟩ := o
        simp only at hf hio
        subst hf
        cases x with
        | apply f n' args =>
          have hn : n' ≠ n := fun hn => hi (hn ▸ (exprRep_isApp hio n').mpr ⟨f, args, rfl⟩)
          simp [appOf, hn]
        | _ => rfl
      rw [List.filterMap_cons_none hnot]
      exact ih

/-- The applications of a root with a name, outside bodies, are those of its occurrences without a
flag. -/
theorem rootApps_filter (n : Nat) (r : Option Nat × Expr × Ann) :
    rootApps n r = ((Expr.occ 0 r.2.2 r.2.1).filter fun o => !o.2.2.1).filterMap (appOf n r.1) := by
  unfold rootApps
  rw [List.filterMap_filter]
  congr 1
  funext o
  obtain ⟨x, F, b, an⟩ := o
  cases b
  · rfl
  · simp [appOf]

/-- The first application with a name of a root, against the order of the Rust. -/
theorem rootApps_of_order {nodes : List ir.program.Node} (hb : PartsBelow nodes) {n j : Nat}
    {r : Option Nat × Expr × Ann} (hx : ExprRep nodes j r.2.1) (hfit : Ann.Fits r.2.2 r.2.1) :
    match (outsideOrder nodes j).find? (isApplicationNamed nodes n) with
    | some x => ∃ X, ExprRep nodes x X ∧ (rootApps n r).head? = some (r.1, X)
    | none => rootApps n r = [] := by
  have hord := order_occ hb (sizeOf r.2.1 + 1) (j + 1) 0 r.2.2 r.2.1 j hx hfit (le_refl _)
    (by omega)
  have hflag : ∀ o ∈ (Expr.occ 0 r.2.2 r.2.1).filter (fun o => !o.2.2.1), o.2.2.1 = false := by
    intro o ho
    simpa using (List.mem_filter.mp ho).2
  have := rootApps_head (n := n) r.1 hord hflag
  rw [rootApps_filter]
  exact this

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
Lean, for evidence of the shape of the expressions, whatever the names of the applications. -/
theorem application_of_first {nodes : List ir.program.Node} (hb : PartsBelow nodes) {d n : Nat}
    {P : Program} {A : Annotations} {D : ir.program.Definition} {Dl : Definition}
    (hD : DefRep nodes D Dl) (hDl : P.definitions[d]? = some Dl)
    (hfit : ∀ r ∈ Dl.roots A d, Ann.Fits r.2 r.1) {i : Nat} {r : Option Usize × Usize} {e : Nat}
    (hr : (defRoots D)[i]? = some r)
    (hne : ∀ (j : Nat) (r' : Option Usize × Usize), j < i → (defRoots D)[j]? = some r' →
      ∀ e', ¬ ApplicationFrom nodes n r'.2.val e')
    (hfind : (outsideOrder nodes r.2.val).find? (isApplicationNamed nodes n) = some e) :
    ∃ X, ExprRep nodes e X ∧ P.application A d n = some (r.1.map (·.val), X) := by
  have hF := defRoots_forall₂ (d := d) (A := A) hD
  have hfitr : ∀ rl ∈ Dl.rootsOf A d, Ann.Fits rl.2.2 rl.2.1 :=
    fun rl hrl => hfit rl.2 (List.mem_map.mpr ⟨rl, hrl, rfl⟩)
  obtain ⟨rl, hrl, hrr⟩ : ∃ rl, (Dl.rootsOf A d)[i]? = some rl ∧
      ExprRep nodes r.2.val rl.2.1 ∧ r.1.map (·.val) = rl.1 := by
    have := forall₂_at hF i
    rw [hr] at this
    cases h : (Dl.rootsOf A d)[i]? with
    | none => rw [h] at this; exact this.elim
    | some rl => rw [h] at this; exact ⟨rl, rfl, this⟩
  have hmain := rootApps_of_order (n := n) hb hrr.1 (hfitr rl (List.mem_of_getElem? hrl))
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
  have hm := rootApps_of_order (n := n) hb hrr'.1 (hfitr rl' (List.mem_of_getElem? hrl'))
  cases hf : (outsideOrder nodes r'.2.val).find? (isApplicationNamed nodes n) with
  | none => rw [hf] at hm; exact hm
  | some x =>
    exfalso
    have hxm := List.mem_of_find?_eq_some hf
    have hxp := List.find?_some hf
    exact hne j r' hj hr' x ⟨reach_of_mem_order _ _ _ hxm, isAppNamed_iff_bool.mpr hxp⟩

end Lemma.Link.Encode
