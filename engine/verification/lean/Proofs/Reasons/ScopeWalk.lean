module
public import Proofs.Reasons.ScopeBfs
public import Proofs.Plan.OccChildren
public import Proofs.Plan.Pl2Tree
public import Proofs.Plan.OccRep
public import Proofs.Common
public import Proofs.Plan.TypingMachineCount
public import Proofs.Plan.ScopeMain

/-! The walks of `scope_reasons` as walks of the Lean (`Expr.AnnStep`, `Program.NameStep`): the nodes
of the walk of the evidence are an expression, its evidence and whether it is in the body of a list
operator, and the parts of a node are those of `Expr.children`. -/

@[expose] public section

namespace Lemma.Link.SC

open Lemma.Ir Lemma.Link
open Classical

/-- A node of the walk of the evidence: an expression, its evidence, whether it is in the body of a
list operator. -/
abbrev Nd := Expr × Ann × Bool

/-- The nodes that a step of the walk of the evidence goes to, in the order of their indices. -/
def kidsB (n : Nd) : List Nd :=
  (Expr.children n.2.2 n.2.1 n.1).map fun c => (c.1, c.2.1, c.2.2)

/-- The weight of a node: the nodes of its evidence. -/
def wB (n : Nd) : Nat := annSize n.2.1

theorem kidsB_eq_kidsOf (n : Nd) :
    kidsB n = (Lemma.Link.kidsOf n.2.2 n.2.1 n.1).map fun k => (k.1, k.2.2, k.2.1) := by
  simp [kidsB, Lemma.Link.kidsOf, List.map_map, Function.comp_def]

theorem map_snd_zip_take' {α β : Type} :
    ∀ (l : List α) (m : List β), ∃ k, (l.zip m).map Prod.snd = m.take k
  | [], m => ⟨0, by simp⟩
  | a :: l, [] => ⟨0, by simp⟩
  | a :: l, b :: m => by
    obtain ⟨k, hk⟩ := map_snd_zip_take' l m
    exact ⟨k + 1, by simp [hk]⟩

theorem annSizes_take_le' (ps : List Ann) (k : Nat) :
    ((ps.take k).map annSize).sum ≤ (ps.map annSize).sum := by
  have := List.sum_append (l₁ := (ps.take k).map annSize) (l₂ := (ps.drop k).map annSize)
  rw [← List.map_append, List.take_append_drop] at this
  omega

theorem kidsB_anns (n : Nd) : ∃ k, (kidsB n).map (fun x => x.2.1) = n.2.1.parts.take k := by
  obtain ⟨e, a, b⟩ := n
  unfold kidsB Expr.children
  cases hb : e.bodyOp? with
  | none =>
    obtain ⟨k, hk⟩ := map_snd_zip_take' e.parts a.parts
    exact ⟨k, by simpa [List.map_map, Function.comp_def] using hk⟩
  | some p =>
    simp only
    split
    · rename_i l body al ab hp hq
      refine ⟨2, ?_⟩
      simp [hq]
    · obtain ⟨k, hk⟩ := map_snd_zip_take' e.parts a.parts
      exact ⟨k, by simpa [List.map_map, Function.comp_def] using hk⟩

theorem weigh_kidsB : Weigh kidsB wB where
  pos n := annSize_pos _
  kids n := by
    obtain ⟨k, hk⟩ := kidsB_anns n
    have : (kidsB n).map wB = ((kidsB n).map (fun x => x.2.1)).map annSize := by
      simp [wB, List.map_map, Function.comp_def]
    rw [this, hk]
    have h1 := annSizes_take_le' n.2.1.parts k
    have h2 := annSize_eq n.2.1
    simp only [wB]
    omega

theorem kidsB_getElem? (e : Expr) (a : Ann) (b : Bool) (i : Nat) (x : Expr) (xa : Ann) (b' : Bool) :
    (kidsB (e, a, b))[i]? = some (x, xa, b') ↔
      e.parts[i]? = some x ∧ a.parts[i]? = some xa ∧
        b' = (if e.bodyOp?.isSome ∧ i = 1 ∧ a.parts.length = 2 then true else b) := by
  unfold kidsB Expr.children
  cases hb : e.bodyOp? with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte, List.getElem?_map]
    cases h : (e.parts.zip a.parts)[i]? with
    | none =>
      simp only [Option.map_none, reduceCtorEq, false_iff]
      intro ⟨h1, h2, _⟩
      have : (e.parts.zip a.parts)[i]? = some (x, xa) := List.getElem?_zip_eq_some.mpr ⟨h1, h2⟩
      rw [h] at this; simp at this
    | some q =>
      obtain ⟨q1, q2⟩ := q
      obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl⟩; exact ⟨h1, h2, rfl⟩
      · rintro ⟨h3, h4, rfl⟩
        rw [h1] at h3; rw [h2] at h4
        cases h3; cases h4; exact ⟨rfl, rfl, rfl⟩
  | some p =>
    obtain ⟨l, bd⟩ := p
    have hp := Expr.parts_of_bodyOp hb
    simp only [Option.isSome_some, true_and]
    split
    · rename_i l' body al ab hp' hq
      rw [hp] at hp'
      cases hp'
      rw [hq, hp]
      cases i with
      | zero => simp [eq_comm]
      | succ j =>
        cases j with
        | zero => simp
        | succ j => simp
    · rename_i hne
      simp only [List.getElem?_map]
      have hcond : ¬ (i = 1 ∧ a.parts.length = 2) := by
        rintro ⟨rfl, hl⟩
        obtain ⟨al, ab, hq⟩ := List.length_eq_two.mp hl
        exact hne l bd al ab hp hq
      simp only [hcond, ↓reduceIte]
      cases h : (e.parts.zip a.parts)[i]? with
      | none =>
        simp only [Option.map_none, reduceCtorEq, false_iff]
        intro ⟨h1, h2, _⟩
        have : (e.parts.zip a.parts)[i]? = some (x, xa) := List.getElem?_zip_eq_some.mpr ⟨h1, h2⟩
        rw [h] at this; simp at this
      | some q =>
        obtain ⟨q1, q2⟩ := q
        obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩; exact ⟨h1, h2, rfl⟩
        · rintro ⟨h3, h4, rfl⟩
          rw [h1] at h3; rw [h2] at h4
          cases h3; cases h4; exact ⟨rfl, rfl, rfl⟩

/-- A walk of the evidence is a path of the nodes of `kidsB`. -/
theorem walk_iff :
    ∀ (ns : List Nat) (e : Expr) (a : Ann) (b : Bool) (x : Expr) (xa : Ann) (b' : Bool),
      Walk Expr.AnnStep ns b (e, a) b' (x, xa) ↔ follow kidsB ns (e, a, b) = some (x, xa, b')
  | [], e, a, b, x, xa, b' => by
    simp only [Walk, follow]
    constructor
    · rintro ⟨rfl, h⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · intro h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
  | i :: ns, e, a, b, x, xa, b' => by
    simp only [Walk, follow]
    constructor
    · rintro ⟨c₁, ⟨p, pa⟩, ⟨h1, h2, h3⟩, hw⟩
      have hk : (kidsB (e, a, b))[i]? = some (p, pa, c₁) :=
        (kidsB_getElem? e a b i p pa c₁).mpr ⟨h1, h2, h3⟩
      rw [hk]
      exact (walk_iff ns p pa c₁ x xa b').mp hw
    · intro h
      cases hk : (kidsB (e, a, b))[i]? with
      | none => rw [hk] at h; simp at h
      | some k =>
        obtain ⟨p, pa, c₁⟩ := k
        rw [hk] at h
        obtain ⟨h1, h2, h3⟩ := (kidsB_getElem? e a b i p pa c₁).mp hk
        exact ⟨c₁, (p, pa), ⟨h1, h2, h3⟩, (walk_iff ns p pa c₁ x xa b').mpr h⟩


theorem fits_part {a : Ann} {e p : Expr} (h : Ann.Fits a e) {i : Nat} (hp : e.parts[i]? = some p) :
    ∃ a', a.parts[i]? = some a' ∧ Ann.Fits a' p := by
  obtain ⟨hl, hall⟩ := (by cases h with | node hl h => exact ⟨hl, h⟩ :
    a.parts.length = e.parts.length ∧ ∀ q ∈ a.parts.zip e.parts, Ann.Fits q.1 q.2)
  have hi : i < e.parts.length := (List.getElem?_eq_some_iff.mp hp).1
  have hi' : i < a.parts.length := by omega
  refine ⟨a.parts[i], List.getElem?_eq_getElem hi', hall (a.parts[i], p) ?_⟩
  exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem hi', hp⟩)

theorem fits_follow {a : Ann} {e : Expr} (h : Ann.Fits a e) :
    ∀ (ns : List Nat) (b : Bool) (x : Expr) (xa : Ann) (b' : Bool),
      follow kidsB ns (e, a, b) = some (x, xa, b') → Ann.Fits xa x
  | [], b, x, xa, b', hf => by
    simp only [follow, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl, rfl⟩ := hf
    exact h
  | i :: ns, b, x, xa, b', hf => by
    simp only [follow] at hf
    cases hk : (kidsB (e, a, b))[i]? with
    | none => rw [hk] at hf; simp at hf
    | some k =>
      obtain ⟨p, pa, c⟩ := k
      rw [hk] at hf
      obtain ⟨h1, h2, -⟩ := (kidsB_getElem? e a b i p pa c).mp hk
      obtain ⟨a', ha', hfa⟩ := fits_part h h1
      rw [h2] at ha'
      cases ha'
      exact fits_follow hfa ns c x xa b' hf

/-- The scope of the part `i` of an expression in the scope `Γ`: the body of a list operator has a
binder of the least element type of its operand (`Typed.LeastElem`). -/
noncomputable def stepN (P : Program) (Γ : Scope) (e : Expr) (i : Nat) : Option Scope :=
  match e.bodyOp? with
  | some (l, _) =>
    if i = 1 then
      (if h : ∃ E, Typed.LeastElem P Γ l E then some (Γ.push (.elem h.choose)) else none)
    else some Γ
  | none => some Γ

theorem nameStep_iff (P : Program) (Γ : Scope) (e : Expr) (i : Nat) (Γ' : Scope) (p : Expr) :
    P.NameStep Γ e i Γ' p ↔ e.parts[i]? = some p ∧ stepN P Γ e i = some Γ' := by
  cases hb : e.bodyOp? with
  | none => simp [Program.NameStep, stepN, hb, eq_comm]
  | some q =>
    obtain ⟨l, bd⟩ := q
    simp only [Program.NameStep, stepN, hb]
    by_cases hi : i = 1
    · simp only [hi, ↓reduceIte]
      constructor
      · rintro ⟨h1, E, hE, rfl⟩
        have hex : ∃ E, Typed.LeastElem P Γ l E := ⟨E, hE⟩
        refine ⟨h1, ?_⟩
        simp only [hex, ↓reduceDIte, Option.some.injEq]
        rw [Lemma.Ir.Typing.elemSub_antisymm (hex.choose_spec.2 _ hE.1) (hE.2 _ hex.choose_spec.1)]
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        by_cases hex : ∃ E, Typed.LeastElem P Γ l E
        · simp only [hex, ↓reduceDIte, Option.some.injEq] at h2
          exact ⟨hex.choose, hex.choose_spec, h2.symm⟩
        · simp only [hex, ↓reduceDIte] at h2
          simp at h2
    · simp [hi, eq_comm]

/-- The scope and the expression that the walk of the names reaches. -/
noncomputable def nameFollow (P : Program) : List Nat → Scope → Expr → Option (Scope × Expr)
  | [], Γ, e => some (Γ, e)
  | i :: ns, Γ, e =>
    match e.parts[i]?, stepN P Γ e i with
    | some p, some Γ' => nameFollow P ns Γ' p
    | _, _ => none

theorem walk_name_iff (P : Program) :
    ∀ (ns : List Nat) (Γ : Scope) (e : Expr) (Γ' : Scope) (x : Expr),
      Walk P.NameStep ns Γ e Γ' x ↔ nameFollow P ns Γ e = some (Γ', x)
  | [], Γ, e, Γ', x => by
    simp only [Walk, nameFollow, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | i :: ns, Γ, e, Γ', x => by
    simp only [Walk, nameFollow]
    constructor
    · rintro ⟨Γ₁, p, hs, hw⟩
      obtain ⟨h1, h2⟩ := (nameStep_iff P Γ e i Γ₁ p).mp hs
      rw [h1, h2]
      exact (walk_name_iff P ns Γ₁ p Γ' x).mp hw
    · intro h
      cases h1 : e.parts[i]? with
      | none => rw [h1] at h; simp at h
      | some p =>
        cases h2 : stepN P Γ e i with
        | none => rw [h1, h2] at h; simp at h
        | some Γ₁ =>
          rw [h1, h2] at h
          exact ⟨Γ₁, p, (nameStep_iff P Γ e i Γ₁ p).mpr ⟨h1, h2⟩,
            (walk_name_iff P ns Γ₁ p Γ' x).mpr h⟩

/-- A walk of the names is a walk of the evidence, where the evidence fits. -/
theorem nameFollow_follow (P : Program) {a : Ann} :
    ∀ (ns : List Nat) (Γ : Scope) (e : Expr) (Γ' : Scope) (x : Expr), Ann.Fits a e →
      ∀ (b : Bool), nameFollow P ns Γ e = some (Γ', x) →
        ∃ xa b', follow kidsB ns (e, a, b) = some (x, xa, b')
  | [], Γ, e, Γ', x, hf, b, h => by
    simp only [nameFollow, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨a, b, rfl⟩
  | i :: ns, Γ, e, Γ', x, hf, b, h => by
    simp only [nameFollow] at h
    cases h1 : e.parts[i]? with
    | none => rw [h1] at h; simp at h
    | some p =>
      cases h2 : stepN P Γ e i with
      | none => rw [h1, h2] at h; simp at h
      | some Γ₁ =>
        rw [h1, h2] at h
        obtain ⟨a', ha', hfa⟩ := fits_part hf h1
        have hk : (kidsB (e, a, b))[i]? = some (p, a',
            if e.bodyOp?.isSome ∧ i = 1 ∧ a.parts.length = 2 then true else b) :=
          (kidsB_getElem? e a b i p a' _).mpr ⟨h1, ha', rfl⟩
        obtain ⟨xa, b', hr⟩ := nameFollow_follow P ns Γ₁ p Γ' x hfa
          (if e.bodyOp?.isSome ∧ i = 1 ∧ a.parts.length = 2 then true else b) h
        exact ⟨xa, b', by simp only [follow, hk, Option.bind_some, hr]⟩


/-- A node that a path leads to is an expression of the parts of the root. -/
theorem follow_sub :
    ∀ (ns : List Nat) (n x : Nd), follow kidsB ns n = some x → x.1.Sub n.1
  | [], n, x, h => by cases h; exact Relation.ReflTransGen.refl
  | i :: ns, n, x, h => by
    simp only [follow] at h
    cases hk : (kidsB n)[i]? with
    | none => rw [hk] at h; simp at h
    | some k =>
      rw [hk] at h
      obtain ⟨e, a, b⟩ := n
      obtain ⟨p, pa, c⟩ := k
      obtain ⟨h1, -, -⟩ := (kidsB_getElem? e a b i p pa c).mp hk
      have := follow_sub ns (p, pa, c) x h
      exact Relation.ReflTransGen.trans this
        (Relation.ReflTransGen.single (List.mem_of_getElem? h1))

end Lemma.Link.SC
