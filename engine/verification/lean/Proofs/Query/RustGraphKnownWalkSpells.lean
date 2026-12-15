module
public import Proofs.Query.RustGraphKnownFallback

/-! Part C6b of goal 5: the keys that the site walk spells from the node of `(root, 0)` (`WSem`) are
those of the Lean walk (`Closure.WalkSpells`), when the edges of the Rust (`Ed`) are the site edges
into definitions that lead to the units (`wsem_iff`); and the walk never comes back to `(root, 0)`:
an application lowers the number of the definition (`Program.dnum`) and a row adds a row
(`wpath_dnum`, `no_return`). -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Lemma.Link.QueryGraphKnown

open Lemma.Ir Lemma.Ir.Closure Lemma.Link

section Translate

variable {Ed : Nat → eval.heap.Seg → Nat → Prop} {c : Ctx} {L : Limits} {U : Nat → Prop}
  {sel : Nat → Nat → Prop}

/-- The edges of the Rust are the site edges into definitions that lead to the units. -/
structure EdOk (Ed : Nat → eval.heap.Seg → Nat → Prop) (c : Ctx) (U : Nat → Prop) : Prop where
  app : ∀ d n f, (∃ nm : Usize, nm.val = n ∧ Ed d (.Application nm) f) ↔
    (∃ l args, c.evidence.application d n = some (l, .apply f n args)) ∧ Leads c U f
  lab : ∀ d l f, (∃ lu : Usize, lu.val = l ∧ Ed d (.Label lu) f) ↔
    SiteEdge c d (.label l) f ∧ Leads c U f

/-- A path of the Rust walk continues a node of the Lean walk. -/
theorem walkTo_wpath (hE : EdOk Ed c U) {d r d' r' : Nat} {q : Key}
    (h : WPath Ed L.rows d r q d' r') : ∀ {p : Key}, WalkTo c L U p d r → WalkTo c L U (p ++ q) d' r' := by
  induction h with
  | nil d r => intro p hp; simpa using hp
  | @app d r f d' r' n q he _ ih =>
    intro p hp
    obtain ⟨⟨l, args, ha⟩, hf⟩ := (hE.app d n.val f).mp ⟨n, rfl, he⟩
    have := ih (WalkTo.app hp ha hf)
    simpa using this
  | @row d r f d' r' j l q he hr hj _ ih =>
    intro p hp
    obtain ⟨hs, hf⟩ := (hE.lab d l.val f).mp ⟨l, rfl, he⟩
    have := ih (WalkTo.row hp hs hf hr hj)
    simpa using this

/-- A node of the Lean walk is reached by a path of the Rust walk from `(root, 0)`. -/
theorem wpath_walkTo (hE : EdOk Ed c U) {q : Key} {d r : Nat} (h : WalkTo c L U q d r) :
    WPath Ed L.rows c.prog.root 0 q d r := by
  induction h with
  | root _ => exact .nil _ _
  | @app q d r n f l args _ he hf ih =>
    obtain ⟨nm, hnm, hEd⟩ := (hE.app d n f).mpr ⟨⟨l, args, he⟩, hf⟩
    have := wpath_app_snoc ih hEd
    rwa [hnm] at this
  | @row q d r l f j _ he hf hr hj ih =>
    obtain ⟨lu, hlu, hEd⟩ := (hE.lab d l f).mpr ⟨he, hf⟩
    have := wpath_row_snoc ih hEd hr hj
    rwa [hlu] at this

/-- **The keys spelled from `(root, 0)` are those of the Lean walk.** -/
theorem wsem_iff (hE : EdOk Ed c U) (hroot : Leads c U c.prog.root) (k : Key) :
    WSem Ed L.rows sel c.prog.root 0 k ↔ WalkSpells c L U sel k := by
  constructor
  · rintro ⟨q, d', r', f, l, hp, he, hs, rfl⟩
    obtain ⟨hse, hf⟩ := (hE.lab d' l.val f).mp ⟨l, rfl, he⟩
    exact ⟨q, d', r', l.val, f, by simpa using walkTo_wpath hE hp (WalkTo.root hroot), hse, hf, hs,
      rfl⟩
  · rintro ⟨q, d, r, l, f, hw, hse, hf, hs, rfl⟩
    obtain ⟨lu, rfl, hEd⟩ := (hE.lab d l f).mpr ⟨hse, hf⟩
    exact ⟨q, d, r, f, lu, wpath_walkTo hE hw, hEd, hs, rfl⟩

/-- Without leads at the root, the Lean walk spells nothing. -/
theorem walkSpells_of_not_root (hroot : ¬ Leads c U c.prog.root) (k : Key) :
    ¬ WalkSpells c L U sel k := by
  rintro ⟨q, d, r, l, f, hw, -⟩
  have : ∀ {q d r}, WalkTo c L U q d r → Leads c U c.prog.root := by
    intro q d r h
    induction h with
    | root h => exact h
    | app _ _ _ ih => exact ih
    | row _ _ _ _ _ ih => exact ih
  exact hroot (this hw)

end Translate

section NoReturn

variable {Ed : Nat → eval.heap.Seg → Nat → Prop} {Lr : Nat}

/-- **Along a path the rows grow, and without a row the number of the definition does not grow; an
application lowers it.** -/
theorem wpath_dnum {dn : Nat → Nat} (hdn : ∀ d n f, Ed d (.Application n) f → dn f < dn d)
    {d r d' r' : Nat} {q : Key} (h : WPath Ed Lr d r q d' r') :
    r ≤ r' ∧ (r' = r → dn d' ≤ dn d) := by
  induction h with
  | nil d r => exact ⟨le_rfl, fun _ => le_rfl⟩
  | app he _ ih =>
    have := hdn _ _ _ he
    exact ⟨ih.1, fun h => by have := ih.2 h; omega⟩
  | row _ _ _ _ ih => exact ⟨by omega, fun h => by omega⟩

/-- **No application from a node of rows `0` reached from `(root, 0)` goes back to the root.** -/
theorem no_return {dn : Nat → Nat} (hdn : ∀ d n f, Ed d (.Application n) f → dn f < dn d)
    {root d : Nat} {q : Key} (h : WPath Ed Lr root 0 q d 0) {n : Usize} :
    ¬ Ed d (.Application n) root := by
  intro he
  have h1 := (wpath_dnum hdn h).2 rfl
  have h2 := hdn _ _ _ he
  omega

end NoReturn

end Lemma.Link.QueryGraphKnown
