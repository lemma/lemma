module
public import Proofs.Table.AppsStep

/-! The marks and the stack of a walk of the search for the applications (`WSeen`): the marked
nodes are reached from the roots, those reached from the earlier roots are marked, and the parts of
a marked node are marked or on the stack. Popping a marked node (`wseen_skip`) and marking a node
and pushing its parts (`wseen_mark`) keep it; an empty stack leaves the marks of the nodes that the
roots reach (`wseen_end`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.TableSpec

open Lemma.Link Lemma.Link.HeapSpec

/-- The marks and the stack `S` of the walk from the root `ρ`, the root `k` of `R`, of the
definition `d`. -/
def WSeen (nodes : List ir.program.Node) (d : Nat) (R : List (Option Usize × Usize)) (k ρ : Nat)
    (seen : List Usize) (S : List Nat) : Prop :=
  seen.length = nodes.length ∧
  (∀ (e : Nat) (x : Usize), seen[e]? = some x → x.val ≤ d + 1) ∧
  (∀ e, Reached nodes (R.take k) e → Stamped seen (d + 1) e) ∧
  (∀ e, Stamped seen (d + 1) e → Reached nodes (R.take k) e ∨ ReachesOutside nodes ρ e) ∧
  (∀ x nd, Stamped seen (d + 1) x → nodes[x]? = some nd → ∀ p ∈ partsOutside nd,
    Stamped seen (d + 1) p ∨ p ∈ S) ∧
  (Stamped seen (d + 1) ρ ∨ ρ ∈ S) ∧
  (∀ s ∈ S, s < nodes.length ∧ ReachesOutside nodes ρ s)

theorem wseen_skip {nodes : List ir.program.Node} {d : Nat} {R : List (Option Usize × Usize)}
    {k ρ : Nat} {seen : List Usize} {S : List Nat} {x : Nat}
    (h : WSeen nodes d R k ρ seen (S ++ [x])) (hx : Stamped seen (d + 1) x) :
    WSeen nodes d R k ρ seen S := by
  obtain ⟨hl, hle, hprev, hsound, hcl, hroot, hstk⟩ := h
  refine ⟨hl, hle, hprev, hsound, fun y nd hy hnd p hp => ?_, ?_, fun s hs => hstk s (by simp [hs])⟩
  · rcases hcl y nd hy hnd p hp with h | h
    · exact Or.inl h
    · simp only [List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · exact Or.inr h
      · exact Or.inl hx
  · rcases hroot with h | h
    · exact Or.inl h
    · simp only [List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · exact Or.inr h
      · exact Or.inl hx

theorem wseen_mark {nodes : List ir.program.Node} {d : Nat} {R : List (Option Usize × Usize)}
    {k ρ : Nat} {seen : List Usize} {S : List Nat} {x : Nat} {nd : ir.program.Node} {u : Usize}
    (h : WSeen nodes d R k ρ seen (S ++ [x])) (hnd : nodes[x]? = some nd) (hu : u.val = d + 1)
    (hparts : ∀ j ∈ partsOutside nd, j < nodes.length) :
    WSeen nodes d R k ρ (seen.set x u) (S ++ (partsOutside nd).reverse) := by
  obtain ⟨hl, hle, hprev, hsound, hcl, hroot, hstk⟩ := h
  have hxS : x < nodes.length ∧ ReachesOutside nodes ρ x := hstk x (by simp)
  have hxl : x < seen.length := by omega
  refine ⟨by simp [hl], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e y hy
    rw [getElem?_set_eq _ hxl] at hy
    split at hy
    · cases hy; omega
    · exact hle e y hy
  · intro e he
    have := hprev e he
    by_cases hxe : x = e
    · subst hxe; exact stamped_set_self hxl hu
    · exact stamped_set_of hxe this
  · intro e he
    rcases stamped_set he with rfl | he
    · exact Or.inr hxS.2
    · exact hsound e he
  · intro y n hy hn p hp
    rcases stamped_set hy with rfl | hy
    · rw [hnd] at hn
      cases hn
      exact Or.inr (by simp [hp])
    · rcases hcl y n hy hn p hp with h | h
      · by_cases hxp : x = p
        · subst hxp; exact Or.inl (stamped_set_self hxl hu)
        · exact Or.inl (stamped_set_of hxp h)
      · simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact Or.inr (by simp [h])
        · exact Or.inl (stamped_set_self hxl hu)
  · rcases hroot with h | h
    · by_cases hxp : x = ρ
      · subst hxp; exact Or.inl (stamped_set_self hxl hu)
      · exact Or.inl (stamped_set_of hxp h)
    · simp only [List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · exact Or.inr (by simp [h])
      · exact Or.inl (stamped_set_self hxl hu)
  · intro s hs
    simp only [List.mem_append, List.mem_reverse] at hs
    rcases hs with hs | hs
    · exact hstk s (by simp [hs])
    · exact ⟨hparts s hs, ReachesOutside.tail hxS.2 hnd hs⟩

/-- The nodes reached from the first `k + 1` roots: those reached from the first `k`, and from the
root `k`. -/
theorem reached_take_succ {nodes : List ir.program.Node} {R : List (Option Usize × Usize)} {k : Nat}
    {r : Option Usize × Usize} (hR : R[k]? = some r) (e : Nat) :
    Reached nodes (R.take (k + 1)) e ↔
      Reached nodes (R.take k) e ∨ ReachesOutside nodes r.2.val e := by
  rw [List.take_add_one, hR]
  simp [Reached, List.mem_append]

/-- A marked node whose parts are all marked marks every node it reaches. -/
theorem stamped_reach {nodes : List ir.program.Node} {seen : List Usize} {st : Nat}
    (hcl : ∀ x nd, Stamped seen st x → nodes[x]? = some nd → ∀ p ∈ partsOutside nd,
      Stamped seen st p) {a e : Nat} (hr : ReachesOutside nodes a e) (ha : Stamped seen st a) :
    Stamped seen st e := by
  induction hr with
  | refl => exact ha
  | step h hj _ ih => exact ih (hcl _ _ ha h _ hj)

/-- With an empty stack, the marked nodes are those that the first `k + 1` roots reach. -/
theorem wseen_end {nodes : List ir.program.Node} {d : Nat} {R : List (Option Usize × Usize)}
    {k : Nat} {r : Option Usize × Usize} {seen : List Usize} (hR : R[k]? = some r)
    (h : WSeen nodes d R k r.2.val seen []) :
    ∀ e, Stamped seen (d + 1) e ↔ Reached nodes (R.take (k + 1)) e := by
  obtain ⟨hl, hle, hprev, hsound, hcl, hroot, hstk⟩ := h
  have hcl' : ∀ x nd, Stamped seen (d + 1) x → nodes[x]? = some nd → ∀ p ∈ partsOutside nd,
      Stamped seen (d + 1) p := by
    intro x nd hx hnd p hp
    rcases hcl x nd hx hnd p hp with h | h
    · exact h
    · simp at h
  have hroot' : Stamped seen (d + 1) r.2.val := by
    rcases hroot with h | h
    · exact h
    · simp at h
  intro e
  rw [reached_take_succ hR]
  constructor
  · exact hsound e
  · rintro (h | h)
    · exact hprev e h
    · exact stamped_reach hcl' h hroot'

end Lemma.Link.TableSpec
