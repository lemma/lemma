module

public import Proofs.QueryOutcomeChain

/-! Part OE of goal 5, run 10: **one place of a chain per slot** (Claim A of the count of one
chain).

The slot of a place is the instance of its frame, the owner of its frame, the operators its frame
binds and its expression: what ties it to an occurrence of the program (`TiedW`), with the
instance. Two places of one slot differ only in the thunks or the positions of their binders.

A chain holds at most one place per slot (`OneSlot`) when no place of a chain in the frame of one of
its places forks from that frame (`NoFork`): a frame `Ψ` forks from `Φ` (`Forks`) when it has the same
instance and owner, the same binders outside some binder, and there a binder of the same operator
bound to another thunk or position: `Ψ` is in the body of the operator of that binder at another
element than `Φ`. Two places of one slot on a chain give exactly that: the later is in a chain in the
frame of the earlier (`chainF_tail`), and their binders, of the same operators, differ, so at the
outermost binder where they differ the later forks from the earlier (`fork_of_ne`).

`NoFork` is what the world must keep for Claim A: an element of the list of an operator nests no
place in the body of that operator at another element (the element is made before the body is
evaluated). `GoodP` and `Made` do not give it (they bound a binder by `μ`, not by what it nests). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeChain

/-! ## Forks -/

/-- **`Ψ` forks from `Φ`**: the same instance and owner, the same binders outside some binder, and
there a binder of the same operator bound to another thunk or position. -/
def Forks (Φ Ψ : Frame) : Prop :=
  Ψ.instance = Φ.instance ∧ Ψ.owner = Φ.owner ∧
    ∃ (xs ys rest : List ((Thunk × Nat) × Expr)) (β β' : Thunk × Nat) (op : Expr),
      Φ.bound = xs ++ (β, op) :: rest ∧ Ψ.bound = ys ++ (β', op) :: rest ∧ β ≠ β'

/-- **No place of a chain in the frame `Φ` forks from `Φ`.** -/
def NoFork (Φ : Frame) : Prop :=
  ∀ cs, ChainF Φ cs → ∀ ρ ∈ cs, ¬ Forks Φ ρ.frame

/-- **One place of a chain per slot** (Claim A): two places of `cs` with the same instance, owner,
operators and expression are the same place. -/
def OneSlot (cs : List Place) : Prop :=
  ∀ ρ ∈ cs, ∀ σ ∈ cs, ρ.frame.instance = σ.frame.instance → ρ.frame.owner = σ.frame.owner →
    ρ.frame.operators = σ.frame.operators → ρ.expr = σ.expr → ρ = σ

/-- What follows a place of `cs` is a chain in the frame of that place. -/
def ChainTails (cs : List Place) : Prop :=
  ∀ xs ρ ys, cs = xs ++ ρ :: ys → ChainF ρ.frame ys

/-! ## The tails of a chain -/

theorem chainF_tail : ∀ {Φ : Frame} (xs : List Place) {ρ : Place} {ys : List Place},
    ChainF Φ (xs ++ ρ :: ys) → ChainF ρ.frame ys
  | _, [], _, _, h => (chainF_cons h).2
  | _, _ :: xs, _, _, h => chainF_tail xs (chainF_cons h).2

theorem chainF_tails {Φ : Frame} {cs : List Place} (h : ChainF Φ cs) : ChainTails cs := by
  intro xs ρ ys he
  subst he
  exact chainF_tail xs h

theorem chainT_tails {t : Thunk} {cs : List Place} (h : ChainT t cs) : ChainTails cs := by
  intro xs ρ ys he
  subst he
  cases xs with
  | nil => exact (chainT_cons h).2
  | cons _ xs => exact chainF_tail xs (chainT_cons h).2

theorem chainV_tails {v : Value} {cs : List Place} (h : ChainV v cs) : ChainTails cs := by
  intro xs ρ ys he
  subst he
  cases xs with
  | nil => exact (chainV_cons' h rfl).2
  | cons _ xs => exact chainF_tail xs (chainV_cons' h rfl).2

theorem chainI_tails {i : Instance} {cs : List Place} (h : ChainI i cs) : ChainTails cs := by
  intro xs ρ ys he
  subst he
  cases xs with
  | nil => exact (chainI_cons' h rfl).2
  | cons _ xs => exact chainF_tail xs (chainI_cons' h rfl).2

/-! ## Two binder lists of the same operators that differ fork -/

/-- Two lists of binders with the same operators that differ are equal outside some binder, and
there differ in the thunk or the position. -/
theorem fork_of_ne : ∀ {bs bs' : List ((Thunk × Nat) × Expr)}, bs.map (·.2) = bs'.map (·.2) →
    bs ≠ bs' → ∃ (xs ys rest : List ((Thunk × Nat) × Expr)) (β β' : Thunk × Nat) (op : Expr),
      bs = xs ++ (β, op) :: rest ∧ bs' = ys ++ (β', op) :: rest ∧ β ≠ β'
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, hm, _ => by simp at hm
  | _ :: _, [], hm, _ => by simp at hm
  | (β, op) :: bt, (β', op') :: bt', hm, hne => by
    simp only [List.map_cons, List.cons.injEq] at hm
    obtain ⟨rfl, hm⟩ := hm
    by_cases ht : bt = bt'
    · subst ht
      refine ⟨[], [], bt, β, β', op, rfl, rfl, fun hb => hne (by rw [hb])⟩
    · obtain ⟨xs, ys, rest, γ, γ', op'', h1, h2, h3⟩ := fork_of_ne hm ht
      exact ⟨(β, op) :: xs, (β', op) :: ys, rest, γ, γ', op'', by rw [h1]; rfl,
        by rw [h2]; rfl, h3⟩

theorem frame_ext {Φ Ψ : Frame} (hi : Φ.instance = Ψ.instance) (hb : Φ.bound = Ψ.bound)
    (ho : Φ.owner = Ψ.owner) : Φ = Ψ := by
  obtain ⟨i, bs, ow⟩ := Φ
  obtain ⟨i', bs', ow'⟩ := Ψ
  simp only [Frame.instance, Frame.bound, Frame.owner] at hi hb ho
  subst hi hb ho
  rfl

/-- Two places of one slot in different frames: the second forks from the first. -/
theorem forks_of_slot {ρ σ : Place} (hi : ρ.frame.instance = σ.frame.instance)
    (ho : ρ.frame.owner = σ.frame.owner) (hop : ρ.frame.operators = σ.frame.operators)
    (he : ρ.expr = σ.expr) (hne : ρ ≠ σ) : Forks ρ.frame σ.frame := by
  have hb : ρ.frame.bound ≠ σ.frame.bound := by
    intro hb
    apply hne
    obtain ⟨Φ, e⟩ := ρ
    obtain ⟨Ψ, e'⟩ := σ
    simp only at hi ho hb he
    rw [frame_ext hi hb ho, he]
  obtain ⟨xs, ys, rest, β, β', op, h1, h2, h3⟩ := fork_of_ne hop hb
  exact ⟨hi.symm, ho.symm, xs, ys, rest, β, β', op, h1, h2, h3⟩

/-! ## Claim A from `NoFork` -/

/-- **Claim A**: a chain whose places are in frames from which no place of a chain in them forks
holds one place per slot. -/
theorem oneSlot_of_noFork {cs : List Place} (ht : ChainTails cs)
    (hn : ∀ ρ ∈ cs, NoFork ρ.frame) : OneSlot cs := by
  intro ρ hρ σ hσ hi ho hop he
  by_contra hne
  obtain ⟨xs, ys, hcs⟩ := List.append_of_mem hρ
  rw [hcs] at hσ
  rcases List.mem_append.mp hσ with hσ | hσ
  · -- `σ` comes before `ρ`: `ρ` is in a chain in the frame of `σ`
    obtain ⟨us, bs, has⟩ := List.append_of_mem hσ
    have hc : ChainF σ.frame (bs ++ ρ :: ys) :=
      ht us σ (bs ++ ρ :: ys) (by rw [hcs, has]; simp)
    exact hn σ (by rw [hcs, has]; simp) _ hc ρ (by simp)
      (forks_of_slot hi.symm ho.symm hop.symm he.symm (Ne.symm hne))
  · rcases List.mem_cons.mp hσ with rfl | hσ
    · exact hne rfl
    · exact hn ρ hρ _ (ht xs ρ ys hcs) σ hσ (forks_of_slot hi ho hop he hne)

end OutcomeChain

end Lemma.Ir
