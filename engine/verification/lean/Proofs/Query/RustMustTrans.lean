module
public import Proofs.Query.RustMustLoop

/-! Part C10b of goal 5, run 2: **the steps of the loop of `must` keep its invariant** (`LI`),
apart from the code: a pop of a top with a set (`LI_pop`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.QueryClose

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {G : List Key → Prop}

/-- **The facts of the run of `must` that the loop uses**, over the places `Stk` on its stack,
asked for by `Ask`, ordered by `m`, in `D`, with forms of at most `K` parts and branches. -/
structure MPrem {β : Type} [Preorder β] (w : World) (A : Annotations) (G : List Key → Prop)
    (Ask Stk : List Key → Place → Prop) (m : Place → β) (D : Finset Place) (K : Nat) : Prop where
  mono : ∀ T T' σ, T <+: T' → Stk T σ → Stk T' σ
  need : ∀ T σ π' ρ, G T → Stk T σ → Done w T σ π' → MustNeeds w π' ρ → Ask T ρ ∧ Stk T ρ
  inD : ∀ T σ π', G T → Stk T σ → Done w T σ π' → π' ∈ D
  lt : ∀ T σ π' ρ ρ', G T → Stk T σ → Done w T σ π' → MustNeeds w π' ρ → Done w T ρ ρ' →
    m ρ' < m π'
  eq : ∀ T σ π', G T → Stk T σ → Done w T σ π' → mustSet w A π' = mustRule w (mustSet w A) π'
  len : ∀ T σ π', G T → Stk T σ → Done w T σ π' →
    formLen π'.expr ≤ K ∧ π'.expr.strictParts.length ≤ K

theorem stackOK_mono {Stk : List Key → Place → Prop} {β : Type} [Preorder β] {Ask : List Key → Place → Prop}
    {m : Place → β} {D : Finset Place} {K : Nat} (P : MPrem w A G Ask Stk m D K)
    {T T' : List Key} {ps ps' : List Place} {c : Nat} (ht : T <+: T') (hp : ps <+: ps')
    (h : StackOK w Stk T ps c) : StackOK w Stk T' ps' c := by
  obtain ⟨σ, π, hπ, hs, hd⟩ := h
  obtain ⟨t, rfl⟩ := hp
  exact ⟨σ, π, getElem?_append_of hπ, P.mono T T' σ ht hs, done_prefix ht hd⟩

/-- `Below` over a longer table, for ids of the stack in the shorter one. -/
theorem below_ext {β : Type} [Preorder β] {m : Place → β} {ps ps' : List Place}
    {st st' : List Usize} {i c : Nat} (hp : ps <+: ps') (hc : c < ps.length)
    (hst : ∀ c' ∈ st', c'.val < ps.length)
    (hsub : ∀ j c', i < j → st'[j]? = some c' → st[j]? = some c')
    (h : Below m ps st i c) : Below m ps' st' i c := by
  intro j c' π π' hij hj hπ' hπ
  obtain ⟨t, rfl⟩ := hp
  have h1 := hst c' (List.mem_of_getElem? hj)
  rw [List.getElem?_append_left h1] at hπ'
  rw [List.getElem?_append_left hc] at hπ
  exact h j c' π π' hij (hsub j c' hij hj) hπ' hπ

theorem topNew_of_set {kt : eval.table.KeyTable} {wt : List Bool} {st0 : List Usize} {t : Usize}
    (h : keyGet kt t.val 0 0 ≠ none) : topNew kt wt (st0 ++ [t]) = 0 := by
  unfold topNew
  split_ifs with hx
  · obtain ⟨t', ht', hn, -⟩ := hx
    rw [List.getLast?_concat] at ht'
    cases ht'
    exact absurd hn h
  · rfl

variable {β : Type} [Preorder β] {Ask Stk : List Key → Place → Prop} {m : Place → β}
  {D : Finset Place} {K : Nat} {H : Nat → Nat} {W0 : eval.query.world.World}
  {heap0 : eval.heap.Heap} {ps0 : List Place} {T0 : List Key} {B c0 : Nat}

/-- **A pop of a top with a set keeps the invariant**, and the potential does not go down. -/
theorem LI_pop (hH : Grows H) {W : eval.query.world.World} {heap : eval.heap.Heap}
    {kt : eval.table.KeyTable} {sets : alloc.vec.Vec eval.query.machine.KeySet}
    {wt : alloc.vec.Vec Bool} {st st' : alloc.vec.Vec Usize} {ps : List Place} {T : List Key}
    (h : LI nodes ctx w A G Stk m D H W0 heap0 ps0 T0 B c0 W heap kt sets wt st ps T)
    {t : Usize} {st0 : List Usize} (hst : st.val = st0 ++ [t]) (ht : keyGet kt t.val 0 0 ≠ none)
    (hst' : st'.val = st0) :
    LI nodes ctx w A G Stk m D H W0 heap0 ps0 T0 B c0 W heap kt sets wt st' ps T ∧
      pot D ps kt wt.val st.val ≤ pot D ps kt wt.val st'.val := by
  have hpot : pot D ps kt wt.val st.val ≤ pot D ps kt wt.val st'.val := by
    unfold pot
    rw [hst, topNew_of_set ht]
    omega
  refine ⟨⟨h.step, h.rep, fun c hc => h.stk c (by rw [hst]; rw [hst'] at hc; simp [hc]), h.cmp,
    fun c hc => ?_, ?_, h.wlb.trans (iterate_le_iterate hH hpot _), ?_,
    h.setsl.trans hpot, h.entl.trans hpot, h.wtl⟩, hpot⟩
  · obtain ⟨hn, i, c', hi, hc', hb⟩ := h.wtg c hc
    refine ⟨hn, i, c', ?_, hc', fun j c'' π π' hij hj => hb j c'' π π' hij ?_⟩
    · rw [hst] at hi
      rw [hst']
      by_cases hil : i < st0.length
      · rwa [List.getElem?_append_left hil] at hi
      · rw [List.getElem?_append_right (by omega)] at hi
        have hi0 : i - st0.length = 0 := by
          have := (List.getElem?_eq_some_iff.mp hi).1
          simp at this
          omega
        rw [hi0] at hi
        cases hi
        subst hc'
        exact absurd hn ht
    · rw [hst', ← List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1, ← hst] at hj
      exact hj
  · rcases h.bot with hb | ⟨c', h0, hc'⟩
    · exact Or.inl hb
    · rw [hst] at h0
      cases st0 with
      | nil =>
        simp at h0
        subst h0
        subst hc'
        exact Or.inl ht
      | cons a st1 =>
        refine Or.inr ⟨c', ?_, hc'⟩
        rw [hst']
        simpa using h0
  · have h1 := h.slen
    have h2 : st'.val.length ≤ st.val.length := by rw [hst, hst']; simp
    have h3 := Nat.mul_le_mul_right (B + 1) hpot
    omega

end Lemma.Link.QueryMust
