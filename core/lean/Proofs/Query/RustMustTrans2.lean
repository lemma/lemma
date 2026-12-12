module
public import Proofs.Query.RustMustTrans

/-! Part C10b of goal 5, run 2: **the steps of the loop of `must` that call `compute` keep its
invariant**: a set computed (`LI_ok`), or the places it needs pushed (`LI_err`); and a place that
the top needs is never under way (`no_wait`: the panic of `push_needs` is impossible). In both the
potential goes up. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.QueryClose

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {G : List Key → Prop}

theorem set_false_true {l : List Bool} {t c : Nat} (ht : t < l.length) :
    (l.set t false)[c]? = some true ↔ c ≠ t ∧ l[c]? = some true := by
  by_cases hc : c = t
  · subst hc
    simp [List.getElem?_set_self ht]
  · rw [List.getElem?_set_ne (Ne.symm hc)]
    simp [hc]

variable {β : Type} [Preorder β] {Ask Stk : List Key → Place → Prop} {m : Place → β}
  {D : Finset Place} {K : Nat} {H : Nat → Nat} {W0 : eval.query.world.World}
  {heap0 : eval.heap.Heap} {ps0 : List Place} {T0 : List Key} {B c0 : Nat}

/-- **A place that the top needs is not under way**: it is lower than the top in `m`, and every
place under way is the top or above it in `m`. -/
theorem no_wait (P : MPrem w A G Ask Stk m D K) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {kt : eval.table.KeyTable}
    {sets : alloc.vec.Vec eval.query.machine.KeySet} {wt : alloc.vec.Vec Bool}
    {st : alloc.vec.Vec Usize} {ps ps1 : List Place} {T T1 : List Key}
    (h : LI nodes ctx w A G Stk m D H W0 heap0 ps0 T0 B c0 W heap kt sets wt st ps T)
    {t : Usize} {st0 : List Usize} (hst : st.val = st0 ++ [t]) {σt πt : Place}
    (hπt : ps[t.val]? = some πt) (hSt : Stk T σt) (hdt : Done w T σt πt)
    (hp : ps <+: ps1) (htp : T <+: T1) (hG : G T1) {wt1 : List Bool}
    (hw1 : ∀ c, wt1[c]? = some true ↔ c = t.val ∨ wt.val[c]? = some true) (c : Nat) (π : Place)
    (hc : ps1[c]? = some π) (hQ : ∃ σ, MustNeeds w πt σ ∧ Done w T1 σ π) :
    wt1[c]? ≠ some true := by
  intro hwc
  obtain ⟨σ, hn, hd⟩ := hQ
  obtain ⟨t', rfl⟩ := hp
  have hlt : m π < m πt := P.lt T1 σt πt σ π hG (P.mono T T1 σt htp hSt) (done_prefix htp hdt) hn hd
  have htop : c = t.val → False := by
    intro e
    subst e
    rw [getElem?_append_of hπt] at hc
    cases hc
    exact lt_irrefl _ hlt
  rcases (hw1 c).mp hwc with e | hwc
  · exact htop e
  · obtain ⟨-, i, c', hi, hc', hb⟩ := h.wtg c hwc
    have hcl := h.wt_lt c hwc
    rw [List.getElem?_append_left hcl] at hc
    rw [hst] at hi
    by_cases hil : i < st0.length
    · have h1 := hb st0.length t π πt hil (by rw [hst]; simp) hπt hc
      exact lt_asymm hlt h1
    · rw [List.getElem?_append_right (by omega)] at hi
      have hi0 : i - st0.length = 0 := by
        have := (List.getElem?_eq_some_iff.mp hi).1
        simp at this
        omega
      rw [hi0] at hi
      cases hi
      exact htop hc'.symm

/-- The potential after a step that keeps the sets, adds `t` under way and pushes a new top. -/
theorem topNew_top {kt : eval.table.KeyTable} {wt : List Bool} {st0 : List Usize} {t : Usize}
    (h : keyGet kt t.val 0 0 = none) :
    topNew kt wt (st0 ++ [t]) = if wt[t.val]? = some true then 0 else 1 := by
  unfold topNew
  split_ifs with hx hw hw
  · obtain ⟨t', ht', -, hn⟩ := hx
    rw [List.getLast?_concat] at ht'
    cases ht'
    exact absurd hw hn
  · rfl
  · rfl
  · exact absurd ⟨t, by rw [List.getLast?_concat], h, hw⟩ hx

end Lemma.Link.QueryMust
