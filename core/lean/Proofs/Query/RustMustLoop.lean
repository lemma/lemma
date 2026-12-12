module
public import Proofs.Query.RustMustPush

/-! Part C10b of goal 5, run 2: **the invariant of the loop of `must`** (`machine.rs`).

The stack holds ids of canonical places of places on the stack of the run (`StackOK`, `Stk`). An
id under way (`waiting`) has no set and an occurrence on the stack with every entry above it lower in
the order `m` (`μ`; `Below`); so a place that the top needs, lower than the top, is never under way,
and `push_needs` does not panic. The bottom of the stack is the entry, until its set is computed.

The potential `pot` (4 per place of `D` with a set, 2 per place under way, 1 when the top is new)
grows with every call of `compute`, the only step of the world; it is at most `4 |D| + 1`
(`pot_le`). So the measure of the world stays below `(compK ..)^[pot]` of that at the start, and
the loop ends: `(4 |D| + 2 - pot, length of the stack)` goes down. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.QueryClose

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {G : List Key → Prop}

/-! ## The bound of one step over the places of the program -/

/-- The bound of `compute` at a place whose form has at most `K` parts and branches. -/
noncomputable def compK (gE g : Nat → Nat) (D : Finset Place) (K n : Nat) : Nat :=
  (mF gE g D)^[K] (projB gE g D n + (mF gE g D)^[1 + 2 * K] n) + K

theorem grows_compK {gE g : Nat → Nat} (hgE : Monotone gE) (hg : Grows g) (D : Finset Place)
    (K : Nat) : Grows (compK gE g D K) := by
  have hF := grows_mF hgE hg D
  have hP := grows_projB hgE hg D
  have hI := grows_iterate hF (1 + 2 * K)
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · unfold compK
    have h1 := hP.1 hab
    have h2 := hI.1 hab
    have := iterate_mono hF K (show projB gE g D a + (mF gE g D)^[1 + 2 * K] a ≤
      projB gE g D b + (mF gE g D)^[1 + 2 * K] b by omega)
    omega
  · unfold compK
    have h1 := hP.2 n
    have h2 := le_iterate hF K (projB gE g D n + (mF gE g D)^[1 + 2 * K] n)
    omega

theorem compB_le_compK {gE g : Nat → Nat} (hgE : Monotone gE) (hg : Grows g) (D : Finset Place)
    {K : Nat} {x : Expr} (h1 : formLen x ≤ K) (h2 : x.strictParts.length ≤ K) (n : Nat) :
    compB gE g D x n ≤ compK gE g D K n := by
  have hF := grows_mF hgE hg D
  unfold compB compK formB
  have a1 : (mF gE g D)^[1 + 2 * formLen x] n ≤ (mF gE g D)^[1 + 2 * K] n :=
    iterate_le_iterate hF (by omega) n
  have a2 := iterate_mono hF x.strictParts.length
    (show projB gE g D n + (mF gE g D)^[1 + 2 * formLen x] n ≤
      projB gE g D n + (mF gE g D)^[1 + 2 * K] n by omega)
  have a3 := iterate_le_iterate hF h2 (projB gE g D n + (mF gE g D)^[1 + 2 * K] n)
  omega

/-! ## Places with a set, places under way -/

/-- A place has a set: some id of it is in the index. -/
def CP (ps : List Place) (kt : eval.table.KeyTable) (π : Place) : Prop :=
  ∃ c : Nat, ps[c]? = some π ∧ keyGet kt c 0 0 ≠ none

/-- A place is under way: some id of it is. -/
def WtP (ps : List Place) (wt : List Bool) (π : Place) : Prop :=
  ∃ c : Nat, ps[c]? = some π ∧ wt[c]? = some true

/-- The top of the stack is new: no set, not under way. -/
noncomputable def topNew (kt : eval.table.KeyTable) (wt : List Bool) (st : List Usize) : Nat :=
  if ∃ t, st.getLast? = some t ∧ keyGet kt t.val 0 0 = none ∧ wt[t.val]? ≠ some true then 1 else 0

/-- **The potential of a state of the loop.** -/
noncomputable def pot (D : Finset Place) (ps : List Place) (kt : eval.table.KeyTable)
    (wt : List Bool) (st : List Usize) : Nat :=
  4 * (D.filter (CP ps kt)).card + 2 * (D.filter (WtP ps wt)).card + topNew kt wt st

theorem topNew_le (kt : eval.table.KeyTable) (wt : List Bool) (st : List Usize) :
    topNew kt wt st ≤ 1 := by
  unfold topNew
  split_ifs <;> omega

/-- No place has a set and is under way. -/
theorem pot_le {D : Finset Place} {ps : List Place} {kt : eval.table.KeyTable} {wt : List Bool}
    (st : List Usize) (hnd : ps.Nodup)
    (hw : ∀ c, wt[c]? = some true → keyGet kt c 0 0 = none) :
    pot D ps kt wt st ≤ 4 * D.card + 1 := by
  have hdis : Disjoint (D.filter (CP ps kt)) (D.filter (WtP ps wt)) := by
    rw [Finset.disjoint_filter]
    rintro π - ⟨c, hc, hk⟩ ⟨c', hc', hw'⟩
    have hcc : c = c' := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hc).1 hnd).mp
      (hc.trans hc'.symm)
    subst hcc
    exact hk (hw c hw')
  have h1 := Finset.card_union_of_disjoint hdis
  have h2 : (D.filter (CP ps kt) ∪ D.filter (WtP ps wt)).card ≤ D.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have h3 := topNew_le kt wt st
  unfold pot
  omega

/-- The filters do not change when the table grows past the ids that count. -/
theorem filter_CP_ext {D : Finset Place} {ps ps' : List Place} {kt : eval.table.KeyTable}
    (hp : ps <+: ps') (hk : ∀ c, keyGet kt c 0 0 ≠ none → c < ps.length) :
    D.filter (CP ps' kt) = D.filter (CP ps kt) := by
  obtain ⟨t, rfl⟩ := hp
  refine Finset.filter_congr fun π _ => ⟨fun ⟨c, hc, hn⟩ => ⟨c, ?_, hn⟩,
    fun ⟨c, hc, hn⟩ => ⟨c, getElem?_append_of hc, hn⟩⟩
  rw [List.getElem?_append_left (hk c hn)] at hc
  exact hc

theorem filter_WtP_ext {D : Finset Place} {ps ps' : List Place} {wt : List Bool}
    (hp : ps <+: ps') (hk : ∀ c, wt[c]? = some true → c < ps.length) :
    D.filter (WtP ps' wt) = D.filter (WtP ps wt) := by
  obtain ⟨t, rfl⟩ := hp
  refine Finset.filter_congr fun π _ => ⟨fun ⟨c, hc, hn⟩ => ⟨c, ?_, hn⟩,
    fun ⟨c, hc, hn⟩ => ⟨c, getElem?_append_of hc, hn⟩⟩
  rw [List.getElem?_append_left (hk c hn)] at hc
  exact hc

/-- One more id with a set, of a place of `D` with none. -/
theorem card_CP_insert {D : Finset Place} {ps : List Place} {kt kt' : eval.table.KeyTable}
    {t : Nat} {πt : Place} (hnd : ps.Nodup) (ht : ps[t]? = some πt) (hD : πt ∈ D)
    (hnone : keyGet kt t 0 0 = none)
    (hk' : ∀ c, keyGet kt' c 0 0 ≠ none ↔ keyGet kt c 0 0 ≠ none ∨ c = t) :
    (D.filter (CP ps kt')).card = (D.filter (CP ps kt)).card + 1 := by
  have heq : D.filter (CP ps kt') = insert πt (D.filter (CP ps kt)) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hπ, c, hc, hn⟩
      rcases (hk' c).mp hn with hn | rfl
      · exact Or.inr ⟨hπ, c, hc, hn⟩
      · exact Or.inl (Option.some.inj (hc.symm.trans ht))
    · rintro (rfl | ⟨hπ, c, hc, hn⟩)
      · exact ⟨hD, t, ht, (hk' t).mpr (Or.inr rfl)⟩
      · exact ⟨hπ, c, hc, (hk' c).mpr (Or.inl hn)⟩
  have hnot : πt ∉ D.filter (CP ps kt) := by
    rintro hm
    obtain ⟨-, c, hc, hn⟩ := Finset.mem_filter.mp hm
    have hcc : c = t := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hc).1 hnd).mp
      (hc.trans ht.symm)
    subst hcc
    exact hn hnone
  rw [heq, Finset.card_insert_of_notMem hnot]

/-- The places under way when an id `t` may change: those before but that of `t`, at least. -/
theorem card_WtP_drop {D : Finset Place} {ps : List Place} {wt wt' : List Bool} {t : Nat}
    {πt : Place} (ht : ps[t]? = some πt)
    (hw : ∀ c, c ≠ t → wt[c]? = some true → wt'[c]? = some true) :
    (D.filter (WtP ps wt)).card ≤ (D.filter (WtP ps wt')).card + 1 := by
  have hsub : D.filter (WtP ps wt) ⊆ insert πt (D.filter (WtP ps wt')) := by
    intro π hm
    obtain ⟨hπ, c, hc, hn⟩ := Finset.mem_filter.mp hm
    by_cases hct : c = t
    · subst hct
      rw [Option.some.inj (hc.symm.trans ht)]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hπ, c, hc, hw c hct hn⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- The places under way after `wait t`: those before, and that of `t`. -/
theorem card_WtP_wait {D : Finset Place} {ps : List Place} {wt wt' : List Bool} {t : Nat}
    {πt : Place} (hnd : ps.Nodup) (ht : ps[t]? = some πt) (hD : πt ∈ D)
    (hw : ∀ c, wt'[c]? = some true ↔ c = t ∨ wt[c]? = some true) :
    (D.filter (WtP ps wt')).card =
      (D.filter (WtP ps wt)).card + (if wt[t]? = some true then 0 else 1) := by
  have heq : D.filter (WtP ps wt') = insert πt (D.filter (WtP ps wt)) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hπ, c, hc, hn⟩
      rcases (hw c).mp hn with rfl | hn
      · exact Or.inl (Option.some.inj (hc.symm.trans ht))
      · exact Or.inr ⟨hπ, c, hc, hn⟩
    · rintro (rfl | ⟨hπ, c, hc, hn⟩)
      · exact ⟨hD, t, ht, (hw t).mpr (Or.inl rfl)⟩
      · exact ⟨hπ, c, hc, (hw c).mpr (Or.inr hn)⟩
  rw [heq]
  split_ifs with h
  · rw [Finset.insert_eq_of_mem (Finset.mem_filter.mpr ⟨hD, t, ht, h⟩)]
    rfl
  · have hnot : πt ∉ D.filter (WtP ps wt) := by
      rintro hm
      obtain ⟨-, c, hc, hn⟩ := Finset.mem_filter.mp hm
      have hcc : c = t := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hc).1 hnd).mp
        (hc.trans ht.symm)
      subst hcc
      exact h hn
    rw [Finset.card_insert_of_notMem hnot]

/-! ## The invariant -/

/-- An id of the stack: the canonical place of a place on the stack of the run. -/
def StackOK (w : World) (Stk : List Key → Place → Prop) (T : List Key) (ps : List Place)
    (c : Nat) : Prop :=
  ∃ σ π, ps[c]? = some π ∧ Stk T σ ∧ Done w T σ π

/-- Every entry of the stack above `i` is lower in `m` than the place of `c`. -/
def Below {β : Type} [Preorder β] (m : Place → β) (ps : List Place) (st : List Usize) (i c : Nat) :
    Prop :=
  ∀ j (c' : Usize) π π', i < j → st[j]? = some c' → ps[c'.val]? = some π' → ps[c]? = some π →
    m π' < m π

/-- **The invariant of the loop of `must`**, from the world `W0` and the bound `B`, with the
entry id `c0`. -/
structure LI {β : Type} [Preorder β] (nodes : List ir.program.Node) (ctx : eval.context.Ctx)
    (w : World) (A : Annotations) (G : List Key → Prop) (Stk : List Key → Place → Prop)
    (m : Place → β) (D : Finset Place) (H : Nat → Nat) (W0 : eval.query.world.World)
    (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key) (B c0 : Nat)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (kt : eval.table.KeyTable)
    (sets : alloc.vec.Vec eval.query.machine.KeySet) (wt : alloc.vec.Vec Bool)
    (st : alloc.vec.Vec Usize) (ps : List Place) (T : List Key) : Prop where
  step : MStep nodes ctx w false G W0 heap0 ps0 T0 W heap ps T
  rep : MustsRep heap w A ps ⟨kt, sets, wt⟩
  stk : ∀ c ∈ st.val, StackOK w Stk T ps c.val
  cmp : ∀ c, keyGet kt c 0 0 ≠ none → StackOK w Stk T ps c
  wtg : ∀ c, wt.val[c]? = some true → keyGet kt c 0 0 = none ∧
    ∃ (i : Nat) (c' : Usize), st.val[i]? = some c' ∧ c'.val = c ∧ Below m ps st.val i c
  bot : keyGet kt c0 0 0 ≠ none ∨ ∃ c' : Usize, st.val[0]? = some c' ∧ c'.val = c0
  wlb : wl W heap ps T ≤ H^[pot D ps kt wt.val st.val] (wl W0 heap0 ps0 T0)
  slen : st.val.length ≤ 1 + pot D ps kt wt.val st.val * (B + 1)
  setsl : sets.val.length ≤ pot D ps kt wt.val st.val
  entl : kt.entries.val.length ≤ pot D ps kt wt.val st.val
  wtl : wt.val.length ≤ ps.length

/-- An id under way is on the stack, so of the table. -/
theorem LI.wt_lt {β : Type} [Preorder β] {Stk : List Key → Place → Prop} {m : Place → β}
    {D : Finset Place} {H : Nat → Nat} {W0 : eval.query.world.World} {heap0 : eval.heap.Heap}
    {ps0 : List Place} {T0 : List Key} {B c0 : Nat} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {kt : eval.table.KeyTable}
    {sets : alloc.vec.Vec eval.query.machine.KeySet} {wt : alloc.vec.Vec Bool}
    {st : alloc.vec.Vec Usize} {ps : List Place} {T : List Key}
    (h : LI nodes ctx w A G Stk m D H W0 heap0 ps0 T0 B c0 W heap kt sets wt st ps T) (c : Nat)
    (hc : wt.val[c]? = some true) : c < ps.length := by
  obtain ⟨-, i, c', hi, rfl, -⟩ := h.wtg c hc
  obtain ⟨σ, π, hπ, -⟩ := h.stk c' (List.mem_of_getElem? hi)
  exact (List.getElem?_eq_some_iff.mp hπ).1

/-- An id with a set is of the table. -/
theorem kt_lt {heap : eval.heap.Heap} {ps : List Place} {kt : eval.table.KeyTable}
    {sets : alloc.vec.Vec eval.query.machine.KeySet} {wt : alloc.vec.Vec Bool}
    (h : MustsRep heap w A ps ⟨kt, sets, wt⟩) (c : Nat) (hc : keyGet kt c 0 0 ≠ none) :
    c < ps.length := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hc
  obtain ⟨-, -, π, -, hπ, -⟩ := h.2 c 0 0 k hk
  exact (List.getElem?_eq_some_iff.mp hπ).1

end Lemma.Link.QueryMust
