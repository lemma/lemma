module
public import Proofs.Query.RustMustComputeL
public import Proofs.Query.RustMustTransErr
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Route B, layer 6 (rd-run-19): **the invariant of the loop of `must` in the ledger** (`LIL`):
that of `LI` (RustMustLoop.lean) with the world a step of the ledger (`MStepL`) and without the
bound on the world (`wlb`). The length of the stack (rd-run-23): every position past the first is
at most `1 + nd` above a position of an id under way, lower than it in the order (`cov`); one top
pushes at most `1 + nd` places (`compute_specL`), so the stack below a top `t` holds at most
`Σ (1 + nd)` over the places of `D` other than the place of `t` (`LIL.top_len`). The transitions:
`LIL_pop`, `LIL_ok`, `LIL_err`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.QueryClose Lemma.Link.RoomLedger

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {G : List Key → Prop}

/-- **Positions of the stack covered by places under way are counted by `Σ (1 + nd)`**: if every
position `1 ≤ q ≤ n` is at most `1 + nd π` above a position `p < q` of an id `c` with place `π` in
`D'`, with every entry above `p` lower than `π` in the order (`Below`), then `n ≤ Σ_{π ∈ D'} (1 + nd π)`.
A place is the place of one id (`ps` has no duplicates), and an id is `Below` at one position at
most, so the pairs `(π, q - p - 1)` are distinct. -/
theorem cover_count {β : Type} [Preorder β] {m : Place → β} {ps : List Place} {st : List Usize}
    (hnd : ps.Nodup) {D' : Finset Place} (n : Nat)
    (hcov : ∀ q, 1 ≤ q → q ≤ n → ∃ (p : Nat) (c : Usize) (π : Place), p < q ∧
      st[p]? = some c ∧ ps[c.val]? = some π ∧ q ≤ p + 1 + nd w π ∧ Below m ps st p c.val ∧
      π ∈ D') :
    n ≤ ∑ π ∈ D', (1 + nd w π) := by
  have hI : (Finset.Icc 1 n).card = n := by simp
  have hT : (D'.sigma fun π => Finset.range (1 + nd w π)).card = ∑ π ∈ D', (1 + nd w π) := by
    rw [Finset.card_sigma]
    simp
  rw [← hI, ← hT]
  refine Finset.card_le_card_of_forall_subsingleton
    (fun q (x : Σ _ : Place, Nat) => ∃ (p : Nat) (c : Usize), p < q ∧ st[p]? = some c ∧
      ps[c.val]? = some x.1 ∧ Below m ps st p c.val ∧ q = p + 1 + x.2) ?_ ?_
  · intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hq
    obtain ⟨p, c, π, hpq, hp, hc, hle, hb, hD⟩ := hcov q h1 h2
    refine ⟨⟨π, q - p - 1⟩, Finset.mem_sigma.mpr ⟨hD, Finset.mem_range.mpr (show q - p - 1 < 1 + nd w π by omega)⟩,
      p, c, hpq, hp, hc, hb, by dsimp only; omega⟩
  · rintro x - q1 ⟨-, p1, c1, hp1, hs1, hc1, hb1, hq1⟩ q2 ⟨-, p2, c2, hp2, hs2, hc2, hb2, hq2⟩
    have hcc : c1.val = c2.val := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hc1).1
      hnd).mp (hc1.trans hc2.symm)
    have hpp : p1 = p2 := by
      rcases Nat.lt_trichotomy p1 p2 with h | h | h
      · exact absurd (hb1 p2 c2 x.1 x.1 h hs2 hc2 hc1) (lt_irrefl _)
      · exact h
      · exact absurd (hb2 p1 c1 x.1 x.1 h hs1 hc1 hc2) (lt_irrefl _)
    show q1 = q2
    omega

/-- `Below` over a stack whose entries are entries of another. -/
theorem below_of_sub {β : Type} [Preorder β] {m : Place → β} {ps : List Place}
    {st st' : List Usize} {i c : Nat}
    (hs : ∀ (j : Nat) (c' : Usize), st'[j]? = some c' → st[j]? = some c')
    (h : Below m ps st i c) : Below m ps st' i c :=
  fun j c' π π' hij hj hπ' hπ => h j c' π π' hij (hs j c' hj) hπ' hπ

/-- **The invariant of the loop of `must` in the ledger**, from the world `W0`, with the entry id
`c0`. -/
structure LIL {β : Type} [Preorder β] (nodes : List ir.program.Node) (Λ : Ledg)
    (ctx : eval.context.Ctx) (w : World) (A : Annotations) (G : List Key → Prop)
    (Stk : List Key → Place → Prop) (m : Place → β) (D : Finset Place) (W0 : eval.query.world.World)
    (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key) (c0 : Nat)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (kt : eval.table.KeyTable)
    (sets : alloc.vec.Vec eval.query.machine.KeySet) (wt : alloc.vec.Vec Bool)
    (st : alloc.vec.Vec Usize) (ps : List Place) (T : List Key) : Prop where
  step : MStepL nodes Λ ctx w false G W0 heap0 ps0 T0 W heap ps T
  rep : MustsRep heap w A ps ⟨kt, sets, wt⟩
  stk : ∀ c ∈ st.val, StackOK w Stk T ps c.val
  fin : ∀ c ∈ st.val, FinishedCanon W c
  cmp : ∀ c, keyGet kt c 0 0 ≠ none → StackOK w Stk T ps c
  wtg : ∀ c, wt.val[c]? = some true → keyGet kt c 0 0 = none ∧
    ∃ (i : Nat) (c' : Usize), st.val[i]? = some c' ∧ c'.val = c ∧ Below m ps st.val i c
  bot : keyGet kt c0 0 0 ≠ none ∨ ∃ c' : Usize, st.val[0]? = some c' ∧ c'.val = c0
  cov : ∀ q, 1 ≤ q → q < st.val.length → ∃ (p : Nat) (c : Usize) (π : Place), p < q ∧
    st.val[p]? = some c ∧ ps[c.val]? = some π ∧ q ≤ p + 1 + nd w π ∧
    wt.val[c.val]? = some true ∧ Below m ps st.val p c.val
  setsl : sets.val.length ≤ pot D ps kt wt.val st.val
  entl : kt.entries.val.length ≤ pot D ps kt wt.val st.val
  wtl : wt.val.length ≤ ps.length

/-- An id under way is on the stack, so of the table. -/
theorem LIL.wt_lt {β : Type} [Preorder β] {Stk : List Key → Place → Prop} {m : Place → β}
    {D : Finset Place} {W0 : eval.query.world.World} {heap0 : eval.heap.Heap}
    {ps0 : List Place} {T0 : List Key} {c0 : Nat} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {kt : eval.table.KeyTable}
    {sets : alloc.vec.Vec eval.query.machine.KeySet} {wt : alloc.vec.Vec Bool}
    {st : alloc.vec.Vec Usize} {ps : List Place} {T : List Key}
    (h : LIL nodes Λ ctx w A G Stk m D W0 heap0 ps0 T0 c0 W heap kt sets wt st ps T) (c : Nat)
    (hc : wt.val[c]? = some true) : c < ps.length := by
  obtain ⟨-, i, c', hi, rfl, -⟩ := h.wtg c hc
  obtain ⟨σ, π, hπ, -⟩ := h.stk c' (List.mem_of_getElem? hi)
  exact (List.getElem?_eq_some_iff.mp hπ).1

variable {β : Type} [Preorder β] {Ask Stk : List Key → Place → Prop} {m : Place → β}
  {D : Finset Place} {K : Nat} {W0 : eval.query.world.World}
  {heap0 : eval.heap.Heap} {ps0 : List Place} {T0 : List Key} {c0 : Nat}

/-- `D` has at most `Σ (1 + nd)` places. -/
theorem card_le_sum_nd (D : Finset Place) : D.card ≤ ∑ π ∈ D, (1 + nd w π) := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun _ _ => by omega

/-- **The length of the stack under its top** (rd-run-23, rd-run-27): below a top `t` with place
`πt`, the stack together with the `1 + nd πt` places `t` may push holds at most `Σ (1 + nd)` over
any set `D'` that holds the places of the stack of the table `T` of the state (for `must`, the
places of the stack of the one run, `MDcT`): the positions past the first are covered by the places
under way below them (`cover_count`), which are places of `D'` other than `πt` (an id `Below` at a
position is not above it). -/
theorem LIL.top_len {W : eval.query.world.World}
    {heap : eval.heap.Heap} {kt : eval.table.KeyTable}
    {sets : alloc.vec.Vec eval.query.machine.KeySet} {wt : alloc.vec.Vec Bool}
    {st : alloc.vec.Vec Usize} {ps : List Place} {T : List Key}
    (h : LIL nodes Λ ctx w A G Stk m D W0 heap0 ps0 T0 c0 W heap kt sets wt st ps T)
    {D' : Finset Place} (hD' : ∀ σ π', Stk T σ → Done w T σ π' → π' ∈ D')
    {t : Usize} {st0 : List Usize} (hst : st.val = st0 ++ [t]) {πt : Place}
    (hπt : ps[t.val]? = some πt) :
    st0.length + (1 + nd w πt) ≤ ∑ π ∈ D', (1 + nd w π) := by
  have hM := h.step.state
  have hnd := hM.rep.table.2.1
  have hD : ∀ (c : Usize) π, c ∈ st.val → ps[c.val]? = some π → π ∈ D' := by
    intro c π hc hπ
    obtain ⟨σ, π', hπ', hs, hd⟩ := h.stk c hc
    rw [hπ] at hπ'
    cases hπ'
    exact hD' σ π hs hd
  have htD : πt ∈ D' := hD t πt (by rw [hst]; simp) hπt
  have hcnt := cover_count (w := w) (m := m) (st := st.val) hnd (D' := D'.erase πt) st0.length
    (fun q h1 h2 => by
      obtain ⟨p, c, π, hpq, hp, hc, hle, -, hb⟩ := h.cov q h1 (by rw [hst]; simp; omega)
      refine ⟨p, c, π, hpq, hp, hc, hle, hb,
        Finset.mem_erase.mpr ⟨fun he => ?_, hD c π (List.mem_of_getElem? hp) hc⟩⟩
      subst he
      have hct : c.val = t.val := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hc).1
        hnd).mp (hc.trans hπt.symm)
      rw [hct] at hb
      exact lt_irrefl _ (hb st0.length t π π (by omega) (by rw [hst]; simp) hπt hπt))
  have := Finset.add_sum_erase D' (fun π => 1 + nd w π) htD
  omega

/-- **The potential against a set that holds the places of the stack** (rd-run-27): a place with a
set or under way is the place of an id of the stack of the table `T` of the state (`cmp`, `wtg`,
`stk`), so in `D'`; no place has both (`pot_le`). -/
theorem LIL.pot_le_of {W : eval.query.world.World}
    {heap : eval.heap.Heap} {kt : eval.table.KeyTable}
    {sets : alloc.vec.Vec eval.query.machine.KeySet} {wt : alloc.vec.Vec Bool}
    {st : alloc.vec.Vec Usize} {ps : List Place} {T : List Key}
    (h : LIL nodes Λ ctx w A G Stk m D W0 heap0 ps0 T0 c0 W heap kt sets wt st ps T)
    {D' : Finset Place} (hD' : ∀ σ π', Stk T σ → Done w T σ π' → π' ∈ D') :
    pot D ps kt wt.val st.val ≤ 4 * D'.card + 1 := by
  have hnd := h.step.state.rep.table.2.1
  have hok : ∀ (c : Nat) π, ps[c]? = some π → StackOK w Stk T ps c → π ∈ D' := by
    intro c π hπ hs
    obtain ⟨σ, π', hπ', hs, hd⟩ := hs
    rw [hπ] at hπ'
    cases hπ'
    exact hD' σ π hs hd
  have hdis : Disjoint (D.filter (CP ps kt)) (D.filter (WtP ps wt.val)) := by
    rw [Finset.disjoint_filter]
    rintro π - ⟨c, hc, hk⟩ ⟨c', hc', hw'⟩
    have hcc : c = c' := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hc).1 hnd).mp
      (hc.trans hc'.symm)
    subst hcc
    exact hk (h.wtg c hw').1
  have h1 := Finset.card_union_of_disjoint hdis
  have h2 : (D.filter (CP ps kt) ∪ D.filter (WtP ps wt.val)).card ≤ D'.card := by
    refine Finset.card_le_card fun π hπ => ?_
    rcases Finset.mem_union.mp hπ with hπ | hπ
    · obtain ⟨c, hc, hk⟩ := (Finset.mem_filter.mp hπ).2
      exact hok c π hc (h.cmp c hk)
    · obtain ⟨c, hc, hw'⟩ := (Finset.mem_filter.mp hπ).2
      obtain ⟨-, i, c', hi, rfl, -⟩ := h.wtg c hw'
      exact hok c'.val π hc (h.stk c' (List.mem_of_getElem? hi))
  have h3 := topNew_le kt wt.val st.val
  unfold pot
  omega

/-- **A pop of a top with a set keeps the invariant**, and the potential does not go down. -/
theorem LIL_pop {W : eval.query.world.World} {heap : eval.heap.Heap}
    {kt : eval.table.KeyTable} {sets : alloc.vec.Vec eval.query.machine.KeySet}
    {wt : alloc.vec.Vec Bool} {st st' : alloc.vec.Vec Usize} {ps : List Place} {T : List Key}
    (h : LIL nodes Λ ctx w A G Stk m D W0 heap0 ps0 T0 c0 W heap kt sets wt st ps T)
    {t : Usize} {st0 : List Usize} (hst : st.val = st0 ++ [t]) (ht : keyGet kt t.val 0 0 ≠ none)
    (hst' : st'.val = st0) :
    LIL nodes Λ ctx w A G Stk m D W0 heap0 ps0 T0 c0 W heap kt sets wt st' ps T ∧
      pot D ps kt wt.val st.val ≤ pot D ps kt wt.val st'.val := by
  have hpot : pot D ps kt wt.val st.val ≤ pot D ps kt wt.val st'.val := by
    unfold pot
    rw [hst, topNew_of_set ht]
    omega
  refine ⟨⟨h.step, h.rep, fun c hc => h.stk c (by rw [hst]; rw [hst'] at hc; simp [hc]),
    fun c hc => h.fin c (by rw [hst]; rw [hst'] at hc; simp [hc]), h.cmp,
    fun c hc => ?_, ?_, ?_,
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
  · intro q h1 h2
    have hq0 : q < st0.length := by rw [← hst']; exact h2
    obtain ⟨p, c, π, hpq, hp, hc, hle, hw, hb⟩ := h.cov q h1 (by rw [hst]; simp; omega)
    refine ⟨p, c, π, hpq, ?_, hc, hle, hw, below_of_sub (fun j c' hj => ?_) hb⟩
    · rw [hst', ← List.getElem?_append_left (show p < st0.length by omega), ← hst]
      exact hp
    · rw [hst]
      rw [hst'] at hj
      exact getElem?_append_of hj

/-- **A place that the top needs is not under way**: it is lower than the top in `m`, and every
place under way is the top or above it in `m`. -/
theorem no_waitL (P : MPrem w A G Ask Stk m D K) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {kt : eval.table.KeyTable}
    {sets : alloc.vec.Vec eval.query.machine.KeySet} {wt : alloc.vec.Vec Bool}
    {st : alloc.vec.Vec Usize} {ps ps1 : List Place} {T T1 : List Key}
    (h : LIL nodes Λ ctx w A G Stk m D W0 heap0 ps0 T0 c0 W heap kt sets wt st ps T)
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

/-- **A set computed keeps the invariant.** -/
theorem LIL_ok (P : MPrem w A G Ask Stk m D K) {W W1 : eval.query.world.World}
    {heap heap1 : eval.heap.Heap} {kt kt1 : eval.table.KeyTable}
    {sets sets1 : alloc.vec.Vec eval.query.machine.KeySet} {wt wt2 : alloc.vec.Vec Bool}
    {st st' : alloc.vec.Vec Usize} {ps ps1 : List Place} {T T1 : List Key}
    (h : LIL nodes Λ ctx w A G Stk m D W0 heap0 ps0 T0 c0 W heap kt sets wt st ps T)
    {t : Usize} {st0 : List Usize} (hst : st.val = st0 ++ [t]) (ht : keyGet kt t.val 0 0 = none)
    {πt : Place} (hπt : ps[t.val]? = some πt)
    (hst1 : MStepL nodes Λ ctx w false G W heap ps T W1 heap1 ps1 T1)
    (hms1 : MustsRep heap1 w A ps1 ⟨kt, sets, wt⟩)
    {s : eval.query.machine.KeySet} (hks : KSet heap1 s (mustRule w (mustSet w A) πt))
    {i1 : Usize} (hi1 : i1.val = sets.val.length) {b : Bool}
    (hins : Inserted kt (t, 0#usize, 0#usize) i1 (b, kt1)) (hwk : WfKeyTable kt1)
    (hsets : sets1.val = sets.val ++ [s]) {k : Nat}
    (hl : t.val < (wt.val ++ List.replicate k false).length)
    (hlm : (wt.val ++ List.replicate k false).length ≤ max wt.val.length (t.val + 1))
    (hwt2 : wt2.val = ((wt.val ++ List.replicate k false).set t.val true).set t.val false)
    (hst' : st'.val = st0) :
    LIL nodes Λ ctx w A G Stk m D W0 heap0 ps0 T0 c0 W1 heap1 kt1 sets1 wt2 st' ps1 T1 ∧
      pot D ps kt wt.val st.val < pot D ps1 kt1 wt2.val st'.val := by
  have hM := h.step.state
  have hnd := hM.rep.table.2.1
  have htmem : t ∈ st.val := by rw [hst]; simp
  obtain ⟨σt, πt', hπt', hSt, hdt⟩ := h.stk t htmem
  rw [hπt] at hπt'
  cases hπt'
  have htl : t.val < ps.length := (List.getElem?_eq_some_iff.mp hπt).1
  have hD : πt ∈ D := P.inD T σt πt hM.run hSt hdt
  have hk1 : ∀ c, keyGet kt1 c 0 0 ≠ none ↔ keyGet kt c 0 0 ≠ none ∨ c = t.val := by
    intro c
    rw [kt_inserted hins c]
    by_cases hc : c = t.val
    · subst hc
      simp
    · cases keyGet kt c 0 0 <;> simp [hc]
  have hw2 : ∀ c, wt2.val[c]? = some true ↔ c ≠ t.val ∧ wt.val[c]? = some true := by
    intro c
    rw [hwt2, set_false_true (by rw [List.length_set]; exact hl)]
    constructor
    · rintro ⟨hc, hw⟩
      refine ⟨hc, ?_⟩
      rw [wait_true rfl hl c] at hw
      exact hw.resolve_left hc
    · rintro ⟨hc, hw⟩
      exact ⟨hc, (wait_true rfl hl c).mpr (Or.inr hw)⟩
  have hpre := hst1.pre
  have htpre := hst1.tpre
  -- potential
  have hC : (D.filter (CP ps1 kt1)).card = (D.filter (CP ps kt)).card + 1 := by
    rw [filter_CP_ext hpre (fun c hc => by
      rcases (hk1 c).mp hc with hc | rfl
      · exact kt_lt h.rep c hc
      · exact htl)]
    exact card_CP_insert hnd hπt hD ht hk1
  have hW : (D.filter (WtP ps wt.val)).card ≤ (D.filter (WtP ps1 wt2.val)).card + 1 := by
    rw [filter_WtP_ext hpre (fun c hc => h.wt_lt c ((hw2 c).mp hc).2)]
    exact card_WtP_drop hπt (fun c hc hw => (hw2 c).mpr ⟨hc, hw⟩)
  have htn := topNew_le kt wt.val st.val
  have hpot : pot D ps kt wt.val st.val < pot D ps1 kt1 wt2.val st'.val := by
    unfold pot
    omega
  have hbelow : ∀ c, wt2.val[c]? = some true → ∃ (i : Nat) (c' : Usize), st'.val[i]? = some c' ∧
      c'.val = c ∧ Below m ps1 st'.val i c := by
    intro c hc
    obtain ⟨hct, hwc⟩ := (hw2 c).mp hc
    obtain ⟨-, i, c', hi, hc', hb⟩ := h.wtg c hwc
    have hil : i < st0.length := by
      by_contra hil
      rw [hst, List.getElem?_append_right (by omega)] at hi
      have hi0 : i - st0.length = 0 := by
        have := (List.getElem?_eq_some_iff.mp hi).1
        simp at this
        omega
      rw [hi0] at hi
      cases hi
      exact hct hc'.symm
    refine ⟨i, c', ?_, hc', below_ext hpre (h.wt_lt c hwc)
      (fun c'' hm => ?_) (fun j c'' _ hj => ?_) hb⟩
    · rw [hst', ← List.getElem?_append_left hil, ← hst]
      exact hi
    · obtain ⟨-, π, hπ, -⟩ := h.stk c'' (by rw [hst]; rw [hst'] at hm; simp [hm])
      exact (List.getElem?_eq_some_iff.mp hπ).1
    · rw [hst', ← List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1, ← hst] at hj
      exact hj
  refine ⟨⟨h.step.trans hst1, ⟨hwk, fun a b' c' k' hk' => ?_⟩, fun c hc => ?_,
    (fun c hc => (h.fin c (by rw [hst]; rw [hst'] at hc; simp [hc])).keep hst1.keeps),
    fun c hc => ?_, fun c hc => ?_, ?_, ?_, ?_, ?_, ?_⟩, hpot⟩
  · -- the sets
    rw [keyGet_inserted hins] at hk'
    cases hold : keyGet kt a b' c' with
    | some k0 =>
      rw [hold, Option.some_or] at hk'
      have e := Option.some.inj hk'
      subst e
      obtain ⟨hb, hc, π, s0, hπ, hs0, hS⟩ := hms1.2 a b' c' k0 hold
      refine ⟨hb, hc, π, s0, hπ, ?_, hS⟩
      rw [hsets]
      exact getElem?_append_of hs0
    | none =>
      rw [hold, Option.none_or] at hk'
      split_ifs at hk' with hkey
      obtain ⟨ha, hb, hc⟩ := hkey
      cases hk'
      refine ⟨by simpa using hb.symm, by simpa using hc.symm, πt, s, ?_, ?_, ?_⟩
      · rw [← ha]
        obtain ⟨u, hu⟩ := hpre
        rw [← hu]
        exact getElem?_append_of hπt
      · rw [hsets, hi1]
        simp
      · rw [P.eq T1 σt πt hst1.state.run (P.mono T T1 σt htpre hSt) (done_prefix htpre hdt)]
        exact hks
  · exact stackOK_mono P htpre hpre (h.stk c (by rw [hst]; rw [hst'] at hc; simp [hc]))
  · rcases (hk1 c).mp hc with hc | rfl
    · exact stackOK_mono P htpre hpre (h.cmp c hc)
    · exact stackOK_mono P htpre hpre (h.stk t htmem)
  · obtain ⟨hct, hwc⟩ := (hw2 c).mp hc
    refine ⟨?_, hbelow c hc⟩
    rw [kt_inserted hins, (h.wtg c hwc).1]
    simp [hct]
  · rcases h.bot with hb | ⟨c', h0, hc'⟩
    · exact Or.inl ((hk1 c0).mpr (Or.inl hb))
    · rw [hst] at h0
      cases st0 with
      | nil =>
        simp at h0
        subst h0
        exact Or.inl ((hk1 c0).mpr (Or.inr hc'.symm))
      | cons a st2 =>
        refine Or.inr ⟨c', ?_, hc'⟩
        rw [hst']
        simpa using h0
  · intro q h1 h2
    have hq0 : q < st0.length := by rw [← hst']; exact h2
    obtain ⟨p, c, π, hpq, hp, hc, hle, hw, hb⟩ := h.cov q h1 (by rw [hst]; simp; omega)
    have hct : c.val ≠ t.val := by
      intro he
      rw [he] at hc hb
      rw [hπt] at hc
      cases hc
      exact lt_irrefl _ (hb st0.length t πt πt (by omega) (by rw [hst]; simp) hπt hπt)
    refine ⟨p, c, π, hpq, ?_, ?_, hle, (hw2 c.val).mpr ⟨hct, hw⟩,
      below_ext hpre (h.wt_lt c.val hw) (fun c'' hm => ?_) (fun j c'' _ hj => ?_) hb⟩
    · rw [hst', ← List.getElem?_append_left (show p < st0.length by omega), ← hst]
      exact hp
    · obtain ⟨u, hu⟩ := hpre
      rw [← hu]
      exact getElem?_append_of hc
    · obtain ⟨-, π, hπ, -⟩ := h.stk c'' (by rw [hst]; rw [hst'] at hm; simp [hm])
      exact (List.getElem?_eq_some_iff.mp hπ).1
    · rw [hst', ← List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1, ← hst] at hj
      exact hj
  · have := h.setsl
    rw [hsets, List.length_append, List.length_singleton]
    omega
  · have := h.entl
    have hle : kt1.entries.val.length ≤ kt.entries.val.length + 1 := by
      rcases hins with ⟨-, -, he⟩ | ⟨-, -, he⟩
      · rw [he, List.length_append, List.length_singleton]
      · cases he
        omega
    omega
  · rw [hwt2, List.length_set, List.length_set]
    have := hpre.length_le
    have := h.wtl
    omega

/-- **The places a top needs, pushed, keep the invariant.** -/
theorem LIL_err (P : MPrem w A G Ask Stk m D K) {W W1 : eval.query.world.World}
    {heap heap1 : eval.heap.Heap} {kt : eval.table.KeyTable}
    {sets : alloc.vec.Vec eval.query.machine.KeySet} {wt wt1 : alloc.vec.Vec Bool}
    {st st1 : alloc.vec.Vec Usize} {ps ps1 : List Place} {T T1 : List Key}
    (h : LIL nodes Λ ctx w A G Stk m D W0 heap0 ps0 T0 c0 W heap kt sets wt st ps T)
    {t : Usize} {st0 : List Usize} (hst : st.val = st0 ++ [t]) (ht : keyGet kt t.val 0 0 = none)
    {σt πt : Place} (hπt : ps[t.val]? = some πt) (hSt : Stk T σt) (hdt : Done w T σt πt)
    (hst1 : MStepL nodes Λ ctx w false G W heap ps T W1 heap1 ps1 T1)
    (hms1 : MustsRep heap1 w A ps1 ⟨kt, sets, wt1⟩) {k : Nat}
    (hl : t.val < (wt.val ++ List.replicate k false).length)
    (hlm : (wt.val ++ List.replicate k false).length ≤ max wt.val.length (t.val + 1))
    (hwt1 : wt1.val = (wt.val ++ List.replicate k false).set t.val true)
    {ids0 : List Usize} {cq : Usize} {πq : Place}
    (hst1v : st1.val = st.val ++ ids0 ++ [cq]) (hids : ids0.length ≤ nd w πt)
    (hcq : ps1[cq.val]? = some πq) (hcqn : ∃ c : Nat, ps1[c]? = some πq ∧ keyGet kt c 0 0 = none)
    (hfin : ∀ c ∈ ids0 ++ [cq], FinishedCanon W1 c)
    (hQ : ∀ c ∈ ids0 ++ [cq], ∃ π, ps1[c.val]? = some π ∧
      ∃ σ, MustNeeds w πt σ ∧ Done w T1 σ π) :
    LIL nodes Λ ctx w A G Stk m D W0 heap0 ps0 T0 c0 W1 heap1 kt sets wt1 st1 ps1 T1 ∧
      pot D ps kt wt.val st.val < pot D ps1 kt wt1.val st1.val := by
  have hM := h.step.state
  have hnd := hM.rep.table.2.1
  have hnd1 := hst1.state.rep.table.2.1
  have hG1 := hst1.state.run
  have hpre := hst1.pre
  have htpre := hst1.tpre
  have htl : t.val < ps.length := (List.getElem?_eq_some_iff.mp hπt).1
  have hD : πt ∈ D := P.inD T σt πt hM.run hSt hdt
  have hw1 : ∀ c, wt1.val[c]? = some true ↔ c = t.val ∨ wt.val[c]? = some true :=
    wait_true hwt1 hl
  have hlt1 : ∀ π, (∃ σ, MustNeeds w πt σ ∧ Done w T1 σ π) → m π < m πt := by
    rintro π ⟨σ, hn, hd⟩
    exact P.lt T1 σt πt σ π hG1 (P.mono T T1 σt htpre hSt) (done_prefix htpre hdt) hn hd
  have hπt1 : ps1[t.val]? = some πt := by
    obtain ⟨u, hu⟩ := hpre
    rw [← hu]
    exact getElem?_append_of hπt
  have hlen : st.val.length = st0.length + 1 := by rw [hst]; simp
  -- the new top
  have hcqk : keyGet kt cq.val 0 0 = none := by
    obtain ⟨c, hc, hn⟩ := hcqn
    have : c = cq.val := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hc).1 hnd1).mp
      (hc.trans hcq.symm)
    rw [← this]
    exact hn
  have hcqw : wt1.val[cq.val]? ≠ some true := by
    obtain ⟨π, hπ, hq⟩ := hQ cq (by simp)
    exact no_waitL P h hst hπt hSt hdt hpre htpre hG1 hw1 cq.val π hπ hq
  -- potential
  have hC : (D.filter (CP ps1 kt)).card = (D.filter (CP ps kt)).card :=
    congrArg Finset.card (filter_CP_ext hpre (kt_lt h.rep))
  have hW : (D.filter (WtP ps1 wt1.val)).card =
      (D.filter (WtP ps wt.val)).card + (if wt.val[t.val]? = some true then 0 else 1) := by
    rw [filter_WtP_ext hpre (fun c hc => by
      rcases (hw1 c).mp hc with rfl | hc
      · exact htl
      · exact h.wt_lt c hc)]
    exact card_WtP_wait hnd hπt hD hw1
  have htn0 : topNew kt wt.val st.val = if wt.val[t.val]? = some true then 0 else 1 := by
    rw [hst]
    exact topNew_top ht
  have htn1 : topNew kt wt1.val st1.val = 1 := by
    unfold topNew
    split_ifs with hx
    · rfl
    · exact absurd ⟨cq, by rw [hst1v]; simp, hcqk, hcqw⟩ hx
  have hpot : pot D ps kt wt.val st.val < pot D ps1 kt wt1.val st1.val := by
    unfold pot
    rw [hC, hW, htn0, htn1]
    split_ifs <;> omega
  -- the ids of the stack
  have hold : ∀ c ∈ st.val, c.val < ps.length := by
    intro c hc
    obtain ⟨-, π, hπ, -⟩ := h.stk c hc
    exact (List.getElem?_eq_some_iff.mp hπ).1
  have hnew : ∀ (j : Nat) (c' : Usize), st.val.length ≤ j → st1.val[j]? = some c' →
      ∃ π, ps1[c'.val]? = some π ∧ ∃ σ, MustNeeds w πt σ ∧ Done w T1 σ π := by
    intro j c' hj hc'
    rw [hst1v, List.append_assoc, List.getElem?_append_right hj] at hc'
    exact hQ c' (List.mem_of_getElem? hc')
  have hst1old : ∀ (j : Nat) (c' : Usize), j < st.val.length → st1.val[j]? = some c' → st.val[j]? = some c' := by
    intro j c' hj hc'
    rwa [hst1v, List.append_assoc, List.getElem?_append_left hj] at hc'
  have hst1st : ∀ (j : Nat) (c' : Usize), st.val[j]? = some c' → st1.val[j]? = some c' := by
    intro j c' hc'
    rw [hst1v, List.append_assoc]
    exact getElem?_append_of hc'
  have hBold : ∀ (i c : Nat), i < st0.length → c < ps.length → Below m ps st.val i c →
      Below m ps1 st1.val i c := by
    intro i c hil hcl hb j c'' π π' hij hj hπ' hπ
    obtain ⟨u, hu⟩ := hpre
    rw [← hu, List.getElem?_append_left hcl] at hπ
    by_cases hjl : j < st.val.length
    · have hj' := hst1old j c'' hjl hj
      have hc''l := hold c'' (List.mem_of_getElem? hj')
      rw [← hu, List.getElem?_append_left hc''l] at hπ'
      exact hb j c'' π π' hij hj' hπ' hπ
    · obtain ⟨π'', hπ'', hq⟩ := hnew j c'' (by omega) hj
      rw [hπ''] at hπ'
      cases hπ'
      have h1 := hlt1 _ hq
      have h2 := hb st0.length t π πt hil (by rw [hst]; simp) hπt hπ
      exact lt_trans h1 h2
  have hBtop : Below m ps1 st1.val st0.length t.val := by
    intro j c' π π' hij hj hπ' hπ
    rw [hπt1] at hπ
    cases hπ
    obtain ⟨π'', hπ'', hq⟩ := hnew j c' (by omega) hj
    rw [hπ''] at hπ'
    cases hπ'
    exact hlt1 _ hq
  refine ⟨⟨h.step.trans hst1, hms1, fun c hc => ?_, fun c hc => ?_, fun c hc => stackOK_mono P htpre hpre (h.cmp c hc),
    fun c hc => ?_, ?_, ?_, ?_, ?_, ?_⟩, hpot⟩
  · rw [hst1v, List.append_assoc] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact stackOK_mono P htpre hpre (h.stk c hc)
    · obtain ⟨π, hπ, σ, hn, hd⟩ := hQ c hc
      exact ⟨σ, π, hπ, (P.need T1 σt πt σ hG1 (P.mono T T1 σt htpre hSt)
        (done_prefix htpre hdt) hn).2, hd⟩
  · rw [hst1v, List.append_assoc] at hc
    exact (List.mem_append.mp hc).elim (fun old => (h.fin c old).keep hst1.keeps) (hfin c)
  · -- under way
    have hct : c = t.val ∨ wt.val[c]? = some true := (hw1 c).mp hc
    have hkn : keyGet kt c 0 0 = none := by
      rcases hct with rfl | hc
      · exact ht
      · exact (h.wtg c hc).1
    refine ⟨hkn, ?_⟩
    by_cases hctop : c = t.val
    · subst hctop
      refine ⟨st0.length, t, hst1st _ _ (by rw [hst]; simp), rfl, ?_⟩
      intro j c' π π' hij hj hπ' hπ
      rw [hπt1] at hπ
      cases hπ
      obtain ⟨π'', hπ'', hq⟩ := hnew j c' (by omega) hj
      rw [hπ''] at hπ'
      cases hπ'
      exact hlt1 _ hq
    · have hwc := hct.resolve_left hctop
      obtain ⟨-, i, c', hi, hc', hb⟩ := h.wtg c hwc
      have hcl := h.wt_lt c hwc
      have hil : i < st0.length := by
        by_contra hil
        rw [hst, List.getElem?_append_right (by omega)] at hi
        have hi0 : i - st0.length = 0 := by
          have := (List.getElem?_eq_some_iff.mp hi).1
          simp at this
          omega
        rw [hi0] at hi
        cases hi
        exact hctop hc'.symm
      refine ⟨i, c', hst1st _ _ hi, hc', ?_⟩
      intro j c'' π π' hij hj hπ' hπ
      obtain ⟨u, hu⟩ := hpre
      rw [← hu, List.getElem?_append_left hcl] at hπ
      by_cases hjl : j < st.val.length
      · have hj' := hst1old j c'' hjl hj
        have hc''l := hold c'' (List.mem_of_getElem? hj')
        rw [← hu, List.getElem?_append_left hc''l] at hπ'
        exact hb j c'' π π' hij hj' hπ' hπ
      · obtain ⟨π'', hπ'', hq⟩ := hnew j c'' (by omega) hj
        rw [hπ''] at hπ'
        cases hπ'
        have h1 := hlt1 _ hq
        have h2 := hb st0.length t π πt hil (by rw [hst]; simp) hπt hπ
        exact lt_trans h1 h2
  · rcases h.bot with hb | ⟨c', h0, hc'⟩
    · exact Or.inl hb
    · exact Or.inr ⟨c', hst1st _ _ h0, hc'⟩
  · -- the stack covered by the places under way
    intro q h1 h2
    have hl1 : st1.val.length = st.val.length + ids0.length + 1 := by
      rw [hst1v, List.length_append, List.length_append, List.length_singleton]
    by_cases hq : q < st.val.length
    · obtain ⟨p, c, π, hpq, hp, hc, hle, hw, hb⟩ := h.cov q h1 hq
      have hct : c.val ≠ t.val := by
        intro he
        rw [he] at hc hb
        rw [hπt] at hc
        cases hc
        exact lt_irrefl _ (hb st0.length t πt πt (by omega) (by rw [hst]; simp) hπt hπt)
      have hcl : c.val < ps.length := (List.getElem?_eq_some_iff.mp hc).1
      refine ⟨p, c, π, hpq, hst1st _ _ hp, ?_, hle, (hw1 c.val).mpr (Or.inr hw),
        hBold p c.val (by omega) hcl hb⟩
      obtain ⟨u, hu⟩ := hpre
      rw [← hu]
      exact getElem?_append_of hc
    · exact ⟨st0.length, t, πt, by omega, hst1st _ _ (by rw [hst]; simp), hπt1, by omega,
        (hw1 t.val).mpr (Or.inl rfl), hBtop⟩
  · exact h.setsl.trans hpot.le
  · exact h.entl.trans hpot.le
  · rw [hwt1, List.length_set]
    have := hpre.length_le
    have := h.wtl
    omega

end Lemma.Link.QueryMust
