module
public import Proofs.Query.RustWorldAdvance
public import Proofs.Query.RustWorldRuns

/-! Part C9a of goal 5, continued: the parts of `World::ensure` (`engine/src/core/eval/query/world.rs`)
below its loop: `push_need`, the loop that pushes the places wanted, the `advance` of a finished
place, a loop lemma with ghost data, and the order of the stack.

The order of the stack (`Lw`): a place is lower than another when it is lower in `ν`, or as high,
its own canonical place, while the other is decided as another place (the step of `advance` to a
canonical place). Decisions are kept, so the order only grows; it is transitive and irreflexive (a
place is not decided both as itself and as another). The places waiting that `ensure` put on its
stack go down in it from the bottom, and every place above one is lower: so the place that a step
asks for is not waiting (`push_need` does not panic). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

variable {w : World} {A : Annotations} {L : Limits}

/-! ## A loop with ghost data -/

/-- **A loop with ghost data**: an invariant of the state and of ghost data, and a well-founded
relation on the ghost data that every turn that goes on descends. -/
theorem loop_ghost {α β δ : Type} {r : δ → δ → Prop} (hwf : WellFounded r)
    (inv : α → δ → Prop) (post : β → Prop) (body : α → Result (ControlFlow α β))
    (hBody : ∀ x d, inv x d → body x ⦃ y =>
      match y with
      | .done z => post z
      | .cont x' => ∃ d', inv x' d' ∧ r d' d ⦄) :
    ∀ d x, inv x d → loop body x ⦃ post ⦄ := by
  intro d
  induction d using hwf.induction with
  | _ d ih =>
    intro x hx
    unfold loop
    apply WP.spec_bind (hBody x d hx)
    intro y hy
    cases y with
    | done z => simpa using hy
    | cont x' =>
      obtain ⟨d', h', hr⟩ := hy
      exact ih d' hr x' h'

/-- The lexicographic order on three numbers. -/
def Lex3 (a b : Nat × Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

theorem lex3_wf : WellFounded Lex3 := by
  have h : WellFounded (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) : Nat × Nat × Nat → _ → Prop) :=
    WellFounded.prod_lex wellFounded_lt (WellFounded.prod_lex wellFounded_lt wellFounded_lt)
  refine Subrelation.wf (fun {a b} hab => ?_) h
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  rcases hab with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩
  · exact Prod.Lex.left _ _ h1
  · dsimp only at e1; subst e1; exact Prod.Lex.right _ (Prod.Lex.left _ _ h2)
  · dsimp only at e1 e2; subst e1 e2; exact Prod.Lex.right _ (Prod.Lex.right _ h3)

/-! ## Finished places -/

/-- The place `σ` is finished: an id of it is finished. -/
def IsFin (W : eval.query.world.World) (ps : List Place) (σ : Place) : Prop :=
  ∃ i : Nat, ps[i]? = some σ ∧ W.finished.val[i]? = some true

/-- The places of `D` not finished. -/
noncomputable def unfinCount (D : Finset Place) (W : eval.query.world.World) (ps : List Place) :
    Nat :=
  (D.filter fun σ => ¬ IsFin W ps σ).card

theorem isFin_mono {W W' : eval.query.world.World} {ps ps' : List Place}
    (hf : ∀ i : Nat, W.finished.val[i]? = some true → W'.finished.val[i]? = some true)
    (hp : ps <+: ps') {σ : Place} (h : IsFin W ps σ) : IsFin W' ps' σ := by
  obtain ⟨i, h1, h2⟩ := h
  exact ⟨i, getElem?_of_prefix hp h1, hf i h2⟩

theorem unfinCount_mono (D : Finset Place) {W W' : eval.query.world.World} {ps ps' : List Place}
    (hf : ∀ i : Nat, W.finished.val[i]? = some true → W'.finished.val[i]? = some true)
    (hp : ps <+: ps') : unfinCount D W' ps' ≤ unfinCount D W ps := by
  unfold unfinCount
  refine Finset.card_le_card fun σ hσ => ?_
  simp only [Finset.mem_filter] at hσ ⊢
  exact ⟨hσ.1, fun h => hσ.2 (isFin_mono hf hp h)⟩

/-- Finishing a place of `D` that was not finished lowers the count. -/
theorem unfinCount_lt (D : Finset Place) {W W' : eval.query.world.World} {ps ps' : List Place}
    (hf : ∀ i : Nat, W.finished.val[i]? = some true → W'.finished.val[i]? = some true)
    (hp : ps <+: ps') {σ : Place} (hσ : σ ∈ D) (hu : ¬ IsFin W ps σ) (hd : IsFin W' ps' σ) :
    unfinCount D W' ps' < unfinCount D W ps := by
  unfold unfinCount
  refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, fun h => hx.2 (isFin_mono hf hp h)⟩
  · have := hsub (Finset.mem_filter.mpr ⟨hσ, hu⟩)
    exact (Finset.mem_filter.mp this).2 hd

theorem unfinCount_le (D : Finset Place) (W : eval.query.world.World) (ps : List Place) :
    unfinCount D W ps ≤ D.card :=
  Finset.card_filter_le _ _

/-! ## The order of the stack -/

/-- The id `j` is lower than the id `i`: its place is lower in `ν`, or as high, decided as itself,
while `i` is decided as another place. -/
def Lw (w : World) (A : Annotations) (W : eval.query.world.World) (ps : List Place) (j i : Nat) :
    Prop :=
  ∃ σi σj, ps[i]? = some σi ∧ ps[j]? = some σj ∧ (ν w A σj < ν w A σi ∨
    (ν w A σj = ν w A σi ∧ (∃ c : Usize, W.canon.val[i]? = some (some c) ∧ c.val ≠ i) ∧
      ∃ c : Usize, W.canon.val[j]? = some (some c) ∧ c.val = j))

theorem lw_le {W : eval.query.world.World} {ps : List Place} {j i : Nat} (h : Lw w A W ps j i)
    {σi σj : Place} (hi : ps[i]? = some σi) (hj : ps[j]? = some σj) : ν w A σj ≤ ν w A σi := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  rw [hi] at ha; rw [hj] at hb
  cases ha; cases hb
  rcases h with h | ⟨h, -⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem lw_trans {W : eval.query.world.World} {ps : List Place} {a b c : Nat}
    (h1 : Lw w A W ps a b) (h2 : Lw w A W ps b c) : Lw w A W ps a c := by
  obtain ⟨σb, σa, hb, ha, h1⟩ := h1
  obtain ⟨σc, σb', hc, hb', h2⟩ := h2
  rw [hb] at hb'
  cases hb'
  refine ⟨σc, σa, hc, ha, ?_⟩
  rcases h1 with h1 | ⟨e1, hoth, -⟩ <;> rcases h2 with h2 | ⟨e2, -, hself⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1 ▸ h2)
  · exfalso
    obtain ⟨c1, hc1, hc1v⟩ := hself
    obtain ⟨c2, hc2, hc2v⟩ := hoth
    rw [hc1] at hc2
    cases hc2
    exact hc2v hc1v

theorem lw_irrefl {W : eval.query.world.World} {ps : List Place} {i : Nat} :
    ¬ Lw w A W ps i i := by
  rintro ⟨σ, σ', h, h', hl⟩
  rw [h] at h'
  cases h'
  rcases hl with hl | ⟨-, ⟨c1, hc1, hc1v⟩, c2, hc2, hc2v⟩
  · exact lt_irrefl _ hl
  · rw [hc1] at hc2
    cases hc2
    exact hc1v hc2v

/-- The order grows with the decisions and the places. -/
theorem lw_mono {W W' : eval.query.world.World} {ps ps' : List Place}
    (hc : ∀ (i : Nat) (j : Usize), W.canon.val[i]? = some (some j) →
      W'.canon.val[i]? = some (some j))
    (hp : ps <+: ps') {j i : Nat} (h : Lw w A W ps j i) : Lw w A W' ps' j i := by
  obtain ⟨σi, σj, hi, hj, h⟩ := h
  refine ⟨σi, σj, getElem?_of_prefix hp hi, getElem?_of_prefix hp hj, ?_⟩
  rcases h with h | ⟨e, ⟨c1, hc1, hv1⟩, c2, hc2, hv2⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, ⟨c1, hc _ _ hc1, hv1⟩, c2, hc _ _ hc2, hv2⟩

/-! ## `advance` of a finished place -/

theorem advance_finished {W : eval.query.world.World} {heap : eval.heap.Heap} {id : Usize}
    (h : W.finished.val[id.val]? = some true) :
    eval.query.world.World.advance W heap id = ok (core.result.Result.Ok (), W, heap) := by
  unfold eval.query.world.World.advance
  rw [vec_index_ok h, bind_ok]
  simp

/-! ## `push_need` -/

/-- **The stack after `push_need` of the id `i`**: `i` moved to the top when it is on the stack,
else pushed. -/
def pushTop (st : List Usize) (i : Usize) : List Usize := st.erase i ++ [i]

/-- Erasing the first `a` of a list is removing the entry at its first index. -/
theorem erase_eq_eraseIdx_first {a : Usize} : ∀ (st : List Usize) (k : Nat) (hk : k < st.length),
    st[k] = a → (∀ j < k, st[j]? ≠ some a) → st.erase a = st.eraseIdx k
  | [], _, hk, _, _ => absurd hk (by simp)
  | b :: r, 0, _, hb, _ => by
    simp only [List.getElem_cons_zero] at hb
    subst hb
    simp
  | b :: r, k + 1, hk, hb, hne => by
    have hba : b ≠ a := fun e => hne 0 (by omega) (by simp [e])
    rw [List.erase_cons_tail (by simpa using hba), List.eraseIdx_cons_succ,
      erase_eq_eraseIdx_first r k (by simpa using hk) (by simpa using hb)
        (fun j hj => by simpa using hne (j + 1) (by omega))]

/-- **The first loop of `push_need`**: the first index of `qid` on the stack, or its length. -/
theorem push_need_loop0_spec (stack : alloc.vec.Vec Usize) (qid n : Usize)
    (hn : n.val = stack.val.length) (k : Usize) (hk : k.val ≤ n.val)
    (hne : ∀ j < k.val, stack.val[j]? ≠ some qid) :
    eval.query.world.World.push_need_loop0 stack qid n k ⦃ r => r.val ≤ n.val ∧
      (∀ j < r.val, stack.val[j]? ≠ some qid) ∧ (r.val < n.val → stack.val[r.val]? = some qid) ⦄ := by
  have hnm : n.val ≤ Usize.max := by scalar_tac
  unfold eval.query.world.World.push_need_loop0
  apply loop.spec_decr_nat (measure := fun k : Usize => n.val - k.val)
    (inv := fun k : Usize => k.val ≤ n.val ∧ ∀ j < k.val, stack.val[j]? ≠ some qid)
  · rintro k ⟨hk, hne⟩
    unfold eval.query.world.World.push_need_loop0.body
    by_cases hlt : k < n
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < n.val := by simpa using hlt
      have hx : stack.val[k.val]? = some stack.val[k.val] := List.getElem?_eq_getElem (by omega)
      rw [vec_index_ok hx, bind_ok]
      by_cases he : stack.val[k.val] = qid
      · simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, spec_ok]
        exact ⟨hk, hne, fun _ => by rw [hx, he]⟩
      · have hb : (stack.val[k.val] != qid) = true := by simpa using he
        simp only [hb, ↓reduceIte]
        obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; omega)
        have hk1' : k1.val = k.val + 1 := by simpa using hk1v
        rw [hk1, bind_ok, spec_ok]
        refine ⟨⟨by omega, fun j hj => ?_⟩, show n.val - k1.val < n.val - k.val by omega⟩
        by_cases hjk : j = k.val
        · subst hjk
          rw [hx]
          exact fun e => he (Option.some.inj e)
        · exact hne j (by omega)
    · simp only [hlt, ↓reduceIte, spec_ok]
      exact ⟨hk, hne, fun h => absurd (by simpa using h) hlt⟩
  · exact ⟨hk, hne⟩

/-- **The second loop of `push_need`**: the entries above the index `k0` move down by one. -/
theorem push_need_loop1_spec (n : Usize) (st : List Usize) (k0 : Nat) (hn : st.length = n.val)
    (s : alloc.vec.Vec Usize) (k : Usize)
    (hI : s.val.length = n.val ∧ k0 ≤ k.val ∧ k.val < n.val ∧ ∀ j, s.val[j]? =
      if j < k0 then st[j]? else if j < k.val then st[j + 1]? else st[j]?) :
    eval.query.world.World.push_need_loop1 s n k ⦃ r => r.val.length = n.val ∧ ∀ j, r.val[j]? =
      if j < k0 then st[j]? else if j < n.val - 1 then st[j + 1]? else st[j]? ⦄ := by
  have hnm : n.val ≤ Usize.max := by scalar_tac
  unfold eval.query.world.World.push_need_loop1
  apply loop.spec_decr_nat
    (measure := fun x : alloc.vec.Vec Usize × Usize => n.val - x.2.val)
    (inv := fun x : alloc.vec.Vec Usize × Usize => x.1.val.length = n.val ∧ k0 ≤ x.2.val ∧
      x.2.val < n.val ∧ ∀ j, x.1.val[j]? =
        if j < k0 then st[j]? else if j < x.2.val then st[j + 1]? else st[j]?)
  · rintro ⟨s, k⟩ ⟨hl, hk0, hkn, hs⟩
    dsimp only at hl hk0 hkn hs ⊢
    unfold eval.query.world.World.push_need_loop1.body
    obtain ⟨i, hi, hiv⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; omega)
    have hi' : i.val = k.val + 1 := by simpa using hiv
    rw [hi, bind_ok]
    by_cases hlt : i < n
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < n.val := by simpa using hlt
      have hx : s.val[i.val]? = some s.val[i.val] := List.getElem?_eq_getElem (by omega)
      rw [vec_index_ok hx, bind_ok]
      have hy : s.val[k.val]? = some s.val[k.val] := List.getElem?_eq_getElem (by omega)
      rw [vec_index_mut_ok hy, bind_ok]
      show (ok (cont (s.set k s.val[i.val], i)) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      have hxv : s.val[i.val] = st[k.val + 1]'(by omega) := by
        have h1 := hs i.val
        rw [hx, ite_eq_right (show ¬ i.val < k0 by omega),
          ite_eq_right (show ¬ i.val < k.val by omega)] at h1
        have h2 : st[i.val]? = some (st[k.val + 1]'(by omega)) := by
          rw [hi']; exact List.getElem?_eq_getElem _
        exact Option.some.inj (h1.trans h2)
      refine ⟨⟨by simp [hl], show k0 ≤ i.val by omega, show i.val < n.val by omega, fun j => ?_⟩,
        show n.val - i.val < n.val - k.val by omega⟩
      show (s.set k s.val[i.val]).val[j]? =
        if j < k0 then st[j]? else if j < i.val then st[j + 1]? else st[j]?
      rw [alloc.vec.Vec.set_val_eq, hxv, hi']
      by_cases hjk : j = k.val
      · subst hjk
        rw [List.getElem?_set_self (by omega), ite_eq_right (show ¬ k.val < k0 by omega),
          ite_eq_left (show k.val < k.val + 1 by omega), List.getElem?_eq_getElem (by omega)]
      · rw [List.getElem?_set_ne (Ne.symm hjk), hs j]
        by_cases h1 : j < k0
        · simp [h1]
        · by_cases h2 : j < k.val
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left (show j < k.val + 1 by omega)]
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1,
              ite_eq_right (show ¬ j < k.val + 1 by omega)]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hkn1 : k.val = n.val - 1 := by
        have : ¬ i.val < n.val := by simpa using hlt
        omega
      rw [← hkn1]
      exact ⟨hl, hs⟩
  · exact hI

/-- **`push_need`** of a place that is not waiting: its id (`World::id`) moved to the top of the
stack, or pushed (`pushTop`). -/
theorem push_need_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} (hn : WfExprs nodes)
    (hw : WfHeap nodes heap) {W : eval.query.world.World} {wid : Bool}
    {ps : List Place} {T : List Key} (h : WorldRep nodes heap W w wid ps T)
    {q : eval.outcome.Place} {σ : Place} (hq : PlaceRep nodes heap q σ)
    (hnw : ∀ i : Nat, ps[i]? = some σ → W.waiting.val[i]? ≠ some true)
    (hroom : ps.length + 2 ≤ Usize.max) {stack : alloc.vec.Vec Usize}
    (hst : stack.val.length + 1 ≤ Usize.max) :
    eval.query.world.World.push_need W q stack ⦃ r => ∃ (ps' : List Place) (i : Usize),
      (ps' = ps ∨ (σ ∉ ps ∧ ps' = ps ++ [σ])) ∧ ps'[i.val]? = some σ ∧
      WorldRep nodes heap r.1 w wid ps' T ∧ Padded W r.1 (ps'.length - ps.length) ∧
      ps <+: ps' ∧ r.2.val = pushTop stack.val i ⦄ := by
  unfold eval.query.world.World.push_need
  step with world_id_spec hn hw h hq hroom as ⟨i, W1, ps', hps', hi, h1, hpad, hpre⟩
  have hil : i.val < W1.waiting.val.length := by
    rw [h1.waitingLen]; exact (List.getElem?_eq_some_iff.mp hi).1
  have hwf : W1.waiting.val[i.val]? = some false := by
    obtain ⟨t, c, s, f, wt, a, rfl, -, -, -, hwt, -⟩ := hpad
    show wt.val[i.val]? = some false
    rw [hwt]
    by_cases hlt : i.val < W.waiting.val.length
    · rw [List.getElem?_append_left hlt]
      have hps : ps[i.val]? = some σ := by
        have hlp : i.val < ps.length := by rw [← h.waitingLen]; exact hlt
        have e := getElem?_of_prefix hpre (List.getElem?_eq_getElem hlp)
        rw [hi] at e
        cases e
        exact List.getElem?_eq_getElem hlp
      have hne := hnw _ hps
      cases hb : W.waiting.val[i.val]? with
      | none => simp at hb; omega
      | some b =>
        cases b
        · rfl
        · exact absurd hb hne
    · have hk : i.val - W.waiting.val.length < ps'.length - ps.length := by
        have : wt.val.length = W.waiting.val.length + (ps'.length - ps.length) := by
          rw [hwt]; simp
        have hil' : i.val < wt.val.length := hil
        omega
      rw [List.getElem?_append_right (by omega)]
      simp [hk]
  rw [index_usize_ok hwf, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hnl : (alloc.vec.Vec.len stack).val = stack.val.length := by simp
  refine spec_bind (push_need_loop0_spec stack i (alloc.vec.Vec.len stack) hnl 0#usize (by simp)
    (by simp)) ?_
  rintro k ⟨hkn, hne, hkq⟩
  by_cases hlt : k < alloc.vec.Vec.len stack
  · simp only [hlt, ↓reduceIte]
    have hlt' : k.val < stack.val.length := by
      have : k.val < (alloc.vec.Vec.len stack).val := by simpa using hlt
      omega
    have hki : stack.val[k.val] = i := by
      have := hkq (by omega)
      rw [List.getElem?_eq_getElem hlt'] at this
      exact Option.some.inj this
    refine spec_bind (push_need_loop1_spec (alloc.vec.Vec.len stack) stack.val k.val hnl.symm stack k
      ⟨hnl, le_rfl, by omega, fun j => by split_ifs <;> rfl⟩) ?_
    rintro s1 ⟨hs1l, hs1⟩
    obtain ⟨m, hm, hmv⟩ := usize_sub_ok (x := alloc.vec.Vec.len stack) (y := 1#usize)
      (by simp; omega)
    have hm' : m.val = stack.val.length - 1 := by simpa using hmv
    rw [hm, bind_ok]
    have hy : s1.val[m.val]? = some s1.val[m.val] := List.getElem?_eq_getElem (by omega)
    have hmut : s1.index_mut_usize m = ok (s1.val[m.val], s1.set m) := by
      simp only [alloc.vec.Vec.index_mut_usize]
      rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hy]
      simp
    rw [hmut, bind_ok]
    show (ok (W1, s1.set m i) : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨ps', i, hps', hi, h1, hpad, hpre, ?_⟩
    rw [alloc.vec.Vec.set_val_eq]
    unfold pushTop
    rw [erase_eq_eraseIdx_first stack.val k.val hlt' hki hne]
    have hel : (stack.val.eraseIdx k.val).length = stack.val.length - 1 :=
      List.length_eraseIdx_of_lt hlt'
    apply List.ext_getElem?
    intro j
    by_cases hjm : j = m.val
    · subst hjm
      rw [List.getElem?_set_self (by omega), List.getElem?_append_right (by omega)]
      simp [hel, hm']
    · rw [List.getElem?_set_ne (Ne.symm hjm), hs1 j]
      by_cases hjl : j < stack.val.length - 1
      · rw [List.getElem?_append_left (by omega), List.getElem?_eraseIdx, hnl]
        by_cases hjk : j < k.val
        · rw [ite_eq_left hjk, ite_eq_left hjk]
        · rw [ite_eq_right hjk, ite_eq_right hjk, ite_eq_left hjl]
      · rw [List.getElem?_append_right (by omega), hnl, ite_eq_right (show ¬ j < k.val by omega),
          ite_eq_right hjl]
        have h1' : j - (stack.val.eraseIdx k.val).length ≠ 0 := by omega
        rw [List.getElem?_eq_none (by omega)]
        simp only [List.getElem?_singleton]
        simp [h1']
  · simp only [hlt, ↓reduceIte]
    have hkn' : k.val = stack.val.length := by
      have : ¬ k.val < (alloc.vec.Vec.len stack).val := by simpa using hlt
      omega
    have hnm : i ∉ stack.val := by
      intro hm
      obtain ⟨j, hj, hji⟩ := List.getElem_of_mem hm
      exact hne j (by omega) (by rw [List.getElem?_eq_getElem hj, hji])
    obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec stack i (by omega))
    rw [hv, bind_ok, spec_ok]
    refine ⟨ps', i, hps', hi, h1, hpad, hpre, ?_⟩
    rw [hvv]
    unfold pushTop
    rw [List.erase_of_not_mem hnm]

theorem length_pushTop_le (st : List Usize) (i : Usize) : (pushTop st i).length ≤ st.length + 1 := by
  unfold pushTop
  have := List.length_erase_le (a := i) (l := st)
  simp only [List.length_append, List.length_singleton]
  omega

theorem length_foldl_pushTop_le : ∀ (xs st : List Usize),
    (xs.foldl pushTop st).length ≤ st.length + xs.length
  | [], st => by simp
  | x :: xs, st => by
    have h1 := length_foldl_pushTop_le xs (pushTop st x)
    have h2 := length_pushTop_le st x
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- **The stack `S` after the ids `N` are moved to the top or pushed** (`pushTop`, in order): the
entries of `S` not in `N`, in order, then the ids of `N`, each once, the last of `N` on top. -/
def MovedTop (S N S' : List Usize) : Prop :=
  ∃ P : List Usize, S' = S.filter (fun u => u ∉ N) ++ P ∧ P.Nodup ∧ (∀ u, u ∈ P ↔ u ∈ N) ∧
    P.getLast? = N.getLast?

/-- `pushTop` of ids in order, on a stack without repeats, is `MovedTop`. -/
theorem foldl_pushTop (S : List Usize) (hS : S.Nodup) :
    ∀ (N : List Usize), MovedTop S N (N.foldl pushTop S) := by
  intro N
  induction N using List.reverseRecOn with
  | nil => exact ⟨[], by simp, List.nodup_nil, by simp, rfl⟩
  | append_singleton N x ih =>
    obtain ⟨P, hP, hPnd, hPm, -⟩ := ih
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hP]
    have hnd1 : (S.filter (fun u => u ∉ N) ++ P).Nodup := by
      refine List.nodup_append.mpr ⟨hS.filter _, hPnd, fun a ha b hb hab => ?_⟩
      subst hab
      have := (List.mem_filter.mp ha).2
      simp only [decide_eq_true_eq] at this
      exact this ((hPm a).mp hb)
    refine ⟨P.filter (fun u => u != x) ++ [x], ?_, ?_, ?_, ?_⟩
    · unfold pushTop
      rw [List.Nodup.erase_eq_filter hnd1, List.filter_append, List.filter_filter,
        List.append_assoc]
      congr 1
      refine List.filter_congr fun u _ => ?_
      have e : (u ∉ N ++ [x]) ↔ (u ∉ N ∧ u ≠ x) := by
        simp only [List.mem_append, List.mem_singleton, not_or]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, e]
      exact and_comm
    · refine List.nodup_append.mpr ⟨hPnd.filter _, List.nodup_singleton _, fun a ha b hb hab => ?_⟩
      rw [List.mem_singleton] at hb
      subst hb
      have := (List.mem_filter.mp ha).2
      simp only [bne_iff_ne] at this
      exact this hab
    · intro u
      simp only [List.mem_append, List.mem_filter, List.mem_singleton, hPm, bne_iff_ne]
      by_cases h2 : u = x
      · simp only [h2, ne_eq, not_true_eq_false, and_false, or_true]
      · simp only [h2, ne_eq, not_false_eq_true, and_true, or_false]
    · simp

/-- The length of a stack after `MovedTop`. -/
theorem movedTop_length {S N S' : List Usize} (h : MovedTop S N S') :
    S'.length ≤ S.length + N.length := by
  obtain ⟨P, rfl, hPnd, hPm, -⟩ := h
  have h1 := List.length_filter_le (fun u => decide (u ∉ N)) S
  have h2 : P.length ≤ N.length :=
    (hPnd.subperm fun u hu => (hPm u).mp hu).length_le
  simp only [List.length_append]
  omega

/-- A stack after `MovedTop` has no repeats. -/
theorem movedTop_nodup {S N S' : List Usize} (h : MovedTop S N S') (hS : S.Nodup) : S'.Nodup := by
  obtain ⟨P, rfl, hPnd, hPm, -⟩ := h
  refine List.nodup_append.mpr ⟨hS.filter _, hPnd, fun a ha b hb hab => ?_⟩
  subst hab
  have := (List.mem_filter.mp ha).2
  simp only [decide_eq_true_eq] at this
  exact this ((hPm a).mp hb)

/-- The entry after a prefix, and the entries above it. -/
theorem mid_facts {A B : List Usize} {x : Usize} :
    (A ++ x :: B)[A.length]? = some x ∧ (A ++ x :: B).drop (A.length + 1) = B := by
  refine ⟨by simp, ?_⟩
  rw [show A ++ x :: B = (A ++ [x]) ++ B by simp, List.drop_left' (by simp)]

/-- An entry of `S` not in `N` after `MovedTop`: its index in `S'`, and the entries above it there,
those above it in `S` not in `N` and those of `N`. -/
theorem movedTop_pos {S N S' : List Usize} (h : MovedTop S N S') {p : Nat} (hp : p < S.length)
    (hx : S[p] ∉ N) : ∃ (k : Nat) (hk : k < S'.length), S'[k] = S[p] ∧
      ∀ u, u ∈ S'.drop (k + 1) ↔ (u ∈ S.drop (p + 1) ∧ u ∉ N) ∨ u ∈ N := by
  obtain ⟨P, rfl, -, hPm, -⟩ := h
  have hS : S = S.take p ++ S[p] :: S.drop (p + 1) := by
    rw [← List.drop_eq_getElem_cons hp, List.take_append_drop]
  have hS' : S.filter (fun u => u ∉ N) ++ P = (S.take p).filter (fun u => u ∉ N) ++
      S[p] :: ((S.drop (p + 1)).filter (fun u => u ∉ N) ++ P) := by
    conv_lhs => rw [hS]
    rw [List.filter_append, List.filter_cons_of_pos (by simpa using hx), List.append_assoc,
      List.cons_append]
  rw [hS']
  obtain ⟨hg, hd⟩ := mid_facts (A := (S.take p).filter (fun u => u ∉ N))
    (B := (S.drop (p + 1)).filter (fun u => u ∉ N) ++ P) (x := S[p])
  have hk : ((S.take p).filter (fun u => u ∉ N)).length < ((S.take p).filter (fun u => u ∉ N) ++
      S[p] :: ((S.drop (p + 1)).filter (fun u => u ∉ N) ++ P)).length := by simp
  refine ⟨_, hk, Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hg), fun u => ?_⟩
  rw [hd]
  simp [hPm]

/-- An entry of `S'` not in `N` after `MovedTop`, without repeats: its index in `S`, and the
entries above it. -/
theorem movedTop_at {S N S' : List Usize} (h : MovedTop S N S') (hnd : S'.Nodup) {k : Nat}
    (hk : k < S'.length) (hx : S'[k] ∉ N) : ∃ (p : Nat) (hp : p < S.length), S[p] = S'[k] ∧
      ∀ u, u ∈ S'.drop (k + 1) ↔ (u ∈ S.drop (p + 1) ∧ u ∉ N) ∨ u ∈ N := by
  obtain ⟨x, hxk⟩ : ∃ x, S'[k] = x := ⟨_, rfl⟩
  have hm : x ∈ S' := hxk ▸ List.getElem_mem hk
  rw [hxk] at hx ⊢
  have hmS : x ∈ S := by
    obtain ⟨P, hP, -, hPm, -⟩ := h
    rw [hP] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact (List.mem_filter.mp hm).1
    · exact absurd ((hPm x).mp hm) hx
  obtain ⟨p, hp, hpx⟩ := List.getElem_of_mem hmS
  obtain ⟨k', hk', hk'x, hd⟩ := movedTop_pos h hp (by rw [hpx]; exact hx)
  have e : k' = k := (hnd.getElem_inj_iff).mp (hk'x.trans (hpx.trans hxk.symm))
  subst e
  exact ⟨p, hp, hpx, hd⟩

/-- The entries above an index, as the entries of the list after it. -/
theorem above_iff {α : Type} (Lst : List α) (p : Nat) (R : α → Prop) :
    (∀ (q : Nat) (hq : q < Lst.length), p < q → R Lst[q]) ↔ ∀ u ∈ Lst.drop (p + 1), R u := by
  constructor
  · intro h u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    rw [List.getElem_drop]
    exact h _ (by simp at hi; omega) (by omega)
  · intro h q hq hpq
    have : Lst[q] = (Lst.drop (p + 1))[q - (p + 1)]'(by simp; omega) := by
      rw [List.getElem_drop]; congr 1; omega
    rw [this]
    exact h _ (List.getElem_mem _)

/-- An entry above an index, as an entry of the list after it. -/
theorem above_ex_iff {α : Type} (Lst : List α) (p : Nat) (R : α → Prop) :
    (∃ (q : Nat) (hq : q < Lst.length), p < q ∧ R Lst[q]) ↔ ∃ u ∈ Lst.drop (p + 1), R u := by
  constructor
  · rintro ⟨q, hq, hpq, hr⟩
    refine ⟨Lst[q], ?_, hr⟩
    have : Lst[q] = (Lst.drop (p + 1))[q - (p + 1)]'(by simp; omega) := by
      rw [List.getElem_drop]; congr 1; omega
    rw [this]
    exact List.getElem_mem _
  · rintro ⟨u, hu, hr⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    rw [List.getElem_drop] at hr
    exact ⟨p + 1 + i, by simp at hi; omega, by omega, hr⟩

/-- A place not waiting in a world is not waiting in one grown from it. -/
theorem notWaiting_grown {W W' : eval.query.world.World} {ps ps' : List Place} {σ : Place}
    (hg : Grown W W') (hlen : W.waiting.val.length = ps.length) (hp : ps <+: ps')
    (h : ∀ i : Nat, ps[i]? = some σ → W.waiting.val[i]? ≠ some true) :
    ∀ i : Nat, ps'[i]? = some σ → W'.waiting.val[i]? ≠ some true := by
  intro i hi
  obtain ⟨t, c, s, f, wt, a, r, rfl, -, -, -, ⟨k, hk⟩, -, -⟩ := hg
  show wt.val[i]? ≠ some true
  rw [hk]
  by_cases hlt : i < ps.length
  · have hps : ps[i]? = some ps[i] := List.getElem?_eq_getElem hlt
    have e := (getElem?_of_prefix hp hps).symm.trans hi
    cases e
    rw [List.getElem?_append_left (by omega)]
    exact h i hps
  · rw [List.getElem?_append_right (by omega)]
    simp [List.getElem?_replicate]

/-- **The loop of `ensure` that pushes the places wanted** (`push_need` of `more[k-1]`, ...,
`more[0]`), none of which is waiting. -/
theorem push_loop_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} (hn : WfExprs nodes)
    (hw : WfHeap nodes heap) {W1 : eval.query.world.World} {wid : Bool} {ps1 : List Place}
    {T : List Key} (h1 : WorldRep nodes heap W1 w wid ps1 T)
    (more : alloc.vec.Vec eval.outcome.Place)
    (Pr : Place → Prop)
    (hrep : ∀ x ∈ more.val, ∃ σ, PlaceRep nodes heap x σ ∧ Pr σ ∧
      ∀ i : Nat, ps1[i]? = some σ → W1.waiting.val[i]? ≠ some true)
    (stack : alloc.vec.Vec Usize) (k : Usize) (hk : k.val ≤ more.val.length)
    (hroom : ps1.length + k.val + 2 ≤ Usize.max)
    (hst : stack.val.length + k.val + 1 ≤ Usize.max) :
    eval.query.world.World.ensure_loop0_loop0 W1.ctx.program W1.ctx.annotations W1.ctx.tables
      W1.ctx.request W1.kind W1.rows_limit W1.depth_limit W1.table W1.canon W1.swaps W1.finished
      W1.waiting W1.asked W1.wanted W1.runs W1.gives W1.classes W1.reached W1.renamer W1.depths
      W1.globals W1.global_sets stack more k ⦃ r => ∃ (W' : eval.query.world.World)
        (st' : alloc.vec.Vec Usize) (ps' : List Place) (Ls : List Usize), r = tup W' st' ∧
      Grown W1 W' ∧ W'.renamer = W1.renamer ∧
      (∃ kk, W'.finished.val = W1.finished.val ++ List.replicate kk false) ∧
      WorldRep nodes heap W' w wid ps' T ∧
      ps1 <+: ps' ∧ ps'.length ≤ ps1.length + k.val ∧ st'.val = Ls.foldl pushTop stack.val ∧
      Ls.length = k.val ∧ (∀ i ∈ Ls, ∃ σ, Pr σ ∧ ps'[i.val]? = some σ) ∧
      ∀ (j : Nat) (x : eval.outcome.Place), j < k.val → more.val[j]? = some x →
        ∃ u ∈ Ls, ∃ σ, PlaceRep nodes heap x σ ∧ ps'[u.val]? = some σ ⦄ := by
  unfold eval.query.world.World.ensure_loop0_loop0
  apply loop.spec_decr_nat (measure := fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val)
    (inv := fun x => ∃ (W' : eval.query.world.World) (st' : alloc.vec.Vec Usize) (k' : Usize)
      (ps' : List Place) (Ls : List Usize), x = tup W' (st', k') ∧ k'.val ≤ k.val ∧
      Grown W1 W' ∧ W'.renamer = W1.renamer ∧
      (∃ kk, W'.finished.val = W1.finished.val ++ List.replicate kk false) ∧
      WorldRep nodes heap W' w wid ps' T ∧
      ps1 <+: ps' ∧ ps'.length + k'.val ≤ ps1.length + k.val ∧ st'.val = Ls.foldl pushTop stack.val ∧
      Ls.length + k'.val = k.val ∧ (∀ i ∈ Ls, ∃ σ, Pr σ ∧ ps'[i.val]? = some σ) ∧
      ∀ (j : Nat) (x : eval.outcome.Place), k'.val ≤ j → j < k.val → more.val[j]? = some x →
        ∃ u ∈ Ls, ∃ σ, PlaceRep nodes heap x σ ∧ ps'[u.val]? = some σ)
  · rintro x ⟨W', st', k', ps', Ls, rfl, hk', hg, hr, ⟨kk, hkk⟩, h', hp, hpl, hst', hLs, hLi,
      hLm⟩
    dsimp only [tup]
    unfold eval.query.world.World.ensure_loop0_loop0.body
    by_cases hpos : k' > 0#usize
    · simp only [hpos, ↓reduceIte]
      have hpos' : 0 < k'.val := by simpa using hpos
      obtain ⟨k2, hk2, hk2v⟩ := usize_sub_ok (x := k') (y := 1#usize) (by simp; omega)
      rw [hk2, bind_ok]
      have hk2' : k2.val = k'.val - 1 := by simpa using hk2v
      have hml : k2.val < more.val.length := by omega
      obtain ⟨x, hx⟩ : ∃ x, more.val[k2.val]? = some x := ⟨_, List.getElem?_eq_getElem hml⟩
      rw [vec_index_ok hx, bind_ok]
      have hxm := List.mem_of_getElem? hx
      obtain ⟨σ, hσ, hPr, hnw0⟩ := hrep x hxm
      have hnw' := notWaiting_grown hg h1.waitingLen hp hnw0
      refine spec_bind (push_need_spec hn hw h' hσ hnw' (by omega)
        (by have := length_foldl_pushTop_le Ls stack.val; rw [hst']; omega)) ?_
      rintro ⟨W2, st2⟩ ⟨ps2, i, hps2, hi, h2, hpad, hp2, hst2⟩
      refine (spec_ok _).mpr ⟨⟨W2, st2, k2, ps2, Ls ++ [i], ?_, by omega, grown_trans hg
        (grown_padded hpad), ?_, ?_, h2, hp.trans hp2, ?_, ?_, by simp; omega, ?_, ?_⟩, ?_⟩
      · rfl
      · obtain ⟨t, c, s, f, wt, a, rfl, -⟩ := hpad
        exact hr
      · obtain ⟨t, c, s, f, wt, a, rfl, -, -, hf, -⟩ := hpad
        exact ⟨kk + (ps2.length - ps'.length), by
          show f.val = _
          rw [hf, hkk, List.append_assoc, List.replicate_add]⟩
      · rcases hps2 with rfl | ⟨-, rfl⟩
        · omega
        · simp only [List.length_append, List.length_singleton]; omega
      · rw [hst2, hst', List.foldl_append, List.foldl_cons, List.foldl_nil]
      · intro j hj
        rcases List.mem_append.mp hj with hj | hj
        · obtain ⟨τ, hτ, hτj⟩ := hLi j hj
          exact ⟨τ, hτ, getElem?_of_prefix hp2 hτj⟩
        · have : j = i := by simpa using hj
          subst this
          exact ⟨σ, hPr, hi⟩
      · intro j y hj1 hj2 hy
        by_cases e : j = k2.val
        · subst e
          rw [hx] at hy
          cases hy
          exact ⟨i, by simp, σ, hσ, hi⟩
        · obtain ⟨u, hu, τ, hτ, hτu⟩ := hLm j y (by omega) hj2 hy
          exact ⟨u, List.mem_append_left _ hu, τ, hτ, getElem?_of_prefix hp2 hτu⟩
      · show k2.val < k'.val
        omega
    · simp only [hpos, ↓reduceIte, spec_ok]
      have hk0 : k'.val = 0 := by
        have : ¬ 0 < k'.val := by simpa using hpos
        omega
      exact ⟨W', st', ps', Ls, rfl, hg, hr, ⟨kk, hkk⟩, h', hp, by omega, hst', by omega, hLi,
        fun j y hj hy => hLm j y (by omega) hj hy⟩
  · exact ⟨W1, stack, k, ps1, [], rfl, le_rfl, grown_refl W1, rfl, ⟨0, by simp⟩, h1,
      List.prefix_refl _,
      le_rfl, by simp, by simp, by simp, fun j y h1 h2 => absurd h2 (by omega)⟩

end Lemma.Link.QueryWorld
