module
public import Proofs.Query.RustWorldAdvance
public import Proofs.Query.RustWorldRuns

/-! Part C9a of goal 5, continued: the parts of `World::ensure` (`core/src/eval/query/world.rs`)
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

/-- **`push_need`** of a place that is not waiting: its id (`World::id`) is pushed. -/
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
      ps <+: ps' ∧ r.2.val = stack.val ++ [i] ⦄ := by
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
  obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec stack i (by omega))
  rw [hv, bind_ok, spec_ok]
  exact ⟨ps', i, hps', hi, h1, hpad, hpre, hvv⟩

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
      ps1 <+: ps' ∧ ps'.length ≤ ps1.length + k.val ∧ st'.val = stack.val ++ Ls ∧
      Ls.length = k.val ∧ ∀ i ∈ Ls, ∃ σ, Pr σ ∧ ps'[i.val]? = some σ ⦄ := by
  unfold eval.query.world.World.ensure_loop0_loop0
  apply loop.spec_decr_nat (measure := fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val)
    (inv := fun x => ∃ (W' : eval.query.world.World) (st' : alloc.vec.Vec Usize) (k' : Usize)
      (ps' : List Place) (Ls : List Usize), x = tup W' (st', k') ∧ k'.val ≤ k.val ∧
      Grown W1 W' ∧ W'.renamer = W1.renamer ∧
      (∃ kk, W'.finished.val = W1.finished.val ++ List.replicate kk false) ∧
      WorldRep nodes heap W' w wid ps' T ∧
      ps1 <+: ps' ∧ ps'.length + k'.val ≤ ps1.length + k.val ∧ st'.val = stack.val ++ Ls ∧
      Ls.length + k'.val = k.val ∧ ∀ i ∈ Ls, ∃ σ, Pr σ ∧ ps'[i.val]? = some σ)
  · rintro x ⟨W', st', k', ps', Ls, rfl, hk', hg, hr, ⟨kk, hkk⟩, h', hp, hpl, hst', hLs, hLi⟩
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
      refine spec_bind (push_need_spec hn hw h' hσ hnw' (by omega) (by rw [hst']; simp; omega)) ?_
      rintro ⟨W2, st2⟩ ⟨ps2, i, hps2, hi, h2, hpad, hp2, hst2⟩
      refine (spec_ok _).mpr ⟨⟨W2, st2, k2, ps2, Ls ++ [i], ?_, by omega, grown_trans hg
        (grown_padded hpad), ?_, ?_, h2, hp.trans hp2, ?_, ?_, by simp; omega, ?_⟩, ?_⟩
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
      · rw [hst2, hst', List.append_assoc]
      · intro j hj
        rcases List.mem_append.mp hj with hj | hj
        · obtain ⟨τ, hτ, hτj⟩ := hLi j hj
          exact ⟨τ, hτ, getElem?_of_prefix hp2 hτj⟩
        · have : j = i := by simpa using hj
          subst this
          exact ⟨σ, hPr, hi⟩
      · show k2.val < k'.val
        omega
    · simp only [hpos, ↓reduceIte, spec_ok]
      have hk0 : k'.val = 0 := by
        have : ¬ 0 < k'.val := by simpa using hpos
        omega
      exact ⟨W', st', ps', Ls, rfl, hg, hr, ⟨kk, hkk⟩, h', hp, by omega, hst', by omega, hLi⟩
  · exact ⟨W1, stack, k, ps1, [], rfl, le_rfl, grown_refl W1, rfl, ⟨0, by simp⟩, h1,
      List.prefix_refl _,
      le_rfl, by simp, by simp, by simp⟩

end Lemma.Link.QueryWorld
