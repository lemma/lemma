module
public import Proofs.Query.RoomLedgerAdvance
public import Proofs.Query.PrivateEnsure

/-! The room of the pushes of `ensure`, route B, layer 3 (rd-run-7): `push_need` and the loop that
pushes the places wanted, in the ledger form. Every retry has a slot in the current table. The push keeps that table
and the stack holds each id once and only ids of places of the table, so it is at most as long as
the table (`nodup_lt_length_le`), which the ledger bounds by `S`. The room is `4 * S + 2 ≤
Usize.max`, whatever the number of places wanted. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room

/-- A list of ids with no two equal, all below `n`, is at most `n` long. -/
theorem nodup_lt_length_le {l : List Usize} (hn : l.Nodup) {n : Nat} (hl : ∀ u ∈ l, u.val < n) :
    l.length ≤ n := by
  have hm : (l.map (fun u : Usize => u.val)).Nodup :=
    hn.map (fun a b h => usize_ext h)
  have := RoomLedger.length_le_card hm (s := Finset.range n) (by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact Finset.mem_range.mpr (hl u hu))
  simpa using this

/-- `pushTop` keeps a stack with no two equal ids. -/
theorem pushTop_nodup {st : List Usize} (h : st.Nodup) (i : Usize) : (pushTop st i).Nodup := by
  unfold pushTop
  exact List.nodup_append.mpr ⟨h.erase i, List.nodup_singleton _,
    fun x hx y hy hxy => by
      rw [List.mem_singleton.mp hy] at hxy
      subst hxy
      exact (List.Nodup.not_mem_erase h) hx⟩

/-- The ids of `pushTop` are those of the stack and the id pushed. -/
theorem mem_pushTop {st : List Usize} {i u : Usize} (h : u ∈ pushTop st i) : u ∈ st ∨ u = i := by
  unfold pushTop at h
  rcases List.mem_append.mp h with h | h
  · exact Or.inl (List.mem_of_mem_erase h)
  · exact Or.inr (List.mem_singleton.mp h)

section Push

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heap1 : eval.heap.Heap}

/-- The ledger of a world padded by `World::id` of a place of the universe of the places. -/
theorem ledger_padded {heap : eval.heap.Heap} {W W' : eval.query.world.World} {w : World}
    {wid : Bool} {ps ps' : List Place} {T : List Key} {rs : Runs} {G : List SObj}
    (h : WorldLedger nodes P A N U heap1 heap W w wid ps T rs G)
    (h' : WorldRep nodes heap W' w wid ps' T) {π : Place} (hπ : π ∈ U.places)
    (hps' : ps' = ps ∨ (π ∉ ps ∧ ps' = ps ++ [π])) {k : Nat} (hpad : Padded W W' k)
    (hpre : ps <+: ps') : WorldLedger nodes P A N U heap1 heap W' w wid ps' T rs G := by
  obtain ⟨t, c, sw, f, wt, a, hW', -⟩ := id hpad
  refine ⟨h', ledger_world h.ledger (by rw [hW']) (by rw [hW']) ?_ ?_,
    decCover_grown h.mat (heapExtends_refl _) hpre (grown_padded hpad),
    famInv_grown h.fams h.rep h' (grown_padded hpad) (heapExtends_refl _) hpre⟩
  · intro σ hσ
    rcases hps' with rfl | ⟨-, rfl⟩
    · exact h.ledger.places σ hσ
    · rcases List.mem_append.mp hσ with hσ | hσ
      · exact h.ledger.places σ hσ
      · rw [List.mem_singleton.mp hσ]; exact hπ
  · rcases hps' with rfl | ⟨hn', rfl⟩
    · exact h.ledger.psNodup
    · exact List.nodup_append.mpr ⟨h.ledger.psNodup, List.nodup_singleton _,
        fun x hx y hy hxy => hn' (by rw [← List.mem_singleton.mp hy, ← hxy]; exact hx)⟩

/-- **`push_need` in the ledger** of a place of the universe of the places that is not waiting, on
a stack of ids of the table with no two equal: `push_need_spec` with the ledger kept, and the stack
still of ids of the table with no two equal. -/
theorem push_need_ledger_spec {Dr : Place → Nat} (hf : UnivFits P A N U Dr heap1)
    (hn : WfExprs nodes) {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    {W : eval.query.world.World} {w : World} {wid : Bool} {ps : List Place} {T : List Key}
    {rs : Runs} {ob : List SObj}
    (h : WorldLedger nodes P A N U heap1 heap W w wid ps T rs ob)
    {q : eval.outcome.Place} {σ : Place} (hq : PlaceRep nodes heap q σ) (hσ : σ ∈ U.places)
    (hnw : ∀ i : Nat, ps[i]? = some σ → W.waiting.val[i]? ≠ some true)
    {stack : alloc.vec.Vec Usize} (hsn : stack.val.Nodup) (hsl : ∀ u ∈ stack.val, u.val < ps.length)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.push_need W q stack ⦃ r => ∃ (ps' : List Place) (i : Usize),
      (ps' = ps ∨ (σ ∉ ps ∧ ps' = ps ++ [σ])) ∧ ps'[i.val]? = some σ ∧
      WorldLedger nodes P A N U heap1 heap r.1 w wid ps' T rs ob ∧ Padded W r.1 (ps'.length - ps.length) ∧
      ps <+: ps' ∧ r.2.val = pushTop stack.val i ∧ r.2.val.Nodup ∧
      ∀ u ∈ r.2.val, u.val < ps'.length ⦄ := by
  have hL := ledger_load h.ledger hw hf
  unfold wlR at hL
  have hstl := nodup_lt_length_le hsn hsl
  refine spec_mono (push_need_spec hn hw h.rep hq hnw (by omega) (by omega)) ?_
  rintro ⟨W', st'⟩ ⟨ps', i, hps', hi, h', hpad, hpre, hst⟩
  refine ⟨ps', i, hps', hi, ledger_padded h h' hσ hps' hpad hpre, hpad, hpre, hst,
    by rw [hst]; exact pushTop_nodup hsn i, fun u hu => ?_⟩
  rw [hst] at hu
  rcases mem_pushTop hu with hu | rfl
  · exact lt_of_lt_of_le (hsl u hu) hpre.length_le
  · exact (List.getElem?_eq_some_iff.mp hi).1

/-- Pushing an indexed miss preserves every slot of the place list. Moving an
existing stack entry and adding one both retain the bound for the whole stack. -/
theorem push_need_indexed {Dr : Place → Nat} (hf : UnivFits P A N U Dr heap1)
    (hn : WfExprs nodes) {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    {W : eval.query.world.World} {w : World} {wid : Bool} {ps : List Place} {T : List Key}
    {rs : Runs} {ob : List SObj}
    (h : WorldLedger nodes P A N U heap1 heap W w wid ps T rs ob)
    {q : eval.outcome.Place} {σ : Place} (hq : PlaceRep nodes heap q σ) (slot : σ ∈ ps)
    (hnw : ∀ i : Nat, ps[i]? = some σ → W.waiting.val[i]? ≠ some true)
    {stack : alloc.vec.Vec Usize} (hsn : stack.val.Nodup) (hsl : ∀ u ∈ stack.val, u.val < ps.length)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.push_need W q stack ⦃ r => ∃ i : Usize, ps[i.val]? = some σ ∧
      WorldLedger nodes P A N U heap1 heap r.1 w wid ps T rs ob ∧ Padded W r.1 0 ∧
      r.2.val = pushTop stack.val i ∧ r.2.val.Nodup ∧ ∀ u ∈ r.2.val, u.val < ps.length ⦄ := by
  refine spec_mono (push_need_ledger_spec hf hn hw h hq (h.ledger.places σ slot) hnw hsn hsl hroom) ?_
  rintro r ⟨ps', i, same | ⟨fresh, _⟩, get, ledger, pad, _, top, nd, ids⟩
  · subst ps'
    exact ⟨i, get, ledger, Nat.sub_self ps.length ▸ pad, top, nd, ids⟩
  · exact (fresh slot).elim

/-- **The loop of `ensure` that pushes the places wanted, in the ledger** (`push_need` of
`more[k-1]`, ..., `more[0]`), places of the universe of the places none of which is waiting, on a
stack of ids of the table with no two equal: `push_loop_spec` with the ledger kept, the stack still
of ids of the table with no two equal, and the room `4 * S + 2 ≤ Usize.max`. -/
theorem push_loop_ledger_spec {Dr : Place → Nat} (hf : UnivFits P A N U Dr heap1)
    (hn : WfExprs nodes) {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    {W1 : eval.query.world.World} {w : World} {wid : Bool} {ps1 : List Place} {T : List Key}
    {rs : Runs} {ob : List SObj}
    (h1 : WorldLedger nodes P A N U heap1 heap W1 w wid ps1 T rs ob)
    (more : alloc.vec.Vec eval.outcome.Place)
    (Pr : Place → Prop)
    (hrep : ∀ x ∈ more.val, ∃ σ, PlaceRep nodes heap x σ ∧ Pr σ ∧ σ ∈ ps1 ∧
      ∀ i : Nat, ps1[i]? = some σ → W1.waiting.val[i]? ≠ some true)
    (stack : alloc.vec.Vec Usize) (hsn : stack.val.Nodup)
    (hsl : ∀ u ∈ stack.val, u.val < ps1.length) (k : Usize) (hk : k.val ≤ more.val.length)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.ensure_loop0_loop0 W1.ctx.program W1.ctx.annotations W1.ctx.tables
      W1.ctx.request W1.kind W1.rows_limit W1.depth_limit W1.table W1.canon W1.swaps W1.finished
      W1.waiting W1.asked W1.wanted W1.runs W1.gives W1.classes W1.reached W1.renamer W1.depths
      W1.globals W1.global_sets stack more k ⦃ r => ∃ (W' : eval.query.world.World)
        (st' : alloc.vec.Vec Usize) (Ls : List Usize), r = tup W' st' ∧
      PushPrefix (ledgerCheck P A N) more W1 stack k W' st' 0 ∧
      Grown W1 W' ∧ W'.renamer = W1.renamer ∧
      (∃ kk, W'.finished.val = W1.finished.val ++ List.replicate kk false) ∧
      WorldLedger nodes P A N U heap1 heap W' w wid ps1 T rs ob ∧
      st'.val = Ls.foldl pushTop stack.val ∧ st'.val.Nodup ∧
      (∀ u ∈ st'.val, u.val < ps1.length) ∧
      Ls.length = k.val ∧ (∀ i ∈ Ls, ∃ σ, Pr σ ∧ ps1[i.val]? = some σ) ∧
      ∀ (j : Nat) (x : eval.outcome.Place), j < k.val → more.val[j]? = some x →
        ∃ u ∈ Ls, ∃ σ, PlaceRep nodes heap x σ ∧ ps1[u.val]? = some σ ⦄ := by
  unfold eval.query.world.World.ensure_loop0_loop0
  apply loop.spec_decr_nat (measure := fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val)
    (inv := fun x => ∃ (W' : eval.query.world.World) (st' : alloc.vec.Vec Usize) (k' : Usize)
      (Ls : List Usize), x = tup W' (st', k') ∧ k'.val ≤ k.val ∧
      PushPrefix (ledgerCheck P A N) more W1 stack k W' st' k'.val ∧
      Grown W1 W' ∧ W'.renamer = W1.renamer ∧
      (∃ kk, W'.finished.val = W1.finished.val ++ List.replicate kk false) ∧
      WorldLedger nodes P A N U heap1 heap W' w wid ps1 T rs ob ∧
      st'.val = Ls.foldl pushTop stack.val ∧ st'.val.Nodup ∧
      (∀ u ∈ st'.val, u.val < ps1.length) ∧
      Ls.length + k'.val = k.val ∧ (∀ i ∈ Ls, ∃ σ, Pr σ ∧ ps1[i.val]? = some σ) ∧
      ∀ (j : Nat) (x : eval.outcome.Place), k'.val ≤ j → j < k.val → more.val[j]? = some x →
        ∃ u ∈ Ls, ∃ σ, PlaceRep nodes heap x σ ∧ ps1[u.val]? = some σ)
  · rintro x ⟨W', st', k', Ls, rfl, hk', path, hg, hr, ⟨kk, hkk⟩, h', hst', hsn', hsl', hLs, hLi,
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
      obtain ⟨σ, hσ, hPr, slot, hnw0⟩ := hrep x hxm
      have hnw' := notWaiting_grown hg h1.rep.waitingLen (List.prefix_refl _) hnw0
      refine spec_bind (with_call (push_need_indexed hf hn hw h' hσ slot hnw' hsn' hsl' hroom)) ?_
      rintro ⟨W2, st2⟩ ⟨call,i, hi, h2, hpad, hst2, hsn2, hsl2⟩
      refine (spec_ok _).mpr ⟨⟨W2, st2, k2, Ls ++ [i], ?_, by omega, .next (by rw [show k2.val + 1 = k'.val by omega]; exact path) hx call hpad hst2
        ⟨hsn2,(nodup_lt_length_le hsn2 hsl2).trans ((RoomLedger.length_le_card h2.ledger.psNodup h2.ledger.places).trans hf.places)⟩, grown_trans hg
        (grown_padded hpad), ?_, ?_, h2, ?_, hsn2, hsl2, by simp; omega, ?_, ?_⟩, ?_⟩
      · rfl
      · obtain ⟨t, c, s, f, wt, a, rfl, -⟩ := hpad
        exact hr
      · obtain ⟨t, c, s, f, wt, a, rfl, -, -, hf', -⟩ := hpad
        exact ⟨kk, by
          show f.val = _
          simp [hf', hkk]⟩
      · rw [hst2, hst', List.foldl_append, List.foldl_cons, List.foldl_nil]
      · intro j hj
        rcases List.mem_append.mp hj with hj | hj
        · obtain ⟨τ, hτ, hτj⟩ := hLi j hj
          exact ⟨τ, hτ, hτj⟩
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
          exact ⟨u, List.mem_append_left _ hu, τ, hτ, hτu⟩
      · show k2.val < k'.val
        omega
    · simp only [hpos, ↓reduceIte, spec_ok]
      have hk0 : k'.val = 0 := by
        have : ¬ 0 < k'.val := by simpa using hpos
        omega
      exact ⟨W', st', Ls, rfl, hk0 ▸ path, hg, hr, ⟨kk, hkk⟩, h', hst', hsn', hsl', by omega, hLi,
        fun j y hj hy => hLm j y (by omega) hj hy⟩
  · exact ⟨W1, stack, k, [], rfl, le_rfl, .start, grown_refl W1, rfl, ⟨0, by simp⟩, h1,
      by simp, hsn, hsl, by simp, by simp, fun j y h1 h2 => absurd h2 (by omega)⟩

end Push

end Lemma.Link.QueryWorld
