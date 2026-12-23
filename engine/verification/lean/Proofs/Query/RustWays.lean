module
public import Proofs.Query.RustIdSet
public import Proofs.CommonRust

/-! The ways of `engine/src/core/eval/query/ways.rs` (`Ways`): a way reads its own places and those of
the ways before it (`WayReads`), and the ways before a way are older ways (`WaysWf`). `Ways::new`
has the way that reads nothing, and `Ways::add` adds a way after the others and keeps what the
others read. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryWays

open Lemma.Link Lemma.Link.QueryTable Lemma.Ir

theorem pre_get_lt {α : Type} {l l' : List α} (h : l <+: l') {k : Nat} (hk : k < l.length)
    {x : α} (hk' : l'[k]? = some x) : l[k]? = some x := by
  obtain ⟨t, rfl⟩ := h
  rwa [List.getElem?_append_left hk] at hk'

/-- What a way reads stays when ways are added after it. -/
theorem wayReads_prefix {ws ws' : eval.query.ways.Ways} (hp : ws.ways.val <+: ws'.ways.val)
    {k i : Nat} (h : WayReads ws k i) : WayReads ws' k i := by
  induction h with
  | own hk hi => exact .own (pre_get hp hk) hi
  | before hk hj _ ih => exact .before (pre_get hp hk) hj ih

/-- What an old way reads in well formed ways with more ways after it, it reads in the old ways:
the ways before it are older. -/
theorem wayReads_old {ws ws' : eval.query.ways.Ways} {n : Nat} (hw : WaysWf ws' n)
    (hp : ws.ways.val <+: ws'.ways.val) {k i : Nat} (h : WayReads ws' k i)
    (hk : k < ws.ways.val.length) : WayReads ws k i := by
  induction h with
  | own hk' hi => exact .own (pre_get_lt hp hk hk') hi
  | @before k0 j0 i0 wy hk' hj _ ih =>
    obtain ⟨-, ys, hys, hy⟩ := hw k0 wy hk'
    have hj0 : j0 ∈ ys := by simpa [hys.1] using hj
    exact .before (pre_get_lt hp hk hk') hj (ih ((hy j0 hj0).trans hk))

/-- Well formed ways stay well formed for a larger table. -/
theorem WaysWf.mono {ws : eval.query.ways.Ways} {n n' : Nat} (h : WaysWf ws n) (hn : n ≤ n') :
    WaysWf ws n' := by
  intro k wy hk
  obtain ⟨⟨xs, hxs, hx⟩, hb⟩ := h k wy hk
  exact ⟨⟨xs, hxs, fun i hi => (hx i hi).trans_le hn⟩, hb⟩

theorem try_add_direct (ws : eval.query.ways.Ways) (own before : eval.query.table.IdSet) :
    eval.query.ways.Ways.try_add (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _)
        ws own before () = (do
      let (i,t) ← ws.add own before
      ok (.Ok i,t,())) := by
  unfold eval.query.ways.Ways.add eval.query.ways.Ways.try_add
  simp only [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,Std.bind_assoc,
    uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]

/-- **`Ways::add`**: the way of the places `xs` after the ways `ys`, at the position after the
other ways, which keep what they read. -/
theorem ways_add_spec {ws : eval.query.ways.Ways} {n : Nat} (hw : WaysWf ws n)
    {own before : eval.query.table.IdSet} {xs ys : List Nat} (hxs : IdSetRep own xs)
    (hys : IdSetRep before ys) (hx : ∀ i ∈ xs, i < n) (hy : ∀ j ∈ ys, j < ws.ways.val.length)
    (hroom : ws.ways.val.length + 1 ≤ Usize.max) :
    eval.query.ways.Ways.add ws own before ⦃ r =>
      r.1.val = ws.ways.val.length ∧ r.2.ways.val = ws.ways.val ++ [⟨own, before⟩] ∧
      WaysWf r.2 n ∧
      ∀ i, WayReads r.2 r.1.val i ↔ i ∈ xs ∨ ∃ j ∈ ys, WayReads ws j i ⦄ := by
  unfold eval.query.ways.Ways.add eval.query.ways.Ways.try_add
  simp only [
    plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store]
  obtain ⟨v, hv, hvv⟩ := spec_imp_exists
    (alloc.vec.Vec.push_spec ws.ways ({ own, before } : eval.query.ways.Way) (by omega))
  simp only [hv, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  have hlen : (alloc.vec.Vec.len v).val = ws.ways.val.length + 1 := by
    simp [hvv]
  step as ⟨k, hk⟩
  have hkv : k.val = ws.ways.val.length := by omega
  have hpre : ws.ways.val <+: v.val := by rw [hvv]; exact List.prefix_append _ _
  have hlast : v.val[ws.ways.val.length]? = some ⟨own, before⟩ := by rw [hvv]; simp
  have hwf : WaysWf ({ ways := v } : eval.query.ways.Ways) n := by
    intro j wy hj
    by_cases hjl : j < ws.ways.val.length
    · exact hw j wy (pre_get_lt hpre hjl hj)
    · have hje : j = ws.ways.val.length := by
        have := (List.getElem?_eq_some_iff.mp hj).1
        simp [hvv] at this
        omega
      subst hje
      rw [hlast] at hj
      cases hj
      exact ⟨⟨xs, hxs, hx⟩, ⟨ys, hys, hy⟩⟩
  simp only [plan.types.copied,bind_ok,spec_ok]
  refine ⟨hkv, hvv, hwf, ?_⟩
  intro i
  simp only [hkv]
  constructor
  · intro h
    cases h with
    | own hk' hi =>
      rw [hlast] at hk'
      cases hk'
      exact .inl (by simpa [hxs.1] using hi)
    | before hk' hj h' =>
      rw [hlast] at hk'
      cases hk'
      rename_i j
      have hjy : j ∈ ys := by simpa [hys.1] using hj
      exact .inr ⟨j, hjy, wayReads_old hwf hpre h' (hy j hjy)⟩
  · rintro (h | ⟨j, hj, h'⟩)
    · exact .own hlast (by simpa [hxs.1] using h)
    · exact .before hlast (by simpa [hys.1] using hj) (wayReads_prefix hpre h')

/-- **`Ways::new`**: the way that reads nothing, at the position `0`. -/
theorem ways_new_spec (n : Nat) :
    eval.query.ways.Ways.new ⦃ ws => ws.ways.val.length = 1 ∧ WaysWf ws n ∧
      ∀ k i, ¬ WayReads ws k i ⦄ := by
  unfold eval.query.ways.Ways.new eval.query.ways.Ways.try_new
  simp only [direct_new_ids,try_add_direct,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]
  obtain ⟨s, hs, hsr⟩ := spec_imp_exists idSet_new_spec
  simp only [hs, bind_ok]
  have hw0 : WaysWf ({ ways := alloc.vec.Vec.new eval.query.ways.Way } : eval.query.ways.Ways) n := by
    intro k wy hk
    simp [alloc.vec.Vec.new] at hk
  have hroom : 1 ≤ Usize.max := by scalar_tac
  refine spec_bind (ways_add_spec hw0 hsr hsr (by simp) (by simp) (by simp [alloc.vec.Vec.new]; omega)) ?_
  rintro ⟨k, ws⟩ ⟨hk, hws, hwf, hr⟩
  show (ok ws : Result _) ⦃ _ ⦄
  rw [spec_ok]
  refine ⟨by simp [hws, alloc.vec.Vec.new], hwf, fun k' i h => ?_⟩
  induction h with
  | own hk' hi =>
    rename_i k'' i'' wy
    have : k'' = 0 := by
      have := (List.getElem?_eq_some_iff.mp hk').1
      simp [hws, alloc.vec.Vec.new] at this
      omega
    subst this
    simp [hws, alloc.vec.Vec.new] at hk'
    subst hk'
    simp [hsr.1] at hi
  | before hk' hj _ ih => exact ih

theorem try_new_direct :
    eval.query.ways.Ways.try_new directIds (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _) () = (do
      let ws ← eval.query.ways.Ways.new
      ok (.Ok ws,())) := by
  unfold eval.query.ways.Ways.new eval.query.ways.Ways.try_new
  simp only [direct_new_ids,try_add_direct,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]

end Lemma.Link.QueryWays
