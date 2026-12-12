module
public import Proofs.Query.RustGraphKnownRepeat

/-! The distinct supplied paths for which the direct row-chain builder can allocate. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraphKnown

open Lemma.Link Lemma.Ir Lemma.Ir.Closure Lemma.Link.QueryGraph

open Classical in
/-- Request paths short enough to be a row key of an admitted value. -/
noncomputable def rowPool (c : Ctx) : Finset Key :=
  if h : ∃ ps : List Key, ps.length < nameLimit ∧ ∀ k ∈ c.reqPaths, k ∈ ps then
    (choose h).toFinset.filter (fun k => k ∈ c.reqPaths ∧ k.length ≤ 2 ^ 28)
  else ∅

theorem mem_rowPool {c : Ctx} (rep : c.RequestRepresentable) {k : Key}
    (path : k ∈ c.reqPaths) (len : k.length ≤ 2 ^ 28) : k ∈ rowPool c := by
  classical
  have h := rep.2.2.2.1
  simp only [rowPool, h, ↓reduceDIte, Finset.mem_filter, List.mem_toFinset]
  exact ⟨(Classical.choose_spec h).2 k path, path, len⟩

theorem rowPool_weight {c : Ctx} (rep : c.RequestRepresentable) :
    ∑ k ∈ rowPool c, k.length ≤ 2 ^ 60 := by
  classical
  have h := rep.2.2.2.1
  unfold rowPool
  simp only [h, ↓reduceDIte]
  apply LE.le.trans (Finset.sum_le_sum (g := fun _ => 2^28) fun k hk => (Finset.mem_filter.mp hk).2.2)
  rw [Finset.sum_const, nsmul_eq_mul]
  have count := (Finset.card_filter_le (Classical.choose h).toFinset (fun k => k ∈ c.reqPaths ∧ k.length ≤ 2 ^ 28)).trans (Classical.choose h).toFinset_card_le
  have size := (Classical.choose_spec h).1
  exact Nat.mul_le_mul_right (2 ^ 28) (count.trans size.le)

open Classical in
/-- Reach emits exactly the eligible supplied row keys. Known's fallback pass
selects a subset of the same keys. Both builders start with an empty direct list. -/
noncomputable def emittedPool (c : Ctx) (L : Limits) (a : AClosed) : Finset Key :=
  (rowPool c).filter fun k => ∃ g ∈ a.givens, SupKeys c L g k

noncomputable def rowBudget (c : Ctx) (L : Limits) (a : AClosed) : Nat :=
  ∑ k ∈ emittedPool c L a, k.length

theorem rowBudget_le {c : Ctx} (rep : c.RequestRepresentable) (L : Limits) (a : AClosed) :
    rowBudget c L a ≤ 2 ^ 60 := by
  classical
  exact (Finset.sum_le_sum_of_subset (Finset.filter_subset ..)).trans (rowPool_weight rep)

theorem rowBudget_zero {c : Ctx} {L : Limits} {a : AClosed}
    (none : ∀ g ∈ a.givens, ∀ k, ¬ SupKeys c L g k) : rowBudget c L a = 0 := by
  classical
  have empty : emittedPool c L a = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨g, hg, eligible⟩ := (Finset.mem_filter.mp hk).2
    exact none g hg k eligible
  simp [rowBudget, empty]

open Classical in
/-- Only keys whose literal runs have already been passed to the builder can have spent room. -/
noncomputable def paidKeys (pool : Finset Key) (direct : List BRun) : Finset Key :=
  pool.filter fun k => ∃ r ∈ direct, r.2.1 = k.map SegPat.ofSegment

noncomputable def rowParts (pool : Finset Key) (direct : List BRun) : Nat :=
  ∑ k ∈ paidKeys pool direct, k.length

@[simp] theorem rowParts_nil (pool : Finset Key) : rowParts pool [] = 0 := by
  classical
  simp [rowParts, paidKeys]

theorem rowParts_le {pool : Finset Key} (direct : List BRun) :
    rowParts pool direct ≤ ∑ k ∈ pool, k.length := by
  classical
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset ..)

theorem rowParts_step (pool : Finset Key) (direct : List BRun) (k : Key) (E : Nat)
    (member : k ∈ pool) :
    let next := direct ++ [(0, k.map SegPat.ofSegment, E)]
    rowParts pool direct ≤ rowParts pool next ∧
      (¬ (∃ r ∈ direct, r.2.1 = k.map SegPat.ofSegment) →
        rowParts pool direct + k.length ≤ rowParts pool next) := by
  classical
  intro next
  have sub : paidKeys pool direct ⊆ paidKeys pool next := by
    intro p hp
    obtain ⟨hp, r, hr, eq⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp, r, List.mem_append_left _ hr, eq⟩
  refine ⟨Finset.sum_le_sum_of_subset sub, fun fresh => ?_⟩
  have missing : k ∉ paidKeys pool direct := fun h => fresh (Finset.mem_filter.mp h).2
  have added : k ∈ paidKeys pool next :=
    Finset.mem_filter.mpr ⟨member, _, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
  have le := Finset.sum_le_sum_of_subset (f := List.length) (Finset.insert_subset added sub)
  rw [Finset.sum_insert missing] at le
  exact (Nat.add_comm ..) ▸ le

section Insert

variable {a : AClosed} {gsel : List AGiven} {direct : List BRun} {walks : List WPart}
  {root Lr : Nat} {b : eval.query.graph.GraphBuilder} {A : Built} {E : Nat}

/-- A repeated direct run takes exactly the same builder after looking up its end.
A fresh run spends at most the length of the key. -/
theorem row_step_k {pool : Finset Key}
    (I : PState a gsel direct walks root Lr b A E) {N : Nat} (hSz : Sz b (N + rowParts pool direct))
    (segs : Slice eval.heap.Seg) {κ : Key} (parts : List.Forall₂ SegRep segs.val κ)
    (hne : κ ≠ []) (member : κ ∈ pool)
    (hroom : N + (∑ k ∈ pool, k.length) + 3 ≤ Usize.max) {β : Type}
    {k : eval.query.graph.GraphBuilder → Result β} {Q : β → Prop}
    (hk : ∀ b', PState a gsel (direct ++ [(0, κ.map SegPat.ofSegment, E)]) walks root Lr b'
        ⟨A.runs ++ [(0, κ.map SegPat.ofSegment, E)], [E]⟩ E ∧
        Sz b' (N + rowParts pool (direct ++ [(0, κ.map SegPat.ofSegment, E)])) → k b' ⦃ Q ⦄) :
    (do
      let r ← eval.query.graph.GraphBuilder.end_node b
      let b' ← eval.query.graph.GraphBuilder.chain_to r.2 0#usize segs r.1
      k b') ⦃ Q ⦄ := by
  have cap := rowParts_le (pool := pool) direct
  have ⟨mono, charge⟩ := rowParts_step pool direct κ E member
  have := hSz.nodes
  have := hSz.keys
  refine spec_bind (end_step I ⟨by omega, by omega⟩) ?_
  rintro ⟨e, b1⟩ ⟨eq, I1, en, n, keys, pats, edges, -⟩
  dsimp only at eq I1 en n keys pats edges ⊢
  have sz := hSz.end n keys pats edges
  have tr := parts_add_direct I1.parts (r := (0, κ.map SegPat.ofSegment, E)) rfl rfl (by simp)
  have := sz.nodes; have := sz.keys; have := sz.pats; have := sz.edges
  by_cases used : (0, κ.map SegPat.ofSegment, E) ∈ A.runs
  · have hit := chain_to_hit I1.rep 0#usize e segs κ parts (by simpa [eq] using used)
    rw [hit, bind_ok]
    let run : BRun := (0, κ.map SegPat.ofSegment, E)
    have mem (r : BRun) : r ∈ A.runs ++ [run] ↔ r ∈ A.runs := by
      rw [List.mem_append, List.mem_singleton]
      exact ⟨fun h => h.elim id (fun e => e ▸ used), Or.inl⟩
    have rep' : BuilderRep b1 ⟨A.runs ++ [run], [E]⟩ :=
      { I1.rep with
        runs_lt := fun r hr => I1.rep.runs_lt r ((mem r).mp hr)
        runs := fun x hx ps z => (I1.rep.runs x hx ps z).trans (mem _).symm }
    exact hk b1 ⟨⟨rep', tr, I1.whi, I1.endc, I1.ctx⟩, sz.mono (by omega)⟩
  · have gain := charge (fun ⟨r, hr, labels⟩ => by
      obtain ⟨fr, dst⟩ := I.parts.dir r hr
      have same : r = (0, κ.map SegPat.ofSegment, E) := Prod.ext fr (Prod.ext labels dst)
      exact used (same ▸ (I.parts.runs r).mpr (.inr (.inr (.inl hr)))))
    have nextCap := rowParts_le (pool := pool) (direct ++ [(0, κ.map SegPat.ofSegment, E)])
    refine spec_bind (chain_step I1 en (fr := 0#usize) eq segs parts hne I1.parts.ok.1 tr
      ⟨by omega, by omega, by omega, by omega⟩) ?_
    rintro b' ⟨I2, en2, -, n2, k2, p2, e2, -⟩
    exact hk b' ⟨I2, (sz.chain en2 n2 k2 p2 e2).mono (by omega)⟩

theorem row_step {pool : Finset Key}
    (I : PState a gsel direct walks root Lr b A E) {N : Nat} (hSz : Sz b (N + rowParts pool direct))
    (segs : Slice eval.heap.Seg) {κ : Key} (parts : List.Forall₂ SegRep segs.val κ)
    (hne : κ ≠ []) (member : κ ∈ pool)
    (hroom : N + (∑ k ∈ pool, k.length) + 3 ≤ Usize.max) :
    (do
      let r ← eval.query.graph.GraphBuilder.end_node b
      eval.query.graph.GraphBuilder.chain_to r.2 0#usize segs r.1) ⦃ b' =>
        PState a gsel (direct ++ [(0, κ.map SegPat.ofSegment, E)]) walks root Lr b'
          ⟨A.runs ++ [(0, κ.map SegPat.ofSegment, E)], [E]⟩ E ∧
        Sz b' (N + rowParts pool (direct ++ [(0, κ.map SegPat.ofSegment, E)])) ⦄ := by
  simpa only [Aeneas.Std.bind_pure] using
    (row_step_k I hSz segs parts hne member hroom (k := ok)
      (hk := fun _ h => by rw [spec_ok]; exact h))

end Insert

end Lemma.Link.QueryGraphKnown
