module
public import Proofs.Machine.BytesExplain

/-! Explain a place already computed by root evaluation. Reserve enough space for
the replay to leave a valid initial heap for a subsequent complete traversal. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir

def RootExplain : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap h : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap heap → c.Representable → c.δ = δRust →
    Setup c c.ann L →
    eval.eval ctx heap = ok (memo, h) →
    MemoRep c ctx.program.exprs.nodes.val h memo es →
    PlaceRep ctx.program.exprs.nodes.val h place π → HasEntry es π →
    h.cells.val.length + (16 + 4 * longest + 2 ^ 29) * memo.entries.val.length ≤ 2 ^ 40 →
    ExplainStatesFit ctx c memo es h π ∧
    ∃ xs h', eval.explain ctx h memo place = ok (xs, h') ∧
      WfHeap ctx.program.exprs.nodes.val h' ∧ InitialHeap h' ∧ HeapBytes h' ∧
      (∃ entries, List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val h') xs.val entries) ∧
      ∀ entries, List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val h') xs.val entries →
        ExplainLaw c π entries

theorem root_explain (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c) :
    RootExplain := by
  intro ctx heap h c L memo es place π hrep hwf hinit hrepr hδ hset hev hm hp he hb
  obtain ⟨E, m2, h2, es2, ⟨hl, h30, hd, hn, hc, hh, hpc⟩, hr, -, env, sub, law⟩ :=
    eval_run hS hC hdet hrep hwf hinit hrepr hδ hset
  rw [hr] at hev
  obtain ⟨rfl, rfl⟩ : m2 = memo ∧ h2 = h := by simpa using hev
  have hes := memoRep_fun hm env.2.2.2.2.2.1
  subst es2
  rw [hm.1.length_eq] at hb
  refine ⟨explain_states_of_answer hdet hrepr hset hl.1 hl.placedIn
    (le_trans hl.2.2.1 hset.planned.hlimit) hc env sub ?_, ?_⟩
  · have hsmall : h2.cells.val.length ≤ 2 ^ 40 := le_trans (Nat.le_add_right _ _) hb
    clear hb
    omega
  have hcost : (es.map (explCost c)).sum ≤ (16 + 4 * longest + 2 ^ 29) * es.length := by
    refine sum_le_of_each fun e hmem => ?_
    have hstep := hc es law.1 sub e hmem
    obtain ⟨e', he', eq⟩ := sub e hmem
    have hbound := hpc e' he'
    rw [eq] at hbound
    unfold explCost
    rw [Nat.add_assoc]
    exact Nat.add_le_add hstep hbound
  have hmax := usizeMax_of hrepr
  have room := le_trans (Nat.add_le_add_left hcost _) hb
  have F : WalkFix ctx c L m2 es E h2 :=
    { step := hS, det := hdet c, ansE := hl.1, allE := hl.placedIn, db := hd, num := hn,
      has := hh, sub := sub, env := env, room := le_trans (Nat.add_le_add_right room _) (by rw [hmax]; decide),
      small := le_trans (entries_le hl.1 law.1 sub) h30 }
  obtain ⟨⟨xs, h'⟩, hx, hw, hs, hlen, -, entries, hxs, hex⟩ :=
    spec_imp_exists (explain_place_spec F place hp he)
  have size : h'.cells.val.length ≤ 2 ^ 40 := le_trans hlen room
  have fits : VecFits h'.cells.val.length keyedIndexBytes := by
    unfold VecFits keyedIndexBytes isizeMax
    exact le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ size) _)) (by decide)
  refine ⟨xs, h', hx, hw, ⟨size, hs⟩, heapBytes_of_cells hw hs fits, ⟨entries, hxs⟩, ?_⟩
  intro other ho
  rwa [← explainedFun hxs ho]

end Lemma.Machine
