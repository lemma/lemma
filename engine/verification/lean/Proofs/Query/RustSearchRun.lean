module
public import Proofs.Query.DirectOperators

public import Proofs.Query.RustSearchLoop

/-! `search` of `astep.rs` as a whole, over the tree of `LoopEnv.K`.

`search_spec`: the memo of the fixed entries is made (`search_memo_loop_spec`), and the loop gives
`SearchPost` (`search_loop1_spec`):

- every leaf visited and no place missing: `Ok` of what was gathered, exact for the closure of the
  outcomes of the done leaves, with their reads (each once) and `any`; `more` unchanged;
- some leaf misses a place: `Err` of the first place missing, the others appended to `more`; the
  places missing are exactly those of the leaves, each once;
- or a stop for the indices. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.MemoSpec Lemma.Link.TableSpec Lemma.Link.QueryTable
open Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Classical

theorem nodup_of_forall₂ {α β γ δ : Type} {R : α → β → Prop} {f : α → γ} {g : β → δ}
    (hR : ∀ a a' b b', R a b → R a' b' → f a = f a' → g b = g b') :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → (m.map g).Nodup → (l.map f).Nodup
  | _, _, .nil, _ => List.nodup_nil
  | _, _, .cons hab hr, hn => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn ⊢
    refine ⟨?_, nodup_of_forall₂ hR hr hn.2⟩
    rintro ⟨a', ha', he⟩
    obtain ⟨b', hb', hr'⟩ := forall₂_mem_left hr ha'
    exact hn.1 ⟨b', hb', hR _ _ _ _ hr' hab he⟩

/-- **Before the first node** nothing was gathered and no place is missing. -/
theorem accAt_root {L : LoopEnv} {g0 : eval.query.astep.Gathered} {k0 : eval.table.KeyTable}
    (hg0v : GatheredRep L.nodes L.heap0 g0 ARep.empty [] false) (hk0e : k0.entries.val = [])
    (hk0w : WfKeyTable k0) :
    AccAt L.nodes L.heap0 L.K (Before L.K []) g0 (alloc.vec.Vec.new eval.outcome.Place) k0 := by
  have hb : ∀ gs, ¬ Before L.K [] gs := before_root
  have hdo : ∀ o, ¬ DoneOut L.K (Before L.K []) o := by
    rintro o ⟨gs, rs, hgs, -⟩
    exact hb gs hgs
  have hex : Exact (Clo (DoneOut L.K (Before L.K []))) ARep.empty :=
    exact_congr (clo_congr fun o => ⟨fun h => h.elim, fun h => absurd h (hdo o)⟩) exact_empty
  refine ⟨ARep.empty, [], false, [], hg0v, hex, ?_, ?_, seenRep_nil hk0e hk0w, ?_⟩
  · intro ρ
    constructor
    · intro h
      exact absurd h List.not_mem_nil
    · rintro ⟨gs, -, -, hgs, -⟩
      exact absurd hgs (hb gs)
  · constructor
    · intro h
      exact absurd h Bool.false_ne_true
    · rintro ⟨o, ho⟩
      exact absurd ho (hdo o)
  · intro q
    constructor
    · intro h
      exact absurd h List.not_mem_nil
    · rintro ⟨gs, hgs, -⟩
      exact absurd hgs (hb gs)

/-- **`search`**: over the tree of `L.K`, from the heap `L.heap0`. -/
theorem search_spec {L : LoopEnv} {look : eval.query.astep.Look}
    {place : eval.outcome.Place} {mode : eval.query.astep.Mode}
    (H : LoopHyp L look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request place
      mode look.reps)
    (fixed : Slice eval.outcome.Entry) (more : alloc.vec.Vec eval.outcome.Place)
    (hfR : fixed.val = L.fixedR) (hw : WfHeap L.nodes L.heap0) (hcs : CellsSmall L.heap0)
    (hfx : List.Forall₂ (EntryRep L.nodes L.heap0) L.fixedR L.fixedL)
    (hnd : (L.fixedL.map (·.place)).Nodup) (hmore : more.val.length ≤ heapRoom) :
    Lemma.Link.QueryLists.directSearch L.heap0 look place mode fixed more ⦃ SearchPost L more ⦄ := by
  obtain ⟨m0, hm0, hm0e, hm0o⟩ := spec_imp_exists new_ord_spec
  have hndR : (fixed.val.map (·.place)).Nodup := by
    rw [hfR]
    exact nodup_of_forall₂ (fun e e' x x' he he' hee => Lemma.Link.Lists.placeFun (hee ▸ he.1) he'.1) hfx hnd
  obtain ⟨_, hm1, m1, rfl, hm1v⟩ := spec_imp_exists (search_memo_loop_spec fixed hndR
    (by have := H.fixed; rw [hfR]; omega) ⟨hm0e, hm0o⟩)
  obtain ⟨g0, hg0, hg0v⟩ := spec_imp_exists (gathered_new_spec L.nodes L.heap0)
  obtain ⟨k0, hk0, hk0e, hk0w⟩ := spec_imp_exists TableSpec.new_spec
  obtain ⟨c0, hc0e, hc0⟩ : ∃ c0, eval.query.astep.Choices.new = ok c0 ∧ ChoicesRep c0 [] :=
    ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, fun i f hf => by simp at hf⟩
  have start := gathered_start hg0
  unfold Lemma.Link.QueryLists.directSearch eval.query.astep.try_search
  simp only [eval.query.astep.search_memo,
    plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepChoiceBuffer.begin,
    hm0,hm1,hc0e,bind_ok,start,hk0,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
    eval.query.astep.lists.allocated,plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index]
  refine spec_bind (search_loop1_spec H hmore _ _ _ _ _ _ _ _ ⟨Kept.refl hw hcs, fun _ => ⟨[], [], ⟨hc0,
    by rw [← hfR]; exact hm1v, .nil, .nil _, by simpa using hnd, hfx⟩,
    accAt_root hg0v hk0e hk0w, .inl rfl⟩, fun h => absurd h (by simp)⟩) ?_
  rintro ⟨result,h,rest,⟨⟩⟩ post
  simpa only [uncurry,spec_ok] using post

end Lemma.Link.QuerySearch
