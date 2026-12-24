module
public import Proofs.Query.GraphSpelling
public import Proofs.Query.NeededGraph

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraph

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.PathsSpec
  Lemma.Link.QueryTable
open plan.occurrences.Direct.Insts
section Chain

variable {heap : eval.heap.Heap} {b : eval.query.graph.GraphBuilder}
  {m : List (Usize × Usize)} {c : Nat}

/-- **`chain`**: the chain of a key that is not empty to the end node; the builder spells the keys
it spelled and those that the key matches. -/
theorem chain_spec {nodes : List ir.program.Node} (hw : WfHeap nodes heap)
    (h : TrieRep heap b m c) (path : Usize) {κ : Key} (hp : PathRep heap path.val κ)
    (hne : κ ≠ []) (hroom : heap.cells.val.length + c + 4 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.chain b heap path ⦃ r =>
      ∃ m', m <+: m' ∧ TrieRep heap r m' (c + 1) ∧
        ∀ k, EndLang heap r m' k ↔ EndLang heap b m k ∨ Key.Matches κ k ⦄ := by
  generalize hi : path.val = i at hp
  cases hp with
  | nil _ => exact absurd rfl hne
  | @push _ p s κ0 g hc hp0 hs =>
    subst hi
    unfold eval.query.graph.GraphBuilder.chain eval.query.graph.GraphBuilder.try_chain
    rw [HeapSpec.vec_index_ok hc, bind_ok]
    obtain ⟨sp, ho, hsp⟩ := spec_imp_exists (of_segment_spec hs)
    exact chain_part_spec hw h hp0 ho hsp hroom

end Chain

section Entries

variable {heap : eval.heap.Heap} {kg : eval.query.graph.KeyGraph}

/-- The keys of the first `i` entries of the request that the graph spells. -/
def EntryKeys (heap : eval.heap.Heap) (rq : eval.request.Request) (kg : eval.query.graph.KeyGraph)
    (i : Nat) (k : Key) : Prop :=
  ∃ j < i, ∃ e, rq.entries.val[j]? = some e ∧ PathRep heap e.1.val k ∧ (decodeGraph kg).Spells k

theorem entryKeys_zero {rq : eval.request.Request} (k : Key) : ¬ EntryKeys heap rq kg 0 k := by
  rintro ⟨j, hj, -⟩
  omega

theorem entryKeys_succ {rq : eval.request.Request} {i : Nat} {e : Usize × Usize} {κ : Key}
    (he : rq.entries.val[i]? = some e) (hp : PathRep heap e.1.val κ) (k : Key) :
    EntryKeys heap rq kg (i + 1) k ↔
      EntryKeys heap rq kg i k ∨ (k = κ ∧ (decodeGraph kg).Spells κ) := by
  constructor
  · rintro ⟨j, hj, e', he', hp', hs⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact Or.inl ⟨j, hj, e', he', hp', hs⟩
    · rw [he] at he'
      cases he'
      obtain rfl := given_pathRep_functional hp' hp
      exact Or.inr ⟨rfl, hs⟩
  · rintro (⟨j, hj, e', he', hp', hs⟩ | ⟨rfl, hs⟩)
    · exact ⟨j, by omega, e', he', hp', hs⟩
    · exact ⟨i, by omega, e, he, hp, hs⟩

/-- A key of an entry of the request is a key the request supplies. -/
theorem req_of_entry {rq : eval.request.Request} {f : Key → Option ReqVal}
    (hr : RequestRep heap rq f) {j : Nat} {e : Usize × Usize} {κ : Key}
    (he : rq.entries.val[j]? = some e) (hp : PathRep heap e.1.val κ) : f κ ≠ none := by
  classical
  have hex : ∃ j, ∃ e : Usize × Usize, rq.entries.val[j]? = some e ∧ PathRep heap e.1.val κ :=
    ⟨j, e, he, hp⟩
  obtain ⟨e0, he0, hp0⟩ := Nat.find_spec hex
  obtain ⟨κ0, x, hκ0, hx⟩ := hr.1 e0 (List.mem_of_getElem? he0)
  obtain rfl := given_pathRep_functional hκ0 hp0
  have hf : f κ0 = some x := (hr.2.1 κ0 x).mpr ⟨Nat.find hex, e0, he0, hp0,
    fun j' e' hj' he' hp' => Nat.find_min hex hj' ⟨e', he', hp'⟩, hx⟩
  rw [hf]
  simp

/-- All the entries: the keys that the request supplies and the graph spells. -/
theorem entryKeys_all {rq : eval.request.Request} {f : Key → Option ReqVal}
    (hr : RequestRep heap rq f) (k : Key) :
    EntryKeys heap rq kg rq.entries.val.length k ↔ f k ≠ none ∧ (decodeGraph kg).Spells k := by
  constructor
  · rintro ⟨j, -, e, he, hp, hs⟩
    exact ⟨req_of_entry hr he hp, hs⟩
  · rintro ⟨hf, hs⟩
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hf
    obtain ⟨i, e, he, hp, -, -⟩ := (hr.2.1 k x).mp hx
    exact ⟨i, (List.getElem?_eq_some_iff.mp he).1, e, he, hp, hs⟩

/-- **`first_entry_is`**: the entry `i` of the request is the first with its key `k`. The panic (no
first entry) is excluded by an entry `i` of the key `k`. -/
theorem first_entry_is_spec {ctx : eval.context.Ctx} {f : Key → Option ReqVal}
    (hr : RequestRep heap ctx.request f) (k i : Usize)
    (hi : ∃ e, ctx.request.entries.val[i.val]? = some e ∧ e.1 = k) :
    eval.query.graph.first_entry_is ctx k i ⦃ b =>
      (b = true ↔ ∀ j < i.val, ∀ e, ctx.request.entries.val[j]? = some e → e.1 ≠ k) ⦄ := by
  unfold eval.query.graph.first_entry_is
  refine spec_bind (given_first_entry ctx.request k) ?_
  intro o ho
  rw [hr.2.2 k.val] at ho
  obtain ⟨e, he, hek⟩ := hi
  have hsome : (ctx.request.entries.val.findIdx? fun e => e.1.val == k.val).isSome := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨e, List.mem_of_getElem? he, by simp [hek]⟩
  cases o with
  | none => simp at ho; rw [← ho] at hsome; simp at hsome
  | some j =>
    simp only [Option.map_some] at ho
    rw [eq_comm, List.findIdx?_eq_some_iff_getElem] at ho
    obtain ⟨hjl, hjk, hbefore⟩ := ho
    rw [spec_ok]
    simp only [decide_eq_true_eq]
    constructor
    · rintro rfl j' hj' e' he' heq
      have := hbefore j' hj'
      rw [List.getElem?_eq_some_iff] at he'
      obtain ⟨hj'l, rfl⟩ := he'
      simp [heq] at this
    · intro h
      apply UScalar.eq_of_val_eq
      rcases Nat.lt_trichotomy j.val i.val with hlt | heq | hgt
      · exfalso
        refine h j.val hlt _ (List.getElem?_eq_getElem hjl) (UScalar.eq_of_val_eq ?_)
        simpa using hjk
      · exact heq
      · have := hbefore i.val hgt
        rw [List.getElem?_eq_some_iff] at he
        obtain ⟨hil, rfl⟩ := he
        simp [hek] at this

/-- The keys of the first `i` entries of a request: the ids of their paths. -/
noncomputable def entryIds (rq : eval.request.Request) (i : Nat) : Finset Nat :=
  ((rq.entries.val.take i).map (·.1.val)).toFinset

theorem entryIds_le {heap : eval.heap.Heap} {rq : eval.request.Request} {f : Key → Option ReqVal}
    (hr : RequestRep heap rq f) (i : Nat) : (entryIds rq i).card ≤ heap.cells.val.length := by
  rw [← Finset.card_range heap.cells.val.length]
  refine Finset.card_le_card fun x hx => ?_
  simp only [entryIds, List.mem_toFinset, List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  obtain ⟨k, -, h, -⟩ := hr.1 e (List.mem_of_mem_take he)
  exact Finset.mem_range.mpr h.lt

theorem entryIds_succ {rq : eval.request.Request} {i : Nat} {e : Usize × Usize}
    (he : rq.entries.val[i]? = some e) : entryIds rq (i + 1) = insert e.1.val (entryIds rq i) := by
  ext x
  simp [entryIds, List.take_add_one, he]

/-- **`known_entry`**: the key of the entry `i` joins the builder when it is the first entry of that
key and the graph spells it. -/
theorem known_entry_spec {nodes : List ir.program.Node} (hw : WfHeap nodes heap)
    {ctx : eval.context.Ctx} {f : Key → Option ReqVal} (hr : RequestRep heap ctx.request f)
    (hz : ∀ κ, f κ ≠ none → Segment.position 0 ∉ κ ∧ κ ≠ []) (hwg : GraphWf kg)
    {b : eval.query.graph.GraphBuilder} {mb : List (Usize × Usize)} {cb : Nat}
    (hb : TrieRep heap b mb cb) {sp : eval.query.graph.Spelling} {ms : List (Usize × Usize)}
    (hs : SpellRep heap kg sp ms) (i : Usize) (hi : i.val < ctx.request.entries.val.length)
    (hroom : kg.nodes.val + 2 ≤ Usize.max ∧ heap.cells.val.length + cb + 4 ≤ Usize.max)
    {E : Key → Prop} (hinv : ∀ k, EndLang heap b mb k ↔ E k ∨ EntryKeys heap ctx.request kg i.val k) :
    eval.query.graph.try_known_entry directEdges Lemma_irEvalPathsPathBuffer
      (Lemma_irPlanTypingSlot _) ctx heap b sp i () ⦃ r =>
      ∃ dst updated mb' cb', r = (.Ok (),dst,updated,()) ∧ TrieRep heap dst mb' cb' ∧

        cb' + (entryIds ctx.request i.val).card ≤ cb + (entryIds ctx.request (i.val + 1)).card ∧
        (∃ ms', ms <+: ms' ∧ SpellRep heap kg updated ms') ∧
        ∀ k, EndLang heap dst mb' k ↔ E k ∨ EntryKeys heap ctx.request kg (i.val + 1) k ⦄ := by
  unfold eval.query.graph.try_known_entry
  obtain ⟨⟨kid, vid⟩, he⟩ : ∃ e, ctx.request.entries.val[i.val]? = some e :=
    ⟨_, List.getElem?_eq_getElem hi⟩
  rw [vec_index_ok he, bind_ok]
  simp only [uncurry]
  obtain ⟨κ, x, hp, -⟩ := hr.1 _ (List.mem_of_getElem? he)
  simp only at hp
  have hsucc := entryKeys_succ (kg := kg) he hp
  have hids := entryIds_succ he
  have hmono : (entryIds ctx.request i.val).card ≤ (entryIds ctx.request (i.val + 1)).card := by
    rw [hids]; exact Finset.card_le_card (Finset.subset_insert _ _)
  refine spec_bind (first_entry_is_spec hr kid i ⟨_, he, rfl⟩) ?_
  intro bf hbf
  cases bf with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    have hdup : ∃ j < i.val, ∃ e, ctx.request.entries.val[j]? = some e ∧ e.1 = kid := by
      by_contra hn
      push Not at hn
      exact absurd (hbf.mpr fun j hj e he' => hn j hj e he') (by simp)
    obtain ⟨j, hj, e', he', hek⟩ := hdup
    refine ⟨_,_,mb,cb,rfl,hb, by omega, ⟨ms, List.prefix_refl _, hs⟩, fun k => ?_⟩
    rw [hinv k, hsucc k]
    apply or_congr_right
    constructor
    · exact Or.inl
    · rintro (h | ⟨rfl, hsp⟩)
      · exact h
      · exact ⟨j, hj, e', he', by rw [hek]; exact hp, hsp⟩
  | true =>
    simp only [↓reduceIte]
    have hml := hs.length_le
    obtain ⟨_,run,sb,sp1,rfl,⟨ms',hpre,hs'⟩,hsb⟩ := spec_imp_exists
      (spelling_spells_spec hw hwg ⟨hroom.1, by omega⟩ hs kid hp)
    simp only [directEdges,QueryTable.directIds] at run ⊢
    simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]

    cases sb with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨_,_,mb,cb,rfl,hb, by omega, ⟨ms', hpre, hs'⟩, fun k => ?_⟩
      rw [hinv k, hsucc k]
      apply or_congr_right
      constructor
      · exact Or.inl
      · rintro (h | ⟨-, hsp⟩)
        · exact h
        · exact absurd (hsb.mpr hsp) (by simp)
    | true =>
      simp only [↓reduceIte]
      have hsp : (decodeGraph kg).Spells κ := hsb.mp rfl
      obtain ⟨hz0, hne⟩ := hz κ (req_of_entry hr he hp)
      obtain ⟨b1,chain,mb',-,hb1,hl1⟩ := spec_imp_exists (chain_spec hw hb kid hp hne (by omega))
      have added := direct_unit_result (call := eval.query.graph.GraphBuilder.try_chain
        Lemma_irEvalQueryGraphEdgeBuffer Lemma_irEvalPathsPathBuffer b heap kid ()) chain
      simp only [added,uncurry,bind_ok,spec_ok]

      have hnew : kid.val ∉ entryIds ctx.request i.val := by
        intro hx
        simp only [entryIds, List.mem_toFinset, List.mem_map] at hx
        obtain ⟨e, hm, hek⟩ := hx
        obtain ⟨j, hj, hje⟩ := List.mem_take_iff_getElem.mp hm
        exact hbf.mp rfl j (by omega) e (by rw [← hje]; exact List.getElem?_eq_getElem _)
          (UScalar.eq_of_val_eq hek)
      refine ⟨_,_,mb',cb + 1,rfl, hb1, by rw [hids, Finset.card_insert_of_notMem hnew]; omega, ⟨ms', hpre, hs'⟩, fun k => ?_⟩
      rw [hl1 k, hinv k, hsucc k]
      have hm : Key.Matches κ k ↔ k = κ :=
        ⟨Key.eq_of_matches hz0, by rintro rfl; exact Lemma.Ir.QueryFinitePattern.finP_matches_self hz0⟩
      rw [hm]
      constructor
      · rintro ((h | h) | rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨rfl, hsp⟩)
      · rintro (h | h | ⟨rfl, -⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr rfl

/-- **`known_entries`**: the keys that the request supplies and the graph spells join the builder,
one per key at most. -/
theorem try_known_entries_lang {nodes : List ir.program.Node} (hw : WfHeap nodes heap)
    {ctx : eval.context.Ctx} {f : Key → Option ReqVal} (hr : RequestRep heap ctx.request f)
    (hz : ∀ κ, f κ ≠ none → Segment.position 0 ∉ κ ∧ κ ≠ []) (hwg : GraphWf kg)
    {b : eval.query.graph.GraphBuilder} {m : List (Usize × Usize)} {cnt : Nat}
    (hb : TrieRep heap b m cnt)
    (hroom : kg.nodes.val + 2 ≤ Usize.max ∧
      2 * heap.cells.val.length + cnt + 4 ≤ Usize.max) :
    eval.query.graph.try_known_entries directEdges Lemma_irEvalPathsPathBuffer
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanTypingSlot _) ctx heap b kg () ⦃ r =>
      ∃ b' m' cnt', r = (.Ok (),b',()) ∧ TrieRep heap b' m' cnt' ∧ cnt' ≤ cnt + heap.cells.val.length ∧

        ∀ k, EndLang heap b' m' k ↔ EndLang heap b m k ∨ (f k ≠ none ∧ (decodeGraph kg).Spells k) ⦄ := by
  unfold eval.query.graph.try_known_entries
  obtain ⟨_,init,sp0,rfl,hsp0⟩ :=
    spec_imp_exists (spelling_new_spec (heap := heap) hw hwg hroom.1)
  simp only [QueryTable.directIds] at init
  simp only [directEdges,init,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]

  obtain ⟨p, a, t, rq⟩ := ctx
  simp only at hr hroom ⊢
  unfold eval.query.graph.try_known_entries_loop
  apply loop.spec_decr_nat
    (measure := fun (s : eval.query.graph.GraphBuilder × Unit × eval.query.graph.Spelling × Usize) =>
      rq.entries.val.length - s.2.2.2.val)
    (inv := fun s => s.2.2.2.val ≤ rq.entries.val.length ∧ ∃ mi ci, TrieRep heap s.1 mi ci ∧
      ci ≤ cnt + (entryIds rq s.2.2.2.val).card ∧ (∃ ms, SpellRep heap kg s.2.2.1 ms) ∧
      ∀ k, EndLang heap s.1 mi k ↔ EndLang heap b m k ∨ EntryKeys heap rq kg s.2.2.2.val k)
  · rintro ⟨bi, ⟨⟩, spi, i⟩ ⟨hi, mi, ci, hbi, hci, ⟨ms, hspi⟩, hlang⟩
    simp only at hi hbi hci hspi hlang ⊢
    have hids := entryIds_le hr i.val
    unfold eval.query.graph.try_known_entries_loop.body
    by_cases hc : i < alloc.vec.Vec.len rq.entries
    · have hil : i.val < rq.entries.val.length := by simpa using hc
      simp only [hc, ↓reduceIte]
      refine spec_bind (known_entry_spec
        (ctx := { program := p, annotations := a, tables := t, request := rq })
        hw hr hz hwg hbi hspi i hil ⟨hroom.1, by omega⟩ hlang) ?_
      rintro _ ⟨b1,sp1,mb',cb',rfl,hb1, hcb, ⟨ms', -, hs1⟩, hl1⟩
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      obtain ⟨i2, hi2, hi2v'⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      have hi2v : i2.val = i.val + 1 := by rw [hi2v']; simp
      rw [hi2, bind_ok, spec_ok]
      dsimp only at hcb ⊢
      refine ⟨⟨by omega, mb', cb', hb1, by rw [hi2v]; omega, ⟨ms', hs1⟩, by rw [hi2v]; exact hl1⟩, by omega⟩
    · simp only [hc, ↓reduceIte, spec_ok]
      have hie : i.val = rq.entries.val.length := by
        have : ¬ i.val < rq.entries.val.length := by simpa using hc
        omega
      refine ⟨bi,mi,ci,rfl,hbi, by omega, fun k => ?_⟩
      rw [hlang k, hie, entryKeys_all hr]
  · refine ⟨by simp, m, cnt, hb, by simp [entryIds], ⟨_, hsp0⟩, fun k => ?_⟩
    simp only
    have := entryKeys_zero (heap := heap) (rq := rq) (kg := kg) k
    tauto
/-- The builder projection of the infallible instance of the supplied-key scan. -/
def directKnownEntries (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (b : eval.query.graph.GraphBuilder) (kg : eval.query.graph.KeyGraph) :
    Result eval.query.graph.GraphBuilder := do
  let (r,out,_) ← eval.query.graph.try_known_entries Lemma_irEvalQueryGraphEdgeBuffer
    Lemma_irEvalPathsPathBuffer (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanTypingSlot _)
    ctx heap b kg ()
  plan.types.copied r
  ok out

theorem known_entries_lang {nodes : List ir.program.Node} (hw : WfHeap nodes heap)
    {ctx : eval.context.Ctx} {f : Key → Option ReqVal} (hr : RequestRep heap ctx.request f)
    (hz : ∀ κ, f κ ≠ none → Segment.position 0 ∉ κ ∧ κ ≠ []) (hwg : GraphWf kg)
    {b : eval.query.graph.GraphBuilder} {m : List (Usize × Usize)} {cnt : Nat}
    (hb : TrieRep heap b m cnt)
    (hroom : kg.nodes.val + 2 ≤ Usize.max ∧
      2 * heap.cells.val.length + cnt + 4 ≤ Usize.max) :
    directKnownEntries ctx heap b kg ⦃ b' =>
      ∃ m' cnt', TrieRep heap b' m' cnt' ∧ cnt' ≤ cnt + heap.cells.val.length ∧
        ∀ k, EndLang heap b' m' k ↔ EndLang heap b m k ∨ (f k ≠ none ∧ (decodeGraph kg).Spells k) ⦄ := by
  unfold directKnownEntries
  obtain ⟨_,run,dst,ms,c,rfl,rep,count,lang⟩ :=
    spec_imp_exists (try_known_entries_lang hw hr hz hwg hb hroom)
  simp only [directEdges] at run
  simp only [run,uncurry,bind_ok,plan.types.copied,spec_ok]
  exact ⟨ms,c,rep,count,lang⟩

end Entries

end Lemma.Link.QueryGraph
