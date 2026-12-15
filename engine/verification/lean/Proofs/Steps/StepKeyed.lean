module
public import Proofs.Steps.StepKeyedRule

/-! Package K2: `StepRefines.keyed`, the rule of `unique` and `index` (`step_keyed` of
`engine/src/core/eval/steps_lists.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

section dispatch
variable {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
  {place : eval.outcome.Place} {cursor : Usize}

theorem kk_step_eq_unique {l : Usize}
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Unique l)) :
    eval.steps.step ctx heap memo place cursor =
      eval.steps_lists.step_keyed ctx heap memo place l false cursor := by
  unfold eval.steps.step
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]
  unfold eval.steps_lists.step_list_operator
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]

theorem kk_step_eq_index {l : Usize}
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Index l)) :
    eval.steps.step ctx heap memo place cursor =
      eval.steps_lists.step_keyed ctx heap memo place l true cursor := by
  unfold eval.steps.step
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]
  unfold eval.steps_lists.step_list_operator
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]

end dispatch

/-- The rule of `unique` and `index` against the scan of its operand. -/
theorem step_keyed_char (hraise : KdRaiseAllR) {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} {L : Limits} {memo : eval.outcome.Memo} {es : List Entry}
    (hE : StepEnv ctx heap c L memo es)
    (place : eval.outcome.Place) (l : Usize) (index : Bool) (Φ : Frame) (le : Expr)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hle : ExprRep ctx.program.exprs.nodes.val l.val le)
    (hOk : ∀ v ts rs os, Memo.ofEntries es ⟨Φ, le⟩ = some (.val v) → v.asList? = some ts →
      ts.length ≤ 2 ^ 30 → listScan c (Memo.ofEntries es) ts = .done rs os →
      TailOk c Φ index os)
    (hTab : ∀ x, Memo.ofEntries es ⟨Φ, le⟩ = some (.val x) → ∀ rl, x = .keyed rl →
      Distinct rl ∧ ∀ r ∈ rl, c.prog.keyLen r.1.definition = some r.2.length) :
    (ruleScan c (Memo.ofEntries es) Φ le index = .stuck ∧ ∃ e,
      eval.steps_lists.step_keyed ctx heap memo place l index 0#usize = .fail e) ∨
    eval.steps_lists.step_keyed ctx heap memo place l index 0#usize ⦃ r =>
      LoopPost ctx.program.exprs.nodes.val c Φ index heap
        (ruleScan c (Memo.ofEntries es) Φ le index) r ⦄ := by
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  have hroom := listRoom_of_env hE
  unfold eval.steps_lists.step_keyed
  rcases list_operand_spec heap memo es place.frame l Φ le hmemo hwf hprog hΦ hle hroom with
    ⟨v, hv, hn, e, he⟩ | hlo
  · left
    refine ⟨?_, e, by simp [he]⟩
    unfold ruleScan
    rw [hv]
    simp [hn]
  · obtain ⟨⟨lr, heap1⟩, hr, hh1, hmatch⟩ := spec_imp_exists hlo
    have hh1' : heap1 = heap := hh1
    subst heap1
    rw [hr]
    simp only [Std.bind_ok, uncurry]
    have hg0 : Grew ctx.program.exprs.nodes.val heap heap 1 := (Grew.refl hwf).mono (by omega)
    cases lr with
    | Need p =>
      right
      refine (spec_ok _).mpr ?_
      cases hm : Memo.ofEntries es ⟨Φ, le⟩ with
      | none =>
        rw [hm] at hmatch
        show LoopPost _ c Φ index heap _ (eval.outcome.Stepped.Need p 0#usize, heap)
        have : ruleScan c (Memo.ofEntries es) Φ le index = .need ⟨Φ, le⟩ := by
          unfold ruleScan; rw [hm]
        rw [this]
        exact ⟨hg0, hmatch⟩
      | some om => rw [hm] at hmatch; cases om <;> exact hmatch.elim
    | Pass p o =>
      right
      dsimp only
      obtain ⟨reads, hrd, hreads⟩ := spec_imp_exists (one_read_spec p)
      rw [hrd]
      simp only [Std.bind_ok]
      refine (spec_ok _).mpr ?_
      cases hm : Memo.ofEntries es ⟨Φ, le⟩ with
      | none => rw [hm] at hmatch; exact hmatch.elim
      | some om =>
        cases om with
        | val x => rw [hm] at hmatch; exact hmatch.elim
        | violation ss hs =>
          rw [hm] at hmatch
          show LoopPost _ c Φ index heap _ (eval.outcome.Stepped.Done reads o, heap)
          have : ruleScan c (Memo.ofEntries es) Φ le index =
              .done [⟨Φ, le⟩] [.violation ss hs] (.violation ss hs) := by
            unfold ruleScan; rw [hm]
          rw [this]
          have hv' : reads.val = [p] := hreads
          refine ⟨⟨by rw [hv']; exact .cons hmatch.1 .nil, hmatch.2⟩, ?_⟩
          have hmn : ([Outcome.violation ss hs]).mapM Outcome.value? = none := by
            simp [List.mapM_cons, Outcome.value?]
          refine (Grew.refl hwf).mono ?_
          unfold DoneGrowth
          rw [hmn]
          omega
    | Elements p v n =>
      dsimp only
      cases hm : Memo.ofEntries es ⟨Φ, le⟩ with
      | none => rw [hm] at hmatch; exact hmatch.elim
      | some om =>
        cases om with
        | violation ss hs => rw [hm] at hmatch; exact hmatch.elim
        | val x =>
          rw [hm] at hmatch
          obtain ⟨hpp, hvx, ts, hts, hn, hn30⟩ := hmatch
          have hR : ruleScan c (Memo.ofEntries es) Φ le index =
              finish c Φ index [⟨Φ, le⟩] [] (listScan c (Memo.ofEntries es) ts) := by
            unfold ruleScan; rw [hm]; simp [hts]
          have hOk' : ∀ rs os, listScan c (Memo.ofEntries es) ts = .done rs os →
              TailOk c Φ index os := fun rs os h => hOk x ts rs os hm hts hn30 h
          have hn' : n.val ≤ 2 ^ 30 := by omega
          rcases keyed_loop_char hraise hE place.frame v n Φ index x ts p ⟨Φ, le⟩ hΦ hvx hts hn hn'
            hpp hOk' (hTab x hm) n.val 0#usize (by simp) (by simp)
            ⟨[], [], by simp [listScan]⟩ with ⟨hs, e, he⟩ | hpost
          · left
            exact ⟨by rw [hR]; exact hs, e, he⟩
          · right
            rw [hR]
            exact hpost

open Classical in
theorem kk_body_of_char {nodes : List ir.program.Node} (c : Ctx) (es : List Entry) (π : Place)
    (R : Result (eval.outcome.Stepped × eval.heap.Heap)) (heap : eval.heap.Heap)
    (hsound : ∀ s heap', R = .ok (s, heap') →
      HeapExtends heap heap' ∧ WfHeap nodes heap' ∧ CellsSmall heap' ∧
      match s with
      | .Done rs o => ∃ rs0 o0, DoneRep nodes heap' rs o rs0 o0 ∧
          Step c (Memo.ofEntries es) π rs0 o0 ∧
          heap'.cells.val.length ≤ heap.cells.val.length + 16 + 4 * max rs0.dedup.length o0.listLen +
            suppliedCost c π + shapeCost π
      | .Need q _ => (∃ πq, PlaceRep nodes heap' q πq) ∧
          heap'.cells.val.length ≤ heap.cells.val.length + 16 + suppliedCost c π + shapeCost π ∧
          ∀ πq, PlaceRep nodes heap' q πq → ∀ (M' : Memo) rs' o',
            (∀ x v, Memo.ofEntries es x = some v → M' x = some v) → Step c M' π rs' o' →
            ∃ pre post, rs' = pre ++ πq :: post ∧ Memo.ofEntries es πq = none ∧
              ∀ r ∈ pre, Memo.ofEntries es r ≠ none)
    (hdone : (∃ rs o, Step c (Memo.ofEntries es) π rs o) →
      ∃ rs o heap', R = .ok (.Done rs o, heap'))
    (hnofail : (∃ (M' : Memo) (rs' : List Place) (o' : Outcome), (∀ x v, Memo.ofEntries es x = some v → M' x = some v) ∧
        Step c M' π rs' o') → ∃ s heap', R = .ok (s, heap')) :
    KkBody nodes c es π R heap := by
  constructor
  · intro s heap' hR
    obtain ⟨hx, hw, hcs, hm⟩ := hsound s heap' hR
    refine ⟨hx, hw, hcs, ?_⟩
    cases s with
    | Done rs o =>
      obtain ⟨rs0, o0, hd, hs, hg⟩ := hm
      refine ⟨⟨_, _, hd⟩, ?_⟩
      intro rs' o' hd'
      have e1 := placesFun hd'.1 hd.1
      have e2 := outcomeFun hd'.2 hd.2
      subst e1; subst e2
      exact ⟨hs, hg⟩
    | Need q k => exact ⟨hm.1, hm.2.1⟩
  · intro M' rs' o' hext hstep _
    have hagree := Memo.agree_of_ext hext
    constructor
    · intro hall
      have hM : Step c (Memo.ofEntries es) π rs' o' := by
        apply Step.congr hstep
        intro r hr
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hall r hr)
        rw [hv, hext r v hv]
      obtain ⟨rs, o, heap', hR⟩ := hdone ⟨_, _, hM⟩
      obtain ⟨hx, hw, hcs, rs0, o0, hd, hs, -⟩ := hsound _ _ hR
      have hdet := Step.det (Memo.agree_self _) hs hM
      obtain ⟨e1, e2⟩ := hdet
      subst e1; subst e2
      exact ⟨rs, o, heap', hR, hd⟩
    · intro hnot
      obtain ⟨s, heap', hR⟩ := hnofail ⟨M', rs', o', hext, hstep⟩
      obtain ⟨hx, hw, hcs, hm⟩ := hsound s heap' hR
      cases s with
      | Done rs o =>
        obtain ⟨rs0, o0, hd, hs, -⟩ := hm
        obtain ⟨e1, e2⟩ := Step.det hagree hs hstep
        subst e1
        exfalso
        apply hnot
        intro r hr
        obtain ⟨x, hx'⟩ := Step.defd hs r hr
        rw [hx']; simp
      | Need q k =>
        obtain ⟨⟨πq, hπq⟩, -, hm2⟩ := hm
        obtain ⟨pre, post, h1, h2, h3⟩ := hm2 πq hπq M' rs' o' hext hstep
        exact ⟨q, k, heap', πq, hR, hπq, pre, post, h1, h2, h3⟩



theorem keys_os_len {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    {M : Memo} {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : Keys c M ts rs os) : os.length ≤ ts.length * (1 + 2 ^ 32) := by
  induction h with
  | nil => simp
  | @cons t rest j ps rt rr oks os hf hp hk hr ih =>
    obtain ⟨D, hD, hm⟩ := (keyPlaces_iff _ _ _).mp hp
    have h2 := ListKeysProof.mapM_length_some hm
    have h3 := key_len_lt hE hD
    have h4 := ListKeysProof.gets_length hk
    simp only [List.length_cons, List.length_append]
    have : (rest.length + 1) * (1 + 2 ^ 32) = rest.length * (1 + 2 ^ 32) + (1 + 2 ^ 32) := by ring
    omega
  | @none t rest o rt rr os hf hn hr ih =>
    simp only [List.length_cons]
    have : (rest.length + 1) * (1 + 2 ^ 32) = rest.length * (1 + 2 ^ 32) + (1 + 2 ^ 32) := by ring
    omega

/-- The outcomes of the keys of a table: at most one and the parts of the key of its definition
(at most `largest`, a planned program) for each element. -/
theorem keys_os_len_largest {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    {M : Memo} {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : Keys c M ts rs os) : os.length ≤ ts.length * (1 + largest) := by
  induction h with
  | nil => simp
  | @cons t rest j ps rt rr oks os hf hp hk hr ih =>
    obtain ⟨D, hD, hm⟩ := (keyPlaces_iff _ _ _).mp hp
    have h2 := ListKeysProof.mapM_length_some hm
    have h3 := key_len_le_largest hE hD
    have h4 := ListKeysProof.gets_length hk
    simp only [List.length_cons, List.length_append]
    have : (rest.length + 1) * (1 + largest) = rest.length * (1 + largest) + (1 + largest) := by
      ring
    omega
  | @none t rest o rt rr os hf hn hr ih =>
    simp only [List.length_cons]
    have : (rest.length + 1) * (1 + largest) = rest.length * (1 + largest) + (1 + largest) := by
      ring
    omega

theorem conflictKeys_length (rl : List (Instance × List Value)) :
    (conflictKeys rl).length ≤ rl.length := by
  unfold conflictKeys
  exact (List.length_filterMap_le _ _).trans (by simp)

theorem emptyParts_length (rl : List (Instance × List Value)) :
    (emptyParts rl).length ≤ (rl.flatMap (·.2)).length := by
  unfold emptyParts
  exact List.length_filter_le _ _

theorem tailOk_of {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    {M : Memo} {Φ : Frame} {index : Bool} {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (hn30 : ts.length ≤ 2 ^ 30) (hk : Keys c M ts rs os)
    (hgr : ∀ xs, os.mapM Outcome.value? = some xs → Kd2OutGrowth c Φ index xs + 2 ^ 30 + 1 < 2 ^ 45)
    (hlast : ∀ xs, os.mapM Outcome.value? = some xs →
      ∀ rl, c.prog.parseRows xs.length xs = some rl → ∀ r ∈ rl, Lemma.Link.KeyRangeLast r.2) :
    TailOk c Φ index os := by
  intro xs hxs
  have hmax := usize_max_big' (heap := heap) (hE.2.2.2.2.2.2.2.1)
  have hosl := keys_os_len hE hk
  have hxl : xs.length = os.length := by
    have := ListKeysProof.mapM_length_some hxs
    omega
  have hrows : ∀ rl, c.prog.parseRows xs.length xs = some rl → rl.length ≤ 2 ^ 30 := by
    intro rl hp
    obtain ⟨h1, -⟩ := ListKeysProof.keys_rows hk xs xs.length rl hxs le_rfl hp
    omega
  have hx51 : xs.length ≤ 2 ^ 51 := by
    have h1 := keys_os_len_largest hE hk
    have h2 : ts.length * (1 + largest) ≤ 2 ^ 30 * (1 + largest) := Nat.mul_le_mul hn30 le_rfl
    unfold largest at h1 h2
    omega
  refine ⟨hx51, hrows, ?_, hgr xs hxs, hlast xs hxs⟩
  intro rl hp
  have hrl := hrows rl hp
  have hpl := kd_pr_length c.prog xs.length xs rl le_rfl hp
  have hfl := kd_flat_le_sum rl
  have hcp := conflictKeys_length rl
  have hep := emptyParts_length rl
  have hsq : rl.length * rl.length ≤ 2 ^ 30 * 2 ^ 30 := Nat.mul_le_mul hrl hrl
  have hts : ts.length * (1 + 2 ^ 32) ≤ 2 ^ 30 * (1 + 2 ^ 32) := Nat.mul_le_mul hn30 le_rfl
  unfold KdReqs
  cases index <;> simp only [List.length_append, List.length_map] <;> split_ifs <;>
    simp only [List.length_map, List.length_nil] <;> omega

/-- The cells of the end of the rule have room. -/
def KeyedGrowthRoom : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (Φ : Frame)
    (le : Expr) (index : Bool) (v : Value) (ts : List Thunk) (rs : List Place) (os : List Outcome)
    (xs : List Value),
    StepEnv ctx heap c L memo es →
    PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, keyedExpr index le⟩ →
    StepSide c (Memo.ofEntries es) ⟨Φ, keyedExpr index le⟩ →
    Memo.ofEntries es ⟨Φ, le⟩ = some (.val v) → v.asList? = some ts →
    listScan c (Memo.ofEntries es) ts = .done rs os → os.mapM Outcome.value? = some xs →
    Kd2OutGrowth c Φ index xs + 2 ^ 30 + 1 < 2 ^ 45

/-- The rows of the table that the values of the elements of `unique` and `index` make have keys
with a range at most at their last place. -/
def KeyedRangeLast : Prop :=
  ∀ (c : Ctx) (L : Limits) (es : List Entry) (Φ : Frame) (le : Expr) (index : Bool) (v : Value)
    (ts : List Thunk) (rs : List Place) (os : List Outcome) (xs : List Value),
    Setup c c.ann L → IsAnswer c es →
    (∃ E : List Entry, IsAnswer c E ∧
      (∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i) ∧
      HasEntry E ⟨Φ, keyedExpr index le⟩) →
    Memo.ofEntries es ⟨Φ, le⟩ = some (.val v) → v.asList? = some ts →
    listScan c (Memo.ofEntries es) ts = .done rs os → os.mapM Outcome.value? = some xs →
    ∀ rl, c.prog.parseRows xs.length xs = some rl → ∀ r ∈ rl, Lemma.Link.KeyRangeLast r.2

/-- The table that `unique` and `index` read has distinct rows, whose keys have the length of the key
of their definition: the table of the answer `es` is the table of the reachable answer `E`
(`determinism`). -/
def KeyedTable : Prop :=
  ∀ (c : Ctx) (es E : List Entry) (Φ : Frame) (le : Expr) (index : Bool), IsAnswer c es →
    IsAnswer c E →
    (∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i) →
    HasEntry E ⟨Φ, keyedExpr index le⟩ →
    ∀ rl, Memo.ofEntries es ⟨Φ, le⟩ = some (.val (.keyed rl)) →
      Distinct rl ∧ ∀ r ∈ rl, c.prog.keyLen r.1.definition = some r.2.length

open Classical in
/-- The cells that the end of the rule makes are within the bound of `StepAt`. -/
def KeyedCount : Prop :=
  ∀ (c : Ctx) (M : Memo) (Φ : Frame) (le : Expr) (index : Bool) (rs : List Place)
    (os : List Outcome) (o : Outcome),
    ruleScan c M Φ le index = .done rs os o →
    DoneGrowth c Φ index rs os ≤ 16 + 4 * max rs.dedup.length o.listLen

theorem shapeCost_keyed (Φ : Frame) (index : Bool) (le : Expr) :
    shapeCost ⟨Φ, keyedExpr index le⟩ = 0 := by
  cases index <;> simp [shapeCost, keyedExpr]

theorem suppliedCost_keyed (c : Ctx) (Φ : Frame) (index : Bool) (le : Expr) :
    suppliedCost c ⟨Φ, keyedExpr index le⟩ = 0 := by
  cases index <;> simp [suppliedCost, keyedExpr]

/-- `StepRefines.keyed`: the rule of `unique` and `index`. The hypotheses are `hraise`, the cells
that `raise_all` adds (`KdRaiseAllR`), `hRoom`, that the cells of a source of a violation
that the rule raises have room in the heap, and `hCount`, that the cells of the end of the rule are
within the bound of `StepAt`. That the table that the rule reads has distinct rows and that the keys
of the rows have a range at most at their last place are `StepSide.keyedTable` and
`StepSide.keyedRangeLast`. -/
theorem stepAt_keyed (hraise : KdRaiseAllR) (hRoom : KeyedGrowthRoom) (hCount : KeyedCount) :
    StepRefines.keyed := by
  apply kk_stepAt_of_body
  intro ctx heap c L memo es place π hE hpl hfam hEx
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  have hsm : CellsSmall heap := hE.2.2.2.2.2.2.2.2
  obtain ⟨Φ, e⟩ := π
  have hΦ := hpl.1
  have hop := hpl.2
  simp only at hΦ hop
  obtain ⟨index, le, hex⟩ : ∃ index le, e = keyedExpr index le := by
    cases e <;> simp only [Fam.keyed] at hfam <;>
      first | exact ⟨false, _, rfl⟩ | exact ⟨true, _, rfl⟩
  subst hex
  obtain ⟨a, hle, hRe⟩ : ∃ a, ExprRep ctx.program.exprs.nodes.val a.val le ∧
      eval.steps.step ctx heap memo place 0#usize =
        eval.steps_lists.step_keyed ctx heap memo place a index 0#usize := by
    cases index
    · simp only [keyedExpr, Bool.false_eq_true, ↓reduceIte] at hop
      cases hop
      rename_i a hn hx
      exact ⟨a, hx, kk_step_eq_unique hn⟩
    · simp only [keyedExpr, ↓reduceIte] at hop
      cases hop
      rename_i a hn hx
      exact ⟨a, hx, kk_step_eq_index hn⟩
  rw [hRe]
  have hTab' : ∀ x, Memo.ofEntries es ⟨Φ, le⟩ = some (.val x) → ∀ rl, x = .keyed rl →
      Distinct rl ∧ ∀ r ∈ rl, c.prog.keyLen r.1.definition = some r.2.length := by
    intro x hx rl hxr
    exact hEx.keyedTable le (by cases index <;> simp [keyedExpr]) rl (by rw [hx, hxr])
  have hOk : ∀ v ts rs os, Memo.ofEntries es ⟨Φ, le⟩ = some (.val v) → v.asList? = some ts →
      ts.length ≤ 2 ^ 30 → listScan c (Memo.ofEntries es) ts = .done rs os →
      TailOk c Φ index os := by
    intro v ts rs os hm hts hn30 hscan
    exact tailOk_of hE hn30 ((listScan_done_iff c _ ts rs os).mp hscan)
      (fun xs hxs => hRoom ctx heap c L memo es place Φ le index v ts rs os xs hE hpl hEx hm hts
        hscan hxs)
      (fun xs hxs => hEx.keyedRangeLast le (by cases index <;> simp [keyedExpr]) v ts rs os xs hm hts
        ((listScan_done_iff c _ ts rs os).mp hscan) hxs)
  have hch := step_keyed_char hraise hE place a index Φ le hΦ hle hOk hTab'
  apply kk_body_of_char
  · intro s heap' hok
    rcases hch with ⟨hs, e', he⟩ | hspec
    · rw [he] at hok; simp at hok
    · obtain ⟨⟨s0, h0⟩, hr0, hpost⟩ := spec_imp_exists hspec
      have hrr : (s0, h0) = (s, heap') := by rw [hr0] at hok; simpa using hok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrr
      cases hR : ruleScan c (Memo.ofEntries es) Φ le index with
      | need q' =>
        rw [hR] at hpost
        cases s0 with
        | Need q =>
          obtain ⟨hg, hpp⟩ := hpost
          have hgl := hg.2.2.1
          refine ⟨hg.1, hg.2.1, hg.2.2.2 hsm, ⟨_, hpp⟩, by omega, ?_⟩
          intro πq hπq M' rs' o' hext hstep
          have : πq = q' := placeFun hπq hpp
          subst this
          exact ruleScan_need hext index hR hstep
        | Done rs o => exact hpost.elim
      | stuck => rw [hR] at hpost; cases s0 <;> exact hpost.elim
      | done rs os o =>
        rw [hR] at hpost
        cases s0 with
        | Need q => exact hpost.elim
        | Done reads out =>
          obtain ⟨hd, hg⟩ := hpost
          have hgl := hg.2.2.1
          have hcnt := hCount c (Memo.ofEntries es) Φ le index rs os o hR
          have hsc := suppliedCost_keyed c Φ index le
          have hsh := shapeCost_keyed Φ index le
          refine ⟨hg.1, hg.2.1, hg.2.2.2 hsm, rs, o, hd, ruleScan_done index hR, ?_⟩
          rw [hsc, hsh]
          omega
  · rintro ⟨rs, o, hstep⟩
    rcases hch with ⟨hs, e', he⟩ | hspec
    · exact (ruleScan_stuck (fun _ _ h => h) index hs hstep).elim
    · obtain ⟨⟨s0, h0⟩, hr0, hpost⟩ := spec_imp_exists hspec
      cases hR : ruleScan c (Memo.ofEntries es) Φ le index with
      | need q' =>
        obtain ⟨pre, post, h1, h2, h3⟩ := ruleScan_need (fun _ _ h => h) index hR hstep
        exfalso
        have hq : q' ∈ rs := by rw [h1]; simp
        obtain ⟨x, hx⟩ := Step.defd hstep q' hq
        rw [h2] at hx; cases hx
      | stuck => exact (ruleScan_stuck (fun _ _ h => h) index hR hstep).elim
      | done rs1 os1 o1 =>
        rw [hR] at hpost
        cases s0 with
        | Need q => exact hpost.elim
        | Done reads out => exact ⟨reads, out, h0, hr0⟩
  · rintro ⟨M', rs', o', hext, hstep⟩
    rcases hch with ⟨hs, e', he⟩ | hspec
    · exact (ruleScan_stuck hext index hs hstep).elim
    · obtain ⟨⟨s0, h0⟩, hr0, hpost⟩ := spec_imp_exists hspec
      exact ⟨s0, h0, hr0⟩

end Lemma.Link.Lists
