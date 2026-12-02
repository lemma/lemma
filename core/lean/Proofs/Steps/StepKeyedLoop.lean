module
public import Proofs.Steps.StepKeyedItems
public import Proofs.Steps.StepKeyedOut
public import Proofs.Steps.PureOutcomes
public import Proofs.Steps.PureOutcomesR
public import Proofs.Steps.StepKeyedTable

/-! Package K2: the loop of `step_keyed` of `core/src/eval/steps_lists.rs` (the elements of the list,
one at a time) and what it does when every element is read: the outcomes of the items, `strict`,
and `keyed_out`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

/-- What the rule gives against the scan of the elements. -/
inductive RScan where
  | need (q : Place)
  | stuck
  | done (rs : List Place) (os : List Outcome) (o : Outcome)

open Classical in
/-- The end of the rule: `strict` and `keyedOut` of the outcomes read, after the places `pr` and the
outcomes `po` of the elements before. -/
noncomputable def finish (c : Ctx) (Φ : Frame) (index : Bool) (pr : List Place) (po : List Outcome) :
    KScan → RScan
  | .need q => .need q
  | .stuck => .stuck
  | .done rs os =>
    match strict (po ++ os) (keyedOut c Φ index) with
    | none => .stuck
    | some o => .done (pr ++ rs) (po ++ os) o

theorem finish_prepend (c : Ctx) (Φ : Frame) (index : Bool) (pr : List Place) (po : List Outcome)
    (r1 : List Place) (o1 : List Outcome) (S : KScan) :
    finish c Φ index pr po (S.prepend r1 o1) = finish c Φ index (pr ++ r1) (po ++ o1) S := by
  cases S with
  | need q => rfl
  | stuck => rfl
  | done rs os => simp [finish, KScan.prepend, List.append_assoc]

theorem finish_seq (c : Ctx) (Φ : Frame) (index : Bool) (pr : List Place) (po : List Outcome)
    (a : KScan) (b : KScan) (r1 : List Place) (o1 : List Outcome) (h : a = .done r1 o1) :
    finish c Φ index pr po (a.seq b) = finish c Φ index (pr ++ r1) (po ++ o1) b := by
  subst h
  simp only [KScan.seq]
  exact finish_prepend c Φ index pr po r1 o1 b

theorem kk_mapM_value_all {os : List Outcome} {xs : List Value}
    (h : os.mapM Outcome.value? = some xs) : os.all Outcome.IsVal = true := by
  induction os generalizing xs with
  | nil => rfl
  | cons o os ih =>
    cases o with
    | val v =>
      simp only [List.mapM_cons, Outcome.value?, Option.bind_eq_bind, Option.bind_some] at h
      cases h' : os.mapM Outcome.value? with
      | none => simp [h'] at h
      | some ys => simp [List.all_cons, Outcome.IsVal, ih h']
    | violation ss hs => simp [List.mapM_cons, Outcome.value?] at h

theorem kk_strict_values {os : List Outcome} {xs : List Value}
    (h : os.mapM Outcome.value? = some xs) (f : List Value → Option Outcome) :
    strict os f = f xs := by
  unfold strict
  simp only [kk_mapM_value_all h, ↓reduceIte, h]
  rfl

theorem kk_strict_needed {os : List Outcome} (h : ¬ os.all Outcome.IsVal = true)
    (f : List Value → Option Outcome) : strict os f = Outcome.needed os := by
  unfold strict
  simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- What the cells of the tail of the rule need: the rows of the table that the values are are few,
and the cells that it makes have room. -/
def TailOk (c : Ctx) (Φ : Frame) (index : Bool) (os : List Outcome) : Prop :=
  ∀ xs, os.mapM Outcome.value? = some xs →
    (∀ rl, c.prog.parseRows xs.length xs = some rl → rl.length ≤ 2 ^ 30) ∧
    (∀ rl, c.prog.parseRows xs.length xs = some rl → (KdReqs index rl).length < Usize.max) ∧
    Kd2OutGrowth c Φ index xs + 2 ^ 30 < 2 ^ 45

open Classical in
/-- The cells that the end of the rule makes: the values of the instances of the rows of the table
(one more than the distinct places read), and the keys that `keyed_out` raises. -/
noncomputable def DoneGrowth (c : Ctx) (Φ : Frame) (index : Bool) (rs : List Place)
    (os : List Outcome) : Nat :=
  (1 + rs.dedup.length) + match os.mapM Outcome.value? with
  | some xs => Kd2OutGrowth c Φ index xs
  | none => 0

/-- What the end of the loop gives against the scan. -/
def TailPost (nodes : List ir.program.Node) (c : Ctx) (Φ : Frame) (index : Bool)
    (heap : eval.heap.Heap) (R : RScan) : eval.outcome.Stepped × eval.heap.Heap → Prop
  | (s, heap2) => match R, s with
    | .done rs os o, .Done reads out =>
      DoneRep nodes heap2.cells.val reads out rs o ∧ Grew nodes heap heap2 (DoneGrowth c Φ index rs os)
    | _, _ => False

theorem kk_pureEnv {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es) :
    PureEnv ctx heap c :=
  ⟨hE.1.1, hE.2.1.1, hE.2.1.2.2.1, hE.2.2.2.1, hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2⟩

theorem kk_mapM_none_of_not_all {os : List Outcome} (h : ¬ os.all Outcome.IsVal = true) :
    os.mapM Outcome.value? = none := by
  cases hm : os.mapM Outcome.value? with
  | none => rfl
  | some xs => exact absurd (kk_mapM_value_all hm) h

theorem usize_max_big' {heap : eval.heap.Heap} (h : HeapRoom heap) : 2 ^ 63 ≤ Usize.max := by
  unfold HeapRoom at h
  have h45 : 2 ^ 45 ≤ Usize.max := by omega
  have hb : Usize.max = 2 ^ System.Platform.numBits - 1 := by
    simp [Usize.max, UScalarTy.numBits, Usize.numBits]
  rcases System.Platform.numBits_eq with h32 | h64
  · rw [hb, h32] at h45; norm_num at h45
  · rw [hb, h64]; norm_num

open Classical in
/-- The end of the loop of `step_keyed`: every element is read. -/
theorem keyed_tail_char (hraise : KdRaiseAllR) {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} {L : Limits} {memo : eval.outcome.Memo} {es : List Entry}
    (hE : StepEnv ctx heap c L memo es) (frame v n i1 : Usize) (Φ : Frame) (index : Bool)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap.cells.val frame.val Φ)
    (reads : alloc.vec.Vec eval.outcome.Place) (items : alloc.vec.Vec eval.steps_lists.Item)
    (pr : List Place) (iss : List (List Outcome)) (hge : ¬ i1 < n)
    (hreads : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap.cells.val) reads.val pr)
    (hitems : List.Forall₂ (ItemRep ctx.program.exprs.nodes.val heap.cells.val) items.val iss)
    (hil : iss.length ≤ 2 ^ 30)
    (hcnt : (rowIds items.val).toFinset.card ≤ 1 + pr.dedup.length)
    (hcapI : iss.flatten.length < Usize.max) (hOk : TailOk c Φ index iss.flatten) :
    (finish c Φ index pr iss.flatten (.done [] []) = .stuck ∧ ∃ e,
      eval.steps_lists.step_keyed_loop0.body ctx memo frame index v n heap reads items i1 =
        .fail e) ∨
    eval.steps_lists.step_keyed_loop0.body ctx memo frame index v n heap reads items i1 ⦃ r =>
      match r with
      | .done z => TailPost ctx.program.exprs.nodes.val c Φ index heap
          (finish c Φ index pr iss.flatten (.done [] [])) z
      | .cont _ => False ⦄ := by
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  have hpe := kk_pureEnv hE
  have hroom := listRoom_of_env hE
  have hroomH : HeapRoom heap := hE.2.2.2.2.2.2.2.1
  have hbig := usize_max_big' (heap := heap) hroomH
  unfold HeapRoom at hroomH
  have hcl : (rowIds items.val).toFinset.card ≤ 2 ^ 30 := by
    have := rowIds_card_le_length items.val
    have := hitems.length_eq
    omega
  have hlen' : heap.cells.val.length + (rowIds items.val).toFinset.card < Usize.max := by omega
  unfold eval.steps_lists.step_keyed_loop0.body
  simp only [hge, ↓reduceIte]
  have hit' : List.Forall₂ (ItemRep ctx.program.exprs.nodes.val heap.cells.val)
      (alloc.vec.Vec.deref items).val iss := by rw [s1_deref_val]; exact hitems
  have hitl : (alloc.vec.Vec.deref items).val = items.val := s1_deref_val _
  have hlen'' : heap.cells.val.length + (rowIds (alloc.vec.Vec.deref items).val).toFinset.card <
      Usize.max := by rw [hitl]; exact hlen'
  obtain ⟨⟨os, heap1⟩, hio, hg1, hosrep⟩ := spec_imp_exists
    (item_outcomes_spec heap (alloc.vec.Vec.deref items) iss hwf hlen'' hit' hcapI)
  rw [hitl] at hg1
  dsimp only at hg1 hosrep
  have hhl : heap1.cells.val.length ≤ heap.cells.val.length + 2 ^ 30 := by
    have := hg1.2.2.1; omega
  rw [hio]
  simp only [Std.bind_ok, uncurry]
  have hpe1 : PureEnvR ctx heap1 c := (PureEnv.noRoom hpe).grew hg1
  have hΦ1 : FrameRep ctx.program.exprs.nodes.val heap1.cells.val frame.val Φ :=
    frameMono hg1.1 hΦ
  have hosrep' : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap1.cells.val)
      (alloc.vec.Vec.deref os).val iss.flatten := by rw [s1_deref_val]; exact hosrep
  obtain ⟨sr, hsr, hspec⟩ := pure_strict_r ctx heap1 c (alloc.vec.Vec.deref os) iss.flatten hpe1
    hosrep'
  rw [hsr]
  simp only [Std.bind_ok]
  have hfin : finish c Φ index pr iss.flatten (.done [] []) =
      match strict iss.flatten (keyedOut c Φ index) with
      | none => .stuck
      | some o => .done pr iss.flatten o := by
    simp [finish]
  cases sr with
  | Values vs =>
    obtain ⟨xs, hxs, hvs⟩ := hspec
    have hval : strict iss.flatten (keyedOut c Φ index) = keyedOut c Φ index xs :=
      kk_strict_values hxs _
    have hvr : ValuesRep ctx.program.exprs.nodes.val heap1.cells.val (alloc.vec.Vec.deref vs) xs := by
      rw [ValuesRep, s1_deref_val]; exact hvs
    obtain ⟨hrl, hcap, hgr⟩ := hOk xs hxs
    dsimp only
    obtain ⟨⟨out, heap2⟩, hr, hg, hrep⟩ := spec_imp_exists
      (kd2_keyed_out_spec hraise ctx heap1 c frame Φ index (alloc.vec.Vec.deref vs) xs hpe1
        (by omega) hΦ1 hvr hrl hcap (by omega))
    rw [hr]
    simp only [Std.bind_ok]
    cases out with
    | none =>
      left
      cases hk : keyedOut c Φ index xs with
      | none =>
        refine ⟨by rw [hfin, hval, hk], .panic, rfl⟩
      | some o' => rw [hk] at hrep; exact hrep.elim
    | some o =>
      right
      cases hk : keyedOut c Φ index xs with
      | none => rw [hk] at hrep; exact hrep.elim
      | some o' =>
        rw [hk] at hrep
        refine (spec_ok _).mpr ?_
        show TailPost _ c Φ index heap _ (eval.outcome.Stepped.Done reads o, heap2)
        rw [hfin, hval, hk]
        refine ⟨⟨placesMono (hg1.1.trans hg.1) hreads, hrep⟩, ?_⟩
        refine (hg1.trans hg).mono ?_
        unfold DoneGrowth
        rw [hxs]
        dsimp only
        omega
  | Violation o =>
    obtain ⟨hnall, hor⟩ := hspec
    have hval : strict iss.flatten (keyedOut c Φ index) = Outcome.needed iss.flatten :=
      kk_strict_needed hnall _
    right
    dsimp only
    refine (spec_ok _).mpr ?_
    show TailPost _ c Φ index heap _ (eval.outcome.Stepped.Done reads o, heap1)
    cases hnd : Outcome.needed iss.flatten with
    | none => rw [hnd] at hor; exact hor.elim
    | some o'' =>
      rw [hnd] at hor
      rw [hfin, hval, hnd]
      refine ⟨⟨placesMono hg1.1 hreads, hor⟩, ?_⟩
      refine hg1.mono ?_
      unfold DoneGrowth
      rw [kk_mapM_none_of_not_all hnall]
      omega

theorem elemScan_done_len {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    {M : Memo} {t : Thunk} {rs : List Place} {os : List Outcome}
    (h : elemScan c M t = .done rs os) : rs.length ≤ 1 + 2 ^ 32 ∧ os.length ≤ 1 + 2 ^ 32 := by
  have hk := (elemScan_done_iff c M t rs os).mp h
  rcases keys_single_iff.mp hk with ⟨rt, j, ps, oks, hf, hp, hg, rfl, rfl⟩ | ⟨rt, o, hf, hn, rfl, rfl⟩
  · have h1 := forces_len_le' hf
    obtain ⟨D, hD, hm⟩ := (keyPlaces_iff _ _ _).mp hp
    have h2 := ListKeysProof.mapM_length_some hm
    have h3 := key_len_lt hE hD
    have h4 := ListKeysProof.gets_length hg
    simp only [List.length_append, List.length_cons]
    omega
  · have h1 := forces_len_le' hf
    simp only [List.length_singleton]
    omega

theorem keyed_push_loop_spec (reads rs : alloc.vec.Vec eval.outcome.Place)
    (hcap : reads.val.length + rs.val.length ≤ Usize.max) :
    eval.steps_lists.step_keyed_loop0_loop0 reads rs 0#usize ⦃ r => r.val = reads.val ++ rs.val ⦄ := by
  unfold eval.steps_lists.step_keyed_loop0_loop0
  exact pushBody_loop_spec rs reads.val reads 0#usize (by simp) hcap (by simp)

/-- One element of the loop: the element is read and its places and item are kept, or a place is
needed. -/
theorem keyed_body_char {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (frame v n i1 : Usize) (index : Bool) (x : Value) (ts : List Ir.Thunk)
    (hx : ValueRep ctx.program.exprs.nodes.val heap.cells.val v.val x)
    (hts : x.asList? = some ts) (hn : n.val = ts.length) (hlt : i1.val < n.val)
    (T : Thunk) (hT : ts[i1.val]? = some T)
    (reads : alloc.vec.Vec eval.outcome.Place) (items : alloc.vec.Vec eval.steps_lists.Item)
    (pr : List Place) (iss : List (List Outcome))
    (hreads : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap.cells.val) reads.val pr)
    (hitems : List.Forall₂ (ItemRep ctx.program.exprs.nodes.val heap.cells.val) items.val iss)
    (hil : iss.length = i1.val) (hcapR : reads.val.length ≤ 1 + i1.val * (2 ^ 32 + 1))
    (hn30 : n.val ≤ 2 ^ 30)
    (hfrom : ∀ it ∈ items.val, ItemFrom heap v it) :
    (elemScan c (Memo.ofEntries es) T = .stuck ∧ ∃ e,
      eval.steps_lists.step_keyed_loop0.body ctx memo frame index v n heap reads items i1 =
        .fail e) ∨
    eval.steps_lists.step_keyed_loop0.body ctx memo frame index v n heap reads items i1 ⦃ r =>
      match r with
      | .done (s, heap1) => ∃ q q', s = .Need q ∧
          elemScan c (Memo.ofEntries es) T = .need q' ∧
          Grew ctx.program.exprs.nodes.val heap heap1 1 ∧
          PlaceRep ctx.program.exprs.nodes.val heap1.cells.val q q'
      | .cont (heap1, reads1, items1, i2) => heap1 = heap ∧ i2.val = i1.val + 1 ∧
          ∃ rs1 os1, elemScan c (Memo.ofEntries es) T = .done rs1 os1 ∧
            List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap.cells.val) reads1.val
              (pr ++ rs1) ∧
            List.Forall₂ (ItemRep ctx.program.exprs.nodes.val heap.cells.val) items1.val
              (iss ++ [os1]) ∧ (∀ it ∈ items1.val, ItemFrom heap v it) ⦄ := by
  have hk : i1.val < ts.length := by omega
  have hmax := usize_max_big' (heap := heap) (hE.2.2.2.2.2.2.2.1)
  unfold eval.steps_lists.step_keyed_loop0.body
  have hlt' : i1 < n := by scalar_tac
  simp only [hlt', ↓reduceIte]
  have hTT : ts[i1.val] = T := by
    have := List.getElem?_eq_getElem hk
    rw [hT] at this
    exact (Option.some.inj this).symm
  rcases element_read_char hE v i1 x ts hx hts hk with ⟨hs, e, he⟩ | hpost
  · left
    rw [hTT] at hs
    refine ⟨hs, e, ?_⟩
    simp [he]
  · right
    obtain ⟨⟨er, heap1⟩, her, hg, hmatch⟩ := spec_imp_exists hpost
    rw [her]
    simp only [Std.bind_ok, uncurry]
    rw [hTT] at hmatch
    cases er with
    | Need q =>
      cases hS : elemScan c (Memo.ofEntries es) T with
      | need q' =>
        rw [hS] at hmatch
        refine (spec_ok _).mpr ⟨q, q', rfl, rfl, hg, hmatch⟩
      | stuck => rw [hS] at hmatch; exact hmatch.elim
      | done rs1 os1 => rw [hS] at hmatch; exact hmatch.elim
    | Got rs item =>
      dsimp only
      cases hS : elemScan c (Memo.ofEntries es) T with
      | need q' => rw [hS] at hmatch; exact hmatch.elim
      | stuck => rw [hS] at hmatch; exact hmatch.elim
      | done rs1 os1 =>
        rw [hS] at hmatch
        obtain ⟨hh, hrs, hitem, hfr⟩ := hmatch
        subst heap1
        obtain ⟨hl1, hl2⟩ := elemScan_done_len hE hS
        have hrsl := hrs.length_eq
        have hcap : reads.val.length + rs.val.length ≤ Usize.max := by
          have : i1.val * (2 ^ 32 + 1) ≤ 2 ^ 30 * (2 ^ 32 + 1) := Nat.mul_le_mul (by omega) le_rfl
          omega
        obtain ⟨reads1, hr1, hr1v⟩ := spec_imp_exists (keyed_push_loop_spec reads rs hcap)
        rw [hr1]
        simp only [Std.bind_ok]
        have hitl := hitems.length_eq
        have hcapI : items.val.length < Usize.max := by omega
        obtain ⟨items1, hp1, hp1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec items item hcapI)
        rw [hp1]
        simp only [Std.bind_ok]
        obtain ⟨i2, hi2, hi2'⟩ : ∃ i2, i1 + 1#usize = ok i2 ∧ i2.val = i1.val + 1 := by
          obtain ⟨i2, h, h2⟩ := spec_imp_exists (Usize.add_spec (x := i1) (y := 1#usize) (by scalar_tac))
          exact ⟨i2, h, by simpa using h2⟩
        rw [hi2]
        simp only [Std.bind_ok]
        refine (spec_ok _).mpr ⟨rfl, hi2', rs1, os1, rfl, ?_, ?_, ?_⟩
        · rw [hr1v]; exact List.rel_append hreads hrs
        · rw [hp1v]; exact List.rel_append hitems (.cons hitem .nil)
        · intro it hit
          rw [hp1v] at hit
          rcases List.mem_append.mp hit with h | h
          · exact hfrom it h
          · simp only [List.mem_singleton] at h
            subst h
            exact hfr

/-- What the loop gives against the scan of the elements from a position. -/
def LoopPost (nodes : List ir.program.Node) (c : Ctx) (Φ : Frame) (index : Bool)
    (heap : eval.heap.Heap) (R : RScan) : eval.outcome.Stepped × eval.heap.Heap → Prop
  | (s, heap2) => match R, s with
    | .need q', .Need q => Grew nodes heap heap2 1 ∧ PlaceRep nodes heap2.cells.val q q'
    | .done rs os o, .Done reads out =>
      DoneRep nodes heap2.cells.val reads out rs o ∧ Grew nodes heap heap2 (DoneGrowth c Φ index rs os)
    | _, _ => False

theorem finish_stuck_seq (c : Ctx) (Φ : Frame) (index : Bool) (pr : List Place) (po : List Outcome)
    (b : KScan) : finish c Φ index pr po (KScan.seq .stuck b) = .stuck := rfl

theorem finish_need_seq (c : Ctx) (Φ : Frame) (index : Bool) (pr : List Place) (po : List Outcome)
    (q : Place) (b : KScan) : finish c Φ index pr po (KScan.seq (.need q) b) = .need q := rfl

open Classical in
theorem keyed_loop_char (hraise : KdRaiseAllR) {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} {L : Limits} {memo : eval.outcome.Memo} {es : List Entry}
    (hE : StepEnv ctx heap c L memo es) (frame v n : Usize) (Φ : Frame) (index : Bool)
    (x : Value) (ts : List Ir.Thunk)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap.cells.val frame.val Φ)
    (hx : ValueRep ctx.program.exprs.nodes.val heap.cells.val v.val x)
    (hts : x.asList? = some ts) (hn : n.val = ts.length) (hn30 : n.val ≤ 2 ^ 30)
    (hOk : ∀ rs os, listScan c (Memo.ofEntries es) ts = .done rs os → TailOk c Φ index os)
    (hTab : ∀ rl, x = .keyed rl → Distinct rl ∧
      ∀ r ∈ rl, c.prog.keyLen r.1.definition = some r.2.length) :
    ∀ (k : Nat) (i1 : Usize) (reads : alloc.vec.Vec eval.outcome.Place)
      (items : alloc.vec.Vec eval.steps_lists.Item) (p0 : Place) (pp : List Place)
      (iss : List (List Outcome)),
      n.val - i1.val = k → i1.val ≤ n.val →
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap.cells.val) reads.val (p0 :: pp) →
      List.Forall₂ (ItemRep ctx.program.exprs.nodes.val heap.cells.val) items.val iss →
      iss.length = i1.val → reads.val.length ≤ 1 + i1.val * (2 ^ 32 + 1) →
      iss.flatten.length ≤ i1.val * (2 ^ 32 + 1) →
      (∀ it ∈ items.val, ItemFrom heap v it) →
      listScan c (Memo.ofEntries es) (ts.take i1.val) = .done pp iss.flatten →
      (finish c Φ index (p0 :: pp) iss.flatten (listScan c (Memo.ofEntries es) (ts.drop i1.val)) =
          .stuck ∧ ∃ e, eval.steps_lists.step_keyed_loop0 ctx heap memo frame index v n reads items
            i1 = .fail e) ∨
      eval.steps_lists.step_keyed_loop0 ctx heap memo frame index v n reads items i1 ⦃ r =>
        LoopPost ctx.program.exprs.nodes.val c Φ index heap
          (finish c Φ index (p0 :: pp) iss.flatten (listScan c (Memo.ofEntries es) (ts.drop i1.val)))
          r ⦄ := by
  have hmax := usize_max_big' (heap := heap) (hE.2.2.2.2.2.2.2.1)
  intro k
  induction k with
  | zero =>
    intro i1 reads items p0 pp iss hk hle hreads hitems hil hcr hci hfrom hscan
    have hge : ¬ i1 < n := by scalar_tac
    have hi1 : i1.val = ts.length := by omega
    have hdrop : ts.drop i1.val = [] := List.drop_eq_nil_of_le (by omega)
    have htake : ts.take i1.val = ts := List.take_of_length_le (by omega)
    rw [hdrop]
    rw [htake] at hscan
    have hok := hOk pp iss.flatten hscan
    obtain ⟨-, hwf, -⟩ := stepEnv_parts hE
    have hscanK : Keys c (Memo.ofEntries es) ts pp iss.flatten :=
      (listScan_done_iff c _ ts pp iss.flatten).mp hscan
    have hcnt : (rowIds items.val).toFinset.card ≤ 1 + (p0 :: pp).dedup.length := by
      have hS : ∀ i ∈ (rowIds items.val).toFinset, ∃ rows : alloc.vec.Vec eval.heap.Row,
          heap.cells.val[v.val]? = some (eval.heap.Cell.Keyed rows) ∧ ∃ r ∈ rows.val,
            r.instance = i := by
        intro i hi
        rw [List.mem_toFinset] at hi
        unfold rowIds at hi
        obtain ⟨it, hit, hrow⟩ := List.mem_filterMap.mp hi
        cases it with
        | Row ii outs =>
          simp only [Option.some.injEq] at hrow
          subst hrow
          exact hfrom _ hit
        | Listed => simp at hrow
        | NoValue => simp at hrow
      have h1 := row_ids_card_le hwf hx hts hscanK hTab _ hS
      have h2 : pp.toFinset.card ≤ (p0 :: pp).dedup.length := by
        rw [← List.card_toFinset]
        exact Finset.card_le_card (fun a ha => by
          simp only [List.mem_toFinset, List.mem_cons] at ha ⊢; exact Or.inr ha)
      omega
    have hil30 : iss.length ≤ 2 ^ 30 := by omega
    have hcapI : iss.flatten.length < Usize.max := by
      have : i1.val * (2 ^ 32 + 1) ≤ 2 ^ 30 * (2 ^ 32 + 1) := Nat.mul_le_mul (by omega) le_rfl
      omega
    rcases keyed_tail_char hraise hE frame v n i1 Φ index hΦ reads items (p0 :: pp) iss hge hreads
      hitems hil30 hcnt hcapI hok with ⟨hs, e, he⟩ | hpost
    · left
      refine ⟨by simpa [listScan] using hs, e, ?_⟩
      unfold eval.steps_lists.step_keyed_loop0
      exact lc_loop_fail he
    · right
      obtain ⟨r, hrb, hp⟩ := spec_imp_exists hpost
      cases r with
      | done z =>
        have hl : eval.steps_lists.step_keyed_loop0 ctx heap memo frame index v n reads items i1 =
            ok z := by
          unfold eval.steps_lists.step_keyed_loop0
          exact lc_loop_done hrb
        rw [hl]
        refine (spec_ok _).mpr ?_
        obtain ⟨s, h2⟩ := z
        have hp' := hp
        simp only [listScan]
        revert hp'
        cases hR : finish c Φ index (p0 :: pp) iss.flatten (KScan.done [] []) with
        | need q => intro hp'; exact hp'.elim
        | stuck => intro hp'; exact hp'.elim
        | done rs os o =>
          intro hp'
          have hp'' : TailPost ctx.program.exprs.nodes.val c Φ index heap (RScan.done rs os o)
              (s, h2) := hp'
          unfold TailPost at hp''
          unfold LoopPost
          cases s with
          | Need q => exact hp''.elim
          | Done rd out => exact hp''
      | cont st => exact hp.elim
  | succ k ih =>
    intro i1 reads items p0 pp iss hk hle hreads hitems hil hcr hci hfrom hscan
    have hlt : i1.val < n.val := by omega
    have hk' : i1.val < ts.length := by omega
    have hdrop : ts.drop i1.val = ts[i1.val] :: ts.drop (i1.val + 1) :=
      List.drop_eq_getElem_cons hk'
    have hT : ts[i1.val]? = some ts[i1.val] := List.getElem?_eq_getElem hk'
    rcases keyed_body_char hE frame v n i1 index x ts hx hts hn hlt _ hT reads items (p0 :: pp) iss
      hreads hitems hil hcr hn30 hfrom with ⟨hs, e, he⟩ | hb
    · left
      refine ⟨?_, e, ?_⟩
      · rw [hdrop]; simp only [listScan, hs]; rfl
      · unfold eval.steps_lists.step_keyed_loop0
        exact lc_loop_fail he
    · obtain ⟨r, hrb, hpost⟩ := spec_imp_exists hb
      cases r with
      | done z =>
        right
        obtain ⟨s, heap1⟩ := z
        obtain ⟨q, q', hs, hS, hg, hpp⟩ := hpost
        subst hs
        have hl : eval.steps_lists.step_keyed_loop0 ctx heap memo frame index v n reads items i1 =
            ok (eval.outcome.Stepped.Need q, heap1) := by
          unfold eval.steps_lists.step_keyed_loop0
          exact lc_loop_done hrb
        rw [hl]
        refine (spec_ok _).mpr ?_
        rw [hdrop]
        simp only [listScan, hS, KScan.seq]
        exact ⟨hg, hpp⟩
      | cont st =>
        obtain ⟨heap1, reads1, items1, i2⟩ := st
        obtain ⟨hh, hi2, rs1, os1, hS, hrd, hit, hfr⟩ := hpost
        subst heap1
        have hl : eval.steps_lists.step_keyed_loop0 ctx heap memo frame index v n reads items i1 =
            eval.steps_lists.step_keyed_loop0 ctx heap memo frame index v n reads1 items1 i2 := by
          unfold eval.steps_lists.step_keyed_loop0
          exact lc_loop_cont hrb
        rw [hl]
        obtain ⟨hl1, hl2⟩ := elemScan_done_len hE hS
        have hscan1 := (listScan_done_iff c (Memo.ofEntries es) _ pp iss.flatten).mp hscan
        have hscan2 := (elemScan_done_iff c (Memo.ofEntries es) _ rs1 os1).mp hS
        have hscan' : listScan c (Memo.ofEntries es) (ts.take i2.val) =
            .done (pp ++ rs1) (iss ++ [os1]).flatten := by
          rw [hi2]
          apply (listScan_done_iff c (Memo.ofEntries es) _ _ _).mpr
          simpa using keys_take_succ hk' hscan1 hscan2
        have hrd' : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap.cells.val) reads1.val
            (p0 :: (pp ++ rs1)) := by simpa using hrd
        have hfin : finish c Φ index (p0 :: pp) iss.flatten (listScan c (Memo.ofEntries es) (ts.drop i1.val)) =
            finish c Φ index (p0 :: (pp ++ rs1)) (iss ++ [os1]).flatten
              (listScan c (Memo.ofEntries es) (ts.drop i2.val)) := by
          rw [hdrop, hi2]
          simp only [listScan]
          rw [finish_seq c Φ index (p0 :: pp) iss.flatten _ _ rs1 os1 hS]
          simp
        rw [hfin]
        have hih := ih i2 reads1 items1 p0 (pp ++ rs1) (iss ++ [os1]) (by omega) (by omega) hrd' hit
          (by simp [hil, hi2]) (by
            have : (i1.val + 1) * (2 ^ 32 + 1) = i1.val * (2 ^ 32 + 1) + (2 ^ 32 + 1) := by ring
            have hrl1 := hrd.length_eq
            have hr0 := hreads.length_eq
            simp only [List.length_append, List.length_cons] at hrl1 hr0
            rw [hi2, this]
            omega) (by
            simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
              List.length_append]
            have : (i1.val + 1) * (2 ^ 32 + 1) = i1.val * (2 ^ 32 + 1) + (2 ^ 32 + 1) := by ring
            rw [hi2, this]
            omega) hfr hscan'
        exact hih

end Lemma.Link.Lists
