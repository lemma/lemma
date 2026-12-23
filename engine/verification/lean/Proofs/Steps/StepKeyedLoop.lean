module
public import Proofs.Steps.StepKeyedItems
public import Proofs.Steps.ListsStepMap
public import Proofs.Steps.StepKeyedOut
public import Proofs.Steps.PureOutcomes
public import Proofs.Steps.PureOutcomesR
public import Proofs.Steps.StepKeyedTable
public import Proofs.CommonRust
public import Proofs.Steps.ListsStepGather

/-! The loop of `step_keyed` of `engine/src/core/eval/steps_lists.rs` (the elements of the list,
one at a time) and what it does when every element is read: the outcomes of the items, `strict`,
and `keyed_out`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

abbrev directReads := plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer eval.outcome.Place
abbrev directItems := plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.steps_lists.Item

/-- Continuation after the two passes, shared by a suspended pass and completed reads. -/
def finishKeys (ctx : eval.context.Ctx) (frame : Usize) (index : Bool)
    : core.result.Result eval.steps_lists.KeyInputs eval.storage.Stop × eval.heap.Heap × Unit →
      Result (eval.outcome.Stepped × eval.heap.Heap) := uncurry fun r => uncurry fun heap1 _ => do
  match r with
  | .Err _ => fail .panic
  | .Ok ki =>
    match ki with
    | .Return step => ok (step,heap1)
    | .Ready reads os =>
      let (s,heap2) ← eval.outcomes.strict heap1 (alloc.vec.Vec.deref os)
      match s with
      | .Values vs =>
        let (out,heap3) ← eval.keyed.keyed_out ctx heap2 frame index (alloc.vec.Vec.deref vs)
        match out with
        | none => fail .panic
        | some o => ok (.Done reads o,heap3)
      | .Violation o => ok (.Done reads o,heap2)

theorem step_keyed_eq (ctx heap memo) (place : eval.outcome.Place) (l index cursor) :
    eval.steps_lists.step_keyed ctx heap memo place l index cursor =
      Std.bind (eval.steps_lists.read_keys directElement directApps directReads directItems
        ctx heap memo place l cursor ()) (finishKeys ctx place.frame index) := by
  unfold eval.steps_lists.step_keyed
  apply congrArg (Std.bind _)
  funext input
  rcases input with ⟨r,h,⟨⟩⟩
  cases r <;> rfl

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

/-- What the cells of the tail of the rule need: the values are at most `heapRoom` and the rows of
the table that they are are few, the cells that it makes have room, and their keys have a common
sequence of typed parts. -/
def TailOk (c : Ctx) (Φ : Frame) (index : Bool) (os : List Outcome) : Prop :=
  ∀ xs, os.mapM Outcome.value? = some xs → xs.length ≤ heapRoom ∧
    (∀ rl, c.prog.parseRows xs.length xs = some rl → rl.length ≤ stepRoom) ∧
    (∀ rl, c.prog.parseRows xs.length xs = some rl → (KdReqs index rl).length < Usize.max) ∧
    Kd2OutGrowth c Φ index xs ≤ 16 + 4 * stepRoom ∧
    (∀ rl, c.prog.parseRows xs.length xs = some rl → Lemma.Link.RowsKeyParts rl)

open Classical in
/-- The cells that the end of the rule makes: the values of the instances of the rows of the table
(one more than the distinct places read), and the keys that `keyed_out` raises or the violation that
`strict` interns. -/
noncomputable def DoneGrowth (c : Ctx) (Φ : Frame) (index : Bool) (rs : List Place)
    (os : List Outcome) : Nat :=
  (1 + rs.dedup.length) + match os.mapM Outcome.value? with
  | some xs => Kd2OutGrowth c Φ index xs
  | none => 1

/-- What the end of the loop gives against the scan. -/
def TailPost (nodes : List ir.program.Node) (c : Ctx) (Φ : Frame) (index : Bool)
    (heap : eval.heap.Heap) (R : RScan) : eval.outcome.Stepped × eval.heap.Heap → Prop
  | (s, heap2) => match R, s with
    | .done rs os o, .Done reads out =>
      DoneRep nodes heap2 reads out rs o ∧ Grew nodes heap heap2 (DoneGrowth c Φ index rs os)
    | _, _ => False

theorem kk_mapM_none_of_not_all {os : List Outcome} (h : ¬ os.all Outcome.IsVal = true) :
    os.mapM Outcome.value? = none := by
  cases hm : os.mapM Outcome.value? with
  | none => rfl
  | some xs => exact absurd (Lemma.Link.s1_mapM_all hm) h

open Classical in
/-- The end of the loop of `step_keyed` once the last pass has read every element into `reads` and
`items`: the outcomes of the items, `strict` and `keyed_out`. -/
theorem keyed_tail_core (hraise : KdRaiseAllR) {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} {memo : eval.outcome.Memo} {es : List Entry}
    (hE : StepEnv ctx heap c memo es) (frame v n i1 : Usize) (Φ : Frame) (index : Bool)
    (p : eval.outcome.Place)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (reads0 reads : alloc.vec.Vec eval.outcome.Place) (items : alloc.vec.Vec eval.steps_lists.Item)
    (pr : List Place) (iss : List (List Outcome)) (hge : ¬ i1 < n)
    (hone : eval.steps_lists.try_one_read directMap.planpremisesTableBufferSelfPlaceInst p () =
      ok (.Ok reads0,()))
    (hinner : eval.steps_lists.collect_keys_loop directElement directItems
      ctx.program ctx.annotations ctx.tables ctx.request heap memo v n reads0 ()
      (alloc.vec.Vec.new eval.steps_lists.Item) 0#usize = ok (.Ok (reads,items),heap,()))
    (hreads : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) reads.val pr)
    (hitems : List.Forall₂ (ItemRep ctx.program.exprs.nodes.val heap) items.val iss)
    (hil : iss.length ≤ stepRoom)
    (hcnt : (rowIds items.val).toFinset.card ≤ 1 + pr.dedup.length)
    (hcapI : iss.flatten.length < Usize.max) (hOk : TailOk c Φ index iss.flatten) :
    (finish c Φ index pr iss.flatten (.done [] []) = .stuck ∧ ∃ e,
      Std.bind (eval.steps_lists.read_keys_loop directElement directApps directReads directItems
        ctx.program ctx.annotations ctx.tables ctx.request heap memo () p v n i1)
        (finishKeys ctx frame index) = .fail e) ∨
    Std.bind (eval.steps_lists.read_keys_loop directElement directApps directReads directItems
      ctx.program ctx.annotations ctx.tables ctx.request heap memo () p v n i1)
      (finishKeys ctx frame index) ⦃ r =>
      TailPost ctx.program.exprs.nodes.val c Φ index heap
        (finish c Φ index pr iss.flatten (.done [] [])) r ⦄ := by
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  have hpe := pureEnv_self' hE
  have hroom := listRoom_of_env hE
  have hroomH := hroom.slack
  have hcl : (rowIds items.val).toFinset.card ≤ stepRoom := by
    have := rowIds_card_le_length items.val
    have := hitems.length_eq
    omega
  have hlen' : heap.cells.val.length + (rowIds items.val).toFinset.card + 1 < Usize.max := by omega
  unfold eval.steps_lists.read_keys_loop
  rw [loop.eq_1]
  dsimp only
  simp only [eval.steps_lists.read_keys_loop.body,hge,↓reduceIte,hone,eval.steps_lists.collect_keys,
    hinner,Std.bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  have hit' : List.Forall₂ (ItemRep ctx.program.exprs.nodes.val heap)
      (alloc.vec.Vec.deref items).val iss := by rw [Lemma.Proofs.deref_val]; exact hitems
  have hitl : (alloc.vec.Vec.deref items).val = items.val := Lemma.Proofs.deref_val _
  have hlen'' : heap.cells.val.length + (rowIds (alloc.vec.Vec.deref items).val).toFinset.card + 1 <
      Usize.max := by rw [hitl]; exact hlen'
  obtain ⟨_,hio,os,heap1,rfl,hg1,hosrep⟩ := spec_imp_exists
    (item_outcomes_spec heap (alloc.vec.Vec.deref items) iss hwf hlen'' hit' hcapI)
  rw [hitl] at hg1
  have hhl : heap1.cells.val.length ≤ heap.cells.val.length + stepRoom := by
    have := hg1.2.2.1; omega
  simp only [hio,Std.bind_ok,uncurry,finishKeys]
  have hpe1 : PureEnvR ctx heap1 c := (PureEnv.noRoom hpe).grew hg1
  have hΦ1 : FrameRep ctx.program.exprs.nodes.val heap1 frame.val Φ :=
    Lemma.Link.HeapSpec.heapExtends_frame hg1.1 hΦ
  have hosrep' : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap1)
      (alloc.vec.Vec.deref os).val iss.flatten := by rw [Lemma.Proofs.deref_val]; exact hosrep
  have hroomS : heap1.cells.val.length + 2 ≤ Usize.max := by omega
  obtain ⟨sr, heapS, hsr, hgS, hspec⟩ := pure_strict_r ctx heap1 c (alloc.vec.Vec.deref os)
    iss.flatten hpe1 hroomS hosrep'
  rw [hsr]
  simp only [Std.bind_ok, uncurry]
  have hfin : finish c Φ index pr iss.flatten (.done [] []) =
      match strict iss.flatten (keyedOut c Φ index) with
      | none => .stuck
      | some o => .done pr iss.flatten o := by
    simp [finish]
  cases sr with
  | Values vs =>
    have hS : heap1 = heapS := (s1_strict_values_heap hsr).symm
    subst hS
    obtain ⟨xs, hxs, hvs⟩ := hspec
    have hval : strict iss.flatten (keyedOut c Φ index) = keyedOut c Φ index xs :=
      strict_values hxs _
    have hvr : ValuesRep ctx.program.exprs.nodes.val heap1 (alloc.vec.Vec.deref vs) xs := by
      rw [ValuesRep, Lemma.Proofs.deref_val]; exact hvs
    obtain ⟨hx51, hrl, hcap, hgr, hlast⟩ := hOk xs hxs
    dsimp only
    obtain ⟨⟨out, heap2⟩, hr, hg, hrep⟩ := spec_imp_exists
      (kd2_keyed_out_spec hraise ctx heap1 c frame Φ index (alloc.vec.Vec.deref vs) xs hpe1
        hΦ1 hvr hx51 hrl hcap (by omega) hlast)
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
        refine ⟨⟨placesMono (HeapSpec.heapExtends_trans hg1.1 hg.1) hreads, hrep⟩, ?_⟩
        refine (hg1.trans hg).mono ?_
        unfold DoneGrowth
        rw [hxs]
        dsimp only
        omega
  | Violation o =>
    obtain ⟨hnall, hor⟩ := hspec
    have hval : strict iss.flatten (keyedOut c Φ index) = Outcome.combined iss.flatten :=
      strict_needed hnall _
    right
    dsimp only
    refine (spec_ok _).mpr ?_
    show TailPost _ c Φ index heap _ (eval.outcome.Stepped.Done reads o, heapS)
    cases hnd : Outcome.combined iss.flatten with
    | none => rw [hnd] at hor; exact hor.elim
    | some o'' =>
      rw [hnd] at hor
      rw [hfin, hval, hnd]
      refine ⟨⟨placesMono (HeapSpec.heapExtends_trans hg1.1 hgS.1) hreads, hor⟩, ?_⟩
      refine (hg1.trans hgS).mono ?_
      unfold DoneGrowth
      rw [kk_mapM_none_of_not_all hnall]
      dsimp only
      omega

/-- The scan counts every repeated key. Each thunk contributes at most one force and
one read and outcome per part of its key. -/
theorem keys_scan_lengths {c : Ctx} {M : Memo} {ts : List Thunk} {rs : List Place}
    {os : List Outcome} {width : Nat}
    (cap : ∀ {d : Nat} {D : Definition}, c.prog.definitions[d]? = some D → D.key.length ≤ width)
    (h : Keys c M ts rs os) :
    rs.length ≤ ts.length * (1 + width) ∧ os.length ≤ ts.length * (1 + width) := by
  induction h with
  | nil => simp
  | @cons t rest j ps rt rr oks os hf hp hk hr ih =>
    obtain ⟨D, hD, hm⟩ := (keyPlaces_iff _ _ _).mp hp
    have := Lemma.Ir.Forces.length_le hf
    have := Lemma.Ir.FKeyed.mapM_length hm
    have := cap hD
    have := Lemma.Ir.Gets.length_eq hk
    simp only [List.length_cons, List.length_append, Nat.add_mul, Nat.one_mul]
    omega
  | @none t rest o rt rr os hf hn hr ih =>
    have := Lemma.Ir.Forces.length_le hf
    simp only [List.length_cons, List.length_append, Nat.add_mul, Nat.one_mul]
    omega

theorem le_foldr_max_of_mem {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ l.foldr max 0
  | [], h => by simp at h
  | a :: l, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max_of_mem h') (le_max_right _ _)

/-- A definition of the program with a key makes `maxKey` at least its length. -/
theorem _root_.Lemma.Link.QueryLists.key_le_kappa {P : Program} {d : Nat} {D : Definition} (hD : P.definitions[d]? = some D) :
    D.key.length ≤ P.maxKey := by
  unfold Program.maxKey
  have hm : D.key.length ∈ P.definitions.map (·.key.length) :=
    List.mem_map.mpr ⟨D, List.mem_of_getElem? hD, rfl⟩
  exact le_foldr_max_of_mem hm

/-- A run of `Keys` gives at least an outcome for every read. -/
theorem keys_reads_le {c : Ctx} {M : Memo} {ts : List Thunk} {rs : List Place}
    {os : List Outcome} (h : Keys c M ts rs os) : rs.length ≤ os.length := by
  induction h with
  | nil => simp
  | @cons t rest j ps rt rr oks os hf hp hk hr ih =>
    have := Lemma.Ir.Forces.length_le hf
    have := Lemma.Ir.Gets.length_eq hk
    simp only [List.length_cons, List.length_append]
    omega
  | @none t rest o rt rr os hf hn hr ih =>
    have := Lemma.Ir.Forces.length_le hf
    simp only [List.length_cons, List.length_append]
    omega

theorem keyed_scan_room {c : Ctx} {M : Memo} {ts : List Thunk} {rs : List Place}
    {os : List Outcome} (raw : os.length ≤ heapRoom)
    (h : Keys c M ts rs os) : 1 + rs.length ≤ Usize.max ∧ os.length < Usize.max := by
  have limits := keys_reads_le h
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  omega

/-- Raw reads and outcomes must fit before any duplicates are removed. -/
def ScanRoom (c : Ctx) (Φ : Frame) (index : Bool) (rs : List Place) (os : List Outcome) : Prop :=
  (1 + rs.length ≤ Usize.max ∧ os.length < Usize.max) ∧ TailOk c Φ index os

theorem kscan_prepend_prepend (a : KScan) (r0 r1 : List Place) (o0 o1 : List Outcome) :
    (a.prepend r1 o1).prepend r0 o0 = a.prepend (r0 ++ r1) (o0 ++ o1) := by
  cases a <;> simp [KScan.prepend, List.append_assoc]

theorem kscan_prepend_seq (rs : List Place) (os : List Outcome) (a b : KScan) :
    (a.prepend rs os).seq b = (a.seq b).prepend rs os := by
  cases a with
  | need q => rfl
  | stuck => rfl
  | done rs' os' =>
    show b.prepend (rs ++ rs') (os ++ os') = (b.prepend rs' os').prepend rs os
    rw [kscan_prepend_prepend]

theorem kscan_seq_assoc (a b d : KScan) : (a.seq b).seq d = a.seq (b.seq d) := by
  cases a with
  | need q => rfl
  | stuck => rfl
  | done rs os =>
    show (b.prepend rs os).seq d = (b.seq d).prepend rs os
    exact kscan_prepend_seq rs os b d

/-- The scan of a list is that of a first part, then of the rest. -/
theorem listScan_append (c : Ctx) (M : Memo) (a b : List Thunk) :
    listScan c M (a ++ b) = (listScan c M a).seq (listScan c M b) := by
  induction a with
  | nil => simp [listScan, KScan.seq, Lemma.Link.Lists.KScan.prepend_nil]
  | cons t a ih => simp [listScan, ih, kscan_seq_assoc]

theorem kscan_seq_done {a b : KScan} {rs : List Place} {os : List Outcome}
    (h : a.seq b = .done rs os) : ∃ r1 o1 r2 o2, a = .done r1 o1 ∧ b = .done r2 o2 ∧
      rs = r1 ++ r2 ∧ os = o1 ++ o2 := by
  cases a with
  | need q => simp [KScan.seq] at h
  | stuck => simp [KScan.seq] at h
  | done r1 o1 =>
    cases b with
    | need q => simp [KScan.seq, KScan.prepend] at h
    | stuck => simp [KScan.seq, KScan.prepend] at h
    | done r2 o2 =>
      simp only [KScan.seq, KScan.prepend, KScan.done.injEq] at h
      exact ⟨r1, o1, r2, o2, rfl, rfl, h.1.symm, h.2.symm⟩

/-- One element of the last pass of `step_keyed`, whose element the scan reads to the end: its
places and item are kept. -/
theorem keyed_read_body {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c memo es)
    (v n i1 : Usize) (x : Value) (ts : List Ir.Thunk)
    (hx : ValueRep ctx.program.exprs.nodes.val heap v.val x)
    (hts : x.asList? = some ts) (hn : n.val = ts.length) (hlt : i1.val < n.val)
    (T : Thunk) (hT : ts[i1.val]? = some T) (rs1 : List Place) (os1 : List Outcome)
    (hS : elemScan c (Memo.ofEntries es) T = .done rs1 os1)
    (reads : alloc.vec.Vec eval.outcome.Place) (items : alloc.vec.Vec eval.steps_lists.Item)
    (pr : List Place) (iss : List (List Outcome))
    (hreads : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) reads.val pr)
    (hitems : List.Forall₂ (ItemRep ctx.program.exprs.nodes.val heap) items.val iss)
    (hil : iss.length = i1.val) (hcapR : reads.val.length + rs1.length ≤ Usize.max)
    (hfrom : ∀ it ∈ items.val, ItemFrom heap v it) :
    eval.steps_lists.collect_keys_loop.body directElement directItems
      ctx.program ctx.annotations ctx.tables ctx.request memo v n heap reads () items i1 ⦃ r =>
      match r with
      | .done _ => False
      | .cont (heap1, reads1, _, items1, i2) => heap1 = heap ∧ i2.val = i1.val + 1 ∧
          List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) reads1.val (pr ++ rs1) ∧
          List.Forall₂ (ItemRep ctx.program.exprs.nodes.val heap) items1.val (iss ++ [os1]) ∧
          (∀ it ∈ items1.val, ItemFrom heap v it) ⦄ := by
  have hk : i1.val < ts.length := by omega
  have hmax : n.val ≤ Usize.max := by scalar_tac
  unfold eval.steps_lists.collect_keys_loop.body
  have hlt' : i1 < n := by scalar_tac
  simp only [hlt', ↓reduceIte]
  have hTT : ts[i1.val] = T := by
    have := List.getElem?_eq_getElem hk
    rw [hT] at this
    exact (Option.some.inj this).symm
  rcases element_read_char hE v i1 x ts hx hts hk with ⟨hs, e, he⟩ | hpost
  · rw [hTT, hS] at hs
    cases hs
  · obtain ⟨_,her,er,heap1,rfl,hg,hmatch⟩ := spec_imp_exists hpost
    simp only [her,Std.bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    rw [hTT, hS] at hmatch
    cases er with
    | Need q => exact hmatch.elim
    | Got rs item =>
      dsimp only
      obtain ⟨hh, hrs, hitem, hfr⟩ := hmatch
      subst heap1
      have hcap : reads.val.length + rs.val.length ≤ Usize.max := by
        rw [hrs.length_eq]
        exact hcapR
      obtain ⟨_,hr1,reads1,rfl,hr1v⟩ := spec_imp_exists
        (direct_append eval.outcome.Place.Insts.CoreMarkerCopy reads rs hcap)
      simp only [hr1,Std.bind_ok,uncurry]
      have hitl := hitems.length_eq
      have hcapI : items.val.length < Usize.max := by omega
      obtain ⟨items1, hp1, hp1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec items item hcapI)
      simp only [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store, hp1,
        Std.bind_ok,uncurry]
      obtain ⟨i2, hi2, hi2'⟩ : ∃ i2, i1 + 1#usize = ok i2 ∧ i2.val = i1.val + 1 := by
        obtain ⟨i2, h, h2⟩ :=
          spec_imp_exists (Usize.add_spec (x := i1) (y := 1#usize) (by scalar_tac))
        exact ⟨i2, h, by simpa using h2⟩
      rw [hi2]
      simp only [Std.bind_ok]
      refine (spec_ok _).mpr ⟨rfl, hi2', ?_, ?_, ?_⟩
      · rw [hr1v]; exact List.rel_append hreads hrs
      · rw [hp1v]; exact List.rel_append hitems (.cons hitem .nil)
      · intro it hit
        rw [hp1v] at hit
        rcases List.mem_append.mp hit with h | h
        · exact hfrom it h
        · simp only [List.mem_singleton] at h
          subst h
          exact hfr

/-- The last pass of `step_keyed`, from the element `i1`, when the scan reads the elements from
there to the end: their places and items, and the heap is unchanged. -/
theorem keyed_read_loop {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c memo es)
    (v n : Usize) (x : Value) (ts : List Ir.Thunk)
    (hx : ValueRep ctx.program.exprs.nodes.val heap v.val x)
    (hts : x.asList? = some ts) (hn : n.val = ts.length) :
    ∀ (k : Nat) (i1 : Usize) (reads : alloc.vec.Vec eval.outcome.Place)
      (items : alloc.vec.Vec eval.steps_lists.Item) (pr : List Place) (iss : List (List Outcome))
      (rsR : List Place) (osR : List Outcome),
      n.val - i1.val = k → i1.val ≤ n.val →
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) reads.val pr →
      List.Forall₂ (ItemRep ctx.program.exprs.nodes.val heap) items.val iss →
      iss.length = i1.val → reads.val.length + rsR.length ≤ Usize.max →
      (∀ it ∈ items.val, ItemFrom heap v it) →
      listScan c (Memo.ofEntries es) (ts.drop i1.val) = .done rsR osR →
      eval.steps_lists.collect_keys_loop directElement directItems
        ctx.program ctx.annotations ctx.tables ctx.request heap memo v n reads () items i1 ⦃ r =>
        ∃ rs its, r = (.Ok (rs,its),heap,()) ∧
        ∃ iss', List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) rs.val
          (pr ++ rsR) ∧ List.Forall₂ (ItemRep ctx.program.exprs.nodes.val heap) its.val iss' ∧
          iss'.length = n.val ∧ iss'.flatten = iss.flatten ++ osR ∧
          (∀ it ∈ its.val, ItemFrom heap v it) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro i1 reads items pr iss rsR osR hk hle hreads hitems hil hcr hfrom hscan
    have hge : ¬ i1 < n := by scalar_tac
    have hi1 : i1.val = n.val := by omega
    have hdrop : ts.drop i1.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop] at hscan
    simp only [listScan, KScan.done.injEq] at hscan
    obtain ⟨rfl, rfl⟩ := hscan
    have hl : eval.steps_lists.collect_keys_loop directElement directItems
      ctx.program ctx.annotations ctx.tables ctx.request heap memo v n reads () items i1 =
        ok (.Ok (reads,items),heap,()) := by
      unfold eval.steps_lists.collect_keys_loop
      apply lc_loop_done
      unfold eval.steps_lists.collect_keys_loop.body
      simp only [hge, ↓reduceIte]
    rw [hl]
    refine (spec_ok _).mpr ⟨_,_,rfl, iss, by simpa using hreads, hitems, by omega, by simp, hfrom⟩
  | succ k ih =>
    intro i1 reads items pr iss rsR osR hk hle hreads hitems hil hcr hfrom hscan
    have hlt : i1.val < n.val := by omega
    have hk' : i1.val < ts.length := by omega
    have hdrop : ts.drop i1.val = ts[i1.val] :: ts.drop (i1.val + 1) :=
      List.drop_eq_getElem_cons hk'
    rw [hdrop] at hscan
    simp only [listScan] at hscan
    obtain ⟨rs1, os1, rs2, os2, hS, hR, rfl, rfl⟩ := kscan_seq_done hscan
    have hT : ts[i1.val]? = some ts[i1.val] := List.getElem?_eq_getElem hk'
    have hb := keyed_read_body hE v n i1 x ts hx hts hn hlt _ hT rs1 os1 hS reads items pr iss
      hreads hitems hil (by rw [List.length_append] at hcr; omega) hfrom
    obtain ⟨r, hrb, hpost⟩ := spec_imp_exists hb
    cases r with
    | done z => exact hpost.elim
    | cont st =>
      obtain ⟨heap1, reads1, ⟨⟩, items1, i2⟩ := st
      obtain ⟨hh, hi2, hrd, hit, hfr⟩ := hpost
      subst heap1
      have hl : eval.steps_lists.collect_keys_loop directElement directItems
        ctx.program ctx.annotations ctx.tables ctx.request heap memo v n reads () items i1 =
          eval.steps_lists.collect_keys_loop directElement directItems
            ctx.program ctx.annotations ctx.tables ctx.request heap memo v n reads1 () items1 i2 := by
        unfold eval.steps_lists.collect_keys_loop
        exact lc_loop_cont hrb
      rw [hl]
      have hih := ih i2 reads1 items1 (pr ++ rs1) (iss ++ [os1]) rs2 os2 (by omega) (by omega) hrd
        hit (by simp [hil, hi2]) (by
          rw [hrd.length_eq, List.length_append]
          rw [hreads.length_eq, List.length_append] at hcr
          omega) hfr (by rw [hi2]; exact hR)
      refine spec_mono hih ?_
      rintro r ⟨rs,its,hr1, iss', h1, h2, h3, h4, h5⟩
      refine ⟨rs,its,hr1, iss', by simpa using h1, h2, h3, ?_, h5⟩
      rw [h4]
      simp

/-- One element of the first pass of `step_keyed`: the element is read, or a place is needed (with
the index of the element as the cursor). -/
theorem keyed_scan_body {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c memo es)
    (v n i1 : Usize) (p : eval.outcome.Place) (x : Value)
    (ts : List Ir.Thunk)
    (hx : ValueRep ctx.program.exprs.nodes.val heap v.val x)
    (hts : x.asList? = some ts) (hn : n.val = ts.length) (hlt : i1.val < n.val)
    (T : Thunk) (hT : ts[i1.val]? = some T) :
    (elemScan c (Memo.ofEntries es) T = .stuck ∧ ∃ e,
      eval.steps_lists.read_keys_loop.body directElement directApps directReads directItems
        ctx.program ctx.annotations ctx.tables ctx.request memo p v n heap () i1 = .fail e) ∨
    eval.steps_lists.read_keys_loop.body directElement directApps directReads directItems
      ctx.program ctx.annotations ctx.tables ctx.request memo p v n heap () i1 ⦃ r =>
      match r with
      | .done (s, heap1, _) => ∃ q q', s = .Ok (.Return (.Need q i1)) ∧
          elemScan c (Memo.ofEntries es) T = .need q' ∧
          Grew ctx.program.exprs.nodes.val heap heap1 1 ∧
          PlaceRep ctx.program.exprs.nodes.val heap1 q q' ∧
          (heap1.cells.val.length = heap.cells.val.length ∨ q.frame.val = heap.cells.val.length)
      | .cont (heap1, _, i2) => heap1 = heap ∧ i2.val = i1.val + 1 ∧
          ∃ rs1 os1, elemScan c (Memo.ofEntries es) T = .done rs1 os1 ⦄ := by
  have hk : i1.val < ts.length := by omega
  unfold eval.steps_lists.read_keys_loop.body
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
    obtain ⟨_,her,er,heap1,rfl,hg,hmatch⟩ := spec_imp_exists hpost
    simp only [her,Std.bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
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
        obtain ⟨hh, -, -, -⟩ := hmatch
        subst heap1
        obtain ⟨i2, hi2, hi2'⟩ : ∃ i2, i1 + 1#usize = ok i2 ∧ i2.val = i1.val + 1 := by
          obtain ⟨i2, h, h2⟩ :=
            spec_imp_exists (Usize.add_spec (x := i1) (y := 1#usize) (by scalar_tac))
          exact ⟨i2, h, by simpa using h2⟩
        rw [hi2]
        simp only [Std.bind_ok]
        exact (spec_ok _).mpr ⟨rfl, hi2', rs1, os1, rfl⟩

/-- What the loop gives against the scan of the elements. -/
def LoopPost (nodes : List ir.program.Node) (c : Ctx) (Φ : Frame) (index : Bool)
    (heap : eval.heap.Heap) (R : RScan) : eval.outcome.Stepped × eval.heap.Heap → Prop
  | (s, heap2) => match R, s with
    | .need q', .Need q _ => Grew nodes heap heap2 1 ∧ PlaceRep nodes heap2 q q'
    | .done rs os o, .Done reads out =>
      DoneRep nodes heap2 reads out rs o ∧ Grew nodes heap heap2 (DoneGrowth c Φ index rs os)
    | _, _ => False

open Classical in
/-- The end of the first pass of `step_keyed`, every element read: the last pass and the tail. -/
theorem keyed_tail_char (hraise : KdRaiseAllR) {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} {memo : eval.outcome.Memo} {es : List Entry}
    (hE : StepEnv ctx heap c memo es) (frame v n i1 : Usize) (Φ : Frame) (index : Bool)
    (x : Value) (ts : List Ir.Thunk) (p : eval.outcome.Place) (p0 : Place)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hx : ValueRep ctx.program.exprs.nodes.val heap v.val x)
    (hts : x.asList? = some ts) (hn : n.val = ts.length) (hn30 : n.val ≤ stepRoom)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p p0)
    (hOk : ∀ rs os, listScan c (Memo.ofEntries es) ts = .done rs os → ScanRoom c Φ index rs os)
    (hTab : ∀ rl, x = .keyed rl → Distinct rl ∧
      ∀ r ∈ rl, c.prog.keyLen r.1.definition = some r.2.length)
    (hge : ¬ i1 < n) (PP : List Place) (OS : List Outcome)
    (hscan : listScan c (Memo.ofEntries es) ts = .done PP OS) :
    (finish c Φ index [p0] [] (listScan c (Memo.ofEntries es) ts) = .stuck ∧ ∃ e,
      Std.bind (eval.steps_lists.read_keys_loop directElement directApps directReads directItems
        ctx.program ctx.annotations ctx.tables ctx.request heap memo () p v n i1)
        (finishKeys ctx frame index) = .fail e) ∨
    Std.bind (eval.steps_lists.read_keys_loop directElement directApps directReads directItems
      ctx.program ctx.annotations ctx.tables ctx.request heap memo () p v n i1)
      (finishKeys ctx frame index) ⦃ r =>
      LoopPost ctx.program.exprs.nodes.val c Φ index heap
        (finish c Φ index [p0] [] (listScan c (Memo.ofEntries es) ts)) r ⦄ := by
  have limits := (hOk PP OS hscan).1
  obtain ⟨-, hwf, -⟩ := stepEnv_parts hE
  obtain ⟨reads0,hone,hreads0⟩ := direct_one_read p
  have hrd0 : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) reads0.val [p0] := by
    rw [show reads0.val = [p] from hreads0]; exact .cons hp .nil
  have hinner := keyed_read_loop hE v n x ts hx hts hn n.val 0#usize reads0
    (alloc.vec.Vec.new eval.steps_lists.Item) [p0] [] PP OS (by simp) (by simp) hrd0
    (by simp [alloc.vec.Vec.new]) (by simp) (by simpa [hreads0] using limits.1)
    (by simp [alloc.vec.Vec.new]) (by simpa using hscan)
  obtain ⟨_,hrl,reads,items,rfl,iss, hreads, hitems, hil, hflat, hfrom⟩ :=
    spec_imp_exists hinner
  simp only [List.flatten_nil, List.nil_append] at hflat
  have hscanK : Keys c (Memo.ofEntries es) ts PP iss.flatten := by
    rw [hflat]; exact (listScan_done_iff c _ ts PP OS).mp hscan
  have hcnt : (rowIds items.val).toFinset.card ≤ 1 + ([p0] ++ PP).dedup.length := by
    have hS : ∀ i ∈ (rowIds items.val).toFinset, ∃ rs w,
        heap.cells.val[v.val]? = some (eval.heap.Cell.Keyed rs w) ∧
          ∃ r ∈ spanOf heap.rows.val rs, r.instance = i := by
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
    have h2 : PP.toFinset.card ≤ ([p0] ++ PP).dedup.length := by
      rw [← List.card_toFinset]
      exact Finset.card_le_card (fun a ha => by
        simp only [List.mem_toFinset, List.mem_append, List.mem_singleton] at ha ⊢
        exact Or.inr ha)
    omega
  have hil30 : iss.length ≤ stepRoom := by omega
  have hcapI : iss.flatten.length < Usize.max := by
    rw [hflat]; exact limits.2
  have hok : TailOk c Φ index iss.flatten := by rw [hflat]; exact (hOk PP OS hscan).2
  have hfin : finish c Φ index ([p0] ++ PP) iss.flatten (.done [] []) =
      finish c Φ index [p0] [] (listScan c (Memo.ofEntries es) ts) := by
    rw [hscan, hflat]; simp [finish]
  rcases keyed_tail_core hraise hE frame v n i1 Φ index p hΦ reads0 reads items ([p0] ++ PP) iss
    hge hone hrl hreads hitems hil30 hcnt hcapI hok with ⟨hs, e, he⟩ | hpost
  · left
    exact ⟨by rw [← hfin]; exact hs, e, he⟩
  · right
    rw [← hfin]
    refine spec_mono hpost ?_
    intro r hr
    obtain ⟨s,h2⟩ := r
    revert hr
    cases hR : finish c Φ index ([p0] ++ PP) iss.flatten (KScan.done [] []) with
    | need q => intro hr; exact hr.elim
    | stuck => intro hr; exact hr.elim
    | done rs os o =>
      intro hr
      have hp'' : TailPost ctx.program.exprs.nodes.val c Φ index heap (RScan.done rs os o)
          (s, h2) := hr
      unfold TailPost at hp''
      show LoopPost _ c Φ index heap (RScan.done rs os o) (s, h2)
      unfold LoopPost
      cases s with
      | Need q k => exact hp''.elim
      | Done rd out => exact hp''
open Classical in
/-- The loop of `step_keyed` from the element `i1` (any cursor whose elements before it the scan
reads): against the scan of all the elements. -/
theorem keyed_loop_char (hraise : KdRaiseAllR) {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} {memo : eval.outcome.Memo} {es : List Entry}
    (hE : StepEnv ctx heap c memo es) (frame v n : Usize) (Φ : Frame) (index : Bool)
    (x : Value) (ts : List Ir.Thunk) (p : eval.outcome.Place) (p0 : Place)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hx : ValueRep ctx.program.exprs.nodes.val heap v.val x)
    (hts : x.asList? = some ts) (hn : n.val = ts.length) (hn30 : n.val ≤ stepRoom)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p p0)
    (hOk : ∀ rs os, listScan c (Memo.ofEntries es) ts = .done rs os → ScanRoom c Φ index rs os)
    (hTab : ∀ rl, x = .keyed rl → Distinct rl ∧
      ∀ r ∈ rl, c.prog.keyLen r.1.definition = some r.2.length) :
    ∀ (k : Nat) (i1 : Usize), n.val - i1.val = k → i1.val ≤ n.val →
      (∃ pp os, listScan c (Memo.ofEntries es) (ts.take i1.val) = .done pp os) →
      (finish c Φ index [p0] [] (listScan c (Memo.ofEntries es) ts) = .stuck ∧
        ∃ e, Std.bind (eval.steps_lists.read_keys_loop directElement directApps directReads directItems
          ctx.program ctx.annotations ctx.tables ctx.request heap memo () p v n i1)
          (finishKeys ctx frame index) = .fail e) ∨
      Std.bind (eval.steps_lists.read_keys_loop directElement directApps directReads directItems
        ctx.program ctx.annotations ctx.tables ctx.request heap memo () p v n i1)
        (finishKeys ctx frame index) ⦃ r =>
        LoopPost ctx.program.exprs.nodes.val c Φ index heap
          (finish c Φ index [p0] [] (listScan c (Memo.ofEntries es) ts)) r ⦄ := by
  intro k
  induction k with
  | zero =>
    intro i1 hk hle hpre
    have hge : ¬ i1 < n := by scalar_tac
    have htake : ts.take i1.val = ts := List.take_of_length_le (by omega)
    rw [htake] at hpre
    obtain ⟨PP, OS, hscan⟩ := hpre
    exact keyed_tail_char hraise hE frame v n i1 Φ index x ts p p0 hΦ hx hts hn hn30 hp hOk hTab
      hge PP OS hscan
  | succ k ih =>
    intro i1 hk hle hpre
    obtain ⟨pp, os, hpre⟩ := hpre
    have hlt : i1.val < n.val := by omega
    have hk' : i1.val < ts.length := by omega
    have hdrop : ts.drop i1.val = ts[i1.val] :: ts.drop (i1.val + 1) :=
      List.drop_eq_getElem_cons hk'
    have hsplit : listScan c (Memo.ofEntries es) ts =
        ((elemScan c (Memo.ofEntries es) ts[i1.val]).seq
          (listScan c (Memo.ofEntries es) (ts.drop (i1.val + 1)))).prepend pp os := by
      conv_lhs => rw [← List.take_append_drop i1.val ts]
      rw [listScan_append, hpre, hdrop]
      rfl
    have hfin : finish c Φ index [p0] [] (listScan c (Memo.ofEntries es) ts) =
        finish c Φ index ([p0] ++ pp) ([] ++ os)
          ((elemScan c (Memo.ofEntries es) ts[i1.val]).seq
            (listScan c (Memo.ofEntries es) (ts.drop (i1.val + 1)))) := by
      rw [hsplit, finish_prepend]
    have hT : ts[i1.val]? = some ts[i1.val] := List.getElem?_eq_getElem hk'
    rcases keyed_scan_body hE v n i1 p x ts hx hts hn hlt _ hT with
      ⟨hs, e, he⟩ | hb
    · left
      refine ⟨?_, e, ?_⟩
      · rw [hfin, hs]; rfl
      · unfold eval.steps_lists.read_keys_loop
        rw [lc_loop_fail he]
        simp
    · obtain ⟨r, hrb, hpost⟩ := spec_imp_exists hb
      cases r with
      | done z =>
        right
        obtain ⟨s, heap1, ⟨⟩⟩ := z
        obtain ⟨q, q', hs, hS, hg, hpp⟩ := hpost
        subst hs
        have hl : eval.steps_lists.read_keys_loop directElement directApps directReads directItems
          ctx.program ctx.annotations ctx.tables ctx.request heap memo () p v n i1 =
            ok (.Ok (.Return (.Need q i1)), heap1, ()) := by
          unfold eval.steps_lists.read_keys_loop
          exact lc_loop_done hrb
        rw [hl]
        simp only [Std.bind_ok,finishKeys]
        refine (spec_ok _).mpr ?_
        rw [hfin, hS]
        exact ⟨hg, hpp.1⟩
      | cont st =>
        obtain ⟨heap1, ⟨⟩, i2⟩ := st
        obtain ⟨hh, hi2, rs1, os1, hS⟩ := hpost
        subst heap1
        have hl : eval.steps_lists.read_keys_loop directElement directApps directReads directItems
          ctx.program ctx.annotations ctx.tables ctx.request heap memo () p v n i1 =
            eval.steps_lists.read_keys_loop directElement directApps directReads directItems
              ctx.program ctx.annotations ctx.tables ctx.request heap memo () p v n i2 := by
          unfold eval.steps_lists.read_keys_loop
          exact lc_loop_cont hrb
        rw [hl]
        have hpre' : ∃ pp os, listScan c (Memo.ofEntries es) (ts.take i2.val) = .done pp os := by
          refine ⟨pp ++ rs1, os ++ os1, ?_⟩
          rw [hi2]
          apply (listScan_done_iff c (Memo.ofEntries es) _ _ _).mpr
          exact keys_take_succ hk' ((listScan_done_iff c _ _ _ _).mp hpre)
            ((elemScan_done_iff c _ _ _ _).mp hS)
        exact ih i2 (by omega) (by omega) hpre'

end Lemma.Link.Lists
