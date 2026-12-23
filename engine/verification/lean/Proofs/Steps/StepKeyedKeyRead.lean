module
public import Proofs.Steps.StepKeyedModel
public import Proofs.Steps.ListsCFind
public import Proofs.Steps.ListsStepMap
public import Proofs.CommonRust

/-! `key_read` of `engine/src/core/eval/steps_lists.rs`, the members of the key of an instance
read one at a time, against `keyScan`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir Lemma.Proofs

/-- `get` of a place of the heap: what the memo has, and that the entry is of the place. -/
theorem get_both {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {es : List Entry} (hm : MemoReads nodes heap memo es)
    (hwf : WfHeap nodes heap) (hprog : WfExprs nodes) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) :
    eval.reads.get memo p ⦃ r => OptOutcomeRep nodes heap r (Memo.ofEntries es π) ∧
      ∀ o, r = some o → ∃ e ∈ memo.entries.val, e.place.frame = p.frame ∧
        e.place.expr = p.expr ⦄ := by
  obtain ⟨r1, h1, p1⟩ := spec_imp_exists (s1_get_spec hwf hprog hm hp)
  obtain ⟨r2, h2, p2⟩ := spec_imp_exists (get_found memo p hm.1.2)
  rw [h1] at h2
  have e := Result.ok_injective h2
  subst e
  rw [h1]
  exact (spec_ok _).mpr ⟨p1, p2⟩

/-- All scanned key fields have distinct frames. The optional initial
place comes from forcing the row and can coincide with a key field. -/
def KeyPrefix (I : Instance) (D : Definition) (m : Nat) (pp : List Place) : Prop :=
  ∃ initial ps, pp = initial ++ ps ∧ initial.length ≤ 1 ∧
    ps.map (·.frame) = (D.key.take m).map I.frame

theorem KeyPrefix.next {I : Instance} {D : Definition} {m : Nat} {pp : List Place}
    {l : Nat} {q : Place} (history : KeyPrefix I D m pp)
    (atKey : D.key[m]? = some l) (place : KdKeyPlace D I l = some q) :
    KeyPrefix I D (m + 1) (pp ++ [q]) := by
  obtain ⟨initial,ps,rfl,len,frames⟩ := history
  simp only [KdKeyPlace, Option.map_eq_some_iff] at place
  obtain ⟨md,_,rfl⟩ := place
  refine ⟨initial,ps ++ [_],List.append_assoc ..,len,?_⟩
  rw [List.take_add_one, atKey]
  simp [frames]

private theorem distinct_frames_fit {nodes : List ir.program.Node} {h' : eval.heap.Heap}
    {pl : List eval.outcome.Place} {ps : List Place}
    (hpl : List.Forall₂ (PlaceRep nodes h') pl ps)
    (hpf : (ps.map (·.frame)).Nodup) : ps.length ≤ h'.cells.val.length := by
    have hrel : List.Forall₂ (fun (p : eval.outcome.Place) (π : Place) =>
        FrameRep nodes h' p.frame.val π.frame) pl ps := hpl.imp fun _ _ hp => hp.1
    have hcells : (pl.map (·.frame.val)).Nodup ∧ ∀ i ∈ pl.map (·.frame.val), i < h'.cells.val.length := by
      clear hpl
      induction hrel with
      | nil => simp
      | @cons p π pl ps hp _ ih =>
        simp only [List.map_cons, List.nodup_cons] at hpf
        obtain ⟨ihn, ihl⟩ := ih hpf.2
        refine ⟨List.nodup_cons.mpr ⟨fun hm => hpf.1 ?_, ihn⟩, fun i hi => ?_⟩
        · obtain ⟨p', hp', he⟩ := List.mem_map.mp hm
          rename_i hrest
          obtain ⟨π', hπ', hr'⟩ := Lemma.Link.QuerySearch.forall₂_mem_left hrest hp'
          rw [he] at hr'
          rw [frameFun hp _ hr']
          exact List.mem_map_of_mem hπ'
        · rcases List.mem_cons.mp hi with rfl | hi'
          · exact Lemma.Link.FrameRep.lt hp
          · exact ihl i hi'
    have hsub := (hcells.1.subperm (l₂ := List.range h'.cells.val.length)
      (fun i hi => List.mem_range.mpr (hcells.2 i hi))).length_le
    have hl := hpl.length_eq
    simp only [List.length_map, List.length_range] at hsub
    omega

theorem KeyPrefix.fit {nodes : List ir.program.Node} {h : eval.heap.Heap}
    {pl : List eval.outcome.Place} {pp : List Place} {I : Instance} {D : Definition} {m : Nat}
    (history : KeyPrefix I D m pp) (nd : D.key.Nodup)
    (rep : List.Forall₂ (PlaceRep nodes h) pl pp) :
    pl.length ≤ h.cells.val.length + 1 := by
  obtain ⟨initial,ps,rfl,len,frames⟩ := history
  have nodup : (ps.map (·.frame)).Nodup := by
    rw [frames]
    refine (show (D.key.take m).Nodup from nd.take).map (fun a b hab => ?_)
    simpa [Instance.frame] using hab
  cases initial with
  | nil => exact (rep.length_eq.trans_le (distinct_frames_fit rep nodup)).trans (by omega)
  | cons p rest =>
    simp at len
    subst rest
    cases rep with
    | cons h1 tail =>
      simpa using Nat.add_le_add_right (tail.length_eq.trans_le (distinct_frames_fit tail nodup)) 1

abbrev directKeyFrames := plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer
abbrev directKeyPlaces := plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place
abbrev directKeyValues := plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Outcome

/-- The step of the loop of `key_read` at a member of the key. -/
theorem key_read_body {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c memo es)
    (inst n m : Usize) (I : Instance) (D : Definition) (l : Nat)
    (hI : InstanceRep ctx.program.exprs.nodes.val heap inst.val I)
    (hD : c.prog.definitions[I.definition]? = some D) (hn : n.val = D.key.length)
    (hmn : m.val < n.val) (hl : D.key[m.val]? = some l)
    (places : alloc.vec.Vec eval.outcome.Place) (outcomes : alloc.vec.Vec eval.outcome.Outcome)
    (pp : List Place) (po : List Outcome)
    (hpl : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) places.val pp)
    (hpo : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap) outcomes.val po)
    (hlen : KeyPrefix I D m.val pp) (hlen2 : po.length = m.val) :
    (KdKeyPlace D I l = none ∧ ∃ e,
      eval.steps_lists.key_read_loop.body directKeyFrames directKeyPlaces directKeyValues ctx.program ctx.annotations
      ctx.tables ctx.request memo inst n heap places () outcomes m = .fail e) ∨
    eval.steps_lists.key_read_loop.body directKeyFrames directKeyPlaces directKeyValues ctx.program ctx.annotations
      ctx.tables ctx.request memo inst n heap places () outcomes m ⦃ r =>
      match r with
      | .done (kr, heap1, _) => ∃ q q', kr = .Ok (.Need q) ∧ KdKeyPlace D I l = some q' ∧
          Memo.ofEntries es q' = none ∧ Grew ctx.program.exprs.nodes.val heap heap1 1 ∧
          PlaceRep ctx.program.exprs.nodes.val heap1 q q' ∧
          (heap1.cells.val.length = heap.cells.val.length ∨
            q.frame.val = heap.cells.val.length)
      | .cont (heap1, pl, (), ou, m') => heap1 = heap ∧ m'.val = m.val + 1 ∧
          ∃ q' o', KdKeyPlace D I l = some q' ∧ Memo.ofEntries es q' = some o' ∧
            List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) pl.val (pp ++ [q']) ∧
            List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap) ou.val
              (po ++ [o']) ⦄ := by
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  have hpe : PureEnv ctx heap c :=
    ⟨hE.1.1, hE.2.1.1, hE.2.1.2.2.1, hE.2.2.2.1, hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2,
    hE.2.1.2.2.2.2⟩
  have hroom := listRoom_of_env hE
  have hmk : m.val < D.key.length := by omega
  have hkl : D.key[m.val] = l := by
    rw [List.getElem?_eq_getElem hmk] at hl
    exact Option.some.inj hl
  unfold eval.steps_lists.key_read_loop.body
  have hlt : m < n := by scalar_tac
  simp only [hlt, ↓reduceIte, directKeyFrames]
  rcases key_place_direct ctx heap c inst m I D hpe hI hD hmk with ⟨hnone, e, he⟩ | hkp
  · left
    rw [hkl] at hnone
    refine ⟨by simp [KdKeyPlace, hnone], e, ?_⟩
    simp [he]
  · right
    obtain ⟨_, hrq, ⟨q, heap1⟩, rfl, md, hmd, hg, hcs, hpp⟩ := spec_imp_exists hkp
    have hg' : Grew ctx.program.exprs.nodes.val heap heap1 1 := hg
    have hcs' : heap1 = heap ∨ (heap1.cells.val.length = heap.cells.val.length + 1 ∧
        q.frame.val = heap.cells.val.length) := hcs
    have hpp' : PlaceRep ctx.program.exprs.nodes.val heap1 q
        ⟨I.frame D.key[m.val], md.expr⟩ := hpp
    rw [hrq]
    simp only [Std.bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
    rw [hkl] at hmd hpp'
    have hkp' : KdKeyPlace D I l = some ⟨I.frame l, md.expr⟩ := by simp [KdKeyPlace, hmd]
    have hmemo1 : MemoReads ctx.program.exprs.nodes.val heap1 memo es :=
      memoReadsMono hg'.1 hmemo
    obtain ⟨og, hrg, hog, hfound⟩ := spec_imp_exists (get_both hmemo1 hg'.2.1 hprog hpp')
    rw [hrg]
    simp only [Std.bind_ok]
    cases og with
    | none =>
      have hM : Memo.ofEntries es ⟨I.frame l, md.expr⟩ = none := by
        cases hh : Memo.ofEntries es ⟨I.frame l, md.expr⟩ <;> simp_all [OptOutcomeRep]
      refine (spec_ok _).mpr ⟨q, _, rfl, hkp', hM, hg', hpp', ?_⟩
      rcases hcs' with h | ⟨-, h2⟩
      · exact Or.inl (by rw [h])
      · exact Or.inr h2
    | some o1 =>
      obtain ⟨o', hM, hor⟩ : ∃ o', Memo.ofEntries es ⟨I.frame l, md.expr⟩ = some o' ∧
          OutcomeRep ctx.program.exprs.nodes.val heap1 o1 o' := by
        cases hh : Memo.ofEntries es ⟨I.frame l, md.expr⟩ <;> simp_all [OptOutcomeRep]
      obtain ⟨e', he', hfr, -⟩ := hfound o1 rfl
      have hlt1 := memo_frame_lt hmemo he'
      have hh1 : heap1 = heap := by
        rcases hcs' with h | ⟨-, h2⟩
        · exact h
        · rw [hfr] at hlt1; omega
      subst hh1
      have hn' : n.val ≤ Usize.max := by scalar_tac
      have hcapP : places.val.length < Usize.max := by
        have nd := (hE.2.2.2.2.1.planned.htyped.2.2 I.definition D hD).1.2.2.2.1
        have h1 := hlen.fit nd hpl
        have h2 := hroom.slack
        omega
      have hcapO : outcomes.val.length < Usize.max := by
        have h1 := hpo.length_eq
        omega
      obtain ⟨places1, hp1, hpl1⟩ := spec_imp_exists (alloc.vec.Vec.push_spec places q hcapP)
      obtain ⟨outcomes1, hp2, hpo1⟩ := spec_imp_exists (alloc.vec.Vec.push_spec outcomes o1 hcapO)
      obtain ⟨m1, hm1, hm1'⟩ : ∃ m1, m + 1#usize = ok m1 ∧ m1.val = m.val + 1 := by
        obtain ⟨i2, h, h2⟩ := spec_imp_exists (Usize.add_spec (x := m) (y := 1#usize) (by scalar_tac))
        exact ⟨i2, h, by simpa using h2⟩
      simp only [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store, hp1, hp2,
        Std.bind_ok, uncurry]
      rw [hm1]
      simp only [Std.bind_ok]
      refine (spec_ok _).mpr ⟨rfl, hm1', _, _, hkp', hM, ?_, ?_⟩
      · rw [hpl1]
        exact List.rel_append hpl (.cons hpp' .nil)
      · rw [hpo1]
        exact List.rel_append hpo (.cons hor .nil)

theorem key_read_end {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} (inst n m : Usize) (hmn : ¬ m.val < n.val)
    (places : alloc.vec.Vec eval.outcome.Place) (outcomes : alloc.vec.Vec eval.outcome.Outcome) :
    eval.steps_lists.key_read_loop.body directKeyFrames directKeyPlaces directKeyValues ctx.program ctx.annotations
      ctx.tables ctx.request memo inst n heap places () outcomes m =
      ok (.done (core.result.Result.Ok (eval.steps_lists.KeyRead.Got places outcomes), heap, ())) := by
  unfold eval.steps_lists.key_read_loop.body
  have : ¬ m < n := by scalar_tac
  simp [this]

theorem KScan.prepend_prepend (rs1 rs2 : List Place) (os1 os2 : List Outcome) (S : KScan) :
    KScan.prepend rs1 os1 (KScan.prepend rs2 os2 S) = KScan.prepend (rs1 ++ rs2) (os1 ++ os2) S := by
  cases S <;> simp [KScan.prepend, List.append_assoc]

/-- What `key_read_loop` gives against the scan of the members from a position. -/
def KeyReadPost (nodes : List ir.program.Node) (heap : eval.heap.Heap) (S : KScan) :
    eval.steps_lists.KeyRead × eval.heap.Heap → Prop
  | (kr, heap1) => Grew nodes heap heap1 1 ∧
    match S, kr with
    | .need q', .Need q => PlaceRep nodes heap1 q q' ∧
        (heap1.cells.val.length = heap.cells.val.length ∨ q.frame.val = heap.cells.val.length)
    | .done ps oks, .Got pl ou => heap1 = heap ∧
        List.Forall₂ (PlaceRep nodes heap) pl.val ps ∧
        List.Forall₂ (OutcomeRep nodes heap) ou.val oks
    | _, _ => False

theorem key_read_loop_char {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c memo es)
    (inst n : Usize) (I : Instance) (D : Definition)
    (hI : InstanceRep ctx.program.exprs.nodes.val heap inst.val I)
    (hD : c.prog.definitions[I.definition]? = some D) (hn : n.val = D.key.length) :
    ∀ (k : Nat) (m : Usize) (places : alloc.vec.Vec eval.outcome.Place)
      (outcomes : alloc.vec.Vec eval.outcome.Outcome) (pp : List Place) (po : List Outcome),
      n.val - m.val = k → m.val ≤ n.val →
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) places.val pp →
      List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap) outcomes.val po →
      KeyPrefix I D m.val pp → po.length = m.val →
      ((keyScan (Memo.ofEntries es) (KdKeyPlace D I) (D.key.drop m.val)).prepend pp po = .stuck ∧
        ∃ e, eval.steps_lists.key_read_loop directKeyFrames directKeyPlaces directKeyValues ctx.program ctx.annotations
          ctx.tables ctx.request heap memo inst places () n outcomes m = .fail e) ∨
      eval.steps_lists.key_read_loop directKeyFrames directKeyPlaces directKeyValues ctx.program ctx.annotations
          ctx.tables ctx.request heap memo inst places () n outcomes m ⦃ r => ∃ kr dst, r = (.Ok kr,dst,()) ∧
        KeyReadPost ctx.program.exprs.nodes.val heap
          ((keyScan (Memo.ofEntries es) (KdKeyPlace D I) (D.key.drop m.val)).prepend pp po) (kr,dst) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro m places outcomes pp po hk hmn hpl hpo hl1 hl2
    right
    have hmn' : ¬ m.val < n.val := by omega
    have hmeq : m.val = D.key.length := by omega
    have hrb := key_read_end (ctx := ctx) (heap := heap) (memo := memo) inst n m hmn' places outcomes
    have hl : eval.steps_lists.key_read_loop directKeyFrames directKeyPlaces directKeyValues ctx.program ctx.annotations
          ctx.tables ctx.request heap memo inst places () n outcomes m =
        ok (core.result.Result.Ok (eval.steps_lists.KeyRead.Got places outcomes), heap, ()) := by
      unfold eval.steps_lists.key_read_loop
      exact lc_loop_done hrb
    rw [hl]
    refine (spec_ok _).mpr ⟨_,_,rfl,?_, ?_⟩
    · exact (Grew.refl (stepEnv_parts hE).2.1).mono (by omega)
    · rw [hmeq, List.drop_length]
      simp only [keyScan, KScan.prepend, List.append_nil, true_and]
      exact ⟨hpl, hpo⟩
  | succ k ih =>
    intro m places outcomes pp po hk hmn hpl hpo hl1 hl2
    have hlt : m.val < n.val := by omega
    have hmk : m.val < D.key.length := by omega
    have hl : D.key[m.val]? = some D.key[m.val] := List.getElem?_eq_getElem hmk
    have hdrop : D.key.drop m.val = D.key[m.val] :: D.key.drop (m.val + 1) :=
      List.drop_eq_getElem_cons hmk
    rcases key_read_body hE inst n m I D D.key[m.val] hI hD hn hlt hl places outcomes pp po hpl hpo
      hl1 hl2 with ⟨hnone, e, he⟩ | hb
    · left
      refine ⟨?_, e, ?_⟩
      · rw [hdrop]; simp [keyScan, hnone, KScan.prepend]
      · unfold eval.steps_lists.key_read_loop
        exact lc_loop_fail he
    · obtain ⟨r, hrb, hpost⟩ := spec_imp_exists hb
      cases r with
      | done z =>
        right
        obtain ⟨kr, heap1, ⟨⟩⟩ := z
        obtain ⟨q, q', hkr, hkp, hM, hg, hpp, hnew⟩ := hpost
        subst hkr
        have hl' : eval.steps_lists.key_read_loop directKeyFrames directKeyPlaces directKeyValues ctx.program ctx.annotations
          ctx.tables ctx.request heap memo inst places () n outcomes m =
            ok (.Ok (.Need q), heap1, ()) := by
          unfold eval.steps_lists.key_read_loop
          exact lc_loop_done hrb
        rw [hl']
        refine (spec_ok _).mpr ⟨_,_,rfl,hg, ?_⟩
        rw [hdrop]
        simp only [keyScan, hkp, hM, KScan.prepend]
        exact ⟨hpp, hnew⟩
      | cont st =>
        obtain ⟨heap1, pl, ⟨⟩, ou, m'⟩ := st
        obtain ⟨hh, hm', q', o', hkp, hM, hpl', hpo'⟩ := hpost
        subst heap1
        have hl' : eval.steps_lists.key_read_loop directKeyFrames directKeyPlaces directKeyValues ctx.program ctx.annotations
          ctx.tables ctx.request heap memo inst places () n outcomes m =
            eval.steps_lists.key_read_loop directKeyFrames directKeyPlaces directKeyValues ctx.program ctx.annotations
              ctx.tables ctx.request heap memo inst pl () n ou m' := by
          unfold eval.steps_lists.key_read_loop
          exact lc_loop_cont hrb
        rw [hl']
        have hsc : keyScan (Memo.ofEntries es) (KdKeyPlace D I) (D.key.drop m.val) =
            (keyScan (Memo.ofEntries es) (KdKeyPlace D I) (D.key.drop (m.val + 1))).prepend
              [q'] [o'] := by
          rw [hdrop]; simp [keyScan, hkp, hM]
        have hih := ih m' pl ou (pp ++ [q']) (po ++ [o']) (by omega) (by omega) hpl' hpo'
          (by rw [hm']; exact hl1.next hl hkp) (by simp [hl2, hm'])
        rw [hsc, KScan.prepend_prepend]
        rw [hm'] at hih
        exact hih

end Lemma.Link.Lists
