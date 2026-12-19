module

public import Proofs.Query.RustAStep
public import Proofs.Query.WorldStage
public import Proofs.Query.WorldHeap

/-! **`World::astep`** (`world.rs`): the abstract step at a place, run until it has the sets of
outcomes of every place it reads.

- `rep_open_spec`, `give_rep_spec`, `give_reps_spec`: the sets given of the places that are
  finished, and the places that are not.
- `run_astep_spec`: each run is the abstract step over the sets given (`abstract_step_spec`); a run
  that needs places is followed by one with more sets given, all of finished places, or the places
  that are not finished are needed first.
- `world_astep_spec`: the rep and the reads of the abstract step (`StepHyp`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.QuerySearch (ReadRepsRep)
open Lemma.Link.WorldId (world_id_core getElem?_rep_false)

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {R E : Place → ARec}

/-! ## The world but for what is asked -/

section

variable {id n : Nat} {W W1 W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
  {ps ps1 ps' : List Place}

/-- A place that is not finished. -/
def Lacks (nodes : List ir.program.Node) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (p : eval.outcome.Place) : Prop :=
  ∃ ρ, PlaceRep nodes heap p ρ ∧ ∀ i : Nat, ps[i]? = some ρ → W.finished.val[i]? = some false

theorem Lacks.move {p : eval.outcome.Place} (h : Lacks nodes W heap ps p)
    (hW : WorldCore nodes c w W heap ps) (M : Move nodes c w id W heap ps W' heap' ps' n) :
    Lacks nodes W' heap' ps' p := by
  obtain ⟨ρ, h1, h4⟩ := h
  refine ⟨ρ, heapExtends_place M.step.heap h1, fun i hi => ?_⟩
  rw [M.finished]
  have hl := hW.finishedLen
  by_cases hil : i < ps.length
  · rw [List.getElem?_append_left (by omega)]
    exact h4 i (QueryWays.pre_get_lt M.step.places hil hi)
  · have h5 := (List.getElem?_eq_some_iff.mp hi).1
    have h6 := M.step.len
    rw [List.getElem?_append_right (by omega), List.getElem?_replicate, ite_eq_left (by omega)]

theorem Lacks.not_finished {p : eval.outcome.Place} (h : Lacks nodes W heap ps p)
    (h' : Finished nodes W heap ps p) : False := by
  obtain ⟨ρ, hp, hl⟩ := h
  obtain ⟨σ, i, hp', hi, hf⟩ := h'
  cases Lists.placeFun hp hp'
  rw [hl i hi] at hf
  cases hf

/-- A finished place is a place of the world that a rule started in. -/
theorem Finished.old {p : eval.outcome.Place} {ρ : Place}
    (M : Move nodes c w id W heap ps W' heap' ps' n) (hW : WorldCore nodes c w W heap ps)
    (h : Finished nodes W' heap' ps' p) (hp : PlaceRep nodes heap' p ρ) : ρ ∈ ps := by
  obtain ⟨σ, i, hp', hi, hf⟩ := h
  cases Lists.placeFun hp hp'
  rw [M.finished] at hf
  obtain ⟨hil, -⟩ := getElem?_rep_false hf
  rw [hW.finishedLen] at hil
  exact List.mem_of_getElem? (QueryWays.pre_get_lt M.step.places hil hi)

/-- The counts of the runs and of the sets given are no part of what the world stands for. -/
theorem worldCore_counts (h : WorldCore nodes c w W heap ps) (r g : Usize) :
    WorldCore nodes c w { W with runs := r, gives := g } heap ps := { h with }

/-- What `World::id` adds: `n` places, at which nothing is asked. -/
def Adds (nodes : List ir.program.Node) (c : Ctx) (w : Late.World) (id : Nat) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (W' : eval.query.world.World) (ps' : List Place)
    (n : Nat) : Prop :=
  Move nodes c w id W heap ps W' heap ps' n ∧
    W'.asked.val = W.asked.val ++ List.replicate n (alloc.vec.Vec.new eval.outcome.Place)

theorem Adds.trans {m : Nat} (a : Adds nodes c w id W heap ps W1 ps1 n)
    (b : Adds nodes c w id W1 heap ps1 W' ps' m) : Adds nodes c w id W heap ps W' ps' (n + m) :=
  ⟨a.1.trans b.1, by rw [b.2, a.2, List.append_assoc, List.replicate_add]⟩

/-- **`World::rep`** of any place: the rep of its record when it is finished; else it is needed
first. -/
theorem rep_open_spec (K : Open nodes c w R E W heap ps) (id : Nat) {p : eval.outcome.Place} {ρ : Place}
    (hp : PlaceRep nodes heap p ρ) :
    eval.query.world.World.rep W p ⦃ r => ∃ ps' n, Adds nodes c w id W heap ps r.2 ps' n ∧
      Open nodes c w R E r.2 heap ps' ∧ match r.1 with
      | .Ok t => RepRep nodes heap t (R ρ).rep ∧ Late.ARec.Rep w ρ (R ρ) ∧
          Finished nodes r.2 heap ps' p
      | .Err (.Need _) => Lacks nodes r.2 heap ps' p
      | .Err (.Stop s) => s = .Index ⦄ := by
  unfold eval.query.world.World.rep eval.query.world.World.recall eval.query.world.World.rule_id
  obtain ⟨⟨r, W1⟩, he0, ps1, n, hpre, hlen, hW1, he, hf, hwt, hpv, hask, hrec, hr⟩ :=
    spec_imp_exists (world_id_core K.core hp)
  rw [he0]
  dsimp only at hW1 he hf hwt hpv hask hrec hr
  have M : Move nodes c w id W heap ps W1 heap ps1 n := by
    refine ⟨⟨heapExtends_refl _, K.wf, by rw [he], by rw [he], hpre, hlen, by rw [he], by
      rw [he], by rw [he], by rw [he], hwt, hpv, by rw [he], hW1⟩, hf, fun i hi => ?_, fun i v _ hv => ?_,
      fun _ h => Or.inl (by rw [he] at h; exact h), fun i v hv => ⟨v, ?_, Nat.le_refl _⟩⟩
    rotate_left 2
    · rw [hask, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).1]; exact hv
    · have hil : i < W.table.records.val.length := by
        rw [K.core.table.2.2.1, ← K.core.finishedLen]
        exact (List.getElem?_eq_some_iff.mp hi).1
      exact (QueryWays.pre_get hrec (List.getElem?_eq_getElem hil)).trans
        (List.getElem?_eq_getElem hil).symm
    · rw [hask] at hv
      by_cases hi : i < W.asked.val.length
      · rw [List.getElem?_append_left hi] at hv
        exact Or.inl hv
      · rw [List.getElem?_append_right (by omega)] at hv
        have := (List.getElem?_eq_some_iff.mp hv).2
        simp only [List.getElem_replicate] at this
        subst this
        exact Or.inr (by simp [alloc.vec.Vec.new])
  have O : Open nodes c w R E W1 heap ps1 := K.move M (by rw [he]; exact K.wanted)
  have G : Adds nodes c w id W heap ps W1 ps1 n := ⟨M, hask⟩
  rw [bind_ok]
  simp only [uncurry]
  cases r with
  | Err s =>
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, Std.uncurry_apply_pair,
      from_halt, spec_ok]
    exact ⟨ps1, n, G, O, hr⟩
  | Ok i =>
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, Std.uncurry_apply_pair]
    have hi : ps1[i.val]? = some ρ := hr
    have hil : i.val < ps1.length := (List.getElem?_eq_some_iff.mp hi).1
    have hfl : i.val < W1.finished.val.length := by rw [O.core.finishedLen]; exact hil
    obtain ⟨b, hb1⟩ : ∃ b, W1.finished.val[i.val]? = some b := ⟨_, List.getElem?_eq_getElem hfl⟩
    rw [vec_index_ok hb1, bind_ok]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Std.uncurry_apply_pair, from_halt,
        spec_ok]
      refine ⟨ps1, n, G, O, ρ, hp, fun j hj => ?_⟩
      rw [(O.core.table.2.1.getElem?_inj hil).mp (hi.trans hj.symm)] at hb1
      exact hb1
    | true =>
      simp only [↓reduceIte]
      obtain ⟨r1, hr1e, hr1⟩ := spec_imp_exists (placeTable_record_spec O.core.table hil)
      have hrec := O.recs i.val ρ r1 hi hb1 hr1
      obtain ⟨r2, hr2e, h1, -, -⟩ := spec_imp_exists (record_copy_spec hrec.1 hrec.2.2.2)
      simp only [hr1e, hr2e, bind_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨ps1, n, G, O, h1.1, hrec.2.1, ρ, i.val, hp, hi, hb1⟩

/-! ## The sets given -/

theorem vec_push_ok {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Usize.max) :
    ∃ w : alloc.vec.Vec α, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := by
  obtain ⟨w, hw, hv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v x h)
  exact ⟨w, hw, hv⟩

/-- `ReadReps::give` of a place not given yet: its set, after the others. -/
theorem readReps_give_spec (hwe : WfExprs nodes) (hw : WfHeap nodes heap)
    {rr : eval.query.astep.ReadReps} {gs : List Place}
    (h : ReadRepsRep nodes heap rr gs R) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) (hn : π ∉ gs) {r : eval.query.table.Rep}
    (hr : RepRep nodes heap r (R π).rep) (hroom : gs.length + 2 ≤ Usize.max) :
    eval.query.astep.ReadReps.give rr p r ⦃ rr' =>
      ReadRepsRep nodes heap rr' (gs ++ [π]) R ∧ rr'.followed = rr.followed ⦄ := by
  have hlp : rr.places.val.length = gs.length := h.1.1.length_eq
  have hlr : rr.reps.val.length = gs.length := h.2.length_eq
  unfold eval.query.astep.ReadReps.give
  obtain ⟨⟨b, kt⟩, hkt, -, hnin⟩ := spec_imp_exists (QuerySearch.seen_insert_spec hwe hw h.1 hp
    (alloc.vec.Vec.len rr.places) (by simp) hroom)
  obtain ⟨hb, hS⟩ := hnin hn
  dsimp only at hb hS
  subst hb
  obtain ⟨v, hv, hvv⟩ := vec_push_ok rr.places p (by omega)
  obtain ⟨v1, hv1, hv1v⟩ := vec_push_ok rr.reps r (by omega)
  simp only [hkt, bind_ok, uncurry, massert, ↓reduceIte, hv, hv1, spec_ok]
  refine ⟨⟨?_, ?_⟩, trivial⟩
  · show QuerySearch.SeenRep nodes heap v.val kt (gs ++ [π])
    rw [hvv]; exact hS
  · show List.Forall₂ _ v1.val _
    rw [hv1v]
    exact List.rel_append h.2 (.cons hr .nil)

theorem give_rep_spec (K : Open nodes c w R E W heap ps) (id : Nat) {p : eval.outcome.Place} {ρ : Place}
    (hp : PlaceRep nodes heap p ρ) {rr : eval.query.astep.ReadReps} {gs : List Place}
    (h : ReadRepsRep nodes heap rr gs R) (hn : ρ ∉ gs) (hroom : gs.length + 2 ≤ Usize.max) :
    eval.query.world.World.give_rep W p rr ⦃ r => ∃ ps' n, Adds nodes c w id W heap ps r.2.1 ps' n ∧
      Open nodes c w R E r.2.1 heap ps' ∧ match r.1 with
      | .Ok true => ReadRepsRep nodes heap r.2.2 (gs ++ [ρ]) R ∧ r.2.2.followed = rr.followed ∧
          Late.ARec.Rep w ρ (R ρ) ∧ Finished nodes r.2.1 heap ps' p
      | .Ok false => r.2.2 = rr ∧ Lacks nodes r.2.1 heap ps' p
      | .Err (.Need _) => False
      | .Err (.Stop s) => s = .Index ⦄ := by
  have hwe : WfExprs nodes := by rw [← K.core.nodesEq]; exact K.core.wfCtx.1.1
  unfold eval.query.world.World.give_rep
  refine spec_bind (rep_open_spec K id hp) ?_
  rintro ⟨r, W1⟩ ⟨ps1, n, G, O, hr⟩
  dsimp only at G O hr
  simp only [uncurry]
  cases r with
  | Ok t =>
    obtain ⟨h1, h2, h3⟩ := hr
    simp only
    refine spec_bind (readReps_give_spec hwe K.wf h hp hn h1 hroom) ?_
    rintro rr' ⟨h4, h5⟩
    simp only [lift, bind_ok, spec_ok]
    have M := G.1
    exact ⟨ps1, n, ⟨⟨{ M.step with core := worldCore_counts M.step.core _ _ }, M.finished,
        M.records, M.asked, M.laterIn, M.grown⟩, G.2⟩,
      ⟨worldCore_counts O.core _ _, O.wf, O.wanted, O.recs, O.table, O.prev, O.fresh⟩, h4, h5, h2, h3⟩
  | Err e =>
    cases e with
    | Need q => simp only [spec_ok]; exact ⟨ps1, n, G, O, trivial, hr⟩
    | Stop s => simp only [spec_ok]; exact ⟨ps1, n, G, O, hr⟩

/-- The sets given of the first `i` of `places`, from those of `gs`: of the finished places; the
others are `missing`. -/
def Giving (nodes : List ir.program.Node) (c : Ctx) (w : Late.World) (R E : Place → ARec) (id : Nat)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps gs : List Place)
    (rr : eval.query.astep.ReadReps) (places : List eval.outcome.Place) (ρs : List Place)
    (W1 : eval.query.world.World) (rr1 : eval.query.astep.ReadReps)
    (missing : List eval.outcome.Place) (i : Nat) : Prop :=
  i ≤ places.length ∧ ∃ ps1 n gs1, Adds nodes c w id W heap ps W1 ps1 n ∧ Open nodes c w R E W1 heap ps1 ∧
    ReadRepsRep nodes heap rr1 gs1 R ∧ rr1.followed = rr.followed ∧
    gs1.length ≤ gs.length + i ∧ missing.length ≤ i ∧
    (∀ ρ ∈ gs1, ρ ∈ gs ∨ ρ ∈ ρs.take i ∧ Late.ARec.Rep w ρ (R ρ)) ∧
    (∀ p ∈ missing, p ∈ places ∧ Lacks nodes W1 heap ps1 p) ∧
    (∀ p ∈ places.take i, p ∈ missing ∨ Finished nodes W1 heap ps1 p) ∧
    (missing = [] → gs1 = gs ++ ρs.take i) ∧ missing.Sublist (places.take i)

/-- **`World::give_reps`**: the sets of those of `places` that are finished are given after those
of `gs`, and the others are returned. -/
theorem give_reps_spec (K : Open nodes c w R E W heap ps) (id : Nat) {places : Slice eval.outcome.Place}
    {ρs : List Place} (hp : List.Forall₂ (PlaceRep nodes heap) places.val ρs)
    {rr : eval.query.astep.ReadReps} {gs : List Place} (h : ReadRepsRep nodes heap rr gs R)
    (hnd : (gs ++ ρs).Nodup) (hroom : gs.length + places.val.length + 2 ≤ Usize.max) :
    eval.query.world.World.give_reps W places rr ⦃ r => match r.1 with
      | .Ok missing => Giving nodes c w R E id W heap ps gs rr places.val ρs r.2.1 r.2.2 missing.val
          places.val.length
      | .Err (.Need _) => False
      | .Err (.Stop s) => s = .Index ⦄ := by
  unfold eval.query.world.World.give_reps eval.query.world.World.give_reps_loop
  have hlen := hp.length_eq
  apply loop.spec_decr_nat
    (measure := fun (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i) =>
      places.val.length - i.val)
    (inv := fun (p2, a1, t1, r1, k1, pt1, v8, v9, v10, b1, is1, v11, v12, v13, i3, i4, ns1, p3, np1,
        mm1, w1, pi1, v14, kt1, v15, reps1, missing1, i5) =>
      Giving nodes c w R E id W heap ps gs rr places.val ρs
        { ctx := { program := p2, annotations := a1, tables := t1, request := r1 }, kind := k1,
          table := pt1, finished := v8, waiting := v9, prev := v10, changed := b1, later := is1, made := v11,
          asked := v12, wanted := v13, runs := i3, gives := i4, stack := ns1, paths := p3,
          named := np1, met := mm1, ways := w1, walk_index := pi1, walks := v14, globals := kt1, global_sets := v15 }
        reps1 missing1.val i5.val)
  · rintro ⟨p2, a1, t1, r1, k1, pt1, v8, v9, v10, b1, is1, v11, v12, v13, i3, i4, ns1, p3, np1,
        mm1, w1, pi1, v14, kt1, v15, rr1, miss, i⟩ hinv
    dsimp only at hinv ⊢
    unfold eval.query.world.World.give_reps_loop.body
    dsimp only
    generalize (
        { ctx := { program := p2, annotations := a1, tables := t1, request := r1 }, kind := k1,
          table := pt1, finished := v8, waiting := v9, prev := v10, changed := b1, later := is1, made := v11,
          asked := v12, wanted := v13, runs := i3, gives := i4, stack := ns1, paths := p3,
          named := np1, met := mm1, ways := w1, walk_index := pi1, walks := v14, globals := kt1, global_sets := v15 } :
        eval.query.world.World) = W1 at hinv ⊢
    obtain ⟨hi, ps1, m, gs1, G, O, hR, hfo, hgl, hml, hgs, hms, hall, hnil, hsub⟩ := hinv
    by_cases hlt : i.val < places.val.length
    · have hcmp : i < Slice.len places := by simpa using hlt
      simp only [hcmp, ↓reduceIte]
      have hget : places.val[i.val]? = some places.val[i.val] := List.getElem?_eq_getElem hlt
      have hltρ : i.val < ρs.length := by omega
      have hpρ : PlaceRep nodes heap places.val[i.val] ρs[i.val] := by
        obtain ⟨σ, hσ, hr⟩ := Lists.forall₂_getElem?_left hp hget
        rw [List.getElem?_eq_getElem hltρ] at hσ
        cases hσ
        exact hr
      have hidx : Slice.index_usize places i = ok places.val[i.val] := by
        unfold Slice.index_usize
        have : places[i]? = some places.val[i.val] := by simpa using hget
        simp [this]
      rw [hidx, bind_ok]
      have hnin : ρs[i.val] ∉ gs1 := by
        intro hmem
        rw [List.nodup_append] at hnd
        rcases hgs _ hmem with h1 | ⟨h1, -⟩
        · exact hnd.2.2 _ h1 _ (List.getElem_mem hltρ) rfl
        · obtain ⟨j, hj, he⟩ := List.mem_take_iff_getElem.mp h1
          have := (hnd.2.1.getElem_inj_iff).mp he
          omega
      refine spec_bind (give_rep_spec O id hpρ hR hnin (by omega)) ?_
      rintro ⟨r, W2, rr2⟩ ⟨ps2, m2, G2, O2, hr⟩
      dsimp only at G2 O2 hr
      simp only [uncurry]
      cases r with
      | Err e =>
        cases e with
        | Need q => exact hr.elim
        | Stop s =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
          exact hr
      | Ok b =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨i', hi', hi'v⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
          (by have := places.property; simp; omega))
        have hi'v : i'.val = i.val + 1 := by simpa using hi'v
        have hstep : ∀ p ∈ places.val.take (i.val + 1),
            p ∈ places.val.take i.val ∨ p = places.val[i.val] := by
          intro p hpm
          rw [List.take_succ_eq_append_getElem hlt] at hpm
          exact (List.mem_append.mp hpm).imp_right List.mem_singleton.mp
        cases b with
        | true =>
          obtain ⟨h1, h2, h3, h4⟩ := hr
          simp only [↓reduceIte, bind_ok, hi', spec_ok]
          refine ⟨⟨by omega, ps2, m + m2, gs1 ++ [ρs[i.val]], G.trans G2, O2, h1, h2.trans hfo,
            by simp; omega, by omega, fun ρ hρ => ?_, fun p hpm => ⟨(hms p hpm).1,
              (hms p hpm).2.move O.core G2.1⟩, fun p hpm => ?_, fun hnl => ?_,
            by rw [hi'v, List.take_succ_eq_append_getElem hlt]; exact hsub.trans (List.sublist_append_left _ _)⟩,
            by omega⟩
          · rw [hi'v, List.take_succ_eq_append_getElem hltρ]
            rcases List.mem_append.mp hρ with hρ | hρ
            · exact (hgs ρ hρ).imp_right fun h => ⟨List.mem_append_left _ h.1, h.2⟩
            · cases List.mem_singleton.mp hρ
              exact Or.inr ⟨List.mem_append_right _ List.mem_cons_self, h3⟩
          · rw [hi'v] at hpm
            rcases hstep p hpm with hpm | rfl
            · exact (hall p hpm).imp_right fun h => h.move G2.1
            · exact Or.inr h4
          · rw [hi'v, List.take_succ_eq_append_getElem hltρ, hnil hnl, List.append_assoc]
        | false =>
          obtain ⟨rfl, h4⟩ := hr
          obtain ⟨miss', hm', hm'v⟩ := vec_push_ok miss places.val[i.val] (by omega)
          simp only [Bool.false_eq_true, ↓reduceIte, hm', bind_ok, hi', spec_ok]
          refine ⟨⟨by omega, ps2, m + m2, gs1, G.trans G2, O2, hR, hfo, by omega,
            by rw [hm'v]; simp; omega, fun ρ hρ => ?_, fun p hpm => ?_, fun p hpm => ?_,
            fun hnl => by rw [hm'v] at hnl; simp at hnl,
            by rw [hm'v, hi'v, List.take_succ_eq_append_getElem hlt]; exact hsub.append_right _⟩, by omega⟩
          · rw [hi'v, List.take_succ_eq_append_getElem hltρ]
            exact (hgs ρ hρ).imp_right fun h => ⟨List.mem_append_left _ h.1, h.2⟩
          · rw [hm'v] at hpm
            rcases List.mem_append.mp hpm with hpm | hpm
            · exact ⟨(hms p hpm).1, (hms p hpm).2.move O.core G2.1⟩
            · cases List.mem_singleton.mp hpm
              exact ⟨List.getElem_mem hlt, h4⟩
          · rw [hi'v] at hpm
            rw [hm'v]
            rcases hstep p hpm with hpm | rfl
            · exact (hall p hpm).imp (List.mem_append_left _) fun h => h.move G2.1
            · exact Or.inl (List.mem_append_right _ List.mem_cons_self)
    · have hcmp : ¬ i < Slice.len places := by simpa using hlt
      simp only [hcmp, ↓reduceIte, spec_ok]
      have hie : i.val = places.val.length := by omega
      rw [← hie]
      exact ⟨hi, ps1, m, gs1, G, O, hR, hfo, hgl, hml, hgs, hms, hall, hnil, hsub⟩
  · have hmv : Move nodes c w id W heap ps W heap ps 0 := Move.refl K.core K.wf id
    exact ⟨Nat.zero_le _, ps, 0, gs, ⟨hmv, by simp⟩, K, h, rfl, by simp, by simp [alloc.vec.Vec.new],
      fun ρ hρ => Or.inl hρ, by simp [alloc.vec.Vec.new], by simp, by simp, by simp [alloc.vec.Vec.new]⟩

end

end Lemma.Link.WorldEnsure
