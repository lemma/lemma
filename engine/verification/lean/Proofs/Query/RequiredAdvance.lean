module

public import Proofs.Query.RequiredForm

/-! **`Requireds::advance`** (`machine.rs`): the place on top of the stack of `required` is under way; its rule
gives its set (`Rnd.finish`), or the places needed that have none yet. The state of a round (`Rnd`) holds
the sets and flags (`St`), what the round has made so far (`RequiredRule.Round`), and how the sets shrank
since the round began. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.RequiredLoop
open plan.occurrences.Direct.Insts

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Link.Lists
open Lemma.Ir.RequiredRule Lemma.Ir.Possible
open Lemma.Link.QueryRequired (KSet kSet_mono ks_none_spec)
open Lemma.Link.WorldId (getElem?_rep_false)

/-- At the end of the solver, ids from the caller still name the same places. -/
structure SolveStart where
  world : eval.query.world.World
  heap : eval.heap.Heap
  places : List Place

variable {origin : SolveStart} {collect : Bool} {Z : Option Sizes} {nodes : List ir.program.Node} {c : Ctx} {dp : Option Nat} {S S0 : Place → Set Key}
  {ms ms' : eval.query.machine.Requireds} {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
  {ps ps' : List Place}

/-! ## Flags at one id -/

theorem idx_uniq (hnd : ps.Nodup) {i j : Nat} {π : Place} (hi : ps[i]? = some π)
    (hj : ps[j]? = some π) : i = j :=
  (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hi).1 hnd).mp (hi.trans hj.symm)

theorem flag_at (hnd : ps.Nodup) {v : alloc.vec.Vec Bool} {i : Nat} {π : Place}
    (hi : ps[i]? = some π) : Flag v ps π ↔ v.val[i]? = some true :=
  ⟨fun ⟨_, h1, h2⟩ => idx_uniq hnd hi h1 ▸ h2, fun h => ⟨i, hi, h⟩⟩

theorem flag_set {v : alloc.vec.Vec Bool} {id : Usize} {π : Place}
    (hi : ps[id.val]? = some π) (hl : id.val < v.val.length) (σ : Place) :
    Flag (v.set id true) ps σ ↔ Flag v ps σ ∨ σ = π := by
  constructor
  · rintro ⟨j, h1, h2⟩
    rw [alloc.vec.Vec.set_val_eq, getElem?_set_bool hl] at h2
    split at h2
    · rename_i he
      subst he
      exact Or.inr (Option.some.inj (h1.symm.trans hi))
    · exact Or.inl ⟨j, h1, h2⟩
  · rintro (⟨j, h1, h2⟩ | rfl)
    · refine ⟨j, h1, ?_⟩
      rw [alloc.vec.Vec.set_val_eq, getElem?_set_bool hl]
      split
      · rfl
      · exact h2
    · exact ⟨id.val, hi, by rw [alloc.vec.Vec.set_val_eq, getElem?_set_bool hl]; simp⟩

theorem flag_unset (hnd : ps.Nodup) {v : alloc.vec.Vec Bool} {id : Usize} {π : Place}
    (hi : ps[id.val]? = some π) (hl : id.val < v.val.length) (σ : Place) :
    Flag (v.set id false) ps σ ↔ Flag v ps σ ∧ σ ≠ π := by
  constructor
  · rintro ⟨j, h1, h2⟩
    rw [alloc.vec.Vec.set_val_eq, getElem?_set_bool hl] at h2
    split at h2
    · cases h2
    · rename_i he
      exact ⟨⟨j, h1, h2⟩, fun h => he (idx_uniq hnd hi (h ▸ h1))⟩
  · rintro ⟨⟨j, h1, h2⟩, hne⟩
    refine ⟨j, h1, ?_⟩
    rw [alloc.vec.Vec.set_val_eq, getElem?_set_bool hl, ite_eq_right]
    · exact h2
    · rintro rfl
      exact hne (Option.some.inj (h1.symm.trans hi))

theorem count_unset {xs : List Bool} {i : Nat} (h : xs[i]? = some true) :
    (xs.set i false).count true + 1 = xs.count true := by
  obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp h
  have hp : 0 < xs.count true := List.count_pos_iff.mpr (List.mem_of_getElem? h)
  rw [List.count_set hi, hv]
  simp
  omega

theorem count_set_le {xs : List Bool} {i : Nat} (h : i < xs.length) :
    xs.count true ≤ (xs.set i true).count true := by
  cases hb : xs[i] with
  | true => rw [set_same (List.getElem?_eq_some_iff.mpr ⟨h, hb⟩)]
  | false => rw [count_set_true (List.getElem?_eq_some_iff.mpr ⟨h, hb⟩)]; omega

/-- `KeySet::is_all`. -/
theorem keySet_is_all_spec {ks : eval.query.machine.KeySet} {X : Set Key} (h : KSet heap ks X) :
    eval.query.machine.KeySet.is_all ks ⦃ b => b = true ↔ X = Set.univ ⦄ := by
  cases ks with
  | All =>
    simp only [eval.query.machine.KeySet.is_all, spec_ok, true_iff]
    exact h
  | Keys s =>
    simp only [eval.query.machine.KeySet.is_all, spec_ok, Bool.false_eq_true, false_iff]
    obtain ⟨xs, -, hk, hX⟩ := h
    choose! k hk using hk
    refine finite_ne ((List.finite_toSet (xs.map k)).subset fun q hq => ?_)
    obtain ⟨i, hi, hq⟩ := (hX q).mp hq
    exact List.mem_map.mpr ⟨i, hi, given_pathRep_functional (hk i hi) hq⟩

theorem is_all_spec {ks : eval.query.machine.KeySet} {X : Set Key} {collect : Bool}
    (h : Tracks collect heap ks X) :
    eval.query.machine.KeySet.is_all ks ⦃ b => b = true ↔ X = Set.univ ⦄ := by
  refine spec_mono (keySet_is_all_spec h.keys) fun b hb => hb.trans ?_
  cases collect <;> by_cases hu : X = Set.univ <;> simp [storedKeys, hu]
  exact finite_ne Set.finite_empty

/-! ## The state of a round -/

/-- The places whose sets the round computed (`Requireds::made`): each once, and all. -/
structure Made (ms : eval.query.machine.Requireds) : Prop where
  len : ms.made.val.length = ms.finished.val.count true
  all : ∀ i : Nat, ms.finished.val[i]? = some true → ∃ x ∈ ms.made.val, x.val = i
  lt : ∀ x ∈ ms.made.val, x.val < ms.sets.val.length

theorem Made.pads (M : Made ms) (h : Pads ms ms') : Made ms' := by
  obtain ⟨n, h1, h2, -⟩ := h.pad
  refine ⟨?_, fun i hi => ?_, fun x hx => ?_⟩
  · rw [h.made, h2, count_app_false, M.len]
  · rw [h2] at hi
    rw [h.made]
    exact M.all i (getElem?_rep_false hi).2
  · rw [h.made] at hx
    rw [h1, List.length_append]
    have := M.lt x hx
    omega

/-- **The state of `required` in a round** that began with the sets `S0`. -/
structure Rnd (origin : SolveStart) (collect : Bool) (Z : Option Sizes) (nodes : List ir.program.Node) (c : Ctx) (dp : Option Nat) (S0 S : Place → Set Key)
    (ms : eval.query.machine.Requireds) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) : Prop where
  st : St Z nodes c dp S ms W heap ps
  round : Round c (Rc c dp) (μ (base c dp) c.ann) (Fin ms ps) (Wait ms ps) (Rel ms ps) (ms.changed = true) S
  made : Made ms
  kept : ∀ σ, S0 σ ≠ Set.univ → S σ ≠ Set.univ
  shrank : ms.changed = true → ∃ σ, AtRow σ ∧ S0 σ = Set.univ ∧ S σ ≠ Set.univ
  mode : ms.collect_keys = collect
  extendsWorld : HStep nodes origin.world origin.heap origin.places W heap ps

theorem Rnd.step (I : Rnd origin collect Z nodes c dp S0 S ms W heap ps) (T : St Z nodes c dp S ms' W' heap' ps')
    (h : Stp nodes ms W heap ps ms' W' heap' ps') : Rnd origin collect Z nodes c dp S0 S ms' W' heap' ps' where
  st := T
  round := by
    rw [h.requireds.changed]
    exact I.round.mono (h.fin I.st) (fun σ => (h.wait I.st σ).mpr) fun σ => h.rel
  made := I.made.pads h.requireds
  kept := I.kept
  mode := h.requireds.mode.trans I.mode
  extendsWorld := I.extendsWorld.trans h.world
  shrank hc := I.shrank (h.requireds.changed ▸ hc)

theorem Rnd.nodup (I : Rnd origin collect Z nodes c dp S0 S ms W heap ps) : ps.Nodup := I.st.world.table.2.1

/-- How far a round is: what `required` does raises this, or takes places from the stack. -/
def prog (ms : eval.query.machine.Requireds) : Nat :=
  2 * ms.finished.val.count true + ms.waiting.val.count true

theorem prog_pads (h : Pads ms ms') : prog ms' = prog ms := by
  obtain ⟨n, -, h2, h3⟩ := h.pad
  rw [prog, prog, h2, h3, count_app_false, count_app_false]

theorem prog_le (M : MState ms heap ps S) (hps : ps.length ≤ heapRoom + 1) :
    prog ms ≤ 3 * (heapRoom + 1) := by
  have h1 : ms.finished.val.count true ≤ ms.finished.val.length := List.count_le_length
  have h2 : ms.waiting.val.count true ≤ ms.waiting.val.length := List.count_le_length
  have := M.finishedLen
  have := M.waitingLen
  have := M.le
  unfold prog
  omega

/-- **The place of `id` is under way.** -/
theorem Rnd.mark (I : Rnd origin collect Z nodes c dp S0 S ms W heap ps) {id : Usize} {π : Place}
    (hi : ps[id.val]? = some π) (hl : id.val < ms.sets.val.length) {b : Bool}
    (hb : AtRow π → b = true) :
    Rnd origin collect Z nodes c dp S0 S { ms with waiting := ms.waiting.set id true, possible := ms.possible.set id b }
      W heap ps := by
  have hnd := I.nodup
  have M := I.st.requireds
  have hlw : id.val < ms.waiting.val.length := by rw [M.waitingLen]; exact hl
  have hlp : id.val < ms.possible.val.length := by rw [M.possibleLen]; exact hl
  refine ⟨⟨I.st.world, { M with
    waitingLen := by simpa using M.waitingLen
    possibleLen := by simpa using M.possibleLen
    possible := fun i σ h1 h2 h3 => ?_ }⟩, I.round.mono (fun _ => Iff.rfl)
      (fun σ h => (flag_set hi hlw σ).mpr (Or.inl h)) (fun _ h => h), ⟨I.made.len, I.made.all,
      I.made.lt⟩, I.kept, I.shrank, I.mode, I.extendsWorld⟩
  dsimp only at h2 ⊢
  rw [alloc.vec.Vec.set_val_eq, getElem?_set_bool hlw] at h2
  rw [alloc.vec.Vec.set_val_eq, getElem?_set_bool hlp]
  split at h2
  · rename_i he
    subst he
    obtain rfl := Option.some.inj (h1.symm.trans hi)
    rw [ite_eq_left rfl, hb h3]
  · rename_i he
    rw [ite_eq_right he]
    exact M.possible i σ h1 h2 h3

/-- **The set `ks` of the place of `id` is computed** by its rule. -/
theorem Rnd.finish (I : Rnd origin collect Z nodes c dp S0 S ms W heap ps) {id : Usize} {π : Place}
    (hi : ps[id.val]? = some π) (hl : id.val < ms.sets.val.length) (hs : Sorted π.frame)
    (hf : ¬ Fin ms ps π) (hn : ∀ σ, Needs c (Rc c dp) π σ → NG c dp π σ ∧ Avail ms ps σ)
    {ks : eval.query.machine.KeySet} (hk : Tracks ms.collect_keys heap ks (rule c (Rc c dp) S π)) {b : Bool}
    (hb : ms.changed = true ∨ (Rel ms ps π ∧ S π = Set.univ ∧ rule c (Rc c dp) S π ≠ Set.univ) → b = true)
    (hb' : b = true → ms.changed = true ∨ (AtRow π ∧ S π = Set.univ ∧ rule c (Rc c dp) S π ≠ Set.univ))
    {made : alloc.vec.Vec Usize} (hm : made.val = ms.made.val ++ [id]) :
    Rnd origin collect Z nodes c dp S0 (Function.update S π (rule c (Rc c dp) S π))
      { ms with
        sets := ms.sets.set id ks, finished := ms.finished.set id true,
        waiting := ms.waiting.set id false, changed := b, made := made } W heap ps := by
  have hnd := I.nodup
  have M := I.st.requireds
  have hlw : id.val < ms.waiting.val.length := by rw [M.waitingLen]; exact hl
  have hlf : id.val < ms.finished.val.length := by rw [M.finishedLen]; exact hl
  have hfi : ms.finished.val[id.val]? = some false := by
    obtain ⟨b, hb⟩ : ∃ b, ms.finished.val[id.val]? = some b := ⟨_, List.getElem?_eq_getElem hlf⟩
    cases b with
    | false => exact hb
    | true => exact absurd ((flag_at hnd hi).mpr hb) hf
  have hself : Function.update S π (rule c (Rc c dp) S π) π = rule c (Rc c dp) S π := Function.update_self ..
  have hne : ∀ {σ}, σ ≠ π → Function.update S π (rule c (Rc c dp) S π) σ = S σ := fun h =>
    Function.update_of_ne h ..
  refine ⟨⟨I.st.world, ?_⟩, ?_, ?_, ?_, ?_, I.mode, I.extendsWorld⟩
  · refine ⟨by simpa using M.finishedLen, by simpa using M.waitingLen, by simpa using M.possibleLen,
      by simpa using M.reliedLen, by simpa using M.le, fun i σ k h1 h2 => ?_, fun i σ h1 h2 => ?_,
      fun σ h => ?_, fun i σ h1 h2 h3 => ?_, M.reliedRow⟩
    · dsimp only at h2
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set] at h2
      split at h2
      · rename_i he
        subst he
        obtain rfl := Option.some.inj h2
        obtain rfl := Option.some.inj (h1.symm.trans hi)
        rw [hself]
        exact hk
      · rename_i he
        rw [hne fun h => he (idx_uniq hnd hi (h ▸ h1))]
        exact M.sets i σ k h1 h2
    · have h2 : ms.sets.val.length ≤ i := by simpa using h2
      rw [hne fun h => by have := idx_uniq hnd hi (h ▸ h1); omega]
      exact M.rest i σ h1 h2
    · have hm := List.mem_of_getElem? hi
      rw [hne fun h' => h (by rw [h']; exact hm)]
      exact M.out σ h
    · dsimp only at h2 ⊢
      rw [alloc.vec.Vec.set_val_eq, getElem?_set_bool hlw] at h2
      split at h2
      · cases h2
      · exact M.possible i σ h1 h2 h3
  · exact I.round.finish hs hf (fun σ h => ⟨(hn σ h).1.under, (hn σ h).2⟩) (flag_set hi hlf)
      (fun σ h h' => (flag_unset hnd hi hlw σ).mpr ⟨h, h'⟩) rfl hb
  · refine ⟨?_, fun i h => ?_, fun x hx => ?_⟩
    · dsimp only
      rw [hm, List.length_append, alloc.vec.Vec.set_val_eq, count_set_true hfi, I.made.len]
      rfl
    · dsimp only at h ⊢
      rw [alloc.vec.Vec.set_val_eq, getElem?_set_bool hlf] at h
      rw [hm]
      split at h
      · rename_i he
        exact ⟨id, by simp, he⟩
      · obtain ⟨x, hx, he⟩ := I.made.all i h
        exact ⟨x, List.mem_append_left _ hx, he⟩
    · dsimp only at hx ⊢
      rw [alloc.vec.Vec.set_val_eq, List.length_set]
      rw [hm] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact I.made.lt x hx
      · rw [List.mem_singleton.mp hx]
        exact hl
  · intro σ h
    by_cases he : σ = π
    · subst he
      rw [hself]
      exact I.round.keep _ (I.kept _ h)
    · rw [hne he]
      exact I.kept σ h
  · intro h
    have old : ms.changed = true → ∃ σ, AtRow σ ∧ S0 σ = Set.univ ∧
        Function.update S π (rule c (Rc c dp) S π) σ ≠ Set.univ := fun h => by
      obtain ⟨σ, row, h1, h2⟩ := I.shrank h
      refine ⟨σ, row, h1, ?_⟩
      by_cases he : σ = π
      · subst he
        rw [hself]
        exact I.round.keep _ h2
      · rwa [hne he]
    rcases hb' h with h | ⟨row, h1, h2⟩
    · exact old h
    · refine ⟨π, row, ?_, by rwa [hself]⟩
      by_contra h0
      exact I.kept π h0 h1

/-! ## `advance` -/

/-- **What `Requireds::advance` gives** for the place `π`: its set, or a place `q` that its rule needs and
that has none yet, and in `wanted` only such places, `π` being under way. -/
def APost (origin : SolveStart) (collect : Bool) (Z : Option Sizes) (nodes : List ir.program.Node) (c : Ctx) (dp : Option Nat) (S0 S : Place → Set Key)
    (ms : eval.query.machine.Requireds) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (π : Place)
    (r : core.result.Result Unit eval.query.table.Halt × eval.query.machine.Requireds ×
      eval.query.world.World × eval.heap.Heap × alloc.vec.Vec eval.outcome.Place) : Prop :=
  match r.1 with
  | .Ok _ => ∃ ps' S', Rnd origin collect Z nodes c dp S0 S' r.2.1 r.2.2.1 r.2.2.2.1 ps' ∧
      HStep nodes W heap ps r.2.2.1 r.2.2.2.1 ps' ∧
      (∀ σ, Fin r.2.1 ps' σ ↔ Fin ms ps σ ∨ σ = π) ∧
      (∀ σ, Wait r.2.1 ps' σ ↔ Wait ms ps σ ∧ σ ≠ π) ∧ (∀ σ, σ ≠ π → S' σ = S σ) ∧ prog ms < prog r.2.1 ∧
      (¬ Wait ms ps π → prog ms + 1 < prog r.2.1)
  | .Err (.Need q) => ∃ ps', Rnd origin collect Z nodes c dp S0 S r.2.1 r.2.2.1 r.2.2.2.1 ps' ∧
      HStep nodes W heap ps r.2.2.1 r.2.2.2.1 ps' ∧
      (∀ σ, Fin r.2.1 ps' σ ↔ Fin ms ps σ) ∧
      (∀ σ, Wait r.2.1 ps' σ ↔ Wait ms ps σ ∨ σ = π) ∧
      prog ms ≤ prog r.2.1 ∧ (¬ Wait ms ps π → prog ms < prog r.2.1) ∧
      ∀ q' ∈ q :: r.2.2.2.2.val, ∃ σ, PlaceRep nodes r.2.2.2.1 q' σ ∧ Nd c dp r.2.2.1 ps' π σ ∧ Fresh r.2.1 ps' σ
  | .Err (.Stop s) => s = .Index

/-- **`Requireds::advance`**. -/
theorem advance_spec (hrep : (requestContext c dp).Fits) (hδ : (requestContext c dp).δ = δRust)
    (hZ : SzEnv Z nodes c dp)
    (I : Rnd origin collect Z nodes c dp S0 S ms W heap ps) (hroom : heap.cells.val.length ≤ heapRoom)
    {id : Usize} {π : Place} (hi : ps[id.val]? = some π) (hg : Gd c dp π) (hm : InG Z π) (hs : Sorted π.frame)
    (hf : ¬ Fin ms ps π) (hw : ∀ σ, NG c dp π σ → Wait ms ps σ ∨ σ = π → AtRow σ)
    {wanted : alloc.vec.Vec eval.outcome.Place} (hwanted : wanted.val = []) :
    eval.query.machine.Requireds.try_advance Lemma_irEvalQueryMachineRequiredBuffer ms W heap id wanted () ⦃ r =>
      APost origin collect Z nodes c dp S0 S ms W heap ps π (r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1) ⦄ := by
  have hbig := usize_big
  have hidl := (List.getElem?_eq_some_iff.mp hi).1
  unfold eval.query.machine.Requireds.try_advance
  refine spec_bind (placeTable_place_spec I.st.world.table hi) ?_
  rintro p ⟨hp, -⟩
  refine spec_bind (gv_frame_instance hp.1) ?_
  intro i hinst
  refine spec_bind (gv_instance_path hinst) ?_
  intro path hpath
  obtain ⟨⟨pf, W1⟩,read,hpf,hW1,hst1⟩ := spec_imp_exists (facts_spec I.st.world path hpath)
  dsimp only at hpf hW1 hst1
  obtain ⟨paths,call,rfl⟩ := read_path_direct read
  let W1 := { W with paths := paths }
  erw [call,bind_ok]
  simp only [uncurry,eval.query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_bind (try_hold_spec I.st.requireds I.st.world.room id hidl) ?_
  rintro ⟨status,ms1,⟨⟩⟩ ⟨eq,M1,hpad,hlt⟩
  dsimp only at eq M1 hpad hlt
  subst status
  simp only [uncurry,bind_ok]
  have hs1 : Stp nodes ms W heap ps ms1 W1 heap ps := ⟨hst1, hpad⟩
  have I1 : Rnd origin collect Z nodes c dp S0 S ms1 W1 heap ps := I.step ⟨hW1, M1⟩ hs1
  have hnd := I1.nodup
  have hlw : id.val < ms1.waiting.val.length := by rw [M1.waitingLen]; exact hlt
  have hlp : id.val < ms1.possible.val.length := by rw [M1.possibleLen]; exact hlt
  rw [vec_index_mut_ok (List.getElem?_eq_getElem hlw), bind_ok]
  simp only [uncurry]
  rw [vec_index_mut_ok (List.getElem?_eq_getElem hlp), bind_ok]
  simp only [uncurry]
  have I2 := I1.mark hi hlt (b := pf.possible) hpf.possible.mpr
  set ms2 : eval.query.machine.Requireds :=
    { ms1 with waiting := ms1.waiting.set id true, possible := ms1.possible.set id pf.possible } with hms2
  have hw2 : ∀ σ, Wait ms2 ps σ ↔ Wait ms ps σ ∨ σ = π := fun σ =>
    (flag_set hi hlw σ).trans (or_congr_left (hs1.wait I.st σ))
  have hf2 : ∀ σ, Fin ms2 ps σ ↔ Fin ms ps σ := fun σ => show Fin ms1 ps σ ↔ _ from hs1.fin I.st σ
  have hp2 : prog ms ≤ prog ms2 := by
    rw [← prog_pads hpad]
    have := count_set_le hlw
    simp only [prog, hms2, alloc.vec.Vec.set_val_eq]
    omega
  have hp2' : ¬ Wait ms ps π → prog ms < prog ms2 := fun h => by
    have h0 : ms1.waiting.val[id.val]? = some false := by
      obtain ⟨b, hb⟩ : ∃ b, ms1.waiting.val[id.val]? = some b := ⟨_, List.getElem?_eq_getElem hlw⟩
      cases b with
      | false => exact hb
      | true => exact absurd ((hs1.wait I.st π).mp ((flag_at hnd hi).mpr hb)) h
    rw [← prog_pads hpad]
    have := count_set_true h0
    simp only [prog, hms2, alloc.vec.Vec.set_val_eq]
    omega
  refine spec_bind (compute_spec hrep hδ hZ I2.st hroom hp hg hm hs
    (fun σ h1 h2 => hw σ h1 ((hw2 σ).mp h2)) hwanted) ?_
  rintro ⟨r, ms3, W3, heap3, wanted3,⟨⟩⟩ hr
  dsimp only [ruleResult] at hr
  simp only [uncurry]
  cases r with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    cases h with
    | Stop s => exact hr
    | Need q =>
      obtain ⟨ps3, T3, hs3, hq, hq'⟩ := hr
      dsimp only at T3 hs3 hq hq'
      have hpr := prog_pads hs3.requireds
      refine ⟨ps3, I2.step T3 hs3, hst1.trans hs3.world, fun σ => (hs3.fin I2.st σ).trans (hf2 σ),
        fun σ => (hs3.wait I2.st σ).trans (hw2 σ), by dsimp only; rw [hpr]; exact hp2,
        fun h => by dsimp only; rw [hpr]; exact hp2' h, fun q0 h0 => ?_⟩
      have : Lacks nodes ms2 ps (Nd c dp W3 ps3 π) heap3 q0 := by
        rcases List.mem_cons.mp h0 with rfl | h0
        · exact hq
        · exact hq' q0 h0
      obtain ⟨σ, h1, h2, h3⟩ := this
      exact ⟨σ, h2, h1, fun h => h3.1 ((hs3.fin I2.st σ).mp h), fun h => h3.2 ((hs3.wait I2.st σ).mp h)⟩
  | Ok ks =>
  obtain ⟨ps3, T3, hs3, hk, hneed⟩ := hr
  dsimp only at T3 hs3 hk hneed
  simp only [bind_ok]
  have I3 := I2.step T3 hs3
  rw [← hs3.requireds.mode] at hk
  have hi3 := QueryWays.pre_get hs3.world.places hi
  have hnd3 := I3.nodup
  have hlt3 : id.val < ms3.sets.val.length := by
    obtain ⟨n, h1, -⟩ := hs3.requireds.pad
    rw [h1, List.length_append]
    have : id.val < ms2.sets.val.length := hlt
    omega
  have hlf3 : id.val < ms3.finished.val.length := by rw [T3.requireds.finishedLen]; exact hlt3
  have hlw3 : id.val < ms3.waiting.val.length := by rw [T3.requireds.waitingLen]; exact hlt3
  have hlr3 : id.val < ms3.relied.val.length := by rw [T3.requireds.reliedLen]; exact hlt3
  obtain ⟨set, hset, hsetk⟩ : ∃ set, eval.query.machine.try_possible
      QueryTable.directIds pf.possible ks () = ok (.Ok set,()) ∧
      Tracks ms3.collect_keys heap3 set (rule c (Rc c dp) S π) := by
    unfold eval.query.machine.try_possible
    by_cases hpos : pf.possible = true
    · simp only [hpos, ↓reduceIte]
      obtain ⟨b, hb, hbu⟩ := spec_imp_exists (is_all_spec hk)
      rw [hb, bind_ok]
      cases b with
      | true => exact ⟨ks, by simp, hk⟩
      | false =>
        obtain ⟨⟨r,⟨⟩⟩, h0, k0, eq, hk0⟩ := spec_imp_exists (try_none_spec ms3.collect_keys heap3)
        dsimp only at eq
        subst r
        refine ⟨k0, by simp [h0], ?_⟩
        have hrow : AtRow π := hpf.possible.mp hpos
        have hne : rule c (Rc c dp) S π ≠ Set.univ := fun h => by simpa using hbu.mpr h
        rw [(I3.round.two (fun σ h => (hneed σ h).1.under) hrow).resolve_right hne]
        exact hk0
    · exact ⟨ks, by simp [hpos], hk⟩
  erw [hset, bind_ok]
  simp only [uncurry,bind_ok]
  obtain ⟨b, hb⟩ : ∃ b, ms3.relied.val[id.val]? = some b := ⟨_, List.getElem?_eq_getElem hlr3⟩
  obtain ⟨k0, hk0⟩ : ∃ k, ms3.sets.val[id.val]? = some k := ⟨_, List.getElem?_eq_getElem hlt3⟩
  have hk0S := T3.requireds.sets id.val π k0 hi3 hk0
  rw [vec_index_ok hb, bind_ok]
  obtain ⟨b1, hb1, hb1t, hb1f⟩ : ∃ b1, (if b = true then do
        let b2 ← eval.query.machine.KeySet.is_all set
        if b2 = true then ok (ms3.changed,W3,heap3,wanted3,()) else do
          let ks1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              eval.query.machine.KeySet) ms3.sets id
          let b3 ← eval.query.machine.KeySet.is_all ks1
          let b4 ← if b3 = true then ok true else ok ms3.changed
          ok (b4,W3,heap3,wanted3,())
      else ok (ms3.changed,W3,heap3,wanted3,())) = ok (b1,W3,heap3,wanted3,()) ∧
      (ms3.changed = true ∨ (Rel ms3 ps3 π ∧ S π = Set.univ ∧ rule c (Rc c dp) S π ≠ Set.univ) → b1 = true) ∧
      (b1 = true → ms3.changed = true ∨ (AtRow π ∧ S π = Set.univ ∧ rule c (Rc c dp) S π ≠ Set.univ)) := by
    cases b with
    | false =>
      refine ⟨ms3.changed, by simp, ?_, Or.inl⟩
      rintro (h | ⟨h, -⟩)
      · exact h
      · rw [(flag_at hnd3 hi3).mp h] at hb
        cases hb
    | true =>
      simp only [↓reduceIte]
      obtain ⟨b2, hb2, hb2u⟩ := spec_imp_exists (is_all_spec hsetk)
      rw [hb2, bind_ok]
      cases b2 with
      | true =>
        exact ⟨ms3.changed, by simp, fun h => h.resolve_right fun h => h.2.2 (hb2u.mp rfl), Or.inl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨b3, hb3, hb3u⟩ := spec_imp_exists (is_all_spec hk0S)
        rw [vec_index_ok hk0, bind_ok, hb3, bind_ok]
        have hne : rule c (Rc c dp) S π ≠ Set.univ := fun h => by simpa using hb2u.mpr h
        cases b3 with
        | true => exact ⟨true, by simp, fun _ => rfl, fun _ => Or.inr ⟨T3.requireds.reliedRow _ _ hi3 hb,hb3u.mp rfl,hne⟩⟩
        | false =>
          exact ⟨ms3.changed, by simp, fun h => h.resolve_right fun h => by
            simpa using hb3u.mpr h.2.1, Or.inl⟩
  rw [hb1, bind_ok]
  simp only [uncurry]
  rw [vec_index_mut_ok hk0, bind_ok]
  simp only [uncurry]
  rw [vec_index_mut_ok (List.getElem?_eq_getElem hlf3), bind_ok]
  simp only [uncurry]
  rw [vec_index_mut_ok (List.getElem?_eq_getElem hlw3), bind_ok]
  simp only [uncurry]
  have hml : ms3.made.val.length < Usize.max := by
    have h1 : ms3.finished.val.count true ≤ ms3.finished.val.length := List.count_le_length
    have h2 := I3.made.len
    have h3 := T3.requireds.finishedLen
    have h4 := T3.requireds.le
    have h5 := T3.world.room
    omega
  obtain ⟨made, push, hmade⟩ := spec_imp_exists (alloc.vec.Vec.push_spec ms3.made id hml)
  erw [Lemma_irPlanTypingSlot.store, push, bind_ok]
  simp only [uncurry,bind_ok,spec_ok]
  have hf3 : ¬ Fin ms3 ps3 π := fun h => hf ((hf2 π).mp ((hs3.fin I2.st π).mp h))
  have hw3 : Wait ms3 ps3 π := (hs3.wait I2.st π).mpr ((hw2 π).mpr (Or.inr rfl))
  refine ⟨ps3, _, I3.finish hi3 hlt3 hs hf3 hneed hsetk hb1t hb1f hmade, hst1.trans hs3.world, ?_, ?_,
    fun σ h => Function.update_of_ne h .., ?_⟩
  · intro σ
    exact (flag_set hi3 hlf3 σ).trans (or_congr_left ((hs3.fin I2.st σ).trans (hf2 σ)))
  · intro σ
    refine (flag_unset hnd3 hi3 hlw3 σ).trans
      ((and_congr_left' ((hs3.wait I2.st σ).trans (hw2 σ))).trans ?_)
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_right h2, h2⟩, fun ⟨h1, h2⟩ => ⟨Or.inl h1, h2⟩⟩
  · have h1 := prog_pads hs3.requireds
    have h2 : ms3.finished.val[id.val]? = some false := by
      obtain ⟨b, hb⟩ : ∃ b, ms3.finished.val[id.val]? = some b := ⟨_, List.getElem?_eq_getElem hlf3⟩
      cases b with
      | false => exact hb
      | true => exact absurd ((flag_at hnd3 hi3).mpr hb) hf3
    have h3 := count_set_true h2
    have h4 := count_unset ((flag_at hnd3 hi3).mp hw3)
    have h5 : prog ms ≤ prog ms3 := by rw [h1]; exact hp2
    have next : prog ms3 + 1 = 2 * (ms3.finished.set id true).val.count true +
        (ms3.waiting.set id false).val.count true := by
      simp only [prog, alloc.vec.Vec.set_val_eq]
      omega
    constructor
    · exact h5.trans_lt (lt_of_lt_of_eq (Nat.lt_succ_self _) next)
    · intro fresh
      have higher := hp2' fresh
      change _ < 2 * (ms3.finished.set id true).val.count true + (ms3.waiting.set id false).val.count true
      omega

end Lemma.Link.RequiredLoop
