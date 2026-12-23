module

public import Proofs.Query.MustAdvance
public import Proofs.Query.Contract
public import Proofs.Plan.OccParts
import all Aeneas.Data.List.List

/-! **The rounds of `must`** (`machine.rs`): `push_needs`, `must_step`, `must_round`, `open_round` and
`solve_loop`. A round computes the set of the entry place and of every place that it needs, each after the
places that its rule needs, but for those below a row that a request may yet give (`RInv`). The rounds
end because the sets that are not every key grow in number in a round that changed a set. Then the sets
solve the rules (`MustRule.Solved`), so they are those of `Must`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.MustLoop

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Link.Lists
open Lemma.Ir.MustRule Lemma.Ir.Possible
open Lemma.Link.QueryMust (KSet)
open Lemma.Link.WorldId (from_err getElem?_rep_false)

variable {origin : eval.heap.Heap} {collect : Bool} {Z : Option Sizes} {nodes : List ir.program.Node} {c : Ctx} {dp : Nat} {S S0 : Place → Set Key}
  {ms ms' : eval.query.machine.Musts} {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
  {ps ps' : List Place} {π₀ : Place}

/-! ## `push_needs` -/

/-- The ids `stack`, the top last, stand for the places `st`, the top first. -/
abbrev Ids (ps : List Place) (stack : alloc.vec.Vec Usize) (st : List Place) : Prop :=
  List.Forall₂ (fun (id : Usize) π => ps[id.val]? = some π) stack.val.reverse st

theorem Ids.mono {stack : alloc.vec.Vec Usize} {st : List Place} (h : Ids ps stack st)
    (hp : ps <+: ps') : Ids ps' stack st := h.imp fun _ _ h => QueryWays.pre_get hp h

theorem Ids.push {stack stack' : alloc.vec.Vec Usize} {st : List Place} (h : Ids ps stack st)
    {id : Usize} {π : Place} (hi : ps[id.val]? = some π) (hs : stack'.val = stack.val ++ [id]) :
    Ids ps stack' (π :: st) := by
  unfold Ids
  rw [hs, List.reverse_append]
  exact .cons hi h

/-- **`push_needs`**: the places needed are on top of the stack, `q` first. -/
theorem push_needs_spec (hW : WState Z nodes c dp W heap ps) {q : eval.outcome.Place}
    {more : Slice eval.outcome.Place} {σ : Place} {σs st : List Place}
    (hq : PlaceRep nodes heap q σ) (hm : List.Forall₂ (PlaceRep nodes heap) more.val σs)
    {stack : alloc.vec.Vec Usize} (hs : Ids ps stack st)
    (hroom : stack.val.length + more.val.length + 1 ≤ Usize.max) :
    eval.query.machine.push_needs W q more stack ⦃ r => match r.1 with
      | .Ok _ => ∃ ps', WState Z nodes c dp r.2.1 heap ps' ∧ HStep nodes W heap ps r.2.1 heap ps' ∧
          Ids ps' r.2.2 (σ :: (σs ++ st))
      | .Err s => s = .Index ⦄ := by
  have hlen : more.val.length = σs.length := hm.length_eq
  unfold eval.query.machine.push_needs eval.query.machine.push_needs_loop
  apply loop.spec_decr_nat (measure := fun x => x.2.2.val)
    (inv := fun x => x.2.2.val ≤ σs.length ∧
      x.2.1.val.length + x.2.2.val = stack.val.length + σs.length ∧
      ∃ ps', WState Z nodes c dp x.1 heap ps' ∧ HStep nodes W heap ps x.1 heap ps' ∧
        Ids ps' x.2.1 (σs.drop x.2.2.val ++ st))
  · rintro ⟨W1, st1, k⟩ ⟨hk, hl, ps1, hW1, hst1, hi1⟩
    dsimp only at hk hl hW1 hst1 hi1 ⊢
    unfold eval.query.machine.push_needs_loop.body
    by_cases hpos : k > 0#usize
    · simp only [hpos, ↓reduceIte]
      have hk0 : 0 < k.val := by scalar_tac
      obtain ⟨k1, hk1, hk1v⟩ := spec_imp_exists (Usize.sub_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1' : k1.val + 1 = k.val := by
        have : k1.val = k.val - 1 := by simpa using hk1v.1
        omega
      rw [hk1, bind_ok]
      have hj : k1.val < σs.length := by omega
      obtain ⟨p, hp, hpr⟩ := Lemma.Link.forall₂_getElem?' hm (List.getElem?_eq_getElem hj)
      rw [slice_index_ok hp, bind_ok]
      refine spec_bind (id_spec hW1 hpr) ?_
      rintro ⟨r, W2⟩ ⟨ps2, hW2, hst2, hr⟩
      dsimp only at hW2 hst2 hr
      simp only [uncurry]
      cases r with
      | Err s =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
        exact hr
      | Ok id =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        refine spec_bind (alloc.vec.Vec.push_spec st1 id (by omega)) ?_
        intro st2 hst2v
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, by rw [hst2v, List.length_append]; simp; omega, ps2, hW2, hst1.trans hst2, ?_⟩,
          by omega⟩
        rw [List.drop_eq_getElem_cons hj, hk1']
        exact (hi1.mono hst2.places).push hr hst2v
    · simp only [hpos, ↓reduceIte]
      have hk0 : k.val = 0 := by scalar_tac
      refine spec_bind (id_spec hW1 hq) ?_
      rintro ⟨r, W2⟩ ⟨ps2, hW2, hst2, hr⟩
      dsimp only at hW2 hst2 hr
      simp only [uncurry]
      cases r with
      | Err s =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
        exact hr
      | Ok id =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        refine spec_bind (alloc.vec.Vec.push_spec st1 id (by omega)) ?_
        intro st2 hst2v
        rw [spec_ok]
        rw [hk0, List.drop_zero] at hi1
        exact ⟨ps2, hW2, hst1.trans hst2, (hi1.mono hst2.places).push hr hst2v⟩
  · refine ⟨by simp [hlen], by simp [hlen], ps, hW, hstep_refl hW.wf, ?_⟩
    have : (Slice.len more).val = σs.length := by simp [hlen]
    rw [this, List.drop_length]
    exact hs

/-! ## `must_step` -/

theorem Rnd.more (I : Rnd origin collect Z nodes c dp S0 S ms W heap ps) {N : Place → Prop}
    (h : ∀ σ, N σ → ∃ π, InG Z π ∧ Nd c dp W ps π σ) : Rnd origin collect (more Z N) nodes c dp S0 S ms W heap ps :=
  { I with st := ⟨I.st.world.more h, I.st.musts⟩ }

/-- **The invariant of a round** of `must` from the entry place `π₀`: the stack stands for `st`, and the
places of `act` are those under way. The places of the stack, and those with a set, are known to be made,
when the sizes are counted. -/
structure RInv (origin : eval.heap.Heap) (collect : Bool) (Z : Option Sizes) (nodes : List ir.program.Node) (c : Ctx) (dp : Nat) (π₀ : Place) (S0 S : Place → Set Key)
    (ms : eval.query.machine.Musts) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (stack : alloc.vec.Vec Usize) (st act : List Place) : Prop where
  rnd : Rnd origin collect Z nodes c dp S0 S ms W heap ps
  ids : Ids ps stack st
  good : ∀ π ∈ st, Gd c dp π ∧ Sorted π.frame ∧ InG Z π
  lay : Lay (μ (base c dp) c.ann) st act
  wait : ∀ σ, Wait ms ps σ ↔ σ ∈ act
  apart : ∀ σ ∈ act, ¬ Fin ms ps σ
  entry : π₀ ∈ st ∨ Fin ms ps π₀
  made : ∀ σ, (Fin ms ps σ ∨ Wait ms ps σ) ∨ S σ ≠ Set.univ → InG Z σ

theorem RInv.same {stack : alloc.vec.Vec Usize} {st act : List Place}
    (I : RInv origin collect Z nodes c dp π₀ S0 S ms W heap ps stack st act) :
    RInv origin collect (more Z fun _ => False) nodes c dp π₀ S0 S ms W heap ps stack st act := by
  rwa [more_none]

/-- The stack, or nothing when a place with no set, and not under way, is on top: its turn raises
`prog`. -/
noncomputable def rk (ms : eval.query.machine.Musts) (ps st : List Place) : Nat :=
  if ∃ π ∈ st.head?, Fresh ms ps π then 0 else 1 + st.length

/-- The stack without its top. -/
theorem Ids.pop {stack stack' : alloc.vec.Vec Usize} {π : Place} {st : List Place}
    (h : Ids ps stack (π :: st)) (hs : stack'.val = stack.val.take (stack.val.length - 1)) :
    Ids ps stack' st := by
  unfold Ids at h ⊢
  rw [hs, ← List.dropLast_eq_take, ← List.tail_reverse]
  generalize stack.val.reverse = l at h ⊢
  cases h with
  | cons _ h => exact h

/-- **`must_step`**: the round goes on, and is further or has a shorter stack. -/
theorem must_step_spec (hrep : (bare c).Fits) (hδ : (bare c).δ = δRust)
    (hZ : SzEnv Z nodes c dp)
    {stack : alloc.vec.Vec Usize} {st act : List Place}
    (I : RInv origin collect Z nodes c dp π₀ S0 S ms W heap ps stack st act) (hne : st ≠ []) :
    eval.query.machine.must_step ms W heap stack ⦃ r => match r.1 with
      | .Ok _ => ∃ N S' ps' st' act',
          RInv origin collect (more Z N) nodes c dp π₀ S0 S' r.2.1 r.2.2.1 r.2.2.2.1 ps' r.2.2.2.2 st' act' ∧ ps <+: ps' ∧
          (prog ms < prog r.2.1 ∨ (prog ms ≤ prog r.2.1 ∧ rk r.2.1 ps' st' < rk ms ps st))
      | .Err s => s = .Index ⦄ := by
  have hbig := usize_big
  obtain ⟨π, st, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hsl : stack.val.length = st.length + 1 := by simpa using I.ids.length_eq
  unfold eval.query.machine.must_step
  dsimp only
  refine spec_bind (Machine.room_spec _) ?_
  intro r hr
  cases r with
  | Err s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
    exact hr.1
  | Ok u =>
  have hcells : heap.cells.val.length ≤ heapRoom := by simpa using hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine spec_bind (placeTable_len_spec I.rnd.st.world.table) ?_
  intro n hn
  refine spec_bind (Machine.room_spec n) ?_
  intro r hr
  cases r with
  | Err s =>
    simp only [bind_ok, from_err, spec_ok]
    exact hr.1
  | Ok u1 =>
  simp only [bind_ok]
  refine spec_bind (Machine.room_spec _) ?_
  intro r hr2
  cases r with
  | Err s =>
    simp only [bind_ok, from_err, spec_ok]
    exact hr2.1
  | Ok u2 =>
  have hstack : stack.val.length ≤ heapRoom := by simpa using hr2
  simp only [bind_ok]
  obtain ⟨i3, hi3, hi3v⟩ := spec_imp_exists (Usize.sub_spec (x := alloc.vec.Vec.len stack)
    (y := 1#usize) (by scalar_tac))
  have hi3' : i3.val = st.length := by
    have := hi3v.1
    simp at this
    omega
  rw [hi3, bind_ok]
  obtain ⟨top, htop, htopπ⟩ : ∃ top, stack.val[i3.val]? = some top ∧ ps[top.val]? = some π := by
    have h := I.ids
    unfold Ids at h
    cases hl : stack.val.reverse with
    | nil => rw [hl] at h; cases h
    | cons a l =>
      rw [hl] at h
      cases h with
      | cons h1 h2 =>
        refine ⟨a, ?_, h1⟩
        have h3 : stack.val = l.reverse ++ [a] := by
          rw [← List.reverse_reverse stack.val, hl, List.reverse_cons]
        have h4 : l.length = st.length := h2.length_eq
        rw [h3, hi3', ← h4]
        simp
  rw [vec_index_ok htop, bind_ok]
  refine spec_bind (hold_spec I.rnd.st.musts I.rnd.st.world.room top
    (List.getElem?_eq_some_iff.mp htopπ).1) ?_
  rintro ms1 ⟨M1, hpad, hlt⟩
  have hs1 : Stp nodes ms W heap ps ms1 W heap ps := ⟨hstep_refl I.rnd.st.world.wf, hpad⟩
  have I1 : Rnd origin collect Z nodes c dp S0 S ms1 W heap ps := I.rnd.step ⟨I.rnd.st.world, M1⟩ hs1
  have hnd := I1.nodup
  obtain ⟨b, hb⟩ : ∃ b, ms1.finished.val[top.val]? = some b :=
    ⟨_, List.getElem?_eq_getElem (by rw [M1.finishedLen]; exact hlt)⟩
  rw [vec_index_ok hb, bind_ok]
  have popv : ∀ {st1 : alloc.vec.Vec Usize}, st1.val = stack.val.resize i3.val 0#usize →
      st1.val = stack.val.take (stack.val.length - 1) := fun {st1} h => by
    rw [h, hi3', hsl]
    simp [List.resize, hsl]
  have hlay0 : π ∉ act → Lay (μ (base c dp) c.ann) st act := fun h => (I.lay.fresh h).1
  cases b with
  | true =>
    simp only [↓reduceIte]
    refine spec_bind (alloc.vec.Vec.resize_spec core.clone.CloneUsize stack i3 0#usize (by rfl)) ?_
    intro st1 hst1
    rw [spec_ok]
    have hfin : Fin ms ps π := (hs1.fin I.rnd.st π).mp ((flag_at hnd htopπ).mpr hb)
    have hna : π ∉ act := fun h => I.apart π h hfin
    refine ⟨fun _ => False, S, ps, st, act, .same ⟨I1, I.ids.pop (popv hst1), fun σ h => I.good σ (by simp [h]), hlay0 hna,
      fun σ => (hs1.wait I.rnd.st σ).trans (I.wait σ), fun σ h h' => I.apart σ h
        ((hs1.fin I.rnd.st σ).mp h'), ?_, fun σ h => I.made σ (h.imp_left (Or.imp
          (hs1.fin I.rnd.st σ).mp (hs1.wait I.rnd.st σ).mp))⟩, List.prefix_refl _,
        Or.inr ⟨(prog_pads hpad).ge, ?_⟩⟩
    · rcases I.entry with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr ((flag_at hnd htopπ).mpr hb)
        · exact Or.inl h
      · exact Or.inr ((hs1.fin I.rnd.st _).mpr h)
    · have h1 : rk ms1 ps st ≤ 1 + st.length := by unfold rk; split <;> omega
      have h2 : rk ms ps (π :: st) = 1 + (st.length + 1) := by
        unfold rk
        rw [ite_eq_right]
        · rfl
        · rintro ⟨σ, hσ, hF⟩
          obtain rfl : π = σ := by simpa using hσ
          exact hF.1 hfin
      dsimp only
      omega
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hnf1 : ¬ Fin ms1 ps π := fun h => by
    rw [(flag_at hnd htopπ).mp h] at hb
    cases hb
  have hnf : ¬ Fin ms ps π := fun h => hnf1 ((hs1.fin I.rnd.st π).mpr h)
  obtain ⟨hgd, hsrt, hmd⟩ := I.good π (by simp)
  have hwt : ∀ σ, Wait ms1 ps σ ↔ σ ∈ act := fun σ => (hs1.wait I.rnd.st σ).trans (I.wait σ)
  -- the places under way with `π` on top
  obtain ⟨act1, hact1, hlay1, hhead, hn1⟩ : ∃ act1, (∀ σ, σ ∈ act ∨ σ = π ↔ σ = π ∨ σ ∈ act1) ∧
      Lay (μ (base c dp) c.ann) st act1 ∧ (∀ σ ∈ act1.head?, Under (μ (base c dp) c.ann) σ π) ∧ π ∉ act1 := by
    by_cases h : π ∈ act
    · obtain ⟨act1, rfl, h1, h2, h3⟩ := I.lay.top h
      exact ⟨act1, fun σ => by simp; tauto, h1, h2, h3⟩
    · obtain ⟨h1, h2⟩ := I.lay.fresh h
      exact ⟨act, fun σ => or_comm, h1, h2, h⟩
  refine spec_bind (advance_spec hrep hδ hZ I1 hcells htopπ hgd hmd hsrt hnf1 (fun σ hσ hwσ => ?_)
    (wanted := alloc.vec.Vec.new _) (by simp)) ?_
  · rw [hwt σ, hact1 σ] at hwσ
    rcases hwσ with rfl | hm
    · exact hσ.under.1.resolve_right (lt_irrefl _)
    · have h1 := hlay1.under hhead σ hm
      rcases hσ.under.1 with h | h
      · exact h
      · exact hσ.under.2 (h1.1.resolve_right fun h' => lt_asymm h h')
  rintro ⟨r, ms2, W2, heap2, more⟩ hr
  simp only [uncurry]
  cases r with
  | Ok u3 =>
    obtain ⟨ps2, S2, I2, hst2, hF, hWt, hS2, hpr⟩ := hr
    dsimp only at I2 hst2 hF hWt hpr ⊢
    refine spec_bind (alloc.vec.Vec.resize_spec core.clone.CloneUsize stack i3 0#usize (by rfl)) ?_
    intro st1 hst1
    rw [spec_ok]
    refine ⟨fun _ => False, S2, ps2, st, act1, .same ⟨I2, (I.ids.pop (popv hst1)).mono hst2.places,
      fun σ h => I.good σ (by simp [h]), hlay1, fun σ => ?_, fun σ h h' => ?_, ?_, fun σ h => ?_⟩, hst2.places,
      Or.inl (by dsimp only; rw [← prog_pads hpad]; exact hpr)⟩
    · rw [hWt σ, hwt σ]
      constructor
      · rintro ⟨h1, h2⟩
        exact ((hact1 σ).mp (Or.inl h1)).resolve_left h2
      · intro h
        have hne : σ ≠ π := fun h' => hn1 (h' ▸ h)
        exact ⟨((hact1 σ).mpr (Or.inr h)).resolve_right hne, hne⟩
    · have hne : σ ≠ π := fun h' => hn1 (h' ▸ h)
      have hm := ((hact1 σ).mpr (Or.inr h)).resolve_right hne
      exact I.apart σ hm ((hs1.fin I.rnd.st σ).mp (((hF σ).mp h').resolve_right hne))
    · rcases I.entry with h | h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr ((hF _).mpr (Or.inr h))
        · exact Or.inl h
      · exact Or.inr ((hF _).mpr (Or.inl ((hs1.fin I.rnd.st _).mpr h)))
    · by_cases he : σ = π
      · exact he ▸ hmd
      · refine I.made σ (h.imp (Or.imp (fun h => ?_) fun h => ?_) fun h => ?_)
        · exact (hs1.fin I.rnd.st σ).mp (((hF σ).mp h).resolve_right he)
        · exact (hs1.wait I.rnd.st σ).mp ((hWt σ).mp h).1
        · rwa [hS2 σ he] at h
  | Err h =>
  cases h with
  | Stop s => exact (spec_ok _).mpr hr
  | Need q =>
  obtain ⟨ps2, I2, hst2, hF, hWt, hpr, hpr', hq⟩ := hr
  dsimp only at I2 hst2 hF hWt hpr hpr' hq ⊢
  refine spec_bind (Machine.room_spec _) ?_
  intro r hr3
  cases r with
  | Err s =>
    simp only [bind_ok, from_err, spec_ok]
    exact hr3.1
  | Ok u4 =>
  have hmore : more.val.length ≤ heapRoom := by simpa using hr3
  simp only [bind_ok]
  obtain ⟨σs0, hσs0⟩ := Lemma.Link.WorldEnsure.forall₂_choose hq
  cases hσs0 with
  | @cons _ σ _ σs hσ hσs =>
  have hd : (alloc.vec.Vec.deref more).val = more.val := by simp [alloc.vec.Vec.deref]
  refine spec_bind (push_needs_spec I2.st.world hσ.1 (more := alloc.vec.Vec.deref more) (σs := σs)
    (by rw [hd]; exact hσs.imp fun _ _ h => h.1) (I.ids.mono hst2.places) (by rw [hd]; omega)) ?_
  rintro ⟨r, W3, st3⟩ hr
  simp only [uncurry]
  cases r with
  | Err s =>
    simp only [bind_ok, from_err, spec_ok]
    exact hr
  | Ok u5 =>
  obtain ⟨ps3, hW3, hst3, hids⟩ := hr
  dsimp only at hW3 hst3 hids
  simp only [bind_ok, spec_ok]
  have hs3 : Stp nodes ms2 W2 heap2 ps2 ms2 W3 heap2 ps3 := ⟨hst3, .refl _⟩
  have I3 : Rnd origin collect Z nodes c dp S0 S ms2 W3 heap2 ps3 :=
    I2.step ⟨hW3, I2.st.musts.world hst3.heap hst3.places hW3.table.2.1⟩ hs3
  have hall : ∀ τ ∈ σ :: σs, Nd c dp W2 ps2 π τ ∧ Fresh ms2 ps2 τ := by
    intro τ hτ
    rcases List.mem_cons.mp hτ with rfl | hτ
    · exact hσ.2
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hτ
      obtain ⟨_, -, h⟩ := Lemma.Link.forall₂_getElem?' hσs hi
      exact h.2
  have hW3w : ∀ τ, Wait ms2 ps3 τ ↔ τ ∈ π :: act1 := fun τ => by
    rw [hs3.wait I2.st τ, hWt τ, hwt τ, hact1 τ, List.mem_cons]
  have hfresh : ∀ {τ}, Fresh ms2 ps2 τ → Fresh ms2 ps3 τ := fun h =>
    ⟨fun h' => h.1 ((hs3.fin I2.st _).mp h'), fun h' => h.2 ((hs3.wait I2.st _).mp h')⟩
  refine ⟨(· ∈ σ :: σs), S, ps3, σ :: (σs ++ π :: st), π :: act1, ⟨I3.more fun τ hτ =>
    ⟨π, hmd, (hall τ hτ).1.step hst3⟩, hids, ?_, ?_, hW3w, ?_, ?_, fun τ h => ?_⟩,
    hst2.places.trans hst3.places, ?_⟩
  · intro τ hτ
    rw [← List.cons_append] at hτ
    rcases List.mem_append.mp hτ with h | h
    · exact ⟨(hall τ h).1.ng.good, (hall τ h).1.ng.sorted, .new h⟩
    · exact ⟨(I.good τ h).1, (I.good τ h).2.1, (I.good τ h).2.2.more _⟩
  · rw [← List.cons_append]
    refine (Lay.act hlay1 hhead hn1).push fun τ hτ => ⟨fun τ' h' => ?_, fun h => ?_⟩
    · obtain rfl : π = τ' := by simpa using h'
      exact (hall τ hτ).1.ng.under
    · exact (hfresh (hall τ hτ).2).2 ((hW3w τ).mpr h)
  · intro τ hτ h'
    have h2 := (hs1.fin I.rnd.st τ).mp ((hF τ).mp ((hs3.fin I2.st τ).mp h'))
    rcases (hact1 τ).mpr (List.mem_cons.mp hτ) with h | rfl
    · exact I.apart τ h h2
    · exact hnf h2
  · rcases I.entry with h | h
    · exact Or.inl (by rw [← List.cons_append]; exact List.mem_append_right _ h)
    · exact Or.inr ((hs3.fin I2.st _).mpr ((hF _).mpr ((hs1.fin I.rnd.st _).mpr h)))
  · refine InG.more ?_ _
    by_cases he : τ = π
    · exact he ▸ hmd
    · refine I.made τ (h.imp_left (Or.imp (fun h => ?_) fun h => ?_))
      · exact (hs1.fin I.rnd.st τ).mp ((hF τ).mp ((hs3.fin I2.st τ).mp h))
      · exact (hs1.wait I.rnd.st τ).mp (((hWt τ).mp ((hs3.wait I2.st τ).mp h)).resolve_right he)
  · rw [← prog_pads hpad]
    by_cases hwπ : Wait ms1 ps π
    · refine Or.inr ⟨hpr, ?_⟩
      have h1 : rk ms2 ps3 (σ :: (σs ++ π :: st)) = 0 := by
        unfold rk
        exact ite_eq_left ⟨σ, rfl, hfresh (hall σ (by simp)).2⟩
      have h2 : rk ms ps (π :: st) = 1 + (st.length + 1) := by
        unfold rk
        rw [ite_eq_right]
        · rfl
        · rintro ⟨τ, hτ, hF⟩
          obtain rfl : π = τ := by simpa using hτ
          exact hF.2 ((hs1.wait I.rnd.st _).mp hwπ)
      omega
    · exact Or.inl (hpr' hwπ)

/-! ## `must_round` -/

/-- The end of a round: the entry place has its set, and nothing is under way. -/
structure REnd (origin : eval.heap.Heap) (collect : Bool) (Z : Option Sizes) (nodes : List ir.program.Node) (c : Ctx) (dp : Nat) (π₀ : Place) (S0 S : Place → Set Key)
    (ms : eval.query.machine.Musts) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) : Prop where
  rnd : Rnd origin collect Z nodes c dp S0 S ms W heap ps
  idle : ∀ σ, ¬ Wait ms ps σ
  entry : Fin ms ps π₀
  made : ∀ σ, S σ ≠ Set.univ → InG Z σ

/-- **`must_round`** from a state in which no place has its set or is under way. -/
theorem must_round_spec (hrep : (bare c).Fits) (hδ : (bare c).δ = δRust)
    (hZ : SzEnv Z nodes c dp)
    (I : Rnd origin collect Z nodes c dp S0 S ms W heap ps) (hw : ∀ σ, ¬ Wait ms ps σ) (hf : ∀ σ, ¬ Fin ms ps σ)
    {id0 : Usize} (hi : ps[id0.val]? = some π₀) (hg : Gd c dp π₀) (hs : Sorted π₀.frame)
    (hm : InG Z π₀) (hSm : ∀ σ, S σ ≠ Set.univ → InG Z σ) :
    eval.query.machine.must_round ms W heap id0 ⦃ r => match r.1 with
      | .Ok _ => ∃ N S' ps', REnd origin collect (more Z N) nodes c dp π₀ S0 S' r.2.1 r.2.2.1 r.2.2.2 ps' ∧ ps'[id0.val]? = some π₀
      | .Err s => s = .Index ⦄ := by
  have hbig := usize_big
  unfold eval.query.machine.must_round
  refine spec_bind (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) id0 (by simp; omega)) ?_
  intro stack hstack
  have hstack : stack.val = [id0] := by simpa using hstack
  unfold eval.query.machine.must_round_loop
  refine loop_ghost (WellFounded.prod_lex wellFounded_lt wellFounded_lt)
    (fun x (d : ℕ × ℕ) => ∃ N S ps st act, RInv origin collect (more Z N) nodes c dp π₀ S0 S x.1 x.2.1 x.2.2.1 ps x.2.2.2 st act ∧
      ps[id0.val]? = some π₀ ∧ d = (3 * (heapRoom + 1) - prog x.1, rk x.1 ps st)) _ _ ?_
    (3 * (heapRoom + 1) - prog ms, rk ms ps [π₀]) (ms, W, heap, stack) ?_
  · rintro ⟨ms1, W1, heap1, stack1⟩ d ⟨N1, S1, ps1, st1, act1, I1, hi1, rfl⟩
    dsimp only at I1 hi1 ⊢
    unfold eval.query.machine.must_round_loop.body
    have hl := I1.ids.length_eq
    rw [List.length_reverse] at hl
    rw [show alloc.vec.Vec.is_empty stack1 = ok (decide (stack1.length = 0)) from rfl, bind_ok]
    by_cases he : st1 = []
    · subst he
      have hb : decide (stack1.length = 0) = true := by
        simp only [alloc.vec.Vec.length, hl, List.length_nil, decide_true]
      rw [hb]
      simp only [↓reduceIte, spec_ok]
      obtain rfl := I1.lay.empty
      exact ⟨N1, S1, ps1, ⟨I1.rnd, fun σ h => by simpa using (I1.wait σ).mp h,
        I1.entry.resolve_left (by simp), fun σ h => I1.made σ (Or.inr h)⟩, hi1⟩
    · have hb : decide (stack1.length = 0) = false := by
        have := List.length_pos_of_ne_nil he
        simp only [alloc.vec.Vec.length, hl, decide_eq_false_iff_not]
        omega
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine spec_bind (must_step_spec hrep hδ (hZ.more N1) I1 he) ?_
      rintro ⟨r, ms2, W2, heap2, stack2⟩ hr
      simp only [uncurry]
      cases r with
      | Err s =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
        exact hr
      | Ok u =>
        obtain ⟨N2, S2, ps2, st2, act2, I2, hpre, hpr⟩ := hr
        rw [more_more] at I2
        dsimp only at I2 hpr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        have hle := prog_le I2.rnd.st.musts I2.rnd.st.world.room
        refine ⟨_, ⟨_, S2, ps2, st2, act2, I2, QueryWays.pre_get hpre hi1, rfl⟩, ?_⟩
        rcases hpr with h | ⟨h1, h2⟩
        · exact Prod.Lex.left _ _ (by omega)
        · rcases h1.lt_or_eq with h | h
          · exact Prod.Lex.left _ _ (by omega)
          · rw [h]
            exact Prod.Lex.right _ h2
  · exact ⟨fun _ => False, S, ps, [π₀], [], by rw [more_none]; exact ⟨I, by unfold Ids; rw [hstack]; exact .cons hi .nil,
      fun σ h => by rw [List.mem_singleton.mp h]; exact ⟨hg, hs, hm⟩, .skip .nil (by simp) (by simp),
      fun σ => ⟨fun h => absurd h (hw σ), by simp⟩, by simp, Or.inl (by simp), fun σ h => h.elim
        (fun h => h.elim (fun h => absurd h (hf σ)) fun h => absurd h (hw σ)) (hSm σ)⟩, hi, rfl⟩

/-! ## `open_round` -/

/-- The state of the loop of `Musts::open_round` at the index `i`: of the flags of `ms` those of the
places made before `i` are taken back. -/
structure OInv (ms ms' : eval.query.machine.Musts) (i : Usize) : Prop where
  mode : ms'.collect_keys = ms.collect_keys
  sets : ms'.sets = ms.sets
  waiting : ms'.waiting = ms.waiting
  possible : ms'.possible = ms.possible
  made : ms'.made = ms.made
  finishedLen : ms'.finished.val.length = ms.finished.val.length
  reliedLen : ms'.relied.val.length = ms.relied.val.length
  le : i.val ≤ ms.made.val.length
  finished : ∀ k : Nat, ms'.finished.val[k]? = some true → ms.finished.val[k]? = some true ∧
    ∀ (j : Nat) (x : Usize), j < i.val → ms.made.val[j]? = some x → x.val ≠ k

/-- **`Musts::open_round`** takes back the flags of the round before and keeps its sets. -/
theorem open_round_spec {ms : eval.query.machine.Musts} (M : MState ms heap ps S) (K : Made ms) :
    eval.query.machine.Musts.open_round ms ⦃ r => MState r heap ps S ∧ r.waiting = ms.waiting ∧
      r.changed = false ∧ r.made.val = [] ∧ r.collect_keys = ms.collect_keys ∧ ∀ k : Nat, r.finished.val[k]? ≠ some true ⦄ := by
  unfold eval.query.machine.Musts.open_round eval.query.machine.Musts.open_round_loop
  refine spec_bind (Pₘ := fun r : Bool × alloc.vec.Vec eval.query.machine.KeySet × alloc.vec.Vec Bool ×
      alloc.vec.Vec Bool × alloc.vec.Vec Bool × alloc.vec.Vec Bool =>
      r.1 = ms.collect_keys ∧ r.2.1 = ms.sets ∧ r.2.2.2.1 = ms.waiting ∧ r.2.2.2.2.1 = ms.possible ∧
      r.2.2.1.val.length = ms.finished.val.length ∧ r.2.2.2.2.2.val.length = ms.relied.val.length ∧
      ∀ k : Nat, r.2.2.1.val[k]? ≠ some true) ?_ ?_
  · apply loop.spec_decr_nat
      (measure := fun (x : eval.query.machine.Musts × Usize) => ms.made.val.length - x.2.val)
      (inv := fun x => OInv ms x.1 x.2)
    · rintro ⟨ms1, i⟩ I
      dsimp only at I ⊢
      unfold eval.query.machine.Musts.open_round_loop.body
      simp only [I.made, alloc.vec.Vec.len]
      by_cases hi : i.val < ms.made.val.length
      · have hlt : i < alloc.vec.Vec.len ms.made := by scalar_tac
        simp only [alloc.vec.Vec.len] at hlt
        simp only [hlt, ↓reduceIte]
        obtain ⟨id, hid⟩ : ∃ id, ms.made.val[i.val]? = some id := ⟨_, List.getElem?_eq_getElem hi⟩
        have hl := K.lt id (List.mem_of_getElem? hid)
        have hlf : id.val < ms1.finished.val.length := by rw [I.finishedLen, M.finishedLen]; exact hl
        have hlr : id.val < ms1.relied.val.length := by rw [I.reliedLen, M.reliedLen]; exact hl
        rw [vec_index_ok hid, bind_ok, vec_index_mut_ok (List.getElem?_eq_getElem hlf), bind_ok]
        simp only [uncurry]
        rw [vec_index_mut_ok (List.getElem?_eq_getElem hlr), bind_ok]
        simp only [uncurry]
        refine spec_bind (Usize.add_spec (by scalar_tac)) ?_
        intro i2 hi2
        have hi2 : i2.val = i.val + 1 := by simpa using hi2
        simp only [spec_ok]
        refine ⟨⟨I.mode, I.sets, I.waiting, I.possible, rfl, by simpa using I.finishedLen,
          by simpa using I.reliedLen, by omega, fun k hk => ?_⟩, by omega⟩
        dsimp only at hk
        rw [alloc.vec.Vec.set_val_eq, getElem?_set_bool hlf] at hk
        split at hk
        · cases hk
        · rename_i hne
          obtain ⟨h1, h2⟩ := I.finished k hk
          refine ⟨h1, fun j x hj hx => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : j < i.val + 1) with h | rfl
          · exact h2 j x h hx
          · obtain rfl := Option.some.inj (hx.symm.trans hid)
            exact hne
      · have hlt : ¬ i < alloc.vec.Vec.len ms.made := by scalar_tac
        simp only [alloc.vec.Vec.len] at hlt
        simp only [hlt, ↓reduceIte, spec_ok]
        refine ⟨I.mode, I.sets, I.waiting, I.possible, I.finishedLen, I.reliedLen, fun k hk => ?_⟩
        obtain ⟨h1, h2⟩ := I.finished k hk
        obtain ⟨x, hx, he⟩ := K.all k h1
        obtain ⟨j, hj, hx⟩ := List.mem_iff_getElem.mp hx
        exact h2 j x (by have := I.le; omega) (List.getElem?_eq_some_iff.mpr ⟨hj, hx⟩) he
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, fun k hk => ⟨hk, fun j x hj => by simp at hj⟩⟩
  · rintro ⟨b, v, v1, v2, v3, v4⟩ ⟨hb, h1, h2, h3, h4, h5, h6⟩
    dsimp only at hb h1 h2 h3 h4 h5 h6 ⊢
    subst hb h1 h2 h3
    simp only [uncurry, spec_ok]
    exact ⟨⟨h4.trans M.finishedLen, M.waitingLen, M.possibleLen, h5.trans M.reliedLen, M.le, M.sets,
      M.rest, M.out, M.possible⟩, trivial, trivial, rfl, trivial, h6⟩

/-- **A round begins** with the sets of the one before. -/
theorem REnd.open (I : REnd origin collect Z nodes c dp π₀ S0 S ms W heap ps) :
    eval.query.machine.Musts.open_round ms ⦃ r => Rnd origin collect Z nodes c dp S S r W heap ps ∧
      (∀ σ, ¬ Wait r ps σ) ∧ ∀ σ, ¬ Fin r ps σ ⦄ := by
  refine spec_mono (open_round_spec I.rnd.st.musts I.rnd.made) ?_
  rintro r ⟨M, hw, hc, hm, mode, hf⟩
  have nf : ∀ σ, ¬ Fin r ps σ := fun σ ⟨i, _, h⟩ => hf i h
  refine ⟨⟨⟨I.rnd.st.world, M⟩, ?_, ⟨?_, fun i h => absurd h (hf i), by simp [hm]⟩, fun _ h => h,
    (fun h => by rw [hc] at h; cases h), mode.trans I.rnd.mode, I.rnd.extendsHeap⟩, fun σ h => I.idle σ ?_, nf⟩
  · exact I.rnd.round.open.mono (Wait := Wait r ps) (Rel := Rel r ps)
      (fun σ => iff_of_false (nf σ) id) (fun _ h => h) fun _ h => h
  · rw [hm]
    exact (List.count_eq_zero.mpr fun h => by
      obtain ⟨i, h⟩ := List.mem_iff_getElem?.mp h
      exact hf i h).symm
  · unfold Wait at h ⊢
    rwa [hw] at h

/-! ## The answer -/

/-- The keys of a list of path ids: those of its ids. -/
theorem forall₂_mem {heap : eval.heap.Heap} {is : List Usize} {ys : List Key}
    (h : List.Forall₂ (fun i k => PathRep heap i.val k) is ys) (k : Key) :
    k ∈ ys ↔ ∃ i ∈ is, PathRep heap i.val k := by
  induction h with
  | nil => simp
  | @cons a b l l' hab _ ih =>
    simp only [List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, hk⟩)
      · exact ⟨a, Or.inl rfl, hab⟩
      · exact ⟨i, Or.inr hi, hk⟩
    · rintro ⟨i, rfl | hi, hk⟩
      · exact Or.inl (given_pathRep_functional hk hab)
      · exact Or.inr ⟨i, hi, hk⟩

theorem forall₂_exists {heap : eval.heap.Heap} :
    ∀ {is : List Usize}, (∀ i ∈ is, ∃ k, PathRep heap i.val k) →
      ∃ ys, List.Forall₂ (fun i k => PathRep heap i.val k) is ys
  | [], _ => ⟨[], .nil⟩
  | i :: is, h => by
    obtain ⟨k, hk⟩ := h i (List.mem_cons_self ..)
    obtain ⟨ys, hys⟩ := forall₂_exists (is := is) fun j hj => h j (List.mem_cons_of_mem _ hj)
    exact ⟨k :: ys, .cons hk hys⟩

/-- The path ids of a set are the answer of `must`, when the set holds the keys of `Must`. -/
theorem mustGood_keys {s : eval.query.table.IdSet} {is : alloc.vec.Vec Usize}
    (h : KSet heap (.Keys s) {k | Must c c.ann π₀ k}) (hi : is.val = s.items.val) :
    MustGood c π₀ heap (.Keys is) := by
  obtain ⟨xs, ⟨hxs, -⟩, hk, hS⟩ := h
  refine ⟨forall₂_exists fun i h => hk i.val (hxs ▸ List.mem_map_of_mem (hi ▸ h)), fun ys hys k => ?_⟩
  rw [forall₂_mem hys k, hi]
  refine (hS k).trans ?_
  rw [← hxs]
  simp

/-- The places whose set is not every key are places of the table. -/
theorem known_le (M : MState ms heap ps S) :
    {σ | S σ ≠ Set.univ}.Finite ∧ {σ | S σ ≠ Set.univ}.ncard ≤ ps.length := by
  have h : {σ | S σ ≠ Set.univ} ⊆ (ps.toFinset : Set Place) := fun σ hσ => by
    by_contra hn
    exact hσ (M.out σ fun h => hn (by simpa using h))
  refine ⟨ps.toFinset.finite_toSet.subset h, ?_⟩
  calc {σ | S σ ≠ Set.univ}.ncard ≤ (ps.toFinset : Set Place).ncard :=
        Set.ncard_le_ncard h ps.toFinset.finite_toSet
    _ = ps.toFinset.card := Set.ncard_coe_finset _
    _ ≤ ps.length := ps.toFinset_card_le

/-- The final accepting round, including every dependency it settled.
The viability pass uses the same round as the public mandatory-key result. -/
def Solution (origin : eval.heap.Heap) (collect : Bool) (nodes : List ir.program.Node) (c : Ctx) (dp : Nat)
    (π₀ : Place) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (result : eval.query.machine.Musts × Usize) : Prop :=
  ∃ Z S0 S ps, REnd origin collect Z nodes c dp π₀ S0 S result.1 W heap ps ∧
    ps[result.2.val]? = some π₀ ∧ result.1.changed = false

/-- **The rounds of `must`**, after the first: at their end the entry place has the keys of `Must`. -/
theorem solve_loop_spec (hrep : (bare c).Fits) (hδ : (bare c).δ = δRust)
    (hZ : SzEnv Z nodes c dp)
    (I : REnd origin collect Z nodes c dp π₀ S0 S ms W heap ps) {id0 : Usize} (hi : ps[id0.val]? = some π₀)
    (hg : Gd c dp π₀) (hs : Sorted π₀.frame) (hm : InG Z π₀) :
    eval.query.machine.solve_loop W heap id0 ms ⦃ r => match r.1 with
      | .Ok res => Solution origin collect nodes c dp π₀ r.2.1 r.2.2 res
      | .Err s => s = .Index ⦄ := by
  unfold eval.query.machine.solve_loop
  let known : (Place → Set Key) → Nat := fun S => {σ | S σ ≠ Set.univ}.ncard
  let B := heapRoom + 1
  let size : (Place → Set Key) → eval.query.machine.Musts → Nat := fun S ms =>
    2 * (B - known S) + if ms.changed = true then 1 else 0
  refine loop_ghost (wellFounded_lt (α := ℕ))
    (fun x d => ∃ N S0 S ps, REnd origin collect (more Z N) nodes c dp π₀ S0 S x.2.2 x.1 x.2.1 ps ∧ ps[id0.val]? = some π₀ ∧
      d = size S x.2.2) _ _ ?_ (size S ms) (W, heap, ms) ⟨fun _ => False, S0, S, ps,
      by rw [more_none]; exact I, hi, rfl⟩
  rintro ⟨W1, heap1, ms1⟩ d ⟨N1, S1, S2, ps1, I1, hi1, rfl⟩
  dsimp only at I1 ⊢
  unfold eval.query.machine.solve_loop.body
  cases hc : ms1.changed with
  | true =>
    simp only [↓reduceIte]
    refine spec_bind I1.open ?_
    rintro ms2 ⟨I2, hw2, hf2⟩
    refine spec_bind (must_round_spec hrep hδ (hZ.more N1) I2 hw2 hf2 hi1 hg hs (hm.more N1) I1.made) ?_
    rintro ⟨r, ms3, W3, heap3⟩ hr
    simp only [uncurry]
    cases r with
    | Err s =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
      exact hr
    | Ok u =>
      obtain ⟨N3, S3, ps3, I3, hi3⟩ := hr
      rw [more_more] at I3
      dsimp only at I3
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine ⟨_, ⟨_, S2, S3, ps3, I3, hi3, rfl⟩, ?_⟩
      obtain ⟨hfin, hle⟩ := known_le I3.rnd.st.musts
      have hB : known S3 ≤ B := hle.trans I3.rnd.st.world.room
      have hsub : {σ | S2 σ ≠ Set.univ} ⊆ {σ | S3 σ ≠ Set.univ} := fun σ h => I3.rnd.kept σ h
      have h1 : known S2 ≤ known S3 := Set.ncard_le_ncard hsub hfin
      show size S3 ms3 < size S2 ms1
      simp only [size, hc, ↓reduceIte]
      split
      · rename_i hc3
        obtain ⟨σ, h2, h3⟩ := I3.rnd.shrank hc3
        have : known S2 < known S3 := Set.ncard_lt_ncard ⟨hsub, fun h => h h3 h2⟩ hfin
        omega
      · omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [spec_ok]
    exact ⟨_, _, _, _, I1, hi1, hc⟩

/-- **`must`** from a world whose table is settled, at a good place. -/
theorem solve_core (collect : Bool) (hrep : (bare c).Fits) (hδ : (bare c).δ = δRust)
    (hZ : SzEnv Z nodes c dp) (hm : InG Z π₀)
    (hW : WState Z nodes c dp W heap ps) (hk : W.kind = .Accepting) {place : eval.outcome.Place}
    (hp : PlaceRep nodes heap place π₀) (hg : Gd c dp π₀) (hs : Sorted π₀.frame) :
    eval.query.machine.solve W heap place collect ⦃ r => match r.1 with
      | .Ok res => Solution heap collect nodes c dp π₀ r.2.1 r.2.2 res
      | .Err s => s = .Index ⦄ := by
  unfold eval.query.machine.solve
  rw [hk]
  refine spec_bind (core.cmp.PartialEq.ne.trait_default.spec _ _ _ ?_) ?_
  · show eval.query.world.Kind.Insts.CoreCmpPartialEqKind.eq .Accepting .Accepting ⦃ _ ⦄
    simp [eval.query.world.Kind.Insts.CoreCmpPartialEqKind.eq, eval.query.world.Kind.read_discriminant]
  intro b hb
  obtain rfl : b = false := by simpa using hb
  simp only [bind_ok, massert, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
  refine spec_bind (id_spec hW hp) ?_
  rintro ⟨r, W1⟩ ⟨ps1, hW1, -, hr⟩
  dsimp only at hW1 hr
  simp only [uncurry]
  cases r with
  | Err s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
    exact hr
  | Ok id =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, eval.query.machine.Musts.new]
    have none : ∀ v : alloc.vec.Vec Bool, v.val = [] → ∀ σ, ¬ Flag v ps1 σ := fun v hv σ ⟨i, _, h⟩ => by
      simp [hv] at h
    have I : Rnd heap collect Z nodes c dp (fun _ => Set.univ) (fun _ => Set.univ)
        { collect_keys := collect, sets := alloc.vec.Vec.new eval.query.machine.KeySet, finished := alloc.vec.Vec.new Bool
          waiting := alloc.vec.Vec.new Bool, possible := alloc.vec.Vec.new Bool
          relied := alloc.vec.Vec.new Bool, changed := false, made := alloc.vec.Vec.new Usize }
        W1 heap ps1 := by
      refine ⟨⟨hW1, ⟨rfl, rfl, rfl, rfl, by simp, fun i σ ks _ h => by simp at h, fun _ _ _ _ => rfl,
        fun _ _ => rfl, fun i σ _ h => by simp at h⟩⟩, ?_, ⟨rfl, fun i h => by simp at h,
        fun x h => by simp at h⟩, fun _ h => h, (fun h => by cases h), rfl, heapExtends_refl _⟩
      exact (Round.start c (Rc c) _ _ _ _).mono (fun σ => iff_of_false (none _ rfl σ) fun h => h)
        (fun _ h => h) fun _ h => h
    refine spec_bind (must_round_spec hrep hδ hZ I (none _ rfl) (none _ rfl) hr hg hs hm fun _ h => absurd rfl h) ?_
    rintro ⟨r2, ms2, W2, heap2⟩ hr2
    simp only [uncurry]
    cases r2 with
    | Err s =>
      simp only [from_err, bind_ok, spec_ok]
      exact hr2
    | Ok u =>
      obtain ⟨N3, S3, ps3, I3, hi3⟩ := hr2
      simp only [bind_ok]
      exact solve_loop_spec hrep hδ (hZ.more N3) I3 hi3 hg hs (hm.more N3)

/-- Reading the root set of the completed full round. -/
theorem must_core (hrep : (bare c).Fits) (hδ : (bare c).δ = δRust)
    (hZ : SzEnv Z nodes c dp) (hm : InG Z π₀)
    (hW : WState Z nodes c dp W heap ps) (hk : W.kind = .Accepting) {place : eval.outcome.Place}
    (hp : PlaceRep nodes heap place π₀) (hg : Gd c dp π₀) (hs : Sorted π₀.frame) :
    eval.query.machine.must W heap place ⦃ r => match r.1 with
      | .Ok mk => MustGood c π₀ r.2.2 mk
      | .Err s => s = .Index ⦄ := by
  unfold eval.query.machine.must
  refine spec_bind (solve_core true hrep hδ hZ hm hW hk hp hg hs) ?_
  rintro ⟨r, W1, heap1⟩ hr
  simp only [uncurry]
  cases r with
  | Err s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
    exact hr
  | Ok res =>
    obtain ⟨ms1, id0⟩ := res
    obtain ⟨Z1, S1, S2, ps1, I1, hi1, hc⟩ := hr
    dsimp only at I1 hi1 hc
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have T := I1.rnd.round.solved I1.idle (by rw [hc]; simp)
    have hS := T.must (w := c.accepting c.ann) (fun _ _ h => h) π₀ I1.entry
    have M := I1.rnd.st.musts
    obtain ⟨i, h1, h2⟩ := I1.entry
    obtain rfl := idx_uniq I1.rnd.nodup hi1 h1
    have hl : id0.val < ms1.sets.val.length := by
      rw [← M.finishedLen]
      exact (List.getElem?_eq_some_iff.mp h2).1
    obtain ⟨ks, hks⟩ : ∃ ks, ms1.sets.val[id0.val]? = some ks := ⟨_, List.getElem?_eq_getElem hl⟩
    have hK := M.sets _ _ _ hi1 hks
    rw [hS, I1.rnd.mode] at hK
    have hK := hK.full
    rw [vec_index_ok hks, bind_ok]
    cases ks with
    | All =>
      simp only [spec_ok]
      exact Set.eq_univ_iff_forall.mp hK
    | Keys s =>
      simp only
      refine spec_bind (to_vec_usize_spec _) ?_
      intro v hv
      simp only [spec_ok]
      exact mustGood_keys hK (by rw [hv]; simp [alloc.vec.Vec.deref])

end Lemma.Link.MustLoop
