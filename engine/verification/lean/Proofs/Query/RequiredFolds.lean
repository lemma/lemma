module

public import Proofs.Query.RequiredState
public import Proofs.Query.WorldInsts
public import Proofs.Query.RustRequiredParts
public import Proofs.Steps.ListsMemo

/-! The direct folds over the dependency places of a `required` rule. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.RequiredLoop

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Link.Lists
open plan.occurrences.Direct.Insts
open Lemma.Ir.RequiredRule Lemma.Ir.Possible

variable {Z : Option Sizes} {nodes : List ir.program.Node} {c : Ctx} {dp : Option Nat} {S : Place → Set Key}
  {ms : eval.query.machine.Requireds} {W : eval.query.world.World} {heap : eval.heap.Heap}
  {ps : List Place}

/-- A place `q` with no set that a rule needs (`N`). -/
def Lacks (nodes : List ir.program.Node) (ms : eval.query.machine.Requireds) (ps : List Place)
    (N : Place → Prop) (heap : eval.heap.Heap) (q : eval.outcome.Place) : Prop :=
  ∃ σ, N σ ∧ PlaceRep nodes heap q σ ∧ Fresh ms ps σ

/-- **What a rule of `required` gives** from the state `ms`, `W`, `heap`, `ps`, when it needs the places of
`N`: the set `X`, every place of `N` having a set that may be read, or a place of `N` with no set. -/
def Got (Z : Option Sizes) (nodes : List ir.program.Node) (c : Ctx) (dp : Option Nat) (S : Place → Set Key)
    (ms : eval.query.machine.Requireds) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (N : Place → Prop) (X : Set Key)
    (r : core.result.Result eval.query.machine.KeySet eval.query.table.Halt)
    (ms' : eval.query.machine.Requireds) (W' : eval.query.world.World) (heap' : eval.heap.Heap) : Prop :=
  match r with
  | .Ok ks => ∃ ps', St Z nodes c dp S ms' W' heap' ps' ∧ Stp nodes ms W heap ps ms' W' heap' ps' ∧
      Tracks ms.collect_keys heap' ks X ∧ ∀ σ, N σ → Avail ms' ps' σ
  | .Err (.Need q) => ∃ ps', St Z nodes c dp S ms' W' heap' ps' ∧
      Stp nodes ms W heap ps ms' W' heap' ps' ∧ Lacks nodes ms ps N heap' q
  | .Err (.Stop s) => s = .Index

theorem Fresh.back (T : St Z nodes c dp S ms W heap ps) {ms' : eval.query.machine.Requireds}
    {W' : eval.query.world.World} {heap' : eval.heap.Heap} {ps' : List Place}
    (h : Stp nodes ms W heap ps ms' W' heap' ps') {σ : Place} (hf : Fresh ms' ps' σ) :
    Fresh ms ps σ :=
  ⟨fun h' => hf.1 ((h.fin T σ).mpr h'), fun h' => hf.2 ((h.wait T σ).mpr h')⟩

/-- `Requireds::get` of a place that a rule needs. -/
theorem get_got (T : St Z nodes c dp S ms W heap ps) (hroom : 2 * heap.cells.val.length + 2 ≤ Usize.max)
    {p : eval.outcome.Place} {ρ : Place} (hp : PlaceRep nodes heap p ρ)
    (hw : Wait ms ps ρ → AtRow ρ) :
    ms.try_get QueryTable.directIds (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) W p () ⦃ r =>
      Got Z nodes c dp S ms W heap ps (· = ρ) (S ρ) r.1 r.2.1 W heap ⦄ := by
  refine spec_mono (try_get_spec T hroom hp hw) ?_
  rintro ⟨r, ms1, ⟨⟩⟩ ⟨T1, hs, h⟩
  cases r with
  | Ok ks => exact ⟨ps, T1, hs, h.1, fun σ hσ => hσ ▸ h.2⟩
  | Err x =>
    cases x with
    | Need q =>
      obtain ⟨rfl, h⟩ := h
      exact ⟨ps, T1, hs, ρ, rfl, hp, h⟩
    | Stop s => exact h

/-- The union of the sets of some places. -/
def Join (S : Place → Set Key) (σs : List Place) : Set Key := {k | ∃ σ ∈ σs, k ∈ S σ}

/-- The keys in every set of some places. -/
def Meet (S : Place → Set Key) (σs : List Place) : Set Key := {k | ∀ σ ∈ σs, k ∈ S σ}

theorem join_snoc (σs : List Place) (σ : Place) : Join S (σs ++ [σ]) = Join S σs ∪ S σ := by
  ext k
  simp [Join, or_and_right, exists_or]

theorem meet_snoc (σs : List Place) (σ : Place) : Meet S (σs ++ [σ]) = Meet S σs ∩ S σ := by
  ext k
  simp [Meet, or_imp, forall_and]

/-- The loops over the places `σs`, from the state `ms`, `W`, `ps`, after `j` of them: the set `acc` of
those, or the reason `need` to stop. -/
def LInv (Z : Option Sizes) (nodes : List ir.program.Node) (c : Ctx) (dp : Option Nat) (S : Place → Set Key)
    (ms : eval.query.machine.Requireds) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps σs : List Place) (X : List Place → Set Key) (ms' : eval.query.machine.Requireds)
    (W' : eval.query.world.World) (acc : eval.query.machine.KeySet)
    (need : Option eval.query.table.Halt) (j : Nat) : Prop :=
  j ≤ σs.length ∧ match need with
    | none => Got Z nodes c dp S ms W heap ps (· ∈ σs.take j) (X (σs.take j)) (.Ok acc) ms' W' heap
    | some x => Got Z nodes c dp S ms W heap ps (· ∈ σs) (X σs) (.Err x) ms' W' heap

theorem LInv.got {σs : List Place} {X : List Place → Set Key} {ms' : eval.query.machine.Requireds}
    {W' : eval.query.world.World} {acc : eval.query.machine.KeySet}
    {need : Option eval.query.table.Halt} {j : Nat}
    (h : LInv Z nodes c dp S ms W heap ps σs X ms' W' acc need j) (hj : need = none → j = σs.length) :
    Got Z nodes c dp S ms W heap ps (· ∈ σs) (X σs)
      (match need with | none => .Ok acc | some x => .Err x) ms' W' heap := by
  cases need with
  | none =>
    have h2 := h.2
    simp only at h2
    rw [hj rfl, List.take_length] at h2
    exact h2
  | some x => exact h.2

/-- **`Requireds::union_of`**: the union of the sets of some places. -/
theorem union_of_spec (T : St Z nodes c dp S ms W heap ps)
    (hroom : 2 * heap.cells.val.length + 2 ≤ Usize.max) {qs : Slice eval.outcome.Place}
    {σs : List Place} (hq : List.Forall₂ (PlaceRep nodes heap) qs.val σs)
    (hw : ∀ σ ∈ σs, Wait ms ps σ → AtRow σ) :
    eval.query.machine.Requireds.try_union_of Lemma_irEvalQueryMachineRequiredBuffer ms W qs () ⦃ r =>
      Got Z nodes c dp S ms W heap ps (· ∈ σs) (Join S σs) r.1 r.2.1 r.2.2.1 heap ⦄ := by
  have hlen : qs.val.length = σs.length := hq.length_eq
  unfold eval.query.machine.Requireds.try_union_of
  refine spec_bind (try_none_spec ms.collect_keys heap) ?_
  rintro ⟨r0,⟨⟩⟩ ⟨ks0,h0,hks0⟩
  dsimp only at h0
  subst r0
  simp only [uncurry,eval.query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  unfold eval.query.machine.Requireds.try_union_of_loop
  refine spec_bind (Pₘ := fun r => Got Z nodes c dp S ms W heap ps (· ∈ σs) (Join S σs)
    r.1 r.2.1 W heap) ?_ ?_
  · apply loop.spec_decr_nat (measure := fun q => σs.length - q.2.2.2.2.val)
      (inv := fun q => LInv Z nodes c dp S ms W heap ps σs (Join S) q.1 W q.2.2.1 q.2.2.2.1 q.2.2.2.2.val)
    · rintro ⟨s,⟨⟩,acc,need,j⟩ h
      dsimp only at h ⊢
      unfold eval.query.machine.Requireds.try_union_of_loop.body
      cases need with
      | some x =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          spec_ok]
        exact h.2
      | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      by_cases hlt : j < Slice.len qs
      · simp only [hlt, ↓reduceIte]
        have hj : j.val < σs.length := by rw [← hlen]; scalar_tac
        obtain ⟨q, hqj, hqr⟩ := Lemma.Link.forall₂_getElem?' hq (List.getElem?_eq_getElem hj)
        rw [slice_index_ok hqj, bind_ok]
        obtain ⟨-, ps1, T1, hs1, hk, hav⟩ := h
        refine spec_bind (get_got T1 hroom hqr fun h => hw _ (List.getElem_mem hj)
          ((hs1.wait T _).mp h)) ?_
        rintro ⟨r1, s1, ⟨⟩⟩ hg
        dsimp only at hg
        simp only [uncurry]
        obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
        have hj1' : j1.val = j.val + 1 := by simpa using hj1v
        cases r1 with
        | Ok ks =>
          obtain ⟨ps2, T2, hs2, hk2, hav2⟩ := hg
          rw [hs1.requireds.mode] at hk2
          refine spec_bind (try_union_spec hk hk2 hroom)
            ?_
          rintro ⟨status,⟨⟩⟩ ⟨acc2,ha,hacc⟩
          dsimp only at ha
          subst status
          simp only [uncurry,eval.query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
          rw [hj1, bind_ok, spec_ok]
          have htk : σs.take j1.val = σs.take j.val ++ [σs[j.val]] := by
            rw [hj1', List.take_succ_eq_append_getElem hj]
          refine ⟨⟨by rw [hj1']; omega, ps2, T2, hs1.trans hs2, ?_, ?_⟩, by
            show σs.length - j1.val < σs.length - j.val; omega⟩
          · rw [htk, join_snoc]
            exact hacc
          · intro σ hσ
            rw [htk] at hσ
            rcases List.mem_append.mp hσ with hσ | hσ
            · exact (hav σ hσ).step T1 hs2
            · exact hav2 σ (List.mem_singleton.mp hσ)
        | Err x =>
          simp only [hj1, bind_ok, spec_ok]
          refine ⟨⟨by rw [hj1']; omega, ?_⟩, by show σs.length - j1.val < σs.length - j.val; omega⟩
          cases x with
          | Need q' =>
            obtain ⟨ps2, T2, hs2, σ, rfl, h1, h2⟩ := hg
            exact ⟨ps2, T2, hs1.trans hs2, _, List.getElem_mem hj, h1, h2.back T hs1⟩
          | Stop e => exact hg
      · simp only [hlt, ↓reduceIte, spec_ok]
        exact h.got (fun _ => by have := h.1; scalar_tac)
    · refine ⟨by simp, ps, T, T.refl, ?_, by simp⟩
      simpa [Join] using hks0
  · rintro ⟨result,t,⟨⟩⟩ post
    exact (spec_ok _).mpr post

/-- **`Requireds::inter_of`**: the keys in every set of some places. -/
theorem inter_of_spec (T : St Z nodes c dp S ms W heap ps)
    (hroom : 2 * heap.cells.val.length + 2 ≤ Usize.max) {qs : Slice eval.outcome.Place}
    {σs : List Place} (hq : List.Forall₂ (PlaceRep nodes heap) qs.val σs)
    (hw : ∀ σ ∈ σs, Wait ms ps σ → AtRow σ) :
    eval.query.machine.Requireds.try_inter_of Lemma_irEvalQueryMachineRequiredBuffer ms W qs () ⦃ r =>
      Got Z nodes c dp S ms W heap ps (· ∈ σs) (Meet S σs) r.1 r.2.1 r.2.2.1 heap ⦄ := by
  have hlen : qs.val.length = σs.length := hq.length_eq
  unfold eval.query.machine.Requireds.try_inter_of
  unfold eval.query.machine.Requireds.try_inter_of_loop
  refine spec_bind (Pₘ := fun r => Got Z nodes c dp S ms W heap ps (· ∈ σs) (Meet S σs)
    r.1 r.2.1 W heap) ?_ ?_
  · apply loop.spec_decr_nat (measure := fun q => σs.length - q.2.2.2.2.val)
      (inv := fun q => LInv Z nodes c dp S ms W heap ps σs (Meet S) q.1 W q.2.2.1 q.2.2.2.1 q.2.2.2.2.val)
    · rintro ⟨s,⟨⟩,acc,need,j⟩ h
      dsimp only at h ⊢
      unfold eval.query.machine.Requireds.try_inter_of_loop.body
      cases need with
      | some x =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          spec_ok]
        exact h.2
      | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      by_cases hlt : j < Slice.len qs
      · simp only [hlt, ↓reduceIte]
        have hj : j.val < σs.length := by rw [← hlen]; scalar_tac
        obtain ⟨q, hqj, hqr⟩ := Lemma.Link.forall₂_getElem?' hq (List.getElem?_eq_getElem hj)
        rw [slice_index_ok hqj, bind_ok]
        obtain ⟨-, ps1, T1, hs1, hk, hav⟩ := h
        refine spec_bind (get_got T1 hroom hqr fun h => hw _ (List.getElem_mem hj)
          ((hs1.wait T _).mp h)) ?_
        rintro ⟨r1, s1, ⟨⟩⟩ hg
        dsimp only at hg
        simp only [uncurry]
        obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
        have hj1' : j1.val = j.val + 1 := by simpa using hj1v
        cases r1 with
        | Ok ks =>
          obtain ⟨ps2, T2, hs2, hk2, hav2⟩ := hg
          rw [hs1.requireds.mode] at hk2
          refine spec_bind (try_inter_spec T.world.wf hk hk2 (by omega))
            ?_
          rintro ⟨status,⟨⟩⟩ ⟨acc2,ha,hacc⟩
          dsimp only at ha
          subst status
          simp only [uncurry,eval.query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
          rw [hj1, bind_ok, spec_ok]
          have htk : σs.take j1.val = σs.take j.val ++ [σs[j.val]] := by
            rw [hj1', List.take_succ_eq_append_getElem hj]
          refine ⟨⟨by rw [hj1']; omega, ps2, T2, hs1.trans hs2, ?_, ?_⟩, by
            show σs.length - j1.val < σs.length - j.val; omega⟩
          · rw [htk, meet_snoc]
            exact hacc
          · intro σ hσ
            rw [htk] at hσ
            rcases List.mem_append.mp hσ with hσ | hσ
            · exact (hav σ hσ).step T1 hs2
            · exact hav2 σ (List.mem_singleton.mp hσ)
        | Err x =>
          simp only [hj1, bind_ok, spec_ok]
          refine ⟨⟨by rw [hj1']; omega, ?_⟩, by show σs.length - j1.val < σs.length - j.val; omega⟩
          cases x with
          | Need q' =>
            obtain ⟨ps2, T2, hs2, σ, rfl, h1, h2⟩ := hg
            exact ⟨ps2, T2, hs1.trans hs2, _, List.getElem_mem hj, h1, h2.back T hs1⟩
          | Stop e => exact hg
      · simp only [hlt, ↓reduceIte, spec_ok]
        exact h.got (fun _ => by have := h.1; scalar_tac)
    · refine ⟨by simp, ps, T, T.refl, ?_, by simp⟩
      simpa [Meet] using (show Tracks ms.collect_keys heap .All Set.univ from Tracks.all)
  · rintro ⟨result,t,⟨⟩⟩ post
    exact (spec_ok _).mpr post

end Lemma.Link.RequiredLoop
