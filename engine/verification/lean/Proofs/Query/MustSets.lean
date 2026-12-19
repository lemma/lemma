module

public import Proofs.Query.MustState
public import Proofs.Query.RustMustParts
public import Proofs.Steps.ListsMemo

/-! **The sets that a rule of `must` reads** (`machine.rs`): `Musts::union_of`, `inter_of`, `lacking`,
`branch_set` and `choose_set` over the places that a rule needs. Each reads the sets of places (`get_spec`)
and gives the set `X` that the rule says, or a place needed with no set (`Got`). Also the places of a
member of the instances of a record (`insts_of`, `member_places`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.MustLoop

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Link.Lists
open Lemma.Ir.MustRule Lemma.Ir.Possible
open Lemma.Link.QueryMust (KSet kSet_mono ks_copy_spec ks_union_spec ks_inter_spec ks_none_spec)

variable {Z : Option Sizes} {nodes : List ir.program.Node} {c : Ctx} {dp : Nat} {S : Place → Set Key}
  {ms : eval.query.machine.Musts} {W : eval.query.world.World} {heap : eval.heap.Heap}
  {ps : List Place}

theorem forall₂_getElem?_both {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {i : Nat} (hi : i < l.length) :
    ∃ a b, l[i]? = some a ∧ m[i]? = some b ∧ R a b :=
  have hm : i < m.length := h.length_eq ▸ hi
  ⟨l[i], m[i], List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hm, h.get hi hm⟩

/-- A place `q` with no set that a rule needs (`N`). -/
def Lacks (nodes : List ir.program.Node) (ms : eval.query.machine.Musts) (ps : List Place)
    (N : Place → Prop) (heap : eval.heap.Heap) (q : eval.outcome.Place) : Prop :=
  ∃ σ, N σ ∧ PlaceRep nodes heap q σ ∧ Fresh ms ps σ

/-- **What a rule of `must` gives** from the state `ms`, `W`, `heap`, `ps`, when it needs the places of
`N`: the set `X`, every place of `N` having a set that may be read, or a place of `N` with no set. -/
def Got (Z : Option Sizes) (nodes : List ir.program.Node) (c : Ctx) (dp : Nat) (S : Place → Set Key)
    (ms : eval.query.machine.Musts) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (N : Place → Prop) (X : Set Key)
    (r : core.result.Result eval.query.machine.KeySet eval.query.table.Halt)
    (ms' : eval.query.machine.Musts) (W' : eval.query.world.World) (heap' : eval.heap.Heap) : Prop :=
  match r with
  | .Ok ks => ∃ ps', St Z nodes c dp S ms' W' heap' ps' ∧ Stp nodes ms W heap ps ms' W' heap' ps' ∧
      KSet heap' ks X ∧ ∀ σ, N σ → Avail ms' ps' σ
  | .Err (.Need q) => ∃ ps', St Z nodes c dp S ms' W' heap' ps' ∧
      Stp nodes ms W heap ps ms' W' heap' ps' ∧ Lacks nodes ms ps N heap' q
  | .Err (.Stop s) => s = .Index

theorem Fresh.back (T : St Z nodes c dp S ms W heap ps) {ms' : eval.query.machine.Musts}
    {W' : eval.query.world.World} {heap' : eval.heap.Heap} {ps' : List Place}
    (h : Stp nodes ms W heap ps ms' W' heap' ps') {σ : Place} (hf : Fresh ms' ps' σ) :
    Fresh ms ps σ :=
  ⟨fun h' => hf.1 ((h.fin T σ).mpr h'), fun h' => hf.2 ((h.wait T σ).mpr h')⟩

/-- `Musts::get` of a place that a rule needs. -/
theorem get_got (T : St Z nodes c dp S ms W heap ps) (hroom : 2 * heap.cells.val.length + 2 ≤ Usize.max)
    {p : eval.outcome.Place} {ρ : Place} (hp : PlaceRep nodes heap p ρ)
    (hw : Wait ms ps ρ → AtRow ρ) :
    eval.query.machine.Musts.get ms W p ⦃ r =>
      Got Z nodes c dp S ms W heap ps (· = ρ) (S ρ) r.1 r.2.1 r.2.2 heap ⦄ := by
  refine spec_mono (get_spec T hroom hp hw) ?_
  rintro ⟨r, ms1, W1⟩ ⟨ps1, T1, hs, h⟩
  cases r with
  | Ok ks => exact ⟨ps1, T1, hs, h.1, fun σ hσ => hσ ▸ h.2⟩
  | Err x =>
    cases x with
    | Need q =>
      obtain ⟨rfl, h⟩ := h
      exact ⟨ps1, T1, hs, ρ, rfl, hp, h⟩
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
def LInv (Z : Option Sizes) (nodes : List ir.program.Node) (c : Ctx) (dp : Nat) (S : Place → Set Key)
    (ms : eval.query.machine.Musts) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps σs : List Place) (X : List Place → Set Key) (ms' : eval.query.machine.Musts)
    (W' : eval.query.world.World) (acc : eval.query.machine.KeySet)
    (need : Option eval.query.table.Halt) (j : Nat) : Prop :=
  j ≤ σs.length ∧ match need with
    | none => Got Z nodes c dp S ms W heap ps (· ∈ σs.take j) (X (σs.take j)) (.Ok acc) ms' W' heap
    | some x => Got Z nodes c dp S ms W heap ps (· ∈ σs) (X σs) (.Err x) ms' W' heap

theorem LInv.got {σs : List Place} {X : List Place → Set Key} {ms' : eval.query.machine.Musts}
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

/-- **`Musts::union_of`**: the union of the sets of some places. -/
theorem union_of_spec (T : St Z nodes c dp S ms W heap ps)
    (hroom : 2 * heap.cells.val.length + 2 ≤ Usize.max) {qs : Slice eval.outcome.Place}
    {σs : List Place} (hq : List.Forall₂ (PlaceRep nodes heap) qs.val σs)
    (hw : ∀ σ ∈ σs, Wait ms ps σ → AtRow σ) :
    eval.query.machine.Musts.union_of ms W qs ⦃ r =>
      Got Z nodes c dp S ms W heap ps (· ∈ σs) (Join S σs) r.1 r.2.1 r.2.2 heap ⦄ := by
  have hlen : qs.val.length = σs.length := hq.length_eq
  unfold eval.query.machine.Musts.union_of
  obtain ⟨ks0, he0, hks0⟩ := spec_imp_exists (ks_none_spec heap)
  rw [he0, bind_ok]
  unfold eval.query.machine.Musts.union_of_loop
  refine spec_bind (Pₘ := fun q => match q with
    | (s, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w, pi, v6, kt, v7, acc, need) =>
      ∃ j, LInv Z nodes c dp S ms W heap ps σs (Join S) s { ctx := { program := p, annotations := a, tables := t, request := r }, kind := k, table := pt, finished := v, waiting := v1, prev := v2, changed := b, later := is, made := v3, asked := v4, wanted := v5, runs := i, gives := i1, stack := ns, paths := p1, named := np, met := mm, ways := w, walk_index := pi, walks := v6, globals := kt, global_sets := v7 } acc need j ∧ (need = none → j = σs.length)) ?_ ?_
  · apply loop.spec_decr_nat (measure := fun q => match q with
        | (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, j) =>
          σs.length - j.val)
      (inv := fun q => match q with
        | (s, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w, pi, v6, kt, v7, acc, need, j) =>
          LInv Z nodes c dp S ms W heap ps σs (Join S) s { ctx := { program := p, annotations := a, tables := t, request := r }, kind := k, table := pt, finished := v, waiting := v1, prev := v2, changed := b, later := is, made := v3, asked := v4, wanted := v5, runs := i, gives := i1, stack := ns, paths := p1, named := np, met := mm, ways := w, walk_index := pi, walks := v6, globals := kt, global_sets := v7 } acc need j.val)
    · rintro ⟨s, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w, pi, v6, kt, v7, acc, need, j⟩ h
      dsimp only at h ⊢
      unfold eval.query.machine.Musts.union_of_loop.body
      cases need with
      | some x =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          spec_ok]
        exact ⟨j.val, h, fun h => by cases h⟩
      | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      by_cases hlt : j < Slice.len qs
      · simp only [hlt, ↓reduceIte]
        have hj : j.val < σs.length := by rw [← hlen]; scalar_tac
        obtain ⟨q, hqj, hqr⟩ := forall₂_getElem?_right hq (List.getElem?_eq_getElem hj)
        rw [slice_index_ok hqj, bind_ok]
        obtain ⟨-, ps1, T1, hs1, hk, hav⟩ := h
        refine spec_bind (get_got T1 hroom hqr fun h => hw _ (List.getElem_mem hj)
          ((hs1.wait T _).mp h)) ?_
        rintro ⟨r1, s1, W1⟩ hg
        dsimp only at hg
        simp only [uncurry]
        obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
        have hj1' : j1.val = j.val + 1 := by simpa using hj1v
        cases r1 with
        | Ok ks =>
          obtain ⟨ps2, T2, hs2, hk2, hav2⟩ := hg
          obtain ⟨acc2, ha, hacc⟩ := spec_imp_exists (ks_union_spec hk hk2 hroom)
          simp only [ha, bind_ok, uncurry]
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
          simp only [bind_ok, uncurry]
          rw [hj1, bind_ok, spec_ok]
          refine ⟨⟨by rw [hj1']; omega, ?_⟩, by show σs.length - j1.val < σs.length - j.val; omega⟩
          cases x with
          | Need q' =>
            obtain ⟨ps2, T2, hs2, σ, rfl, h1, h2⟩ := hg
            exact ⟨ps2, T2, hs1.trans hs2, _, List.getElem_mem hj, h1, h2.back T hs1⟩
          | Stop e => exact hg
      · simp only [hlt, ↓reduceIte, spec_ok]
        exact ⟨j.val, h, fun _ => by have := h.1; scalar_tac⟩
    · refine ⟨by simp, ps, T, T.refl, ?_, by simp⟩
      simpa [Join] using hks0
  · rintro ⟨s, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w, pi, v6, kt, v7, acc, need⟩ ⟨j, h, hj⟩
    have := h.got hj
    cases need <;> exact (spec_ok _).mpr this

/-- **`Musts::inter_of`**: the keys in every set of some places. -/
theorem inter_of_spec (T : St Z nodes c dp S ms W heap ps)
    (hroom : 2 * heap.cells.val.length + 2 ≤ Usize.max) {qs : Slice eval.outcome.Place}
    {σs : List Place} (hq : List.Forall₂ (PlaceRep nodes heap) qs.val σs)
    (hw : ∀ σ ∈ σs, Wait ms ps σ → AtRow σ) :
    eval.query.machine.Musts.inter_of ms W qs ⦃ r =>
      Got Z nodes c dp S ms W heap ps (· ∈ σs) (Meet S σs) r.1 r.2.1 r.2.2 heap ⦄ := by
  have hlen : qs.val.length = σs.length := hq.length_eq
  unfold eval.query.machine.Musts.inter_of
  unfold eval.query.machine.Musts.inter_of_loop
  refine spec_bind (Pₘ := fun q => match q with
    | (s, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w, pi, v6, kt, v7, acc, need) =>
      ∃ j, LInv Z nodes c dp S ms W heap ps σs (Meet S) s { ctx := { program := p, annotations := a, tables := t, request := r }, kind := k, table := pt, finished := v, waiting := v1, prev := v2, changed := b, later := is, made := v3, asked := v4, wanted := v5, runs := i, gives := i1, stack := ns, paths := p1, named := np, met := mm, ways := w, walk_index := pi, walks := v6, globals := kt, global_sets := v7 } acc need j ∧ (need = none → j = σs.length)) ?_ ?_
  · apply loop.spec_decr_nat (measure := fun q => match q with
        | (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, j) =>
          σs.length - j.val)
      (inv := fun q => match q with
        | (s, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w, pi, v6, kt, v7, acc, need, j) =>
          LInv Z nodes c dp S ms W heap ps σs (Meet S) s { ctx := { program := p, annotations := a, tables := t, request := r }, kind := k, table := pt, finished := v, waiting := v1, prev := v2, changed := b, later := is, made := v3, asked := v4, wanted := v5, runs := i, gives := i1, stack := ns, paths := p1, named := np, met := mm, ways := w, walk_index := pi, walks := v6, globals := kt, global_sets := v7 } acc need j.val)
    · rintro ⟨s, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w, pi, v6, kt, v7, acc, need, j⟩ h
      dsimp only at h ⊢
      unfold eval.query.machine.Musts.inter_of_loop.body
      cases need with
      | some x =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          spec_ok]
        exact ⟨j.val, h, fun h => by cases h⟩
      | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      by_cases hlt : j < Slice.len qs
      · simp only [hlt, ↓reduceIte]
        have hj : j.val < σs.length := by rw [← hlen]; scalar_tac
        obtain ⟨q, hqj, hqr⟩ := forall₂_getElem?_right hq (List.getElem?_eq_getElem hj)
        rw [slice_index_ok hqj, bind_ok]
        obtain ⟨-, ps1, T1, hs1, hk, hav⟩ := h
        refine spec_bind (get_got T1 hroom hqr fun h => hw _ (List.getElem_mem hj)
          ((hs1.wait T _).mp h)) ?_
        rintro ⟨r1, s1, W1⟩ hg
        dsimp only at hg
        simp only [uncurry]
        obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
        have hj1' : j1.val = j.val + 1 := by simpa using hj1v
        cases r1 with
        | Ok ks =>
          obtain ⟨ps2, T2, hs2, hk2, hav2⟩ := hg
          obtain ⟨acc2, ha, hacc⟩ := spec_imp_exists (ks_inter_spec T.world.wf hk hk2 (by omega))
          simp only [ha, bind_ok, uncurry]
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
          simp only [bind_ok, uncurry]
          rw [hj1, bind_ok, spec_ok]
          refine ⟨⟨by rw [hj1']; omega, ?_⟩, by show σs.length - j1.val < σs.length - j.val; omega⟩
          cases x with
          | Need q' =>
            obtain ⟨ps2, T2, hs2, σ, rfl, h1, h2⟩ := hg
            exact ⟨ps2, T2, hs1.trans hs2, _, List.getElem_mem hj, h1, h2.back T hs1⟩
          | Stop e => exact hg
      · simp only [hlt, ↓reduceIte, spec_ok]
        exact ⟨j.val, h, fun _ => by have := h.1; scalar_tac⟩
    · refine ⟨by simp, ps, T, T.refl, ?_, by simp⟩
      simpa [Meet] using (show KSet heap .All Set.univ from rfl)
  · rintro ⟨s, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w, pi, v6, kt, v7, acc, need⟩ ⟨j, h, hj⟩
    have := h.got hj
    cases need <;> exact (spec_ok _).mpr this

/-- **`Musts::lacking`**: the places of some that have no set. -/
theorem lacking_spec (T : St Z nodes c dp S ms W heap ps)
    (hroom : 2 * heap.cells.val.length + 2 ≤ Usize.max) {qs : Slice eval.outcome.Place}
    {σs : List Place} (hq : List.Forall₂ (PlaceRep nodes heap) qs.val σs)
    (hw : ∀ σ ∈ σs, Wait ms ps σ → AtRow σ) :
    eval.query.machine.Musts.lacking ms W qs ⦃ r => match r.1 with
      | .Ok out => ∃ ps', St Z nodes c dp S r.2.1 r.2.2 heap ps' ∧ Stp nodes ms W heap ps r.2.1 r.2.2 heap ps' ∧
          ∀ q ∈ out.val, Lacks nodes ms ps (· ∈ σs) heap q
      | .Err x => x = .Stop .Index ⦄ := by
  have hlen : qs.val.length = σs.length := hq.length_eq
  have hql : qs.val.length ≤ Usize.max := qs.property
  unfold eval.query.machine.Musts.lacking eval.query.machine.Musts.lacking_loop
  apply loop.spec_decr_nat (measure := fun q => σs.length - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ σs.length ∧ q.2.2.1.val.length ≤ q.2.2.2.val ∧
      ∃ ps', St Z nodes c dp S q.1 q.2.1 heap ps' ∧ Stp nodes ms W heap ps q.1 q.2.1 heap ps' ∧
        ∀ x ∈ q.2.2.1.val, Lacks nodes ms ps (· ∈ σs) heap x)
  · rintro ⟨s, W1, out, j⟩ ⟨hj, hol, ps1, T1, hs1, hout⟩
    dsimp only at hj hol T1 hs1 hout ⊢
    unfold eval.query.machine.Musts.lacking_loop.body
    by_cases hlt : j < Slice.len qs
    · simp only [hlt, ↓reduceIte]
      have hj : j.val < σs.length := by rw [← hlen]; scalar_tac
      obtain ⟨q, hqj, hqr⟩ := forall₂_getElem?_right hq (List.getElem?_eq_getElem hj)
      rw [slice_index_ok hqj, bind_ok]
      refine spec_bind (get_got T1 hroom hqr fun h => hw _ (List.getElem_mem hj)
        ((hs1.wait T _).mp h)) ?_
      rintro ⟨r1, s1, W2⟩ hg
      dsimp only at hg
      simp only [uncurry]
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      cases r1 with
      | Ok ks =>
        obtain ⟨ps2, T2, hs2, -, -⟩ := hg
        simp only []
        rw [hj1, bind_ok, spec_ok]
        dsimp only
        exact ⟨⟨by omega, by omega, ps2, T2, hs1.trans hs2, hout⟩, by omega⟩
      | Err x =>
        cases x with
        | Need q' =>
          obtain ⟨ps2, T2, hs2, σ, rfl, h1, h2⟩ := hg
          simp only []
          obtain ⟨out1, ho1, ho1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec out q' (by omega))
          rw [ho1, bind_ok, hj1, bind_ok, spec_ok]
          dsimp only
          refine ⟨⟨by omega, by rw [ho1v]; simp; omega, ps2, T2, hs1.trans hs2, fun x hx => ?_⟩,
            by omega⟩
          rw [ho1v] at hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hout x hx
          · rw [List.mem_singleton.mp hx]
            exact ⟨_, List.getElem_mem hj, h1, h2.back T hs1⟩
        | Stop e =>
          simp only [spec_ok]
          rw [show e = .Index from hg]
    · simp only [hlt, ↓reduceIte, spec_ok]
      exact ⟨ps1, T1, hs1, hout⟩
  · exact ⟨by simp, by simp, ps, T, T.refl, by simp⟩

/-! ## `choose` -/

/-- A step before what a rule gives. -/
theorem Got.after (T : St Z nodes c dp S ms W heap ps) {ms1 : eval.query.machine.Musts}
    {W1 : eval.query.world.World} {heap1 : eval.heap.Heap} {ps1 : List Place}
    (h : Stp nodes ms W heap ps ms1 W1 heap1 ps1) {N : Place → Prop} {X : Set Key}
    {r : core.result.Result eval.query.machine.KeySet eval.query.table.Halt}
    {ms' : eval.query.machine.Musts} {W' : eval.query.world.World} {heap' : eval.heap.Heap}
    (hg : Got Z nodes c dp S ms1 W1 heap1 ps1 N X r ms' W' heap') :
    Got Z nodes c dp S ms W heap ps N X r ms' W' heap' := by
  cases r with
  | Ok ks =>
    obtain ⟨ps2, T2, h2, h3, h4⟩ := hg
    exact ⟨ps2, T2, h.trans h2, h3, h4⟩
  | Err x =>
    cases x with
    | Need q =>
      obtain ⟨ps2, T2, h2, σ, h3, h4, h5⟩ := hg
      exact ⟨ps2, T2, h.trans h2, σ, h3, h4, h5.back T h⟩
    | Stop s => exact hg

/-- The places that a rule needs, seen as some of more places. -/
theorem Got.err {N N' : Place → Prop} {X X' : Set Key} {x : eval.query.table.Halt}
    {ms' : eval.query.machine.Musts} {W' : eval.query.world.World} {heap' : eval.heap.Heap}
    (hg : Got Z nodes c dp S ms W heap ps N X (.Err x) ms' W' heap') (h : ∀ σ, N σ → N' σ) :
    Got Z nodes c dp S ms W heap ps N' X' (.Err x) ms' W' heap' := by
  cases x with
  | Need q =>
    obtain ⟨ps2, T2, h2, σ, h3, h4⟩ := hg
    exact ⟨ps2, T2, h2, σ, h σ h3, h4⟩
  | Stop s => exact hg

/-- **`Musts::branch_set`**: one branch over the set `R` of the branches after it. -/
theorem branch_set_spec (T : St Z nodes c dp S ms W heap ps)
    (hroom : 2 * heap.cells.val.length + 2 ≤ Usize.max) {frame : Usize} {Φ : Frame}
    {b : ir.program.Branch} {x y : Expr} {rest : eval.query.machine.KeySet} {R : Set Key}
    (hΦ : FrameRep nodes heap frame.val Φ) (hx : ExprRep nodes b.condition.val x)
    (hy : ExprRep nodes b.value.val y) (hrest : KSet heap rest R)
    (hw : ∀ σ, σ = ⟨Φ, x⟩ ∨ σ = ⟨Φ, y⟩ → Wait ms ps σ → AtRow σ) :
    eval.query.machine.Musts.branch_set ms W frame b rest ⦃ r =>
      Got Z nodes c dp S ms W heap ps (fun σ => σ = ⟨Φ, x⟩ ∨ σ = ⟨Φ, y⟩)
        (S ⟨Φ, x⟩ ∪ (S ⟨Φ, y⟩ ∩ R)) r.1 r.2.1 r.2.2 heap ⦄ := by
  unfold eval.query.machine.Musts.branch_set
  refine spec_bind (get_got T hroom (ρ := ⟨Φ, x⟩) ⟨hΦ, hx⟩ (hw _ (Or.inl rfl))) ?_
  rintro ⟨r1, s1, W1⟩ hg1
  dsimp only at hg1
  simp only [uncurry]
  cases r1 with
  | Err z =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact hg1.err fun σ h => Or.inl h
  | Ok k1 =>
  obtain ⟨ps1, T1, hs1, hk1, hav1⟩ := hg1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine spec_bind (get_got T1 hroom (ρ := ⟨Φ, y⟩) ⟨hΦ, hy⟩
    fun h => hw _ (Or.inr rfl) ((hs1.wait T _).mp h)) ?_
  rintro ⟨r2, s2, W2⟩ hg2
  dsimp only at hg2
  simp only [uncurry]
  cases r2 with
  | Err z =>
    simp only [bind_ok, from_halt, spec_ok]
    exact (hg2.after T hs1).err fun σ h => Or.inr h
  | Ok k2 =>
  obtain ⟨ps2, T2, hs2, hk2, hav2⟩ := hg2
  simp only [bind_ok]
  refine spec_bind (ks_inter_spec T.world.wf hk2 hrest (by omega)) ?_
  intro k3 hk3
  refine spec_bind (ks_union_spec hk1 hk3 hroom) ?_
  intro k4 hk4
  rw [spec_ok]
  refine ⟨ps2, T2, hs1.trans hs2, hk4, fun σ hσ => ?_⟩
  rcases hσ with hσ | hσ
  · exact (hav1 σ hσ).step T1 hs2
  · exact hav2 σ hσ

theorem branches_get {bs : List ir.program.Branch} {bl : List (Expr × Expr)}
    (h : BranchesRep nodes bs bl) : ∀ {i : Nat} {b : ir.program.Branch}, bs[i]? = some b →
      ∃ x y, bl[i]? = some (x, y) ∧ ExprRep nodes b.condition.val x ∧ ExprRep nodes b.value.val y := by
  induction bs generalizing bl with
  | nil => intro i b hb; simp at hb
  | cons a bs ih =>
    cases h with
    | @cons _ _ x y rest hc hv hr =>
      intro i b hb
      cases i with
      | zero => simp at hb; subst hb; exact ⟨x, y, rfl, hc, hv⟩
      | succ i => exact ih hr (by simpa using hb)

theorem branches_length {bs : List ir.program.Branch} {bl : List (Expr × Expr)}
    (h : BranchesRep nodes bs bl) : bs.length = bl.length := by
  induction bs generalizing bl with
  | nil => cases h; rfl
  | cons a bs ih => cases h with | cons _ _ hr => simp [ih hr]

/-- The places of the branches `bl` in the frame `Φ`. -/
def InBranch (Φ : Frame) (bl : List (Expr × Expr)) (σ : Place) : Prop :=
  ∃ b ∈ bl, σ = ⟨Φ, b.1⟩ ∨ σ = ⟨Φ, b.2⟩

/-- The rule of `choose` over the first branches, the first of them last (`chooseSet_reverse`). -/
def foldBranches (S : Place → Set Key) (Φ : Frame) (bl : List (Expr × Expr)) (X : Set Key) : Set Key :=
  bl.foldl (fun v b => S ⟨Φ, b.1⟩ ∪ (S ⟨Φ, b.2⟩ ∩ v)) X

/-- **`Musts::choose_set`**. -/
theorem choose_set_spec (T : St Z nodes c dp S ms W heap ps)
    (hroom : 2 * heap.cells.val.length + 2 ≤ Usize.max) {frame d : Usize} {Φ : Frame} {x : Expr}
    {bs : Slice ir.program.Branch} {bl : List (Expr × Expr)}
    (hΦ : FrameRep nodes heap frame.val Φ) (hd : ExprRep nodes d.val x)
    (hb : BranchesRep nodes bs.val bl)
    (hw : ∀ σ, σ = ⟨Φ, x⟩ ∨ InBranch Φ bl σ → Wait ms ps σ → AtRow σ) :
    eval.query.machine.Musts.choose_set ms W frame d bs ⦃ r =>
      Got Z nodes c dp S ms W heap ps (fun σ => σ = ⟨Φ, x⟩ ∨ InBranch Φ bl σ)
        (chooseSet S Φ bl.reverse x) r.1 r.2.1 r.2.2 heap ⦄ := by
  have hlen : bs.val.length = bl.length := branches_length hb
  rw [chooseSet_reverse]
  change eval.query.machine.Musts.choose_set ms W frame d bs ⦃ r => Got Z nodes c dp S ms W heap ps _
    (foldBranches S Φ bl (S ⟨Φ, x⟩)) r.1 r.2.1 r.2.2 heap ⦄
  unfold eval.query.machine.Musts.choose_set
  refine spec_bind (get_got T hroom (ρ := ⟨Φ, x⟩) ⟨hΦ, hd⟩ (hw _ (Or.inl rfl))) ?_
  rintro ⟨r1, s1, W1⟩ hg1
  dsimp only at hg1
  simp only [uncurry]
  cases r1 with
  | Err z =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact hg1.err fun σ h => Or.inl h
  | Ok k1 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  unfold eval.query.machine.Musts.choose_set_loop
  let Inv : eval.query.machine.Musts → eval.query.world.World → eval.query.machine.KeySet →
      Option eval.query.table.Halt → Nat → Prop := fun s W' v need j =>
    j ≤ bl.length ∧ match need with
      | none => Got Z nodes c dp S ms W heap ps (fun σ => σ = ⟨Φ, x⟩ ∨ InBranch Φ (bl.take j) σ)
          (foldBranches S Φ (bl.take j) (S ⟨Φ, x⟩)) (.Ok v) s W' heap
      | some z => Got Z nodes c dp S ms W heap ps (fun σ => σ = ⟨Φ, x⟩ ∨ InBranch Φ bl σ)
          (foldBranches S Φ bl (S ⟨Φ, x⟩)) (.Err z) s W' heap
  refine spec_bind (Pₘ := fun q => match q with
    | (s, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w, pi, v6, kt, v7, acc, need) =>
      ∃ j, Inv s { ctx := { program := p, annotations := a, tables := t, request := r }, kind := k, table := pt, finished := v, waiting := v1, prev := v2, changed := b, later := is, made := v3, asked := v4, wanted := v5, runs := i, gives := i1, stack := ns, paths := p1, named := np, met := mm, ways := w, walk_index := pi, walks := v6, globals := kt, global_sets := v7 } acc need j ∧ (need = none → j = bl.length)) ?_ ?_
  · apply loop.spec_decr_nat (measure := fun q => bl.length - q.2.2.2.2.val)
      (inv := fun q => Inv q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.val)
    · rintro ⟨s, W2, acc, need, j⟩ h
      dsimp only at h ⊢
      unfold eval.query.machine.Musts.choose_set_loop.body
      cases need with
      | some z =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          spec_ok]
        exact ⟨j.val, h, fun h => by cases h⟩
      | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      by_cases hlt : j < Slice.len bs
      · simp only [hlt, ↓reduceIte]
        have hjb : j.val < bs.val.length := by scalar_tac
        have hj : j.val < bl.length := by omega
        have hbj := List.getElem?_eq_getElem hjb
        obtain ⟨y, z, hyz, hy, hz⟩ := branches_get hb hbj
        have hyz' : bl[j.val] = (y, z) := (List.getElem?_eq_some_iff.mp hyz).2
        have hm : (y, z) ∈ bl := List.mem_of_getElem? hyz
        rw [slice_index_ok hbj, bind_ok]
        obtain ⟨-, ps2, T2, hs2, hk, hav⟩ := h
        refine spec_bind (branch_set_spec T2 hroom hΦ hy hz hk fun σ hσ h => hw σ
          (Or.inr ⟨_, hm, hσ⟩) ((hs2.wait T _).mp h)) ?_
        rintro ⟨r3, s3, W3⟩ hg
        dsimp only at hg
        simp only [uncurry]
        obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
        have hj1' : j1.val = j.val + 1 := by simpa using hj1v
        cases r3 with
        | Ok ks =>
          obtain ⟨ps3, T3, hs3, hk3, hav3⟩ := hg
          simp only [bind_ok, uncurry]
          rw [hj1, bind_ok, spec_ok]
          have htk : bl.take j1.val = bl.take j.val ++ [(y, z)] := by
            rw [hj1', List.take_succ_eq_append_getElem hj, hyz']
          refine ⟨⟨by rw [hj1']; omega, ps3, T3, hs2.trans hs3, ?_, ?_⟩, by dsimp only; omega⟩
          · rw [htk, foldBranches, List.foldl_append]
            exact hk3
          · rintro σ (hσ | ⟨b, hb, hσ⟩)
            · exact (hav σ (Or.inl hσ)).step T2 hs3
            · rw [htk] at hb
              rcases List.mem_append.mp hb with hb | hb
              · exact (hav σ (Or.inr ⟨b, hb, hσ⟩)).step T2 hs3
              · rw [List.mem_singleton.mp hb] at hσ
                exact hav3 σ hσ
        | Err z' =>
          simp only [bind_ok, uncurry]
          rw [hj1, bind_ok, spec_ok]
          exact ⟨⟨by rw [hj1']; omega, (hg.after T hs2).err fun σ hσ => Or.inr ⟨_, hm, hσ⟩⟩,
            by dsimp only; omega⟩
      · simp only [hlt, ↓reduceIte, spec_ok]
        exact ⟨j.val, h, fun _ => by have := h.1; scalar_tac⟩
    · obtain ⟨ps1, T1, hs1, hk1, hav1⟩ := hg1
      refine ⟨by simp, ps1, T1, hs1, by simpa [foldBranches] using hk1, ?_⟩
      rintro σ (h | ⟨b, hb, -⟩)
      · exact hav1 σ h
      · simp at hb
  · rintro ⟨s, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w, pi, v6, kt, v7, acc, need⟩ ⟨j, h, hj⟩
    cases need with
    | none =>
      have h2 := h.2
      simp only at h2
      rw [hj rfl, List.take_length] at h2
      exact (spec_ok _).mpr h2
    | some z => exact (spec_ok _).mpr h.2

/-! ## The members of the instances of a record -/

/-- The invariant of the loop of `insts_of` over the instance values `is` of the parts. -/
def InstsInv (nodes : List ir.program.Node) (heap : eval.heap.Heap) (items : List Usize)
    (Js : List Instance) (x : alloc.vec.Vec Usize × Usize) : Prop :=
  x.2.val ≤ items.length ∧
    List.Forall₂ (fun (y : Usize) J => InstanceRep nodes heap y.val J) x.1.val (Js.take x.2.val)

theorem insts_loop_spec {heap : eval.heap.Heap} {p : eval.query.table.Parts} {Js : List Instance}
    (hJ : List.Forall₂ (fun (i : Usize) j => ValueRep nodes heap i.val (.inst j)) p.insts.items.val
      Js)
    (x : alloc.vec.Vec Usize × Usize) (hx : InstsInv nodes heap p.insts.items.val Js x) :
    loop (fun (out1, i1) => eval.query.machine.insts_of_loop0.body heap p out1 i1) x
      ⦃ r => List.Forall₂ (fun (y : Usize) J => InstanceRep nodes heap y.val J) r.val Js ⦄ := by
  have hlen : p.insts.items.val.length = Js.length := hJ.length_eq
  apply loop.spec_decr_nat (measure := fun q => p.insts.items.val.length - q.2.val)
    (inv := InstsInv nodes heap p.insts.items.val Js)
  · rintro ⟨out, i⟩ ⟨hi, hout⟩
    dsimp only at hi hout ⊢
    unfold eval.query.machine.insts_of_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len p.insts.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < p.insts.items.val.length := by scalar_tac
      obtain ⟨v, J, hv, hJv, hvJ⟩ := forall₂_getElem?_both hJ (i := i.val) hlt'
      rw [vec_index_ok hv, bind_ok]
      obtain ⟨k, hk, hkJ⟩ := spec_imp_exists (kd_instance_of_value_inst heap v J hvJ)
      obtain ⟨k', rfl, hkI⟩ := hkJ
      rw [hk, bind_ok]
      simp only []
      have hol : out.val.length = i.val := by
        have := hout.length_eq
        rw [List.length_take] at this
        omega
      obtain ⟨out1, ho1, ho1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec out k'
        (by have := alloc.vec.Vec.len_ineq p.insts.items; omega))
      rw [ho1, bind_ok]
      obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok (x := i) (y := 1#usize)
        (by simp; scalar_tac)
      rw [hi3, bind_ok, spec_ok]
      have hi3' : i3.val = i.val + 1 := by simpa using hi3v
      dsimp only
      refine ⟨⟨by show i3.val ≤ _; omega, ?_⟩, by omega⟩
      rw [ho1v, hi3', List.take_add_one, hJv]
      exact List.rel_append hout (List.Forall₂.cons hkI List.Forall₂.nil)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : i.val = Js.length := by
        have : p.insts.items.val.length ≤ i.val := by scalar_tac
        omega
      rw [hie, List.take_length] at hout
      exact hout
  · exact hx

/-- **`insts_of`** of the rep of a record: its instances, as those of the model. -/
theorem insts_of_spec {heap : eval.heap.Heap} {r : eval.query.table.Rep} {a : ARep}
    (h : RepRep nodes heap r a) :
    eval.query.machine.insts_of heap r ⦃ js =>
      List.Forall₂ (fun (y : Usize) J => InstanceRep nodes heap y.val J) js.val a.parts.insts ⦄ := by
  unfold eval.query.machine.insts_of
  cases r with
  | Top p =>
    cases a with
    | top q =>
      obtain ⟨-, ⟨is, ⟨his, -⟩, hJ⟩, -⟩ := (h : PartsRep nodes heap p q)
      have hJ' : List.Forall₂ (fun (i : Usize) j => ValueRep nodes heap i.val (.inst j))
          p.insts.items.val q.insts := by
        rw [← his] at hJ
        exact List.forall₂_map_left_iff.mp hJ
      unfold eval.query.machine.insts_of_loop0
      exact insts_loop_spec hJ' _ ⟨by simp, by simp⟩
    | single _ => exact absurd h (by simp [RepRep])
    | plain _ _ => exact absurd h (by simp [RepRep])
  | Single v =>
    cases a with
    | single _ => simp [ARep.parts, AParts.empty]
    | top _ => exact absurd h (by simp [RepRep])
    | plain _ _ => exact absurd h (by simp [RepRep])
  | Plain f p =>
    cases a with
    | plain g q =>
      obtain ⟨-, -, ⟨is, ⟨his, -⟩, hJ⟩, -⟩ := (h : f = g ∧ PartsRep nodes heap p q)
      have hJ' : List.Forall₂ (fun (i : Usize) j => ValueRep nodes heap i.val (.inst j))
          p.insts.items.val q.insts := by
        rw [← his] at hJ
        exact List.forall₂_map_left_iff.mp hJ
      unfold eval.query.machine.insts_of_loop1
      have e : (fun (x : alloc.vec.Vec Usize × Usize) =>
          eval.query.machine.insts_of_loop1.body heap p x.1 x.2) =
          (fun x => eval.query.machine.insts_of_loop0.body heap p x.1 x.2) := rfl
      exact insts_loop_spec hJ' _ ⟨by simp, by simp⟩
    | single _ => exact absurd h (by simp [RepRep])
    | top _ => exact absurd h (by simp [RepRep])

/-- The member `l` of the instance `J` is the place `ρ`. -/
def MemberAt (P : Program) (l : Nat) (J : Instance) (ρ : Place) : Prop :=
  ∃ D m, P.definitions[J.definition]? = some D ∧ D.member l = some m ∧ ρ = ⟨J.frame l, m.expr⟩

/-- **`add_member`**: the place of a member of an instance joins the places. -/
theorem add_member_spec (hW : WState Z nodes c dp W heap ps) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    {out : alloc.vec.Vec eval.outcome.Place} {ρs : List Place}
    (hρ : List.Forall₂ (PlaceRep nodes heap) out.val ρs) (hout : out.val.length < Usize.max)
    {j l : Usize} {J : Instance} {ln : Nat} (hJ : InstanceRep nodes heap j.val J) (hl : NatRep l ln) :
    eval.query.machine.add_member W.ctx heap out j l ⦃ r => HeapExtends heap r.1 ∧ WfHeap nodes r.1 ∧
      CellsSmall r.1 ∧ r.2.val.length ≤ out.val.length + 1 ∧
      ∃ σs, List.Forall₂ (PlaceRep nodes r.1) r.2.val σs ∧
        ∀ ρ, ρ ∈ σs ↔ ρ ∈ ρs ∨ MemberAt c.prog ln J ρ ⦄ := by
  have hca := hW.env.agree
  have hN := hW.nodesEq
  unfold eval.query.machine.add_member
  refine spec_bind (gv_instance_definition hJ) ?_
  intro d hd
  refine spec_bind (given_member hca.prog hca.tables d l) ?_
  intro o ho
  rw [hd.1, hl.1] at ho
  have none' : (∀ ρ, ¬ MemberAt c.prog ln J ρ) →
      (ok (heap, out) : Result (eval.heap.Heap × alloc.vec.Vec eval.outcome.Place)) ⦃ r =>
        HeapExtends heap r.1 ∧ WfHeap nodes r.1 ∧ CellsSmall r.1 ∧
        r.2.val.length ≤ out.val.length + 1 ∧ ∃ σs, List.Forall₂ (PlaceRep nodes r.1) r.2.val σs ∧
          ∀ ρ, ρ ∈ σs ↔ ρ ∈ ρs ∨ MemberAt c.prog ln J ρ ⦄ := fun h =>
    (spec_ok _).mpr ⟨heapExtends_refl _, hW.wf, hW.small, Nat.le_succ _, ρs, hρ,
      fun ρ => (or_iff_left (h ρ)).symm⟩
  cases hD : c.prog.definitions[J.definition]? with
  | none =>
    rw [show (bare c).prog.definitions[J.definition]? = _ from hD] at ho
    dsimp only at ho
    subst ho
    exact none' fun ρ ⟨D, m, h, _⟩ => by rw [hD] at h; cases h
  | some D =>
  rw [show (bare c).prog.definitions[J.definition]? = _ from hD] at ho
  dsimp only at ho
  cases hm : D.member ln with
  | none =>
    rw [hm] at ho
    dsimp only at ho
    subst ho
    exact none' fun ρ ⟨D', m, h, h', _⟩ => by
      rw [hD] at h; cases h; rw [hm] at h'; cases h'
  | some m =>
  rw [hm] at ho
  obtain ⟨mr, rfl, hmr⟩ := ho
  simp only []
  refine spec_bind (Machine.member_place_spec (Machine.gvInternAt_of hW.exprs) hW.wf hroom hW.small
    hJ hl (by rw [← hN]; exact hmr.2.2.2)) ?_
  rintro ⟨q, heap1⟩ ⟨hext, -, hwf1, hsm1, hq⟩
  dsimp only at hext hwf1 hsm1 hq
  obtain ⟨out1, ho1, ho1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec out q hout)
  simp only [uncurry, ho1, bind_ok, spec_ok]
  refine ⟨hext, hwf1, hsm1, by rw [ho1v]; simp, _, by
    rw [ho1v]
    exact List.rel_append (hρ.imp fun _ _ h => heapExtends_place hext h) (.cons hq .nil), fun ρ' => ?_⟩
  rw [List.mem_append, List.mem_singleton]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨D, m, hD, hm, rfl⟩
  · rintro ⟨D', m', h, h', rfl⟩
    rw [hD] at h; cases h; rw [hm] at h'; cases h'; rfl

/-- **`member_places`**: the places of a member of some instances. -/
theorem member_places_spec (hW : WState Z nodes c dp W heap ps) {js : Slice Usize} {l : Usize} {ln : Nat}
    {Js : List Instance} (hjs : List.Forall₂ (fun (y : Usize) J => InstanceRep nodes heap y.val J) js.val Js)
    (hl : NatRep l ln) :
    eval.query.machine.member_places W.ctx heap js l ⦃ r => match r.1 with
      | .Ok out => HeapExtends heap r.2 ∧ WfHeap nodes r.2 ∧ CellsSmall r.2 ∧
          ∃ ρs, List.Forall₂ (PlaceRep nodes r.2) out.val ρs ∧
            ∀ ρ, ρ ∈ ρs ↔ ∃ J ∈ Js, MemberAt c.prog ln J ρ
      | .Err x => x = .Stop .Index ⦄ := by
  have hlen : js.val.length = Js.length := hjs.length_eq
  have hjl : js.val.length ≤ Usize.max := js.property
  unfold eval.query.machine.member_places eval.query.machine.member_places_loop
  apply loop.spec_decr_nat (measure := fun q => Js.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ Js.length ∧ q.2.1.val.length ≤ q.2.2.val ∧ HeapExtends heap q.1 ∧
      WfHeap nodes q.1 ∧ CellsSmall q.1 ∧ ∃ ρs, List.Forall₂ (PlaceRep nodes q.1) q.2.1.val ρs ∧
        ∀ ρ, ρ ∈ ρs ↔ ∃ J ∈ Js.take q.2.2.val, MemberAt c.prog ln J ρ)
  · rintro ⟨h1, out, j⟩ ⟨hj, hol, hext, hwf1, hsm1, ρs, hρ, hmem⟩
    dsimp only at hj hol hext hwf1 hsm1 hρ hmem ⊢
    unfold eval.query.machine.member_places_loop.body
    by_cases hlt : j < Slice.len js
    · simp only [hlt, ↓reduceIte]
      have hj' : j.val < Js.length := by rw [← hlen]; scalar_tac
      refine spec_bind (table_room_spec _) ?_
      intro r0 hr0
      cases r0 with
      | Err z =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
        exact hr0
      | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have hr0' : h1.cells.val.length ≤ Usize.max / 8 := by simpa using hr0
      have hbig := usize_big
      obtain ⟨u, hu, hJ⟩ := forall₂_getElem?_right hjs (List.getElem?_eq_getElem hj')
      rw [slice_index_ok hu, bind_ok]
      have hW1 := (hW.grow hext hwf1 hsm1).1
      refine spec_bind (add_member_spec hW1 (by omega) hρ (by omega)
        (heapExtends_instance hext hJ) hl) ?_
      rintro ⟨h2, out1⟩ ⟨hext2, hwf2, hsm2, ho1, σs, hσ, hmem2⟩
      dsimp only at hext2 hwf2 hsm2 ho1 hσ hmem2
      simp only [uncurry]
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      have htk : Js.take j1.val = Js.take j.val ++ [Js[j.val]] := by
        rw [hj1', List.take_succ_eq_append_getElem hj']
      rw [hj1, bind_ok, spec_ok]
      dsimp only
      refine ⟨⟨by omega, by omega, heapExtends_trans hext hext2, hwf2, hsm2, σs, hσ, fun ρ => ?_⟩,
        by omega⟩
      rw [hmem2 ρ, hmem ρ, htk]
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : j.val = Js.length := by scalar_tac
      rw [this, List.take_length] at hmem
      exact ⟨hext, hwf1, hsm1, ρs, hρ, hmem⟩
  · exact ⟨by simp, by simp, heapExtends_refl _, hW.wf, hW.small, [], by simp, by simp⟩

end Lemma.Link.MustLoop
