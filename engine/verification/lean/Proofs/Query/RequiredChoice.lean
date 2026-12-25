module
public import Proofs.Query.RequiredFolds

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.RequiredLoop

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Link.Lists
open Lemma.Ir.RequiredRule Lemma.Ir.Possible

variable {Z : Option Sizes} {nodes : List ir.program.Node} {c : Ctx} {dp : Option Nat} {S : Place → Set Key}
  {ms : eval.query.machine.Requireds} {W : eval.query.world.World} {heap : eval.heap.Heap}
  {ps : List Place}

open plan.occurrences.Direct.Insts

/-- **`Requireds::lacking`**: the places of some that have no set. -/
theorem lacking_spec (T : St Z nodes c dp S ms W heap ps)
    (hroom : 2 * heap.cells.val.length + 2 ≤ Usize.max) {qs : Slice eval.outcome.Place}
    {σs : List Place} (hq : List.Forall₂ (PlaceRep nodes heap) qs.val σs)
    (hw : ∀ σ ∈ σs, Wait ms ps σ → AtRow σ) :
    eval.query.machine.Requireds.try_lacking Lemma_irEvalQueryMachineRequiredBuffer ms W qs () ⦃ r => match r.1 with
      | .Ok out => ∃ ps', St Z nodes c dp S r.2.1 r.2.2.1 heap ps' ∧ Stp nodes ms W heap ps r.2.1 r.2.2.1 heap ps' ∧
          ∀ q ∈ out.val, Lacks nodes ms ps (· ∈ σs) heap q
      | .Err x => x = .Stop .Index ⦄ := by
  have hlen : qs.val.length = σs.length := hq.length_eq
  have hql : qs.val.length ≤ Usize.max := qs.property
  unfold eval.query.machine.Requireds.try_lacking eval.query.machine.Requireds.try_lacking_loop
  refine spec_bind (Pₘ := fun r => match r.1 with
      | .Ok out => ∃ ps', St Z nodes c dp S r.2.1 W heap ps' ∧ Stp nodes ms W heap ps r.2.1 W heap ps' ∧
          ∀ q ∈ out.val, Lacks nodes ms ps (· ∈ σs) heap q
      | .Err x => x = .Stop .Index) ?_ ?_
  · apply loop.spec_decr_nat (measure := fun q => σs.length - q.2.2.2.val)
      (inv := fun q => q.2.2.2.val ≤ σs.length ∧ q.2.2.1.val.length ≤ q.2.2.2.val ∧
        ∃ ps', St Z nodes c dp S q.1 W heap ps' ∧ Stp nodes ms W heap ps q.1 W heap ps' ∧
          ∀ x ∈ q.2.2.1.val, Lacks nodes ms ps (· ∈ σs) heap x)
    · rintro ⟨s, ⟨⟩, out, j⟩ ⟨hj, hol, ps1, T1, hs1, hout⟩
      dsimp only at hj hol T1 hs1 hout ⊢
      unfold eval.query.machine.Requireds.try_lacking_loop.body
      by_cases hlt : j < Slice.len qs
      · simp only [hlt, ↓reduceIte]
        have hj : j.val < σs.length := by rw [← hlen]; scalar_tac
        obtain ⟨q, hqj, hqr⟩ := Lemma.Link.forall₂_getElem?' hq (List.getElem?_eq_getElem hj)
        rw [slice_index_ok hqj, bind_ok]
        refine spec_bind (get_got T1 hroom hqr fun h => hw _ (List.getElem_mem hj)
          ((hs1.wait T _).mp h)) ?_
        rintro ⟨r1, s1, ⟨⟩⟩ hg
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
            have store : Lemma_irPlanTypingSlot.store () out q' = ok (.Ok (),(),out1) := by
              simp only [Lemma_irPlanTypingSlot.store,ho1,bind_ok]
            simp only [store,uncurry,bind_ok,eval.query.astep.lists.allocated,
              core.result.Result.Insts.CoreOpsTry.branch,hj1,spec_ok]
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
  · rintro ⟨r,t,⟨⟩⟩ post
    exact (spec_ok _).mpr post

/-! ## `choose` -/

/-- A step before what a rule gives. -/
theorem Got.after (T : St Z nodes c dp S ms W heap ps) {ms1 : eval.query.machine.Requireds}
    {W1 : eval.query.world.World} {heap1 : eval.heap.Heap} {ps1 : List Place}
    (h : Stp nodes ms W heap ps ms1 W1 heap1 ps1) {N : Place → Prop} {X : Set Key}
    {r : core.result.Result eval.query.machine.KeySet eval.query.table.Halt}
    {ms' : eval.query.machine.Requireds} {W' : eval.query.world.World} {heap' : eval.heap.Heap}
    (hg : Got Z nodes c dp S ms1 W1 heap1 ps1 N X r ms' W' heap') :
    Got Z nodes c dp S ms W heap ps N X r ms' W' heap' := by
  cases r with
  | Ok ks =>
    obtain ⟨ps2, T2, h2, h3, h4⟩ := hg
    rw [h.requireds.mode] at h3
    exact ⟨ps2, T2, h.trans h2, h3, h4⟩
  | Err x =>
    cases x with
    | Need q =>
      obtain ⟨ps2, T2, h2, σ, h3, h4, h5⟩ := hg
      exact ⟨ps2, T2, h.trans h2, σ, h3, h4, h5.back T h⟩
    | Stop s => exact hg

/-- The places that a rule needs, seen as some of more places. -/
theorem Got.err {N N' : Place → Prop} {X X' : Set Key} {x : eval.query.table.Halt}
    {ms' : eval.query.machine.Requireds} {W' : eval.query.world.World} {heap' : eval.heap.Heap}
    (hg : Got Z nodes c dp S ms W heap ps N X (.Err x) ms' W' heap') (h : ∀ σ, N σ → N' σ) :
    Got Z nodes c dp S ms W heap ps N' X' (.Err x) ms' W' heap' := by
  cases x with
  | Need q =>
    obtain ⟨ps2, T2, h2, σ, h3, h4⟩ := hg
    exact ⟨ps2, T2, h2, σ, h σ h3, h4⟩
  | Stop s => exact hg

/-- **`Requireds::branch_set`**: one branch over the set `R` of the branches after it. -/
theorem branch_set_spec (T : St Z nodes c dp S ms W heap ps)
    (hroom : 2 * heap.cells.val.length + 2 ≤ Usize.max) {frame : Usize} {Φ : Frame}
    {b : ir.program.Branch} {x y : Expr} {rest : eval.query.machine.KeySet} {R : Set Key}
    (hΦ : FrameRep nodes heap frame.val Φ) (hx : ExprRep nodes b.condition.val x)
    (hy : ExprRep nodes b.value.val y) (hrest : Tracks ms.collect_keys heap rest R)
    (hw : ∀ σ, σ = ⟨Φ, x⟩ ∨ σ = ⟨Φ, y⟩ → Wait ms ps σ → AtRow σ) :
    eval.query.machine.Requireds.try_branch_set Lemma_irEvalQueryMachineRequiredBuffer ms W frame b rest () ⦃ r =>
      Got Z nodes c dp S ms W heap ps (fun σ => σ = ⟨Φ, x⟩ ∨ σ = ⟨Φ, y⟩)
        (S ⟨Φ, x⟩ ∪ (S ⟨Φ, y⟩ ∩ R)) r.1 r.2.1 r.2.2.1 heap ⦄ := by
  unfold eval.query.machine.Requireds.try_branch_set
  refine spec_bind (get_got T hroom (ρ := ⟨Φ, x⟩) ⟨hΦ, hx⟩ (hw _ (Or.inl rfl))) ?_
  rintro ⟨r1, s1, ⟨⟩⟩ hg1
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
  rintro ⟨r2, s2, ⟨⟩⟩ hg2
  dsimp only at hg2
  simp only [uncurry]
  cases r2 with
  | Err z =>
    simp only [bind_ok, from_halt, spec_ok]
    exact (hg2.after T hs1).err fun σ h => Or.inr h
  | Ok k2 =>
  obtain ⟨ps2, T2, hs2, hk2, hav2⟩ := hg2
  rw [hs1.requireds.mode] at hk2
  simp only [bind_ok]
  refine spec_bind (try_inter_spec T.world.wf hk2 hrest (by omega)) ?_
  rintro ⟨r3,⟨⟩⟩ ⟨k3,h3,hk3⟩
  dsimp only at h3
  subst r3
  simp only [uncurry,eval.query.astep.lists.allocated,bind_ok]
  refine spec_bind (try_union_spec hk1 hk3 hroom) ?_
  rintro ⟨r4,⟨⟩⟩ ⟨k4,h4,hk4⟩
  dsimp only at h4
  subst r4
  simp only [uncurry,bind_ok,spec_ok]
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

/-- The places of the branches `bl` in the frame `Φ`. -/
def InBranch (Φ : Frame) (bl : List (Expr × Expr)) (σ : Place) : Prop :=
  ∃ b ∈ bl, σ = ⟨Φ, b.1⟩ ∨ σ = ⟨Φ, b.2⟩

/-- The rule of `choose` over the first branches, the first of them last (`chooseSet_reverse`). -/
def foldBranches (S : Place → Set Key) (Φ : Frame) (bl : List (Expr × Expr)) (X : Set Key) : Set Key :=
  bl.foldl (fun v b => S ⟨Φ, b.1⟩ ∪ (S ⟨Φ, b.2⟩ ∩ v)) X

/-- **`Requireds::choose_set`**. -/
theorem choose_set_spec (T : St Z nodes c dp S ms W heap ps)
    (hroom : 2 * heap.cells.val.length + 2 ≤ Usize.max) {frame d : Usize} {Φ : Frame} {x : Expr}
    {bs : Slice ir.program.Branch} {bl : List (Expr × Expr)}
    (hΦ : FrameRep nodes heap frame.val Φ) (hd : ExprRep nodes d.val x)
    (hb : BranchesRep nodes bs.val bl)
    (hw : ∀ σ, σ = ⟨Φ, x⟩ ∨ InBranch Φ bl σ → Wait ms ps σ → AtRow σ) :
    eval.query.machine.Requireds.try_choose_set Lemma_irEvalQueryMachineRequiredBuffer ms W frame d bs () ⦃ r =>
      Got Z nodes c dp S ms W heap ps (fun σ => σ = ⟨Φ, x⟩ ∨ InBranch Φ bl σ)
        (chooseSet S Φ bl.reverse x) r.1 r.2.1 r.2.2.1 heap ⦄ := by
  have hlen : bs.val.length = bl.length := Lemma.Link.s1_branches_length hb
  rw [chooseSet_reverse]
  change eval.query.machine.Requireds.try_choose_set Lemma_irEvalQueryMachineRequiredBuffer ms W frame d bs () ⦃ r => Got Z nodes c dp S ms W heap ps _
    (foldBranches S Φ bl (S ⟨Φ, x⟩)) r.1 r.2.1 r.2.2.1 heap ⦄
  unfold eval.query.machine.Requireds.try_choose_set
  refine spec_bind (get_got T hroom (ρ := ⟨Φ, x⟩) ⟨hΦ, hd⟩ (hw _ (Or.inl rfl))) ?_
  rintro ⟨r1, s1, ⟨⟩⟩ hg1
  dsimp only at hg1
  simp only [uncurry]
  cases r1 with
  | Err z =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact hg1.err fun σ h => Or.inl h
  | Ok k1 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  unfold eval.query.machine.Requireds.try_choose_set_loop
  let Inv : eval.query.machine.Requireds → eval.query.world.World → eval.query.machine.KeySet →
      Option eval.query.table.Halt → Nat → Prop := fun s W' v need j =>
    j ≤ bl.length ∧ match need with
      | none => Got Z nodes c dp S ms W heap ps (fun σ => σ = ⟨Φ, x⟩ ∨ InBranch Φ (bl.take j) σ)
          (foldBranches S Φ (bl.take j) (S ⟨Φ, x⟩)) (.Ok v) s W' heap
      | some z => Got Z nodes c dp S ms W heap ps (fun σ => σ = ⟨Φ, x⟩ ∨ InBranch Φ bl σ)
          (foldBranches S Φ bl (S ⟨Φ, x⟩)) (.Err z) s W' heap
  refine spec_bind (Pₘ := fun q => match q with
    | (s, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w, pi, v6, kt, v7, ⟨⟩, acc, need) =>
      ∃ j, Inv s { ctx := { program := p, annotations := a, tables := t, request := r }, kind := k, table := pt, finished := v, waiting := v1, prev := v2, changed := b, later := is, made := v3, asked := v4, wanted := v5, runs := i, gives := i1, stack := ns, paths := p1, named := np, met := mm, ways := w, walk_index := pi, walks := v6, globals := kt, global_sets := v7 } acc need j ∧ (need = none → j = bl.length)) ?_ ?_
  · apply loop.spec_decr_nat (measure := fun q => match q with
      | (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, j) => bl.length - j.val)
      (inv := fun q => match q with
        | (s, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w, pi, v6, kt, v7, ⟨⟩, acc, need, j) => Inv s { ctx := { program := p, annotations := a, tables := t, request := r }, kind := k, table := pt, finished := v, waiting := v1, prev := v2, changed := b, later := is, made := v3, asked := v4, wanted := v5, runs := i, gives := i1, stack := ns, paths := p1, named := np, met := mm, ways := w, walk_index := pi, walks := v6, globals := kt, global_sets := v7 } acc need j.val)
    · rintro ⟨s, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w, pi, v6, kt, v7, ⟨⟩, acc, need, j⟩ h
      dsimp only at h ⊢
      unfold eval.query.machine.Requireds.try_choose_set_loop.body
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
        rw [← hs2.requireds.mode] at hk
        refine spec_bind (branch_set_spec T2 hroom hΦ hy hz hk fun σ hσ h => hw σ
          (Or.inr ⟨_, hm, hσ⟩) ((hs2.wait T _).mp h)) ?_
        rintro ⟨r3, s3, W3, ⟨⟩⟩ hg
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
            rwa [hs2.requireds.mode] at hk3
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
  · rintro ⟨s, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w, pi, v6, kt, v7, ⟨⟩, acc, need⟩ ⟨j, h, hj⟩
    cases need with
    | none =>
      have h2 := h.2
      simp only at h2
      rw [hj rfl, List.take_length] at h2
      exact (spec_ok _).mpr h2
    | some z => exact (spec_ok _).mpr h.2
