module
public import Proofs.Query.RustMustMember

/-! Part C10b of goal 5, run 2: **the loops of `Musts::project_set`** (`machine.rs`).

Over the instances `Js` that the operand may be (`insts_of`): the first loop (`member_lacks`)
gathers the canonical places, with no set, of the member places (`MemIn`); when it gathers none,
every member place has a set (`HasSet`), and the second loop (`member_set`) meets their sets
(`interM`). The third loop puts the gathered places after the first on `wanted`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.QueryClose Lemma.Ir.Record

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {G : List Key → Prop}

/-! ## The member places and their sets -/

/-- The member places `lab` of the first `k` instances of `Js`. -/
def MemIn (w : World) (lab : Nat) (Js : List Instance) (k : Nat) (σ : Place) : Prop :=
  ∃ J ∈ Js.take k, memberPlace? w lab J = some σ

theorem memIn_succ {lab : Nat} {Js : List Instance} {k : Nat} {J : Instance}
    (hk : Js[k]? = some J) (σ : Place) :
    MemIn w lab Js (k + 1) σ ↔ MemIn w lab Js k σ ∨ memberPlace? w lab J = some σ := by
  unfold MemIn
  rw [List.take_add_one, hk]
  simp only [Option.toList_some, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨J', hJ' | rfl, h⟩
    · exact Or.inl ⟨J', hJ', h⟩
    · exact Or.inr h
  · rintro (⟨J', hJ', h⟩ | h)
    · exact ⟨J', Or.inl hJ', h⟩
    · exact ⟨J, Or.inr rfl, h⟩

theorem memIn_le {lab : Nat} {Js : List Instance} {k k' : Nat} (hle : k ≤ k') {σ : Place}
    (h : MemIn w lab Js k σ) : MemIn w lab Js k' σ := by
  obtain ⟨J, hJ, h⟩ := h
  refine ⟨J, ?_, h⟩
  have : (Js.take k').take k = Js.take k := by rw [List.take_take, Nat.min_eq_left hle]
  rw [← this] at hJ
  exact List.mem_of_mem_take hJ

/-- The meet of the member sets of the first `k` instances. -/
def interM (w : World) (A : Annotations) (lab : Nat) (Js : List Instance) (k : Nat) : Set Key :=
  {key | ∀ J ∈ Js.take k, key ∈ memberSet w A lab J}

theorem interM_zero (lab : Nat) (Js : List Instance) : interM w A lab Js 0 = Set.univ := by
  ext key
  simp [interM]

theorem interM_succ {lab : Nat} {Js : List Instance} {k : Nat} {J : Instance}
    (hk : Js[k]? = some J) : interM w A lab Js (k + 1) = interM w A lab Js k ∩ memberSet w A lab J := by
  ext key
  simp only [interM, List.take_add_one, hk, Option.toList_some, List.mem_append,
    List.mem_singleton, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨fun J' hJ' => h J' (Or.inl hJ'), h J (Or.inr rfl)⟩
  · rintro ⟨h1, h2⟩ J' (hJ' | rfl)
    · exact h1 J' hJ'
    · exact h2

/-! ## The loop of `member_lacks` -/

/-- The invariant of the first loop: from the world `W0`, the bound `B` at its start. -/
def L0Inv (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World) (A : Annotations)
    (G : List Key → Prop) (gE g : Nat → Nat) (D : Finset Place) (ms : eval.query.machine.Musts)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (B lab : Nat) (Js : List Instance)
    (x : eval.query.world.World × eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × Usize) :
    Prop :=
  ∃ (ps : List Place) (T : List Key), x.2.2.2.val ≤ Js.length ∧
    MStep nodes ctx w false G W0 heap0 ps0 T0 x.1 x.2.1 ps T ∧ MustsRep x.2.1 w A ps ms ∧
    wl x.1 x.2.1 ps T ≤ (mF gE g D)^[x.2.2.2.val] B ∧ x.2.2.1.val.length ≤ x.2.2.2.val ∧
    (∀ y ∈ x.2.2.1.val, GetErr nodes w x.1 x.2.1 ps T ms (MemIn w lab Js Js.length) y) ∧
    (x.2.2.1.val = [] → ∀ σ, MemIn w lab Js x.2.2.2.val σ → HasSet w T ps ms σ)

/-- What the first loop gives. -/
def L0Post (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World) (A : Annotations)
    (G : List Key → Prop) (gE g : Nat → Nat) (D : Finset Place) (ms : eval.query.machine.Musts)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (B lab : Nat) (Js : List Instance)
    (x : WTup (eval.heap.Heap × alloc.vec.Vec eval.outcome.Place)) : Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (missing : alloc.vec.Vec eval.outcome.Place)
    (ps : List Place) (T : List Key), x = tup W (heap, missing) ∧
    MStep nodes ctx w false G W0 heap0 ps0 T0 W heap ps T ∧ MustsRep heap w A ps ms ∧
    wl W heap ps T ≤ (mF gE g D)^[Js.length] B ∧ missing.val.length ≤ Js.length ∧
    (∀ y ∈ missing.val, GetErr nodes w W heap ps T ms (MemIn w lab Js Js.length) y) ∧
    (missing.val = [] → ∀ σ, MemIn w lab Js Js.length σ → HasSet w T ps ms σ)

/-- **The loop of `member_lacks`.** -/
theorem lacks_loop_spec {gE g : Nat → Nat} {Ask : List Key → Place → Prop} {D : Finset Place}
    (hwe : WfExprs nodes) (hgE : Monotone gE) (hg : Grows g) (hc : WCtx nodes ctx w)
    (hens : ∀ σ, EnsureAt nodes ctx w A false gE G Ask D σ)
    {ms : eval.query.machine.Musts} {W0 : eval.query.world.World} {heap0 : eval.heap.Heap}
    {ps0 : List Place} {T0 : List Key} {B : Nat} {lu : Usize} {lab : Nat} {js : alloc.vec.Vec Usize}
    {Js : List Instance} (hl : NatRep lu lab)
    (hjs : List.Forall₂ (fun (y : Usize) J => InstanceRep nodes heap0 y.val J) js.val Js)
    (hAsk : ∀ T', T0 <+: T' → G T' → ∀ σ, MemIn w lab Js Js.length σ → Ask T' σ)
    (hroom : 2 * (mF gE g D)^[Js.length] B + 2 ≤ Usize.max)
    (x : eval.query.world.World × eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × Usize)
    (hx : L0Inv nodes ctx w A G gE g D ms W0 heap0 ps0 T0 B lab Js x) :
    loop (fun (world1, heap1, missing1, k1) =>
      eval.query.machine.Musts.project_set_loop0.body ms lu js world1 heap1 missing1 k1) x
      ⦃ L0Post nodes ctx w A G gE g D ms W0 heap0 ps0 T0 B lab Js ⦄ := by
  have hF := grows_mF hgE hg D
  have hlen : js.val.length = Js.length := hjs.length_eq
  apply loop.spec_decr_nat (measure := fun q => Js.length - q.2.2.2.val)
    (inv := L0Inv nodes ctx w A G gE g D ms W0 heap0 ps0 T0 B lab Js)
  · rintro ⟨W1, heap1, missing, k⟩ ⟨ps1, T1, hk, hst, hms, hwl, hml, herr, hall⟩
    dsimp only at hk hst hms hwl hml herr hall ⊢
    unfold eval.query.machine.Musts.project_set_loop0.body
    by_cases hlt : k < alloc.vec.Vec.len js
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < Js.length := by rw [← hlen]; scalar_tac
      obtain ⟨u, J, hu, hJk, huJ⟩ := forall₂_getElem?_both hjs (i := k.val) (by omega)
      rw [vec_index_ok hu, bind_ok]
      have hJ1 : InstanceRep nodes heap1 u.val J := heapExtends_instance hst.ext huJ
      have hk1B : (mF gE g D)^[k.val + 1] B ≤ (mF gE g D)^[Js.length] B :=
        iterate_le_iterate hF (by omega) _
      have hc1 : mF gE g D (wl W1 heap1 ps1 T1) ≤ (mF gE g D)^[k.val + 1] B := by
        rw [Function.iterate_succ_apply']
        exact hF.1 hwl
      have hmemJ : ∀ σ, memberPlace? w lab J = some σ → MemIn w lab Js Js.length σ :=
        fun σ hσ => memIn_le (k := k.val + 1) (by omega) ((memIn_succ hJk σ).mpr (Or.inr hσ))
      refine spec_bind (member_lacks_spec (g := g) hwe hgE hc hens hst.state hms hJ1 hl
        (fun σ hσ => hAsk T1 hst.tpre hst.state.run σ (hmemJ σ hσ)) (by omega)) ?_
      rintro ⟨lk, W2, heap2⟩ ⟨ps2, T2, hst2, hms2, hwl2, hnone, hsome⟩
      dsimp only at hst2 hms2 hwl2 hnone hsome
      have hst02 := hst.trans hst2
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
      have hk1' : k1.val = k.val + 1 := by simpa using hk1v
      have hwl2' : wl W2 heap2 ps2 T2 ≤ (mF gE g D)^[k1.val] B := by
        rw [hk1']
        exact hwl2.trans hc1
      cases lk with
      | none =>
        show (Std.bind (ok missing) (fun m1 => Std.bind (k + 1#usize)
          (fun k2 => ok (cont (W2, heap2, m1, k2))))) ⦃ _ ⦄
        rw [bind_ok, hk1, bind_ok, spec_ok]
        refine ⟨⟨ps2, T2, by show k1.val ≤ _; omega, hst02, hms2, hwl2',
          by show missing.val.length ≤ k1.val; omega,
          fun y hy => getErr_mono hst2 (herr y hy), fun he σ hσ => ?_⟩, by dsimp only; omega⟩
        rw [hk1'] at hσ
        rcases (memIn_succ hJk σ).mp hσ with hσ | hσ
        · exact hasSet_mono hst2.tpre hst2.pre (hall he σ hσ)
        · exact hnone rfl σ hσ
      | some y =>
        obtain ⟨σ, hσ, hge⟩ := hsome y rfl
        have hml' : missing.val.length < Usize.max := by
          have := alloc.vec.Vec.len_ineq js
          omega
        obtain ⟨m1, hm1, hm1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec missing y hml')
        show (Std.bind (alloc.vec.Vec.push missing y) (fun m1 => Std.bind (k + 1#usize)
          (fun k2 => ok (cont (W2, heap2, m1, k2))))) ⦃ _ ⦄
        rw [hm1, bind_ok, hk1, bind_ok, spec_ok]
        refine ⟨⟨ps2, T2, by show k1.val ≤ _; omega, hst02, hms2, hwl2',
          by show m1.val.length ≤ k1.val; rw [hm1v]; simp; omega,
          fun y' hy' => ?_, fun he => ?_⟩, by dsimp only; omega⟩
        · rw [hm1v] at hy'
          rcases List.mem_append.mp hy' with hy' | hy'
          · exact getErr_mono hst2 (herr y' hy')
          · rw [List.mem_singleton] at hy'
            subst hy'
            exact getErr_imp (fun σ' h => by rw [h]; exact hmemJ σ hσ) hge
        · rw [hm1v] at he
          simp at he
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hke : k.val = Js.length := by
        have : js.val.length ≤ k.val := by scalar_tac
        omega
      refine ⟨W1, heap1, missing, ps1, T1, rfl, hst, hms, by rw [← hke]; exact hwl,
        by omega, herr, fun he => by rw [← hke]; exact hall he⟩
  · exact hx

/-! ## The loop of `member_set` -/

/-- The invariant of the second loop: from the world `W0`, the bound `B` at its start. -/
def L1Inv (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World) (A : Annotations)
    (G : List Key → Prop) (gE g : Nat → Nat) (D : Finset Place) (ms : eval.query.machine.Musts)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (B lab : Nat) (Js : List Instance)
    (x : eval.query.world.World × eval.heap.Heap × eval.query.machine.KeySet × Usize) : Prop :=
  ∃ (ps : List Place) (T : List Key), x.2.2.2.val ≤ Js.length ∧
    MStep nodes ctx w false G W0 heap0 ps0 T0 x.1 x.2.1 ps T ∧ MustsRep x.2.1 w A ps ms ∧
    wl x.1 x.2.1 ps T ≤ (mF gE g D)^[x.2.2.2.val] B ∧
    KSet x.2.1 x.2.2.1 (interM w A lab Js x.2.2.2.val)

/-- What the second loop gives. -/
def L1Post (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World) (A : Annotations)
    (G : List Key → Prop) (gE g : Nat → Nat) (D : Finset Place) (ms : eval.query.machine.Musts)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (B lab : Nat) (Js : List Instance)
    (x : WTup (eval.heap.Heap × eval.query.machine.KeySet)) : Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (all : eval.query.machine.KeySet)
    (ps : List Place) (T : List Key), x = tup W (heap, all) ∧
    MStep nodes ctx w false G W0 heap0 ps0 T0 W heap ps T ∧ MustsRep heap w A ps ms ∧
    wl W heap ps T ≤ (mF gE g D)^[Js.length] B ∧ KSet heap all (interM w A lab Js Js.length)

/-- **The loop of `member_set`**, every member place with a set. -/
theorem sets_loop_spec {gE g : Nat → Nat} {Ask : List Key → Place → Prop} {D : Finset Place}
    (hwe : WfExprs nodes) (hgE : Monotone gE) (hg : Grows g) (hc : WCtx nodes ctx w)
    (hens : ∀ σ, EnsureAt nodes ctx w A false gE G Ask D σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    {ms : eval.query.machine.Musts} {W0 : eval.query.world.World} {heap0 : eval.heap.Heap}
    {ps0 : List Place} {T0 : List Key} {B : Nat} {lu : Usize} {lab : Nat} {js : alloc.vec.Vec Usize}
    {Js : List Instance} (hl : NatRep lu lab)
    (hjs : List.Forall₂ (fun (y : Usize) J => InstanceRep nodes heap0 y.val J) js.val Js)
    (hAsk : ∀ T', T0 <+: T' → G T' → ∀ σ, MemIn w lab Js Js.length σ → Ask T' σ)
    (hH : ∀ σ, MemIn w lab Js Js.length σ → HasSet w T0 ps0 ms σ)
    (hroom : 2 * (mF gE g D)^[Js.length] B + 2 ≤ Usize.max)
    (x : eval.query.world.World × eval.heap.Heap × eval.query.machine.KeySet × Usize)
    (hx : L1Inv nodes ctx w A G gE g D ms W0 heap0 ps0 T0 B lab Js x) :
    loop (fun (world1, heap1, all1, k1) =>
      eval.query.machine.Musts.project_set_loop1.body ms lu js world1 heap1 all1 k1) x
      ⦃ L1Post nodes ctx w A G gE g D ms W0 heap0 ps0 T0 B lab Js ⦄ := by
  have hF := grows_mF hgE hg D
  have hlen : js.val.length = Js.length := hjs.length_eq
  apply loop.spec_decr_nat (measure := fun q => Js.length - q.2.2.2.val)
    (inv := L1Inv nodes ctx w A G gE g D ms W0 heap0 ps0 T0 B lab Js)
  · rintro ⟨W1, heap1, all, k⟩ ⟨ps1, T1, hk, hst, hms, hwl, hall⟩
    dsimp only at hk hst hms hwl hall ⊢
    unfold eval.query.machine.Musts.project_set_loop1.body
    by_cases hlt : k < alloc.vec.Vec.len js
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < Js.length := by rw [← hlen]; scalar_tac
      obtain ⟨u, J, hu, hJk, huJ⟩ := forall₂_getElem?_both hjs (i := k.val) (by omega)
      rw [vec_index_ok hu, bind_ok]
      have hJ1 : InstanceRep nodes heap1 u.val J := heapExtends_instance hst.ext huJ
      have hk1B : (mF gE g D)^[k.val + 1] B ≤ (mF gE g D)^[Js.length] B :=
        iterate_le_iterate hF (by omega) _
      have hc1 : mF gE g D (wl W1 heap1 ps1 T1) ≤ (mF gE g D)^[k.val + 1] B := by
        rw [Function.iterate_succ_apply']
        exact hF.1 hwl
      have hmemJ : ∀ σ, memberPlace? w lab J = some σ → MemIn w lab Js Js.length σ :=
        fun σ hσ => memIn_le (k := k.val + 1) (by omega) ((memIn_succ hJk σ).mpr (Or.inr hσ))
      refine spec_bind (member_set_spec (g := g) hwe hgE hc hens hcan hst.state hms hJ1 hl
        (fun T' h1 h2 σ hσ => hAsk T' (hst.tpre.trans h1) h2 σ (hmemJ σ hσ))
        (fun σ hσ => hasSet_mono hst.tpre hst.pre (hH σ (hmemJ σ hσ))) (by omega)) ?_
      rintro ⟨s, W2, heap2⟩ ⟨ps2, T2, hst2, hms2, hwl2, hs⟩
      dsimp only at hst2 hms2 hwl2 hs
      have hst02 := hst.trans hst2
      have hcells : heap2.cells.val.length + ps2.length + 2 ≤ wl W2 heap2 ps2 T2 :=
        cells_le_wl W2 heap2 ps2 T2
      refine spec_bind (ks_inter_spec hst2.state.wf (kSet_mono hst2.ext hall) hs (by omega)) ?_
      intro all1 hall1
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
      have hk1' : k1.val = k.val + 1 := by simpa using hk1v
      rw [hk1, bind_ok, spec_ok]
      refine ⟨⟨ps2, T2, by show k1.val ≤ _; omega, hst02, hms2,
        by show _ ≤ (mF gE g D)^[k1.val] B; rw [hk1']; exact hwl2.trans hc1, ?_⟩,
        by dsimp only; omega⟩
      dsimp only
      rw [hk1', interM_succ hJk]
      exact hall1
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hke : k.val = Js.length := by
        have : js.val.length ≤ k.val := by scalar_tac
        omega
      refine ⟨W1, heap1, all, ps1, T1, rfl, hst, hms, by rw [← hke]; exact hwl, ?_⟩
      rw [← hke]
      exact hall
  · exact hx

/-! ## The loop of `wanted` -/

/-- **The loop that puts the gathered places after the first on `wanted`.** -/
theorem wanted_loop_spec (missing wanted : alloc.vec.Vec eval.outcome.Place)
    (hw : wanted.val.length + missing.val.length ≤ Usize.max) :
    eval.query.machine.Musts.project_set_loop2 wanted missing 1#usize ⦃ r =>
      r.val = wanted.val ++ missing.val.drop 1 ⦄ := by
  unfold eval.query.machine.Musts.project_set_loop2
  apply loop.spec_decr_nat (measure := fun q => missing.val.length - q.2.val)
    (inv := fun q => 1 ≤ q.2.val ∧ q.1.val = wanted.val ++ (missing.val.take q.2.val).drop 1)
  · rintro ⟨v, j⟩ ⟨hj, hv⟩
    dsimp only at hj hv ⊢
    unfold eval.query.machine.Musts.project_set_loop2.body
    by_cases hlt : j < alloc.vec.Vec.len missing
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < missing.val.length := by scalar_tac
      obtain ⟨p, hp⟩ : ∃ p, missing.val[j.val]? = some p := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hp, bind_ok]
      have hvl : v.val.length < Usize.max := by
        rw [hv, List.length_append, List.length_drop, List.length_take]
        omega
      obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v p hvl)
      rw [hv1, bind_ok]
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      rw [hj1, bind_ok, spec_ok]
      refine ⟨⟨by show 1 ≤ j1.val; omega, ?_⟩, by dsimp only; omega⟩
      dsimp only
      rw [hv1v, hv, hj1', List.take_add_one, hp, Option.toList_some,
        List.drop_append_of_le_length (by rw [List.length_take]; omega), List.append_assoc]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hle : missing.val.length ≤ j.val := by scalar_tac
      rw [hv, List.take_of_length_le hle]
  · exact ⟨by simp, by simp⟩

end Lemma.Link.QueryMust
