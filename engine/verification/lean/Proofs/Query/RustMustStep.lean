module
public import Proofs.Query.RustMustChoose
public import Proofs.Query.RustCloseRecord

/-! Part C10b of goal 5, run 2: **the step bound of the run of `must`** and the pieces of
`project_set` that touch the world.

One step of the run of `must` reads a place (`get`: `canonical_of`, bound `canF`), reads the
record of a place (`World::record`, bound `recF g (canF ..) + canF ..`, C10a's `record_specC`), or
makes the frame of a member place and then reads it (`member_place`: two cells at most, then
`canonical_of`). `mF` bounds each of them (`canF_le_mF`, `canF2_le_mF`, `rec_le_mF`), so a run of
`n` steps from a world `W0` stays below `(mF ..)^[n]` of the measure of `W0` (`get_runF`; the specs
of run 1 over `canF` carry over by `iterate_le_of_le`). `insts_of` gives the instances of a record
(`insts_of_spec`), `member_place` is a step of the world (`member_place_mstep`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.QueryClose

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {G : List Key → Prop}

/-! ## The step bound -/

/-- **The bound of one step of the run of `must`** on the measure `wl`: a frame of two cells at
most, and then `canonical_of` and `recall`. -/
noncomputable def mF (gE g : Nat → Nat) (D : Finset Place) (x : Nat) : Nat :=
  recF g (canF gE D (x + 2)) + canF gE D (x + 2)

theorem grows_mF {gE g : Nat → Nat} (hgE : Monotone gE) (hg : Grows g) (D : Finset Place) :
    Grows (mF gE g D) := by
  have hc := grows_canF hgE D
  have hr := grows_recF hg
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · unfold mF
    have h1 : canF gE D (a + 2) ≤ canF gE D (b + 2) := hc.1 (by omega)
    have h2 := hr.1 h1
    omega
  · unfold mF
    have := hc.2 (n + 2)
    omega

theorem canF2_le_mF {gE g : Nat → Nat} (D : Finset Place) (x : Nat) :
    canF gE D (x + 2) ≤ mF gE g D x := by
  unfold mF
  omega

theorem canF_le_mF {gE g : Nat → Nat} (hgE : Monotone gE) (D : Finset Place) (x : Nat) :
    canF gE D x ≤ mF gE g D x :=
  ((grows_canF hgE D).1 (by omega : x ≤ x + 2)).trans (canF2_le_mF D x)

theorem rec_le_mF {gE g : Nat → Nat} (hgE : Monotone gE) (hg : Grows g) (D : Finset Place)
    (x : Nat) : recF g (canF gE D x) + canF gE D x ≤ mF gE g D x := by
  have hc := grows_canF hgE D
  have h1 : canF gE D x ≤ canF gE D (x + 2) := hc.1 (by omega)
  have h2 := (grows_recF hg).1 h1
  unfold mF
  omega

/-- A smaller step function iterates to a smaller bound. -/
theorem iterate_le_of_le {f F : Nat → Nat} (hF : Grows F) (h : ∀ x, f x ≤ F x) :
    ∀ (n x : Nat), f^[n] x ≤ F^[n] x
  | 0, _ => le_rfl
  | n + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (h _).trans (hF.1 (iterate_le_of_le hF h n x))

/-- **One `get` in a run from `W0`, on a step bound `F ≥ canF`**: the `j`-th bound `F^[j]` becomes
the `j + 1`-th. -/
theorem get_runF {gE F : Nat → Nat} {Ask : List Key → Place → Prop} {D : Finset Place}
    (hwe : WfExprs nodes) (hF : Grows F) (hcF : ∀ x, canF gE D x ≤ F x)
    (hens : ∀ σ, EnsureAt nodes ctx w A false gE G Ask D σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    {ms : eval.query.machine.Musts} {W0 W1 : eval.query.world.World}
    {heap0 heap1 : eval.heap.Heap} {ps0 ps1 : List Place} {T0 T1 : List Key} {j : Nat}
    {q : eval.outcome.Place} {π : Place}
    (hst : MStep nodes ctx w false G W0 heap0 ps0 T0 W1 heap1 ps1 T1)
    (hms : MustsRep heap1 w A ps1 ms)
    (hwl : wl W1 heap1 ps1 T1 ≤ F^[j] (wl W0 heap0 ps0 T0))
    (hroom : F^[j + 1] (wl W0 heap0 ps0 T0) + 2 ≤ Usize.max)
    (hp : PlaceRep nodes heap1 q π) (hAsk : ∀ T', T0 <+: T' → G T' → Ask T' π) :
    eval.query.machine.Musts.get ms W1 heap1 q ⦃ r => ∃ ps' T',
      MStep nodes ctx w false G W0 heap0 ps0 T0 r.2.1 r.2.2 ps' T' ∧
      MStep nodes ctx w false G W1 heap1 ps1 T1 r.2.1 r.2.2 ps' T' ∧ MustsRep r.2.2 w A ps' ms ∧
      wl r.2.1 r.2.2 ps' T' ≤ F^[j + 1] (wl W0 heap0 ps0 T0) ∧
      (∀ s, r.1 = .Ok s → KSet r.2.2 s (mustSet w A π)) ∧
      (∀ x, r.1 = .Err x → GetErr nodes w r.2.1 r.2.2 ps' T' ms (· = π) x) ⦄ := by
  have hc1 : canF gE D (wl W1 heap1 ps1 T1) ≤ F^[j + 1] (wl W0 heap0 ps0 T0) := by
    rw [Function.iterate_succ_apply']
    exact (hcF _).trans (hF.1 hwl)
  refine spec_mono (musts_get_spec hwe (hens π) hst.state hms hp
    (hAsk T1 hst.tpre hst.state.run) (by omega)) ?_
  rintro ⟨r1, W2, heap2⟩ ⟨ps2, T2, π', hst2, hdone, hms2, hwl2, hok, herr⟩
  have hst12 := hst.trans hst2
  refine ⟨ps2, T2, hst12, hst2, hms2, hwl2.trans hc1, fun s hs => ?_, fun x hx => ?_⟩
  · rw [hcan T2 π π' hst12.state.run (hAsk T2 hst12.tpre hst12.state.run) hdone]
    exact hok s hs
  · obtain ⟨c, hpr, hc, hk, hcc⟩ := herr x hx
    exact ⟨c, π, π', rfl, hdone, hpr, hc, hk, hcc⟩

/-! ## `member_place` and `insts_of` -/

/-- **`member_place`** of an instance in the world of the run: a step of the world that adds two
cells at most, and the place of the member. -/
theorem member_place_mstep (hwe : WfExprs nodes) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {wid : Bool}
    (hM : MWorld nodes ctx w wid G W heap ps T) {u lu ex : Usize} {I : Instance} {l : Nat}
    {e : Expr} (hI : InstanceRep nodes heap u.val I) (hl : NatRep lu l)
    (he : ExprRep nodes ex.val e) (hroom : wl W heap ps T + 2 ≤ Usize.max) :
    eval.cells.member_place heap u lu ex ⦃ r =>
      MStep nodes ctx w wid G W heap ps T W r.2 ps T ∧ wl W r.2 ps T ≤ wl W heap ps T + 2 ∧
      PlaceRep nodes r.2 r.1 ⟨I.frame l, e⟩ ⦄ := by
  have hc : heap.cells.val.length + ps.length + 2 ≤ wl W heap ps T := cells_le_wl W heap ps T
  obtain ⟨fid, hk1, emk, hG1, hfr⟩ := make_frame_step hwe hM.wf (by omega) hI
    (o := some lu) (ol := some l) hl
  obtain ⟨fid', hk1', emk', -, -, -, -, hsm⟩ := gv_make_frame_small
    (Lemma.Machine.gvInternAt_of hwe) hM.wf (by omega) hI (o := some lu) (ol := some l) hl
  rw [emk] at emk'
  simp only [Result.ok.injEq, Prod.mk.injEq] at emk'
  obtain ⟨rfl, rfl⟩ := emk'
  unfold eval.cells.member_place
  rw [emk, bind_ok]
  show (ok ({ frame := fid, expr := ex }, hk1) : Result (eval.outcome.Place × eval.heap.Heap)) ⦃ _ ⦄
  rw [spec_ok]
  dsimp only
  obtain ⟨hS1, hl1⟩ := stpR_heap hM.rep hG1
  refine ⟨cStep_of_stpR hM hS1 hsm, ?_, ⟨hfr, he⟩⟩
  unfold wl
  omega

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

theorem forall₂_left_ex {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ x ∈ l1, ∃ y, R x y
  | _, _, .nil, _, hx => by simp at hx
  | _, _, .cons hr rest, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, hr⟩
    · exact forall₂_left_ex rest x hx

/-- The instances of the parts of a rep are at most the cells: their values are distinct cells. -/
theorem insts_length_le {heap : eval.heap.Heap} {p : eval.query.table.Parts} {q : AParts}
    (h : ∃ is, IdSetRep p.insts is ∧
      List.Forall₂ (fun i j => ValueRep nodes heap i (.inst j)) is q.insts) :
    q.insts.length ≤ heap.cells.val.length := by
  obtain ⟨is, ⟨-, hnd, -⟩, hJ⟩ := h
  rw [← hJ.length_eq]
  have hsub : is.toFinset ⊆ Finset.range heap.cells.val.length := fun i hi => by
    obtain ⟨J, hv⟩ := forall₂_left_ex hJ i (List.mem_toFinset.mp hi)
    exact Finset.mem_range.mpr (valueRep_lt hv)
  have := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hnd, Finset.card_range] at this

/-- The instances of a rep are at most the cells. -/
theorem rep_insts_le {heap : eval.heap.Heap} {r : eval.query.table.Rep} {a : ARep}
    (h : RepRep nodes heap r a) : a.parts.insts.length ≤ heap.cells.val.length := by
  cases r with
  | Top p =>
    cases a with
    | top q => exact insts_length_le (h : PartsRep nodes heap p q).2.1
    | single _ => exact absurd h (by simp [RepRep])
    | plain _ _ => exact absurd h (by simp [RepRep])
  | Single v =>
    cases a with
    | single _ => simp [ARep.parts, AParts.empty]
    | top _ => exact absurd h (by simp [RepRep])
    | plain _ _ => exact absurd h (by simp [RepRep])
  | Plain f p =>
    cases a with
    | plain g q => exact insts_length_le (h : f = g ∧ PartsRep nodes heap p q).2.2.1
    | single _ => exact absurd h (by simp [RepRep])
    | top _ => exact absurd h (by simp [RepRep])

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

end Lemma.Link.QueryMust
