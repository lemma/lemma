module
public import Proofs.Query.RustWorldGlobalRecall
public import Proofs.Query.RustWorldGlobalKey

/-! Part C9d of goal 5: the instances of a set of outcomes (`insts_of`) and of an element of a list
(`forced_insts`), as the walk of `world.rs` reads them. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-! ## `insts_of` -/

theorem vpush_ok {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Usize.max) :
    ∃ w : alloc.vec.Vec α, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := by
  obtain ⟨w, hw, hv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v x h)
  exact ⟨w, hw, hv⟩

/-- Related lists relate the items at one index. -/
theorem forall₂_at {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {i : Nat} {a : α} {b : β} (ha : l[i]? = some a) (hb : m[i]? = some b) :
    R a b := by
  have hl : i < l.length := (List.getElem?_eq_some_iff.mp ha).1
  obtain ⟨a', b', ha', hb', hr⟩ := forall₂_getElem?_both h hl
  rw [ha] at ha'; rw [hb] at hb'
  cases ha'; cases hb'
  exact hr

/-- The instances of the parts of a rep, as cells. -/
def InstsRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (p : eval.query.table.Parts)
    (js : List Instance) : Prop :=
  ∃ is, IdSetRep p.insts is ∧ List.Forall₂ (fun i j => ValueRep nodes heap i (.inst j)) is js

/-- The cell of a value is in the heap. -/
theorem valueRep_lt {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat} {v : Value}
    (h : ValueRep nodes heap i v) : i < heap.cells.val.length := by
  cases h <;> exact (List.getElem?_eq_some_iff.mp (by assumption)).1

/-- A loop of `insts_of`: the instance of every value of the set, in order. -/
theorem insts_loop_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {p : eval.query.table.Parts} {js : List Instance} (h : InstsRep nodes heap p js)
    (body : alloc.vec.Vec Usize × Usize →
      Result (ControlFlow (alloc.vec.Vec Usize × Usize) (alloc.vec.Vec Usize)))
    (hb : ∀ out i, body (out, i) = eval.query.world.insts_of_loop0.body heap p out i) :
    loop body (alloc.vec.Vec.new Usize, 0#usize) ⦃ out =>
      List.Forall₂ (fun x J => InstanceRep nodes heap x.val J) out.val js ∧
        out.val.length ≤ heap.cells.val.length ⦄ := by
  obtain ⟨is, ⟨hitems, hnd, -, -⟩, hf⟩ := h
  have hisl : is.length ≤ heap.cells.val.length := nodup_length_le hnd (fun i hi => by
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hi
    obtain ⟨a, b, ha, hb, hr⟩ := forall₂_getElem?_both hf (List.getElem?_eq_some_iff.mp hk).1
    rw [hk] at ha
    cases ha
    exact valueRep_lt hr)
  have hlen : p.insts.items.val.length = js.length := by
    rw [← hf.length_eq, ← hitems, List.length_map]
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × Usize => js.length + 1 - q.2.val)
    (inv := fun q => q.2.val ≤ js.length ∧
      List.Forall₂ (fun x J => InstanceRep nodes heap x.val J) q.1.val (js.take q.2.val))
  · rintro ⟨out, i⟩ ⟨hi, ho⟩
    dsimp only at hi ho ⊢
    rw [hb]
    unfold eval.query.world.insts_of_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len p.insts.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < js.length := by rw [← hlen]; simpa using hlt
      obtain ⟨x, hx⟩ : ∃ x, p.insts.items.val[i.val]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by rw [hlen]; exact hlt')⟩
      obtain ⟨J, hJ⟩ : ∃ J, js[i.val]? = some J := ⟨_, List.getElem?_eq_getElem hlt'⟩
      have hxi : is[i.val]? = some x.val := by
        rw [← hitems, List.getElem?_map, hx]; rfl
      have hv : ValueRep nodes heap x.val (.inst J) := forall₂_at hf hxi hJ
      rw [vec_index_ok hx, bind_ok]
      obtain ⟨j, hj, hjr⟩ := spec_imp_exists (gv_instance_of_value hv)
      rw [hj, bind_ok]
      obtain ⟨j', rfl, hjr'⟩ := hjr
      dsimp only
      have hol : out.val.length = i.val := by
        rw [ho.length_eq, List.length_take]; omega
      have hmax := alloc.vec.Vec.len_ineq p.insts.items
      obtain ⟨out1, ho1, ho1v⟩ := vpush_ok out j' (by omega)
      rw [ho1, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      rw [hi2, bind_ok, spec_ok]
      have hi2' : i2.val = i.val + 1 := by simpa using hi2v
      refine ⟨⟨show i2.val ≤ js.length by omega, ?_⟩,
        show js.length + 1 - i2.val < js.length + 1 - i.val by omega⟩
      show List.Forall₂ _ out1.val (js.take i2.val)
      rw [ho1v, hi2', List.take_add_one, hJ]
      exact List.rel_append ho (List.Forall₂.cons hjr' .nil)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = js.length := by
        have : ¬ i.val < p.insts.items.val.length := by simpa using hlt
        omega
      rw [this, List.take_length] at ho
      refine ⟨ho, ?_⟩
      rw [ho.length_eq, ← hf.length_eq]
      exact hisl
  · exact ⟨by simp, by simp⟩

/-- **`insts_of`**: the instances of the values of a rep, in order (none of a `Single`). -/
theorem insts_of_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {r : eval.query.table.Rep} {a : ARep} (h : RepRep nodes heap r a) :
    eval.query.world.insts_of heap r ⦃ out =>
      List.Forall₂ (fun x J => InstanceRep nodes heap x.val J) out.val a.parts.insts ∧
        out.val.length ≤ heap.cells.val.length ⦄ := by
  unfold eval.query.world.insts_of
  cases r with
  | Top p =>
    cases a with
    | top q =>
      exact insts_loop_spec h.2.1 _ (fun _ _ => rfl)
    | single _ => exact absurd h (by simp [RepRep])
    | plain _ _ => exact absurd h (by simp [RepRep])
  | Single v =>
    cases a with
    | single _ => simp [spec_ok, ARep.parts, AParts.empty]
    | top _ => exact absurd h (by simp [RepRep])
    | plain _ _ => exact absurd h (by simp [RepRep])
  | Plain f p =>
    cases a with
    | plain _ q =>
      exact insts_loop_spec h.2.2.1 _ (fun _ _ => rfl)
    | top _ => exact absurd h (by simp [RepRep])
    | single _ => exact absurd h (by simp [RepRep])

/-! ## `forced_insts` -/

/-- The loop of `forced_insts`: every instance, with the place forcing it reads. -/
theorem forced_loop_spec (W : eval.query.world.World) (f e : Usize) (js : alloc.vec.Vec Usize) :
    eval.query.world.World.forced_insts_loop W (alloc.vec.Vec.new _) f e js 0#usize ⦃ r =>
      ∃ out : alloc.vec.Vec (Usize × Option eval.outcome.Place), r = tup W out ∧
        out.val = js.val.map (fun j => (j, some ({ frame := f, expr := e } : eval.outcome.Place))) ⦄ := by
  unfold eval.query.world.World.forced_insts_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec (Usize × Option eval.outcome.Place) × Usize =>
      js.val.length + 1 - q.2.val)
    (inv := fun q => q.2.val ≤ js.val.length ∧
      q.1.val = (js.val.take q.2.val).map
        (fun j => (j, some ({ frame := f, expr := e } : eval.outcome.Place))))
  · rintro ⟨out, i⟩ ⟨hi, ho⟩
    dsimp only at hi ho ⊢
    unfold eval.query.world.World.forced_insts_loop.body
    by_cases hlt : i < alloc.vec.Vec.len js
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < js.val.length := by simpa using hlt
      obtain ⟨j, hj⟩ : ∃ j, js.val[i.val]? = some j := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hj, bind_ok]
      have hmax := alloc.vec.Vec.len_ineq js
      have hol : out.val.length = i.val := by rw [ho]; simp; omega
      obtain ⟨out1, ho1, ho1v⟩ := vpush_ok out (j, some ({ frame := f, expr := e } :
        eval.outcome.Place)) (by omega)
      rw [ho1, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      rw [hi2, bind_ok, spec_ok]
      have hi2' : i2.val = i.val + 1 := by simpa using hi2v
      refine ⟨⟨show i2.val ≤ js.val.length by omega, ?_⟩,
        show js.val.length + 1 - i2.val < js.val.length + 1 - i.val by omega⟩
      show out1.val = _
      rw [ho1v, hi2', List.take_add_one, hj, ho]
      simp
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = js.val.length := by
        have : ¬ i.val < js.val.length := by simpa using hlt
        omega
      rw [this, List.take_length] at ho
      exact ⟨out, rfl, ho⟩
  · exact ⟨by simp, by simp⟩

/-- `instance_of_value` of a value that is no instance. -/
theorem instance_of_value_none {nodes : List ir.program.Node} {heap : eval.heap.Heap} {v : Usize}
    {x : Value} (hx : ValueRep nodes heap v.val x) (hn : ∀ I, x ≠ .inst I) :
    eval.cells.instance_of_value heap v = ok none := by
  cases hx <;> first
    | exact absurd rfl (hn _)
    | exact given_instance_of_value_other _ _ _ (by assumption) (by intro i h; cases h)

/-- What `forced_insts` gives of an element: the instances it may force to, each an instance cell,
with the place forcing it reads (none for a ready value), at most as many as the cells. -/
def ForcedOk (nodes : List ir.program.Node) (w : World) (heap : eval.heap.Heap) (τ : Thunk)
    (fs : List (Usize × Option eval.outcome.Place)) : Prop :=
  (∀ x ∈ fs, ∃ J, InstanceRep nodes heap x.1.val J ∧ ForceOut w τ (.val (.inst J))) ∧
  (∀ J, ForceOut w τ (.val (.inst J)) → ∃ x ∈ fs, InstanceRep nodes heap x.1.val J) ∧
  (∀ x ∈ fs, ∀ p, x.2 = some p → ∃ e Ψ, τ = .pending e Ψ ∧ PlaceRep nodes heap p ⟨Ψ, e⟩) ∧
  fs.length ≤ heap.cells.val.length ∧
  (∀ x ∈ fs, x.2 = none → τ.reads = [])

theorem forcedOk_mono {nodes : List ir.program.Node} {w : World} {heap heap' : eval.heap.Heap}
    {τ : Thunk} {fs : List (Usize × Option eval.outcome.Place)} (he : HeapExtends heap heap')
    (h : ForcedOk nodes w heap τ fs) : ForcedOk nodes w heap' τ fs := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun x hx => ?_, fun J hJ => ?_, fun x hx p hp => ?_, h4.trans he.1.length_le, h5⟩
  · obtain ⟨J, hJ, hf⟩ := h1 x hx
    exact ⟨J, gv_instanceRep_ext he hJ, hf⟩
  · obtain ⟨x, hx, hr⟩ := h2 J hJ
    exact ⟨x, hx, gv_instanceRep_ext he hr⟩
  · obtain ⟨e, Ψ, rfl, hpr⟩ := h3 x hx p hp
    exact ⟨e, Ψ, rfl, gv_placeRep_ext he hpr⟩

/-- **`World::forced_insts`** in the walk. -/
theorem forced_insts_walk {nodes : List ir.program.Node} {w : World} {A : Annotations} {L : Limits}
    (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g) (hK : KidsSpec nodes g)
    (hwe : WfExprs nodes) {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    {t : Usize} {τ : Thunk} (ht : ThunkRep nodes heap t.val τ)
    (hroom : recF g (load W heap ps) + 2 ≤ Usize.max) :
    eval.query.world.World.forced_insts W heap t ⦃ q => ∃ ps',
      Stp nodes w wid T W heap ps q.2.1 q.2.2 ps' ∧ load q.2.1 q.2.2 ps' ≤ recF g (load W heap ps) ∧
      (∀ fs, q.1 = .Ok fs → ForcedOk nodes w q.2.2 τ fs.val) ∧
      (∀ e, q.1 = .Err e → ∃ x Ψ, τ = .pending x Ψ ∧ PlaceRep nodes q.2.2 e ⟨Ψ, x⟩ ∧
        Unfin q.2.1 ps' ⟨Ψ, x⟩) ∧ (CellsSmall heap → CellsSmall q.2.2) ∧
      (∀ fs, q.1 = .Ok fs → ∀ x Ψ, τ = .pending x Ψ → ∃ a, FinRec nodes q.2.1 q.2.2 ps' ⟨Ψ, x⟩ a) ⦄ := by
  have hle : load W heap ps ≤ recF g (load W heap ps) := (grows_recF hg).2 _
  unfold eval.query.world.World.forced_insts
  cases ht with
  | @ready _ v x hc hv =>
    rw [given_index_cell heap t _ hc, bind_ok]
    dsimp only
    by_cases hx : ∃ I, x = .inst I
    · obtain ⟨I, rfl⟩ := hx
      obtain ⟨j, hj, hjr⟩ := spec_imp_exists (gv_instance_of_value hv)
      rw [hj, bind_ok]
      obtain ⟨j', rfl, hjr'⟩ := hjr
      dsimp only
      obtain ⟨out, ho, hov⟩ := vpush_ok (alloc.vec.Vec.new (Usize × Option eval.outcome.Place))
        (j', none) (by simp; omega)
      rw [ho, bind_ok, spec_ok]
      refine ⟨ps, Stp.refl hw h, hle, fun fs hfs => ?_, fun e he => (by cases he), id,
        fun _ _ _ _ hτ => by cases hτ⟩
      injection hfs with hfs
      subst hfs
      rw [hov]
      refine ⟨fun y hy => ?_, fun J hJ => ?_, fun y hy p hp => ?_, ?_, fun _ _ _ => rfl⟩
      · simp at hy
        subst hy
        exact ⟨I, hjr', .ready⟩
      · cases hJ
        exact ⟨(j', none), by simp, hjr'⟩
      · simp at hy
        subst hy
        cases hp
      · have := (List.getElem?_eq_some_iff.mp (by cases hjr'; assumption)).1
        simp
        omega
    · rw [instance_of_value_none hv (fun I e => hx ⟨I, e⟩), bind_ok, spec_ok]
      refine ⟨ps, Stp.refl hw h, hle, fun fs hfs => ?_, fun e he => (by cases he), id,
        fun _ _ _ _ hτ => by cases hτ⟩
      injection hfs with hfs
      subst hfs
      refine ⟨fun y hy => by simp at hy, fun J hJ => ?_, fun y hy => by simp at hy, by simp,
        fun y hy => by simp at hy⟩
      cases hJ
      exact absurd ⟨J, rfl⟩ hx
  | @pending _ e f x Φ hc hex hf =>
    rw [given_index_cell heap t _ hc, bind_ok]
    dsimp only
    have hp : PlaceRep nodes heap { frame := f, expr := e } ⟨Φ, x⟩ := ⟨hf, hex⟩
    step with rep_walk E hg hK hwe hw h hp hroom as
      ⟨r, W1, heap1, ps1, hst, hmem, hl, hok, herr, hsm⟩
    cases r with
    | Err q =>
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      obtain ⟨rfl, hu⟩ := herr q rfl
      refine ⟨ps1, hst, hl, fun fs hfs => ?_, fun e' he' => ?_, hsm, fun fs hfs => by cases hfs⟩
      · cases hfs
      · injection he' with he'
        subst he'
        exact ⟨x, Φ, rfl, gv_placeRep_ext hst.ext hp, hu⟩
    | Ok val =>
      rw [branch_ok', bind_ok]
      obtain ⟨a, hra, har, hfin⟩ := hok val rfl
      step with insts_of_spec hra as ⟨js, hjs, hjsl⟩
      refine spec_bind (forced_loop_spec W1 f e js) ?_
      rintro _ ⟨out, rfl, hov⟩
      simp only [tup]
      refine (spec_ok _).mpr ⟨ps1, hst, hl, fun fs hfs => ?_, fun e he => (by cases he), hsm,
        fun _ _ x' Ψ' hτ => by cases hτ; exact ⟨a, hfin⟩⟩
      injection hfs with hfs
      subst hfs
      dsimp only
      rw [hov]
      have hpr1 : PlaceRep nodes heap1 { frame := f, expr := e } ⟨Φ, x⟩ := gv_placeRep_ext hst.ext hp
      refine ⟨fun y hy => ?_, fun J hJ => ?_, fun y hy p hp' => ?_, ?_, fun y hy hn => ?_⟩
      rotate_right
      · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
        cases hn
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
        obtain ⟨k, hk⟩ := List.getElem?_of_mem hj
        have hkl : k < js.val.length := (List.getElem?_eq_some_iff.mp hk).1
        obtain ⟨j1, J, hj1, hJ, hrel⟩ := forall₂_getElem?_both hjs hkl
        rw [hk] at hj1
        cases hj1
        exact ⟨J, hrel, .pending ((har.insts J).mpr (List.mem_of_getElem? hJ))⟩
      · cases hJ with
        | pending hm =>
          have hmem' := (har.insts J).mp hm
          obtain ⟨k, hk⟩ := List.getElem?_of_mem hmem'
          have hkl : k < js.val.length := by
            rw [hjs.length_eq]; exact (List.getElem?_eq_some_iff.mp hk).1
          obtain ⟨j1, J1, hj1, hJ1, hrel⟩ := forall₂_getElem?_both hjs hkl
          rw [hk] at hJ1
          cases hJ1
          exact ⟨(j1, _), List.mem_map.mpr ⟨j1, List.mem_of_getElem? hj1, rfl⟩, hrel⟩
      · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
        cases hp'
        exact ⟨x, Φ, rfl, hpr1⟩
      · rw [List.length_map]
        exact hjsl

end Lemma.Link.QueryWorld
