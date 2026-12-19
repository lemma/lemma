module

public import Proofs.Query.WorldHeap

/-! **The instances that a rep holds and that an element of a list may force to**: `insts_of` and
`World::forced_insts` (`world.rs`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.Lists

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-! ## `insts_of` -/

/-- A loop of `insts_of`: the instance of every value of the set, in order. -/
theorem insts_loop_spec {p : eval.query.table.Parts} {js : List Instance}
    (h : ∃ is, IdSetRep p.insts is ∧ List.Forall₂ (fun i j => ValueRep nodes heap i (.inst j)) is js)
    (body : alloc.vec.Vec Usize × Usize →
      Result (ControlFlow (alloc.vec.Vec Usize × Usize) (alloc.vec.Vec Usize)))
    (hb : ∀ out i, body (out, i) = eval.query.world.insts_of_loop0.body heap p out i) :
    loop body (alloc.vec.Vec.new Usize, 0#usize) ⦃ out =>
      List.Forall₂ (fun x J => InstanceRep nodes heap x.val J) out.val js ∧
        out.val.length ≤ heap.cells.val.length ⦄ := by
  obtain ⟨is, hs, hf⟩ := h
  have hitems := hs.1
  have hisl : is.length ≤ heap.cells.val.length := nodup_lt_length hs.2.1 fun i hi => by
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hi
    obtain ⟨J, -, hr⟩ := Lists.forall₂_getElem?_left hf hk
    exact valueRep_lt hr
  have hlen : p.insts.items.val.length = js.length := by
    rw [← hf.length_eq, ← hitems, List.length_map]
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × Usize => js.length - q.2.val)
    (inv := fun q => q.2.val ≤ js.length ∧
      List.Forall₂ (fun x J => InstanceRep nodes heap x.val J) q.1.val (js.take q.2.val))
  · rintro ⟨out, i⟩ ⟨hi, ho⟩
    dsimp only at hi ho ⊢
    rw [hb]
    unfold eval.query.world.insts_of_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len p.insts.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < p.insts.items.val.length := by simpa using hlt
      obtain ⟨x, hx⟩ : ∃ x, p.insts.items.val[i.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt'⟩
      have hxi : is[i.val]? = some x.val := by rw [← hitems, List.getElem?_map, hx]; rfl
      obtain ⟨J, hJ, hv⟩ := Lists.forall₂_getElem?_left hf hxi
      rw [vec_index_ok hx, bind_ok]
      obtain ⟨j, hj, j', rfl, hjr⟩ := spec_imp_exists (gv_instance_of_value hv)
      rw [hj, bind_ok]
      dsimp only
      have hol : out.val.length = i.val := by
        rw [ho.length_eq, List.length_take]; omega
      have hmax := alloc.vec.Vec.len_ineq p.insts.items
      obtain ⟨out1, ho1, ho1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec out j' (by omega))
      rw [ho1, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      rw [hi2, bind_ok, spec_ok]
      have hi2' : i2.val = i.val + 1 := by simpa using hi2v
      refine ⟨⟨show i2.val ≤ js.length by omega, ?_⟩,
        show js.length - i2.val < js.length - i.val by omega⟩
      show List.Forall₂ _ out1.val (js.take i2.val)
      rw [ho1v, hi2', List.take_add_one, hJ]
      exact List.rel_append ho (List.Forall₂.cons hjr .nil)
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
theorem insts_of_spec {r : eval.query.table.Rep} {a : ARep} (h : RepRep nodes heap r a) :
    eval.query.world.insts_of heap r ⦃ out =>
      List.Forall₂ (fun x J => InstanceRep nodes heap x.val J) out.val a.parts.insts ∧
        out.val.length ≤ heap.cells.val.length ⦄ := by
  unfold eval.query.world.insts_of
  cases r <;> cases a <;> simp only [RepRep] at h
  · exact insts_loop_spec h.2.1 _ (fun _ _ => rfl)
  · simp [spec_ok, ARep.parts, AParts.empty, alloc.vec.Vec.new]
  · exact insts_loop_spec h.2.2.1 _ (fun _ _ => rfl)

/-! ## `forced_insts` -/

/-- The loop of `forced_insts`: every instance, with the place that forcing it reads. -/
theorem forced_loop_spec (W : eval.query.world.World) (f e : Usize) (js : alloc.vec.Vec Usize) :
    eval.query.world.World.forced_insts_loop W (alloc.vec.Vec.new _) f e js 0#usize ⦃ r =>
      ∃ out : alloc.vec.Vec (Usize × Option eval.outcome.Place),
        r = (W.ctx.program, W.ctx.annotations, W.ctx.tables, W.ctx.request, W.kind, W.table,
          W.finished, W.waiting, W.prev, W.changed, W.later, W.made, W.asked, W.wanted, W.runs,
          W.gives, W.stack, W.paths, W.named, W.met, W.ways, W.walk_index, W.walks, W.globals,
          W.global_sets, out) ∧
        out.val = js.val.map
          (fun j => (j, some ({ frame := f, expr := e } : eval.outcome.Place))) ⦄ := by
  unfold eval.query.world.World.forced_insts_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec (Usize × Option eval.outcome.Place) × Usize =>
      js.val.length - q.2.val)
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
      obtain ⟨out1, ho1, ho1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec out
        (j, some ({ frame := f, expr := e } : eval.outcome.Place)) (by omega))
      rw [ho1, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      rw [hi2, bind_ok, spec_ok]
      have hi2' : i2.val = i.val + 1 := by simpa using hi2v
      refine ⟨⟨show i2.val ≤ js.val.length by omega, ?_⟩,
        show js.val.length - i2.val < js.val.length - i.val by omega⟩
      show out1.val = _
      rw [ho1v, hi2', List.take_add_one, hj, ho]
      simp
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = js.val.length := by
        have : ¬ i.val < js.val.length := by simpa using hlt
        omega
      rw [this, List.take_length] at ho
      exact ⟨out, rfl, ho⟩
  · exact ⟨by simp, by simp [alloc.vec.Vec.new]⟩

/-- What `forced_insts` gives of an element `τ`: the instances that its record says it may force to,
each with the place that forcing it reads (none for a ready value), at most as many as the cells. -/
structure ForcedOk (nodes : List ir.program.Node) (R : Place → ARec) (heap : eval.heap.Heap)
    (τ : Thunk) (fs : List (Usize × Option eval.outcome.Place)) : Prop where
  insts : List.Forall₂ (fun x J => InstanceRep nodes heap x.1.val J) fs (forcedInsts R τ)
  ready : ∀ v, τ = .ready v → ∀ x ∈ fs, x.2 = none
  pending : ∀ e Ψ, τ = .pending e Ψ → ∀ x ∈ fs, ∃ p, x.2 = some p ∧ PlaceRep nodes heap p ⟨Ψ, e⟩
  len : fs.length ≤ heap.cells.val.length

theorem ForcedOk.mono {heap' : eval.heap.Heap} (he : HeapExtends heap heap') {τ : Thunk}
    {fs : List (Usize × Option eval.outcome.Place)} (h : ForcedOk nodes R heap τ fs) :
    ForcedOk nodes R heap' τ fs :=
  ⟨h.insts.imp fun _ _ h => gv_instanceRep_ext he h, h.ready,
    fun e Ψ hτ x hx => (h.pending e Ψ hτ x hx).imp fun _ h => ⟨h.1, heapExtends_place he h.2⟩,
    h.len.trans he.1.length_le⟩

/-- **`World::forced_insts`** of an element whose place, when it is pending, is below `π`. -/
theorem forced_insts_spec (A : At nodes c w R E id.val π pi W heap ps) {t : Usize} {τ : Thunk}
    (ht : ThunkRep nodes heap t.val τ)
    (hb : ∀ e Ψ, τ = .pending e Ψ → Below w c.ann π ⟨Ψ, e⟩) :
    eval.query.world.World.forced_insts W heap t ⦃ r => r.2.2 = heap ∧
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 heap fun fs _ =>
        ForcedOk nodes R heap τ fs.val ∧
        ∀ e Ψ, τ = .pending e Ψ → Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩) ⦄ := by
  unfold eval.query.world.World.forced_insts
  cases ht with
  | @ready _ v x hc hv =>
    rw [given_index_cell heap t _ hc, bind_ok]
    dsimp only
    by_cases hx : ∃ I, x = .inst I
    · obtain ⟨I, rfl⟩ := hx
      obtain ⟨j, hj, j', rfl, hjr⟩ := spec_imp_exists (gv_instance_of_value hv)
      rw [hj, bind_ok]
      dsimp only
      obtain ⟨out, ho, hov⟩ := spec_imp_exists (alloc.vec.Vec.push_spec
        (alloc.vec.Vec.new (Usize × Option eval.outcome.Place)) (j', none)
        (by have := usize_big; simp [alloc.vec.Vec.new]; omega))
      rw [ho, bind_ok, spec_ok]
      have hov' : out.val = [(j', none)] := by rw [hov]; simp [alloc.vec.Vec.new]
      refine ⟨rfl, A.ok ⟨?_, fun _ _ h => by cases h⟩⟩
      rw [hov']
      refine ⟨.cons hjr .nil, fun _ _ y hy => by simp at hy; rw [hy], fun _ _ h => (by cases h), ?_⟩
      have := (List.getElem?_eq_some_iff.mp hc).1
      simp; omega
    · have hn : eval.cells.instance_of_value heap v = ok none := by
        cases hv <;> first
          | exact absurd ⟨_, rfl⟩ hx
          | exact given_instance_of_value_other _ _ _ (by assumption) (by intro i h; cases h)
      rw [hn, bind_ok, spec_ok]
      refine ⟨rfl, A.ok ⟨⟨?_, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new],
        by simp [alloc.vec.Vec.new]⟩, fun _ _ h => by cases h⟩⟩
      have : forcedInsts R (.ready x) = [] := by
        cases x <;> first | rfl | exact absurd ⟨_, rfl⟩ hx
      rw [this]
      simp [alloc.vec.Vec.new]
  | @pending _ e f x Φ hc hex hf =>
    rw [given_index_cell heap t _ hc, bind_ok]
    dsimp only
    have hp : PlaceRep nodes heap { frame := f, expr := e } ⟨Φ, x⟩ := ⟨hf, hex⟩
    refine spec_bind (rep_spec A hp (hb x Φ rfl)) ?_
    rintro ⟨r, W1⟩ hr
    simp only [uncurry]
    cases r with
    | Err h =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
      exact ⟨trivial, hr.err⟩
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨ps1, n, M, K, hra, hrec⟩ := hr
      refine spec_bind (insts_of_spec hra) ?_
      rintro js ⟨hjs, hjsl⟩
      refine spec_bind (forced_loop_spec W1 f e js) ?_
      rintro _ ⟨out, rfl, hov⟩
      simp only [uncurry]
      refine (spec_ok _).mpr ⟨rfl, ps1, n, M, K, ?_, fun e' Ψ' h => by cases h; exact hrec⟩
      rw [hov]
      refine ⟨List.forall₂_map_left_iff.mpr hjs, fun _ h => (by cases h), fun e' Ψ' h y hy => ?_, by
        simpa using hjsl⟩
      cases h
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
      exact ⟨_, rfl, hp⟩

end Lemma.Link.WorldEnsure
