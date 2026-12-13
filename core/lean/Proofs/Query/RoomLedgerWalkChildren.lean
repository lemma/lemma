module
public import Proofs.Query.ChildTrace

/-! The room of the walks, route B, layer 5 (rd-run-18): the rows of a list a walk reads
(`forced_insts`, `rows_of_element`, `row_children`) in the ledger.

The elements of a list a walk reads are ready (`ReadReady`): forcing an element changes neither
the world nor the heap and gives at most one instance, so the states of `row_children` are at most
the elements of the list. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld


open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room Lemma.Link.Lists

/-- What a function of the walk gives in the ledger (`WalkPost` with `WS` for `Stp` and the load):
an `Ok` is what `Q` says, and an `Err` names a place `D` says of, which is not finished. -/
def WalkPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : WalkBudget)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    {α : Type} (Q : eval.heap.Heap → List Place → α → Prop) (D : Place → Prop)
    (q : core.result.Result α eval.outcome.Place × eval.query.world.World × eval.heap.Heap) :
    Prop :=
  ∃ ps', WS nodes P A N U heapB w wid T rs W heap ps q.2.1 q.2.2 ps' ∧
    (∀ r, q.1 = .Ok r → Q q.2.2 ps' r) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2 e σ ∧ D σ ∧ Unfin q.2.1 ps' σ)

/-! ## A ready element -/

/-- **`World::forced_insts` of a ready element**: the world and the heap are kept, and at most one
instance, read by no place. -/
theorem forced_ready {nodes : List ir.program.Node} {w : World} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {t : Usize} {v : Value}
    (ht : ThunkRep nodes heap t.val (.ready v)) :
    eval.query.world.World.forced_insts W heap t ⦃ q => q.2.1 = W ∧ q.2.2 = heap ∧
      ∃ fs, q.1 = .Ok fs ∧ ForcedOk nodes w heap (.ready v) fs.val ∧ fs.val.length ≤ 1 ∧
        ∀ x ∈ fs.val, x.2 = none ⦄ := by
  unfold eval.query.world.World.forced_insts
  cases ht with
  | @ready _ v' x hc hv =>
    rw [given_index_cell heap t _ hc, bind_ok]
    dsimp only
    by_cases hx : ∃ I, v = .inst I
    · obtain ⟨I, rfl⟩ := hx
      obtain ⟨j, hj, hjr⟩ := spec_imp_exists (gv_instance_of_value hv)
      rw [hj, bind_ok]
      obtain ⟨j', rfl, hjr'⟩ := hjr
      dsimp only
      have hjl : j'.val < heap.cells.val.length := by
        cases hjr'; exact (List.getElem?_eq_some_iff.mp (by assumption)).1
      obtain ⟨out, ho, hov⟩ := vpush_ok (alloc.vec.Vec.new (Usize × Option eval.outcome.Place))
        (j', none) (by simp; have := heap.cells.property; omega)
      rw [ho, bind_ok, spec_ok]
      refine ⟨rfl, rfl, out, rfl, ?_, by rw [hov]; simp, fun y hy => by
        rw [hov] at hy; simp at hy; subst hy; rfl⟩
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
      · simp
        omega
    · rw [instance_of_value_none hv (fun I e => hx ⟨I, e⟩), bind_ok, spec_ok]
      refine ⟨rfl, rfl, alloc.vec.Vec.new _, rfl, ?_, by simp [alloc.vec.Vec.new],
        fun y hy => by simp [alloc.vec.Vec.new] at hy⟩
      refine ⟨fun y hy => by simp [alloc.vec.Vec.new] at hy, fun J hJ => ?_,
        fun y hy => by simp [alloc.vec.Vec.new] at hy, by simp [alloc.vec.Vec.new],
        fun y hy => by simp [alloc.vec.Vec.new] at hy⟩
      cases hJ
      exact absurd ⟨J, rfl⟩ hx

/-! ## `rows_of_element` of a ready element -/

/-- The invariant of the loop of `rows_of_element` when no instance is forced by a place. -/
abbrev RowsElInvR (nodes : List ir.program.Node) (w : World) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place)
    (s : eval.query.world.Reached) (τ : Thunk) (K : Key) (k : Option Usize) (lp : Place)
    (fs : List (Usize × Option eval.outcome.Place)) (out : List eval.query.world.Reached) (lid : Usize)
    (x : WTup (eval.query.world.Reached × alloc.vec.Vec eval.query.world.Reached × Usize)) :
    Prop :=
  ∃ (out' : alloc.vec.Vec eval.query.world.Reached) (j : Usize) (new : List eval.query.world.Reached),
    x = tup W (s, out', j) ∧ j.val ≤ fs.length ∧ ReadsAll ps out'.val ∧ out'.val = out ++ new ∧
    (∀ y ∈ new, ReadBuild s.reads lid y.reads) ∧
    (∀ y ∈ new, ∃ J, InstanceRep nodes heap y.«instance».val J ∧ ForceOut w τ (.val (.inst J)) ∧
      RowAt K k J) ∧
    (∀ i y J, i < j.val → fs[i]? = some y → InstanceRep nodes heap y.1.val J → RowAt K k J →
      ∃ z ∈ new, InstanceRep nodes heap z.«instance».val J) ∧
    new.length ≤ j.val ∧
    (∀ y ∈ new, ∀ ρ, Holds ps y.reads ρ ↔ Holds ps s.reads ρ ∨ ρ = lp)

/-- **`World::rows_of_element` when no instance is forced by a place** (the instances of a ready
element): the world and the heap are kept; the rows, each reading what the state reads and the
list. -/
theorem rows_of_element_R {nodes : List ir.program.Node} {w : World}
    {W : eval.query.world.World} {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    {ps : List Place} {s : eval.query.world.Reached} (hsr : ReadsOk ps s.reads)
    {ra : eval.query.world.RowsAt}
    {K : Key} (hK : PathRep heap ra.key.val K) {lp : Place} (hlid : ps[ra.lid.val]? = some lp)
    {τ : Thunk}
    {fs : Slice (Usize × Option eval.outcome.Place)} (hfs : ForcedOk nodes w heap τ fs.val)
    (hnone : ∀ x ∈ fs.val, x.2 = none)
    {out : alloc.vec.Vec eval.query.world.Reached} (hout : ReadsAll ps out.val)
    (hroom : ps.length + fs.val.length + out.val.length + 3 ≤ Usize.max) :
    eval.query.world.World.rows_of_element W heap s ra fs out ⦃ r =>
      r.1 = W ∧ r.2.1 = heap ∧ ReadsAll ps r.2.2.val ∧
      ∃ new, r.2.2.val = out.val ++ new ∧
        (∀ y ∈ new, ReadBuild s.reads ra.lid y.reads) ∧
        (∀ y ∈ new, ∃ J, InstanceRep nodes heap y.«instance».val J ∧
          ForceOut w τ (.val (.inst J)) ∧ RowAt K ra.k J) ∧
        (∀ J, ForceOut w τ (.val (.inst J)) → RowAt K ra.k J →
          ∃ z ∈ new, InstanceRep nodes heap z.«instance».val J) ∧
        new.length ≤ fs.val.length ∧
        (∀ y ∈ new, ∀ ρ, Holds ps y.reads ρ ↔ Holds ps s.reads ρ ∨ ρ = lp) ⦄ := by
  obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := hfs
  unfold eval.query.world.World.rows_of_element eval.query.world.World.rows_of_element_loop
  refine spec_bind (Pₘ := fun x => ∃ (out' : alloc.vec.Vec eval.query.world.Reached)
    (new : List eval.query.world.Reached),
    x = tup W out' ∧ ReadsAll ps out'.val ∧ out'.val = out.val ++ new ∧
    (∀ y ∈ new, ReadBuild s.reads ra.lid y.reads) ∧
    (∀ y ∈ new, ∃ J, InstanceRep nodes heap y.«instance».val J ∧ ForceOut w τ (.val (.inst J)) ∧
      RowAt K ra.k J) ∧
    (∀ J, ForceOut w τ (.val (.inst J)) → RowAt K ra.k J →
      ∃ z ∈ new, InstanceRep nodes heap z.«instance».val J) ∧
    new.length ≤ fs.val.length ∧
    (∀ y ∈ new, ∀ ρ, Holds ps y.reads ρ ↔ Holds ps s.reads ρ ∨ ρ = lp)) ?_ ?_
  · apply loop.spec_decr_nat
      (measure := fun x => fs.val.length + 1 -
        x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val)
      (inv := RowsElInvR nodes w W heap ps s τ K ra.k lp fs.val out.val ra.lid)
    · rintro x ⟨out', j, new, rfl, hj, hrs, hov, builds, hnew, hcov, hnl, hhr⟩
      dsimp only [tup]
      unfold eval.query.world.World.rows_of_element_loop.body
      by_cases hlt : j < Slice.len fs
      · simp only [hlt, ↓reduceIte]
        have hlt' : j.val < fs.val.length := by simpa using hlt
        obtain ⟨y, hy⟩ : ∃ y, fs.val[j.val]? = some y := ⟨_, List.getElem?_eq_getElem hlt'⟩
        obtain ⟨i5, o⟩ := y
        rw [slice_index_ok hy, bind_ok]
        have hym := List.mem_of_getElem? hy
        obtain ⟨J, hJ, hJf⟩ := hf1 _ hym
        have hK' : PathRep heap ra.key.val K := hK
        obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; omega)
        have hj1' : j1.val = j.val + 1 := by simpa using hj1v
        refine spec_bind (row_at_spec hw hJ hK') ?_
        intro b hb
        cases b with
        | false =>
          have hnot : ¬ RowAt K ra.k J := fun hr => by simpa using hb.mpr hr
          show (do
            let (p1, a1, t1, r2, k1, i6, i7, pt1, v7, v8, v9, v10, v11, v12, i8, i9, kt3, kt4, r3,
              dt1, kt5, v13, s1, out1) ← (ok (tup W (s, out')) : Result _)
            let j1 ← j + 1#usize
            ok (cont (p1, a1, t1, r2, k1, i6, i7, pt1, v7, v8, v9, v10, v11, v12, i8, i9, kt3, kt4,
              r3, dt1, kt5, v13, s1, out1, j1))) ⦃ _ ⦄
          rw [bind_ok]
          show (do
            let j1 ← j + 1#usize
            ok (cont (tup W (s, out', j1)))) ⦃ _ ⦄
          rw [hj1, bind_ok, spec_ok]
          refine ⟨⟨out', j1, new, rfl, by omega, hrs, hov, builds, hnew,
            fun i y J' hi hy' hJ' hr => ?_, by omega, hhr⟩,
            show fs.val.length + 1 - j1.val < fs.val.length + 1 - j.val by omega⟩
          by_cases hij : i < j.val
          · exact hcov i y J' hij hy' hJ' hr
          · have : i = j.val := by omega
            subst this
            rw [hy] at hy'
            cases hy'
            obtain ⟨jj, hjj, hjy⟩ := hr
            exact absurd ⟨jj, (instanceRep_path hJ hJ').trans hjj, hjy⟩ hnot
        | true =>
          have hrow : RowAt K ra.k J := hb.mp rfl
          obtain ⟨xs, hxs, hxl⟩ := hsr
          have hxlen := readsOk_length hxs hxl
          have hlidl : ra.lid.val < ps.length := (List.getElem?_eq_some_iff.mp hlid).1
          have ho : o = none := hnone _ hym
          subst ho
          refine spec_bind (Pₘ := fun x => ∃ (out2 : alloc.vec.Vec eval.query.world.Reached)
            (rd : eval.query.table.IdSet), x = tup W (s, out2) ∧
            ReadBuild s.reads ra.lid rd ∧ ReadsOk ps rd ∧ out2.val = out'.val ++ [{ «instance» := i5, reads := rd }] ∧
            ∀ ρ, Holds ps rd ρ ↔ Holds ps s.reads ρ ∨ ρ = lp) ?_ ?_
          · simp only [↓reduceIte]
            refine spec_bind (with_call (idSet_copy_spec hxs (by omega))) ?_
            rintro rd0 ⟨copy,hrd0⟩
            refine spec_bind (with_call (idSet_insert_spec hrd0 ra.lid (by omega))) ?_
            rintro ⟨bb, rd1⟩ ⟨ins,-, hrd1⟩
            have hrd1ok : ReadsOk ps rd1 := ⟨_, hrd1, fun x hx => by
              split at hx
              · exact hxl x hx
              · rcases List.mem_append.mp hx with hx | hx
                · exact hxl x hx
                · simp at hx; omega⟩
            have hh1 : ∀ ρ, Holds ps rd1 ρ ↔ Holds ps s.reads ρ ∨ ρ = lp := fun ρ => by
              rw [holds_ins hrd0 hrd1 hlid, holds_copy hxs hrd0]
            show (do
              let (p2, a2, t2, r4, k2, i10, i11, pt2, v14, v15, v16, v17, v18, v19, i12, i13, kt6,
                kt7, r5, dt2, kt8, v20, reads2) ← (ok (tup W rd1) : Result _)
              let out2 ← alloc.vec.Vec.push out' { «instance» := i5, reads := reads2 }
              ok (p2, a2, t2, r4, k2, i10, i11, pt2, v14, v15, v16, v17, v18, v19, i12, i13, kt6,
                kt7, r5, dt2, kt8, v20, s, out2)) ⦃ _ ⦄
            rw [bind_ok]
            obtain ⟨out2, ho2, ho2v⟩ := vpush_ok out' { «instance» := i5, reads := rd1 }
              (by rw [hov]; simp; omega)
            show (do
              let out2 ← alloc.vec.Vec.push out' { «instance» := i5, reads := rd1 }
              ok (tup W (s, out2))) ⦃ _ ⦄
            rw [ho2, bind_ok, spec_ok]
            exact ⟨out2, rd1, rfl, ⟨rd0,bb,copy,ins⟩, hrd1ok, ho2v, hh1⟩
          · rintro x ⟨out2, rd, rfl, made, hrd, ho2, hhrd⟩
            show (do
              let j1 ← j + 1#usize
              ok (cont (tup W (s, out2, j1)))) ⦃ _ ⦄
            rw [hj1, bind_ok, spec_ok]
            have hJ2 : InstanceRep nodes heap i5.val J := hJ
            refine ⟨⟨out2, j1, new ++ [{ «instance» := i5, reads := rd }], rfl, by omega,
              fun y hy => ?_, by rw [ho2, hov, List.append_assoc],
              fun y hy => by
                rcases List.mem_append.mp hy with prev | last
                · exact builds y prev
                cases List.mem_singleton.mp last
                exact made, ?_,
              fun i y J' hi hy' hJ' hr => ?_, by simp; omega, fun y hy ρ => ?_⟩,
              show fs.val.length + 1 - j1.val < fs.val.length + 1 - j.val by omega⟩
            · rw [ho2] at hy
              rcases List.mem_append.mp hy with hy | hy
              · exact hrs y hy
              · simp only [List.mem_singleton] at hy
                subst hy
                exact hrd
            · intro y hy
              rcases List.mem_append.mp hy with hy | hy
              · exact hnew y hy
              · simp only [List.mem_singleton] at hy
                subst hy
                exact ⟨J, hJ2, hJf, hrow⟩
            · by_cases hij : i < j.val
              · obtain ⟨z, hz, hzr⟩ := hcov i y J' hij hy' hJ' hr
                exact ⟨z, List.mem_append_left _ hz, hzr⟩
              · have : i = j.val := by omega
                subst this
                rw [hy] at hy'
                cases hy'
                exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hJ'⟩
            · rcases List.mem_append.mp hy with hy | hy
              · exact hhr y hy ρ
              · simp only [List.mem_singleton] at hy
                subst hy
                exact hhrd ρ
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hje : j.val = fs.val.length := by
          have : ¬ j.val < fs.val.length := by simpa using hlt
          omega
        refine ⟨out', new, rfl, hrs, hov, builds, hnew, fun J' hJf' hr => ?_, by omega, hhr⟩
        obtain ⟨y, hy, hyJ⟩ := hf2 J' hJf'
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
        exact hcov i y J' (by rw [hje]; exact (List.getElem?_eq_some_iff.mp hi).1) hi hyJ hr
    · exact ⟨out, 0#usize, [], rfl, by simp, hout, by simp, fun y hy => by simp at hy,
        fun y hy => by simp at hy, fun i y J hi => by simp at hi, by simp,
        fun y hy => by simp at hy⟩
  · rintro x ⟨out', new, rfl, hrs, hov, builds, hnew, hcov, hnl, hhr⟩
    show (ok (W, heap, out') : Result _) ⦃ _ ⦄
    rw [spec_ok]
    exact ⟨rfl, rfl, hrs, new, hov, builds, hnew, hcov, hnl, hhr⟩

/-! ## Counting the children (rw-run-4) -/

/-- **Distinct instances that an application may be are at most one.** -/
theorem apply_insts_le_one {w : World} {Φ : Frame} {e : Expr} {d n : Nat} {o : Option Nat}
    (he : w.ctx.evidence.application d n = some (o, e)) {Js : List Instance} (hnd : Js.Nodup)
    (hJ : ∀ J ∈ Js, MayOut w ⟨Φ, e⟩ (.val (.inst J))) : Js.length ≤ 1 := by
  obtain ⟨f, args, rfl⟩ := evidence_apply he
  match Js, hnd, hJ with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: rest, hnd, hJ =>
    exfalso
    have hab : a = b :=
      (mayOut_apply (hJ a (by simp))).trans (mayOut_apply (hJ b (by simp))).symm
    exact (List.nodup_cons.mp hnd).1 (by rw [hab]; exact List.mem_cons_self)

/-- The instance of a ready element that is a row of the list at `K` (at the position `k`, or at any
position for `none`). -/
noncomputable def rowInst (K : Key) (k : Option Usize) : Thunk → Option Instance
  | .ready (.inst J) => if RowAt K k J then some J else none
  | _ => none

theorem rowInst_some {K : Key} {k : Option Usize} {τ : Thunk} {J : Instance}
    (h : rowInst K k τ = some J) : τ = .ready (.inst J) ∧ RowAt K k J := by
  unfold rowInst at h
  split at h
  · rename_i J'
    split at h
    · cases h
      exact ⟨rfl, by assumption⟩
    · cases h
  · cases h

theorem rowInst_of {K : Key} {k : Option Usize} {J : Instance} (h : RowAt K k J) :
    rowInst K k (.ready (.inst J)) = some J := by
  unfold rowInst
  simp [h]

/-- The rows of the elements `τs` of a list at `K`, one per element that is a ready row. -/
noncomputable def rowInsts (K : Key) (k : Option Usize) (τs : List Thunk) : List Instance :=
  τs.filterMap (rowInst K k)

/-- **Distinct elements give distinct rows.** -/
theorem rowInsts_nodup {K : Key} {k : Option Usize} {τs : List Thunk} (h : τs.Nodup) :
    (rowInsts K k τs).Nodup := by
  refine List.Nodup.filterMap (fun a a' b ha ha' => ?_) h
  rw [(rowInst_some (Option.mem_def.mp ha)).1, (rowInst_some (Option.mem_def.mp ha')).1]

theorem rowInsts_take_succ {K : Key} {k : Option Usize} {τs : List Thunk} {i : Nat} {τ : Thunk}
    (hτ : τs[i]? = some τ) :
    rowInsts K k (τs.take (i + 1)) = rowInsts K k (τs.take i) ++ (rowInst K k τ).toList := by
  unfold rowInsts
  rw [List.take_add_one, hτ, List.filterMap_append]
  cases h : rowInst K k τ <;> simp [h]

/-! ## The loop of `row_children` over ready elements -/

/-- The invariant of the loop of `row_children` over ready elements `τs`: the world and the heap are
kept, no place is needed, and the rows of the elements before `i`. -/
abbrev RowLoopInvR (nodes : List ir.program.Node) (w : World) (W0 : eval.query.world.World)
    (heap0 : eval.heap.Heap) (ps0 : List Place)
    (τs : List Thunk) (K : Key) (k : Option Usize) (is : eval.query.table.IdSet)
    (lp : Place) (lid : Usize) (inst key : Usize) (r0 : eval.query.table.Record)
    (q : eval.query.world.World × eval.heap.Heap × alloc.vec.Vec eval.query.world.Reached ×
      Option eval.outcome.Place × Usize) : Prop :=
  ElementPrefix W0 heap0 ⟨inst,is⟩ ⟨lid,key,k⟩ r0 q.2.2.2.2 q.2.2.1 ∧
    q.1 = W0 ∧ q.2.1 = heap0 ∧ q.2.2.2.1 = none ∧ q.2.2.2.2.val ≤ τs.length ∧
    ReadsAll ps0 q.2.2.1.val ∧
    (∀ y ∈ q.2.2.1.val, ∃ J, InstanceRep nodes heap0 y.«instance».val J ∧
      (∃ τ ∈ τs, ForceOut w τ (.val (.inst J)) ∧
        ∀ ρ, Holds ps0 y.reads ρ ↔ Holds ps0 is ρ ∨ ρ = lp ∨ ρ ∈ τ.reads) ∧ RowAt K k J) ∧
    (∀ i τ J, i < q.2.2.2.2.val → τs[i]? = some τ →
      ForceOut w τ (.val (.inst J)) → RowAt K k J →
      ∃ z ∈ q.2.2.1.val, InstanceRep nodes heap0 z.«instance».val J ∧
        ∀ ρ, Holds ps0 z.reads ρ ↔ Holds ps0 is ρ ∨ ρ = lp ∨ ρ ∈ τ.reads) ∧
    q.2.2.1.val.length ≤ q.2.2.2.2.val ∧
    (W0.finished.val[lid.val]? = some true → ∀ y ∈ q.2.2.1.val, ReadsFrom W0 is y.reads) ∧
    q.2.2.1.val.length ≤ (rowInsts K k (τs.take q.2.2.2.2.val)).length

/-- What the loop of `row_children` over ready elements gives. -/
abbrev RowLoopDoneR (nodes : List ir.program.Node) (w : World) (W0 : eval.query.world.World)
    (heap0 : eval.heap.Heap) (ps0 : List Place)
    (τs : List Thunk) (K : Key) (k : Option Usize) (is : eval.query.table.IdSet)
    (lp : Place) (lid : Usize) (inst key : Usize) (r0 : eval.query.table.Record)
    (r : WTup (eval.heap.Heap × alloc.vec.Vec eval.query.world.Reached ×
      Option eval.outcome.Place)) : Prop :=
  ∃ out : alloc.vec.Vec eval.query.world.Reached,
    r = tup W0 (heap0, out, none) ∧
    (∃ j : Usize, j.val = r0.elems.items.val.length ∧ ElementPrefix W0 heap0 ⟨inst,is⟩ ⟨lid,key,k⟩ r0 j out) ∧ ReadsAll ps0 out.val ∧
    (∀ y ∈ out.val, ∃ J, InstanceRep nodes heap0 y.«instance».val J ∧
      (∃ τ ∈ τs, ForceOut w τ (.val (.inst J)) ∧
        ∀ ρ, Holds ps0 y.reads ρ ↔ Holds ps0 is ρ ∨ ρ = lp ∨ ρ ∈ τ.reads) ∧ RowAt K k J) ∧
    (∀ τ ∈ τs, ∀ J, ForceOut w τ (.val (.inst J)) → RowAt K k J →
      ∃ z ∈ out.val, InstanceRep nodes heap0 z.«instance».val J ∧
        ∀ ρ, Holds ps0 z.reads ρ ↔ Holds ps0 is ρ ∨ ρ = lp ∨ ρ ∈ τ.reads) ∧
    out.val.length ≤ τs.length ∧
    (W0.finished.val[lid.val]? = some true → ∀ y ∈ out.val, ReadsFrom W0 is y.reads) ∧
    out.val.length ≤ (rowInsts K k τs).length

/-- **The loop of `row_children` over ready elements**: the world and the heap are kept; the rows
of every element, in order, at most one per element. -/
theorem row_loop_R {nodes : List ir.program.Node} {w : World} {W0 : eval.query.world.World}
    {heap0 : eval.heap.Heap} {ps0 : List Place} (hw0 : WfHeap nodes heap0)
    (hnd : ps0.Nodup) {r : eval.query.table.Record} {ts : List Nat}
    {τs : List Thunk} (hts : IdSetRep r.elems ts)
    (hτ : List.Forall₂ (fun i t => ThunkRep nodes heap0 i t) ts τs)
    (hready : ∀ τ ∈ τs, ∃ v, τ = .ready v)
    {inst : Usize} {is : eval.query.table.IdSet} (his : ReadsOk ps0 is) {lid key : Usize}
    {K : Key} {lp : Place} (hlid : ps0[lid.val]? = some lp) (hkey : PathRep heap0 key.val K)
    (k : Option Usize) (hroom : ps0.length + τs.length + 4 ≤ Usize.max) :
    eval.query.world.World.row_children_loop W0 heap0 inst is k (alloc.vec.Vec.new _) r lid key
      none 0#usize ⦃ RowLoopDoneR nodes w W0 heap0 ps0 τs K k is lp lid inst key r ⦄ := by
  have hlen : r.elems.items.val.length = τs.length := by
    rw [← hτ.length_eq, ← hts.1, List.length_map]
  unfold eval.query.world.World.row_children_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.world.World × eval.heap.Heap ×
      alloc.vec.Vec eval.query.world.Reached × Option eval.outcome.Place × Usize =>
      τs.length + 1 - q.2.2.2.2.val)
    (inv := RowLoopInvR nodes w W0 heap0 ps0 τs K k is lp lid inst key r)
  · rintro ⟨W1, heap1, out, need, i⟩ ⟨path, hW1, hh1, hneed, hi, hrs, hsnd, hcmp, hol, hrf, hcnt⟩
    dsimp only at hW1 hh1 hneed hi hrs hsnd hcmp hol hrf hcnt ⊢
    subst hW1 hh1 hneed
    unfold eval.query.world.World.row_children_loop.body
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
    by_cases hlt : i < alloc.vec.Vec.len r.elems.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < τs.length := by rw [← hlen]; simpa using hlt
      obtain ⟨t, τ, ht, hτi, htτ⟩ := forall₂_getElem?_both hτ (by rw [hτ.length_eq]; exact hlt')
      obtain ⟨u, hu, hut⟩ : ∃ u : Usize, r.elems.items.val[i.val]? = some u ∧ u.val = t := by
        have hm : (r.elems.items.val.map (·.val))[i.val]? = some t := by rw [hts.1]; exact ht
        rw [List.getElem?_map] at hm
        cases hu : r.elems.items.val[i.val]? with
        | none => rw [hu] at hm; cases hm
        | some u => rw [hu] at hm; cases hm; exact ⟨u, rfl, rfl⟩
      rw [vec_index_ok hu, bind_ok]
      obtain ⟨v, rfl⟩ := hready τ (List.mem_of_getElem? hτi)
      have htu : ThunkRep nodes heap1 u.val (.ready v) := hut ▸ htτ
      refine spec_bind (with_call (forced_ready (w := w) (W := W1) htu)) ?_
      rintro ⟨q, W2, heap2⟩ ⟨force, rfl, rfl, fs, rfl, hfs, hfl, hfn⟩
      dsimp only
      have hdv : (alloc.vec.Vec.deref fs).val = fs.val := by simp [alloc.vec.Vec.deref]
      step with with_call (rows_of_element_R (s := { «instance» := inst, reads := is })
        (fs := alloc.vec.Vec.deref fs) (τ := .ready v)
        (ra := { lid := lid, key := key, k := k }) hw0 his hkey hlid (by rw [hdv]; exact hfs)
        (by rw [hdv]; exact hfn) hrs (by rw [hdv]; omega)) as
        ⟨x3, element, hW3, hh3, hrs3, new, ho2, builds, hnew, hcov, hnl, hhr⟩
      obtain ⟨W3, heap3, out2⟩ := x3
      dsimp only at hW3 hh3 hrs3 ho2 hnew hcov hnl hhr
      subst hW3 hh3
      rw [hdv] at hnl
      show (do
        let (self2, heap2, out1, need1) ← (ok (_, _, out2, none) : Result _)
        let i4 ← i + 1#usize
        ok (cont (self2, heap2, out1, need1, i4))) ⦃ _ ⦄
      rw [bind_ok]
      show (do
        let i4 ← i + 1#usize
        ok (cont (_, _, out2, none, i4))) ⦃ _ ⦄
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize)
        (by have := alloc.vec.Vec.len_ineq r.elems.items; simp; omega)
      have hi2' : i2.val = i.val + 1 := by simpa using hi2v
      rw [hi2, bind_ok, spec_ok]
      refine ⟨ElementPrefix.next path hu force hfl hfn element ⟨new,ho2,builds⟩ hi2 hi2',
        rfl, rfl, rfl, show i2.val ≤ τs.length by omega, hrs3, fun y hy => ?_,
        fun i' τ' J hi' hτ' hJ hr => ?_, ?_, fun hlf y hy => ?_, ?_, ?_⟩
      rotate_right
      rotate_right
      · show out2.val.length ≤ (rowInsts K k (τs.take i2.val)).length
        rw [hi2', rowInsts_take_succ hτi, List.length_append, ho2, List.length_append]
        cases hri : rowInst K k (.ready v) with
        | some J => simp only [Option.toList_some, List.length_singleton]; omega
        | none =>
          have hnew0 : new = [] := by
            cases new with
            | nil => rfl
            | cons y ys =>
              obtain ⟨J, -, hτJ, hr⟩ := hnew y (List.mem_cons_self)
              cases hτJ
              rw [rowInst_of hr] at hri
              cases hri
          subst hnew0
          simp only [Option.toList_none, List.length_nil]
          omega
      · show τs.length + 1 - i2.val < τs.length + 1 - i.val
        omega
      · rw [ho2] at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hsnd y hy
        · obtain ⟨J, hJ, hτJ, hr⟩ := hnew y hy
          refine ⟨J, hJ, ⟨.ready v, List.mem_of_getElem? hτi, hτJ, fun ρ => ?_⟩, hr⟩
          rw [hhr y hy ρ]
          simp [Thunk.reads]
      · change i' < i2.val at hi'
        rw [ho2]
        by_cases hii : i' < i.val
        · obtain ⟨z, hz, hzr, hzh⟩ := hcmp i' τ' J hii hτ' hJ hr
          exact ⟨z, List.mem_append_left _ hz, hzr, hzh⟩
        · have : i' = i.val := by omega
          subst this
          rw [hτi] at hτ'
          cases hτ'
          obtain ⟨z, hz, hzr⟩ := hcov J hJ hr
          refine ⟨z, List.mem_append_right _ hz, hzr, fun ρ => ?_⟩
          rw [hhr z hz ρ]
          simp [Thunk.reads]
      · show out2.val.length ≤ i2.val
        rw [ho2, List.length_append, hi2']
        omega
      · rw [ho2] at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hrf hlf y hy
        · have hyo : y ∈ out2.val := by rw [ho2]; exact List.mem_append_right _ hy
          refine readsFrom_of_holds hnd (hrs3 y hyo) fun ρ hρ => ?_
          rcases (hhr y hy ρ).mp hρ with h1 | rfl
          · exact Or.inl h1
          · exact Or.inr ⟨lid.val, hlid, hlf⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : i.val = τs.length := by
        have : ¬ i.val < τs.length := by rw [← hlen]; simpa using hlt
        omega
      refine ⟨out, rfl, ⟨i,hie.trans hlen.symm,path⟩, hrs, hsnd, fun τ hτm J hJ hr => ?_, by omega, hrf, ?_⟩
      rotate_left
      · rwa [List.take_of_length_le (by omega)] at hcnt
      obtain ⟨n, hn⟩ := List.getElem?_of_mem hτm
      exact hcmp n τ J (by rw [hie]; exact (List.getElem?_eq_some_iff.mp hn).1) hn hJ hr
  · exact ⟨.start, rfl, rfl, rfl, by simp, fun y hy => by simp at hy, fun y hy => by simp at hy,
      fun i τ J hi => by simp at hi, by simp, fun _ y hy => by simp at hy, by simp⟩

/-! ## `row_children` -/

section Ledger

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : WalkBudget}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {T : List Key} {rs : Runs}

/-- **`World::row_children` in the walk** (`row_children_spec` in the ledger): the instances at a
position of the list `l` of the instance of a state, at most as many as the cells; or the list,
when its record is not known. -/
theorem row_children_W {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World} (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap}
    (hreq : RequestRep heap W.ctx.request w.ctx.req) {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WalkState nodes P A N U heapB w wid T rs W heap ps) {s : eval.query.world.Reached} {I : Instance}
    (hs : InstanceRep nodes heap s.«instance».val I) (hsr : ReadsOk ps s.reads) {l : Usize}
    (hl : l.val < nameLimit) (k : Option Usize) (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (hU : RowsCover U w T I l.val) (hAI : ∃ κ rs, AInstanceAt w κ I rs) :
    eval.query.world.World.row_children W heap s l k ⦃ q =>
      (P.queryRoom A N ≤ roomCap → RowRun W heap s l k q) ∧
      WalkPostL nodes P A N U heapB w wid T rs W heap ps
        (fun heap' ps' (out : alloc.vec.Vec eval.query.world.Reached) =>
          Covers nodes heap' ps' (RowOf w I l.val k) out.val ∧
            out.val.length ≤ heap'.cells.val.length ∧
            (∀ y ∈ out.val, ∀ J, InstanceRep nodes heap' y.«instance».val J → ∀ ρ,
              Holds ps' y.reads ρ → RowRd w I l.val k (Holds ps s.reads) J ρ) ∧
            (∀ J ρ, RowRd w I l.val k (Holds ps s.reads) J ρ →
              ∃ y ∈ out.val, InstanceRep nodes heap' y.«instance».val J ∧ Holds ps' y.reads ρ) ∧
            ∃ Js : List Instance, Js.Nodup ∧ out.val.length ≤ Js.length ∧
              ∀ J ∈ Js, RowOf w I l.val k J)
        (RowDem w I l.val) q ∧
      (∀ r, q.1 = .Ok r → ∀ y ∈ r.val, ReadsFrom q.2.1 s.reads y.reads) ⦄ := by
  unfold eval.query.world.World.row_children
  step with with_call (rows_place_W hf hwe hc.nodes hc.agree hw hcs h hreq hs hl hroom hU) as ⟨o, heap1, placeCall, hS1, hRP⟩
  cases o with
  | none =>
    dsimp only
    rw [spec_ok]
    refine ⟨fun plan => .inl ⟨rowsAbsent placeCall (walkCounts plan hf hS1.wl hS1.stp.wf).1,rfl⟩, ?_, fun r hr y hy => by
      injection hr with hr; subst hr; simp [alloc.vec.Vec.new] at hy⟩
    refine ⟨ps, hS1, fun r hr => ?_, fun e he => (by cases he)⟩
    injection hr with hr
    subst hr
    refine ⟨⟨fun x hx => by simp at hx, fun x hx => by simp at hx, fun J hJ => ?_⟩, by simp,
      fun y hy => by simp at hy, fun J ρ hJ => ?_, [], List.nodup_nil, by simp,
      fun J hJ => by simp at hJ⟩
    · obtain ⟨D, m, t, hD, hm, hRR, -⟩ := hJ
      exact absurd hRR (hRP D m hD hm)
    · obtain ⟨D, m, t, hD, hm, hRR, -⟩ := hJ
      exact absurd hRR (hRP D m hD hm)
  | some p =>
    dsimp only
    obtain ⟨D, m, hD, hm, hRR, hpp⟩ := hRP
    have hπ := (hU.2 D m hD hm hRR).2
    step with with_call (recall_W E h64 hf hwe hS1.stp.wf hS1.small hS1.wl hpp hπ hroom) as
      ⟨r, W2, heap2, recallCall, ps2, hS2, hmem2, hok, herr⟩
    cases r with
    | Err q =>
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      refine ⟨fun plan => .inr ⟨p,heap1,
          rowsMade placeCall (walkCounts plan hf hS1.wl hS1.stp.wf).1,recallCall⟩, ?_, fun r hr => by cases hr⟩
      obtain ⟨rfl, hu⟩ := herr _ rfl
      refine ⟨ps2, hS1.trans hS2, fun r hr => (by cases hr), fun e' he' => ?_⟩
      injection he' with he'
      subst he'
      exact ⟨_, gv_placeRep_ext hS2.stp.ext hpp, ⟨D, m, hD, hm, hRR, Or.inl rfl⟩, hu⟩
    | Ok val =>
      rw [branch_ok', bind_ok]
      obtain ⟨a, hra, har, hfin, source⟩ := hok val rfl
      obtain ⟨ts, hts, hτ⟩ := hra.2.1
      have hp2 := gv_placeRep_ext hS2.stp.ext hpp
      step with with_call (id_W hf hwe hS2.stp.wf hS2.small hS2.wl hp2 hπ hroom) as ⟨lid, W3, idCall, ps3, hlid, hS3⟩
      have hs2 := gv_instanceRep_ext (heapExtends_trans hS1.stp.ext hS2.stp.ext) hs
      step with with_call (gv_instance_path hs2) as ⟨base, baseCall, hbase⟩
      obtain ⟨key, heap4, hpush, hkey, hS4⟩ := ws_path_pushR (s := .Label l) (g := .label l.val) hf
        hwe hS3.stp.wf hS3.small hS3.wl hroom hbase ⟨rfl, hl⟩ (hU.1 hRR.1)
      rw [hpush, bind_ok]
      have hτ4 : List.Forall₂ (fun i t => ThunkRep nodes heap4 i t) ts a.elems :=
        hτ.imp fun _ _ ht => heapExtends_thunk hS4.stp.ext ht
      have hsr4 : ReadsOk ps3 s.reads := readsOk_mono ((hS1.trans hS2).trans hS3).stp.pre hsr
      have hts_len : a.elems.length ≤ heap4.cells.val.length := by
        rw [← hτ.length_eq]
        have := nodup_length_le hts.2.1 (thunks_lt hτ)
        have : heap2.cells.val.length ≤ heap4.cells.val.length := hS4.stp.ext.1.length_le
        omega
      have hW4 := wl_load hS4.wl.1 hS4.stp.wf hf
      unfold wlR at hW4
      obtain ⟨κ, rsA, hAI⟩ := hAI
      have hready := readReady_of E κ rsA I l.val D m hAI hD hm hRR a har
      refine spec_bind (row_loop_R (w := w) hS4.stp.wf hS4.wl.1.rep.table.2.1 hts hτ4 hready hsr4
        hlid hkey k (by omega)) ?_
      rintro _ ⟨out, rfl, ⟨j,last,events⟩, hrs, hsnd, hcmp, hol, hrf5, hcntR⟩
      have hlf : W3.finished.val[lid.val]? = some true := by
        obtain ⟨i0, hi0, hf0⟩ := pFin_of_finRec hfin
        have hi0' := getElem?_of_prefix hS3.stp.pre hi0
        have hil : i0 < ps3.length := (List.getElem?_eq_some_iff.mp hi0').1
        have e : i0 = lid.val := (List.Nodup.getElem?_inj hil hS3.wl.1.rep.table.2.1).mp
          (hi0'.trans hlid.symm)
        subst e
        exact hS3.stp.keeps.1.1.1 _ hf0
      have hS := ((hS1.trans hS2).trans hS3).trans hS4
      show (ok (core.result.Result.Ok out, W3, heap4) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      refine ⟨fun plan => ?_, ?_, fun r hr y hy => by
        injection hr with hr; subst hr; exact hrf5 hlf y hy⟩
      · have c2 := walkCounts plan hf hS2.wl hS2.stp.wf
        have c4 := walkCounts plan hf hS4.wl hS4.stp.wf
        exact .inr ⟨p,heap1,
          rowsMade placeCall (walkCounts plan hf hS1.wl hS1.stp.wf).1,val,W2,heap2,lid,base,key,j,recallCall,
          ⟨c2.1,nodes,ps2,a,c2.2,hra,_,source⟩,idCall,baseCall,Machine.GlobalBytes.pathStore hpush c4.1,last,events,
          hol.trans (hts_len.trans c4.1),fun x hx => ⟨ps3,c4.2,hrs x hx⟩⟩
      refine ⟨ps3, hS, fun r hr => ?_, fun e he => (by cases he)⟩
      injection hr with hr
      subst hr
      have hsx : ∀ ρ, Holds ps3 s.reads ρ ↔ Holds ps s.reads ρ := fun ρ =>
        holds_iff ((hS1.trans hS2).trans hS3).stp.pre hsr
      have hτnd : a.elems.Nodup :=
        nodup_of_forall₂ (R := fun i t => ThunkRep nodes heap4 i t)
          (fun i i' t h1 h2 => (wfHeap_iff.mp hS4.stp.wf).2.1.thunk _ _ _ h1 h2) hτ4 hts.2.1
      refine ⟨⟨hrs, fun y hy => ?_, fun J hJ => ?_⟩, hol.trans hts_len, fun y hy J hJ ρ hρ => ?_,
        fun J ρ hJ => ?_, rowInsts _ k a.elems, rowInsts_nodup hτnd, hcntR, fun J hJ => ?_⟩
      rotate_right
      · obtain ⟨τ, hτm, hτJ⟩ := List.mem_filterMap.mp hJ
        obtain ⟨rfl, hra⟩ := rowInst_some hτJ
        exact ⟨D, m, _, hD, hm, hRR, (har.elems _).mpr (Or.inl hτm), .ready, hra⟩
      · obtain ⟨J, hJ, ⟨τ, hτm, hτJ, -⟩, hra⟩ := hsnd y hy
        exact ⟨J, hJ, D, m, τ, hD, hm, hRR, (har.elems τ).mpr (Or.inl hτm), hτJ, hra⟩
      · obtain ⟨D', m', t, hD', hm', -, hEF, hFO, hra⟩ := hJ
        rw [hD] at hD'
        cases hD'
        rw [hm] at hm'
        cases hm'
        rcases (har.elems t).mp hEF with ht | ⟨σ, -, v, ts', x, -, -, rfl, -⟩
        · obtain ⟨z, hz, hzr, -⟩ := hcmp t ht J hFO hra
          exact ⟨z, hz, hzr⟩
        · cases hFO
          rcases har.readyCovered _ hEF with hrig | ⟨t', ht', hFO'⟩
          · exact absurd rfl (Value.Rigid.ne_inst hrig J)
          · obtain ⟨z, hz, hzr, -⟩ := hcmp t' ht' J hFO' hra
            exact ⟨z, hz, hzr⟩
      · obtain ⟨J0, hJ0, ⟨τ, hτm, hτJ, hhy⟩, hra⟩ := hsnd y hy
        have := Lists.instanceFun hJ0 _ hJ
        subst this
        refine ⟨D, m, τ, hD, hm, hRR, (har.elems τ).mpr (Or.inl hτm), hτJ, hra, ?_⟩
        rcases (hhy ρ).mp hρ with h1 | h1 | h1
        · exact Or.inl ((hsx ρ).mp h1)
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)
      · obtain ⟨D', m', t, hD', hm', -, hEF, hFO, hra, hρ⟩ := hJ
        rw [hD] at hD'
        cases hD'
        rw [hm] at hm'
        cases hm'
        rcases (har.elems t).mp hEF with ht | ⟨σ, -, v, ts', x, -, -, rfl, -⟩
        · obtain ⟨z, hz, hzr, hzh⟩ := hcmp t ht J hFO hra
          refine ⟨z, hz, hzr, (hzh ρ).mpr ?_⟩
          rcases hρ with h1 | h1 | h1
          · exact Or.inl ((hsx ρ).mpr h1)
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h1)
        · cases hFO
          rcases har.readyCovered _ hEF with hrig | ⟨t', ht', hFO'⟩
          · exact absurd rfl (Value.Rigid.ne_inst hrig J)
          · obtain ⟨z, hz, hzr, hzh⟩ := hcmp t' ht' J hFO' hra
            refine ⟨z, hz, hzr, (hzh ρ).mpr ?_⟩
            rcases hρ with h1 | h1 | h1
            · exact Or.inl ((hsx ρ).mpr h1)
            · exact Or.inr (Or.inl h1)
            · simp [Thunk.reads] at h1

end Ledger

end Lemma.Link.QueryWorld
