module
public import Proofs.Query.RustWorldGlobalApp

/-! Part C9d of goal 5: the rows of a list of an instance reached by a walk of `world.rs`
(`rows_of_element`, `row_children`, `AInstanceAt.row`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-- The fields of a world followed by a value of `α`: the type of `tup`. -/
abbrev WTup (α : Type) : Type :=
  ir.program.Program × ir.annotations.Annotations × eval.context.Tables × eval.request.Request ×
    eval.query.world.Kind × Usize × Usize × eval.query.table.PlaceTable ×
    alloc.vec.Vec (Option Usize) × alloc.vec.Vec (alloc.vec.Vec eval.query.canon.Swap) ×
    alloc.vec.Vec Bool × alloc.vec.Vec Bool × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
    alloc.vec.Vec eval.outcome.Place × Usize × Usize × eval.table.KeyTable × eval.table.KeyTable ×
    eval.query.canon.Renamer × eval.query.table.DepthTable × eval.table.KeyTable ×
    alloc.vec.Vec eval.query.world.Globals × α

/-- One instance cell has one path. -/
theorem instanceRep_path {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat}
    {J J' : Instance} (h : InstanceRep nodes heap i J) (h' : InstanceRep nodes heap i J') :
    J.path = J'.path := by
  cases h with
  | mk hc _ hp _ _ =>
    cases h' with
    | mk hc' _ hp' _ _ =>
      rw [hc] at hc'
      simp only [Option.some.injEq, eval.heap.Cell.Instance.injEq] at hc'
      obtain ⟨-, rfl, -⟩ := hc'
      exact given_pathRep_functional hp hp'

/-- An instance at a position of the list at the key `K`: the position `k` when one is given. -/
def RowAt (K : Key) (k : Option Usize) (J : Instance) : Prop :=
  ∃ j, J.path = K ++ [.position j] ∧ ∀ y, k = some y → j = y.val

/-- The invariant of the loop of `rows_of_element`. -/
abbrev RowsElInv (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (s : eval.query.world.Reached) (τ : Thunk) (K : Key) (k : Option Usize) (lp : Place)
    (fs : List (Usize × Option eval.outcome.Place)) (out : List eval.query.world.Reached)
    (x : WTup (eval.query.world.Reached × alloc.vec.Vec eval.query.world.Reached × Usize)) :
    Prop :=
  ∃ (W' : eval.query.world.World) (out' : alloc.vec.Vec eval.query.world.Reached) (j : Usize)
    (ps' : List Place) (new : List eval.query.world.Reached),
    x = tup W' (s, out', j) ∧ j.val ≤ fs.length ∧ Stp nodes w wid T W heap ps W' heap ps' ∧
    load W' heap ps' ≤ load W heap ps + j.val ∧ ReadsAll ps' out'.val ∧ out'.val = out ++ new ∧
    (∀ y ∈ new, ∃ J, InstanceRep nodes heap y.«instance».val J ∧ ForceOut w τ (.val (.inst J)) ∧
      RowAt K k J) ∧
    (∀ i y J, i < j.val → fs[i]? = some y → InstanceRep nodes heap y.1.val J → RowAt K k J →
      ∃ z ∈ new, InstanceRep nodes heap z.«instance».val J) ∧
    new.length ≤ j.val ∧
    (∀ y ∈ new, ∀ ρ, Holds ps' y.reads ρ ↔ Holds ps s.reads ρ ∨ ρ = lp ∨ ρ ∈ τ.reads)

/-- What the loop of `rows_of_element` gives. -/
abbrev RowsElDone (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (s : eval.query.world.Reached) (τ : Thunk) (K : Key)
    (k : Option Usize) (lp : Place) (fs : List (Usize × Option eval.outcome.Place))
    (out : List eval.query.world.Reached) (x : WTup (alloc.vec.Vec eval.query.world.Reached)) :
    Prop :=
  ∃ (W' : eval.query.world.World) (out' : alloc.vec.Vec eval.query.world.Reached)
    (ps' : List Place) (new : List eval.query.world.Reached),
    x = tup W' out' ∧ Stp nodes w wid T W heap ps W' heap ps' ∧
    load W' heap ps' ≤ load W heap ps + fs.length ∧ ReadsAll ps' out'.val ∧ out'.val = out ++ new ∧
    (∀ y ∈ new, ∃ J, InstanceRep nodes heap y.«instance».val J ∧ ForceOut w τ (.val (.inst J)) ∧
      RowAt K k J) ∧
    (∀ J, ForceOut w τ (.val (.inst J)) → RowAt K k J →
      ∃ z ∈ new, InstanceRep nodes heap z.«instance».val J) ∧
    new.length ≤ fs.length ∧
    (∀ y ∈ new, ∀ ρ, Holds ps' y.reads ρ ↔ Holds ps s.reads ρ ∨ ρ = lp ∨ ρ ∈ τ.reads)

/-- **`World::rows_of_element`**: the instances an element may force to that are rows at the
position, each reading what the state reads, the list and the place forcing it reads. -/
theorem rows_of_element_spec {nodes : List ir.program.Node} {w : World} {wid : Bool}
    {T : List Key} (hwe : WfExprs nodes) {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    {s : eval.query.world.Reached} (hsr : ReadsOk ps s.reads) {ra : eval.query.world.RowsAt}
    {K : Key} (hK : PathRep heap ra.key.val K) {lp : Place} (hlid : ps[ra.lid.val]? = some lp)
    {τ : Thunk}
    {fs : Slice (Usize × Option eval.outcome.Place)} (hfs : ForcedOk nodes w heap τ fs.val)
    {out : alloc.vec.Vec eval.query.world.Reached} (hout : ReadsAll ps out.val)
    (hroom : load W heap ps + fs.val.length + out.val.length + 3 ≤ Usize.max) :
    eval.query.world.World.rows_of_element W heap s ra fs out ⦃ r => ∃ ps',
      Stp nodes w wid T W heap ps r.1 r.2.1 ps' ∧ r.2.1 = heap ∧
      load r.1 r.2.1 ps' ≤ load W heap ps + fs.val.length ∧ ReadsAll ps' r.2.2.val ∧
      ∃ new, r.2.2.val = out.val ++ new ∧
        (∀ y ∈ new, ∃ J, InstanceRep nodes heap y.«instance».val J ∧
          ForceOut w τ (.val (.inst J)) ∧ RowAt K ra.k J) ∧
        (∀ J, ForceOut w τ (.val (.inst J)) → RowAt K ra.k J →
          ∃ z ∈ new, InstanceRep nodes heap z.«instance».val J) ∧
        new.length ≤ fs.val.length ∧
        (∀ y ∈ new, ∀ ρ, Holds ps' y.reads ρ ↔ Holds ps s.reads ρ ∨ ρ = lp ∨ ρ ∈ τ.reads) ⦄ := by
  obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := hfs
  have hL0 : ps.length ≤ load W heap ps := by unfold load; omega
  unfold eval.query.world.World.rows_of_element eval.query.world.World.rows_of_element_loop
  refine spec_bind (Pₘ := RowsElDone nodes w wid T W heap ps s τ K ra.k lp fs.val out.val) ?_ ?_
  · apply loop.spec_decr_nat
      (measure := fun x => fs.val.length + 1 -
        x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val)
      (inv := RowsElInv nodes w wid T W heap ps s τ K ra.k lp fs.val out.val)
    · rintro x ⟨W', out', j, ps', new, rfl, hj, hS, hl, hrs, hov, hnew, hcov, hnl, hhr⟩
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
        have hpl' : ps'.length ≤ load W' heap ps' := by unfold load; omega
        refine spec_bind (row_at_spec hS.wf hJ hK') ?_
        intro b hb
        cases b with
        | false =>
          have hnot : ¬ RowAt K ra.k J := fun hr => by simpa using hb.mpr hr
          show (do
            let (p1, a1, t1, r2, k1, i6, i7, pt1, v7, v8, v9, v10, v11, v12, i8, i9, kt3, kt4, r3,
              dt1, kt5, v13, s1, out1) ← (ok (tup W' (s, out')) : Result _)
            let j1 ← j + 1#usize
            ok (cont (p1, a1, t1, r2, k1, i6, i7, pt1, v7, v8, v9, v10, v11, v12, i8, i9, kt3, kt4,
              r3, dt1, kt5, v13, s1, out1, j1))) ⦃ _ ⦄
          rw [bind_ok]
          show (do
            let j1 ← j + 1#usize
            ok (cont (tup W' (s, out', j1)))) ⦃ _ ⦄
          rw [hj1, bind_ok, spec_ok]
          refine ⟨⟨W', out', j1, ps', new, rfl, by omega, hS, by omega, hrs, hov, hnew,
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
          obtain ⟨xs, hxs, hxl⟩ := readsOk_mono hS.pre hsr
          have hxlen := readsOk_length hxs hxl
          have hlid' : ps'[ra.lid.val]? = some lp := getElem?_of_prefix hS.pre hlid
          have hlidl : ra.lid.val < ps'.length := (List.getElem?_eq_some_iff.mp hlid').1
          have hsx : ∀ ρ, Holds ps' s.reads ρ ↔ Holds ps s.reads ρ := fun ρ => holds_iff hS.pre hsr
          refine spec_bind (Pₘ := fun x => ∃ (W2 : eval.query.world.World)
            (out2 : alloc.vec.Vec eval.query.world.Reached) (ps2 : List Place)
            (rd : eval.query.table.IdSet), x = tup W2 (s, out2) ∧
            Stp nodes w wid T W' heap ps' W2 heap ps2 ∧ load W2 heap ps2 ≤ load W' heap ps' + 1 ∧
            ReadsOk ps2 rd ∧ out2.val = out'.val ++ [{ «instance» := i5, reads := rd }] ∧
            ∀ ρ, Holds ps2 rd ρ ↔ Holds ps s.reads ρ ∨ ρ = lp ∨ ρ ∈ τ.reads) ?_ ?_
          · simp only [↓reduceIte]
            refine spec_bind (idSet_copy_spec hxs (by omega)) ?_
            intro rd0 hrd0
            refine spec_bind (idSet_insert_spec hrd0 ra.lid (by omega)) ?_
            rintro ⟨bb, rd1⟩ ⟨-, hrd1⟩
            have hrd1ok : ReadsOk ps' rd1 := ⟨_, hrd1, fun x hx => by
              split at hx
              · exact hxl x hx
              · rcases List.mem_append.mp hx with hx | hx
                · exact hxl x hx
                · simp at hx; omega⟩
            have hh1 : ∀ ρ, Holds ps' rd1 ρ ↔ Holds ps s.reads ρ ∨ ρ = lp := fun ρ => by
              rw [holds_ins hrd0 hrd1 hlid', holds_copy hxs hrd0, hsx ρ]
            cases o with
            | none =>
              show (do
                let (p2, a2, t2, r4, k2, i10, i11, pt2, v14, v15, v16, v17, v18, v19, i12, i13, kt6,
                  kt7, r5, dt2, kt8, v20, reads2) ← (ok (tup W' rd1) : Result _)
                let out2 ← alloc.vec.Vec.push out' { «instance» := i5, reads := reads2 }
                ok (p2, a2, t2, r4, k2, i10, i11, pt2, v14, v15, v16, v17, v18, v19, i12, i13, kt6,
                  kt7, r5, dt2, kt8, v20, s, out2)) ⦃ _ ⦄
              rw [bind_ok]
              obtain ⟨out2, ho2, ho2v⟩ := vpush_ok out' { «instance» := i5, reads := rd1 }
                (by rw [hov]; simp; omega)
              show (do
                let out2 ← alloc.vec.Vec.push out' { «instance» := i5, reads := rd1 }
                ok (tup W' (s, out2))) ⦃ _ ⦄
              rw [ho2, bind_ok, spec_ok]
              refine ⟨W', out2, ps', rd1, rfl, Stp.refl hS.wf hS.rep, by omega, hrd1ok, ho2v,
                fun ρ => ?_⟩
              rw [hh1, hf5 _ hym rfl]
              simp
            | some p3 =>
              obtain ⟨e3, Ψ3, hτ3, hp3⟩ := hf3 _ hym p3 rfl
              have hp3' := gv_placeRep_ext hS.ext hp3
              step with insert_id_walk hwe hS.wf hS.rep hp3' hrd1ok (by omega) as
                ⟨pr3, ps3, hS3, hrd3, hl3, i3, xa, xb, hxa, hxb, hi3, hxab⟩
              obtain ⟨W3, rd3⟩ := pr3
              show (do
                let (p2, a2, t2, r4, k2, i10, i11, pt2, v14, v15, v16, v17, v18, v19, i12, i13, kt6,
                  kt7, r5, dt2, kt8, v20, reads2) ← (ok (tup W3 rd3) : Result _)
                let out2 ← alloc.vec.Vec.push out' { «instance» := i5, reads := reads2 }
                ok (p2, a2, t2, r4, k2, i10, i11, pt2, v14, v15, v16, v17, v18, v19, i12, i13, kt6,
                  kt7, r5, dt2, kt8, v20, s, out2)) ⦃ _ ⦄
              rw [bind_ok]
              obtain ⟨out2, ho2, ho2v⟩ := vpush_ok out' { «instance» := i5, reads := rd3 }
                (by rw [hov]; simp; omega)
              show (do
                let out2 ← alloc.vec.Vec.push out' { «instance» := i5, reads := rd3 }
                ok (tup W3 (s, out2))) ⦃ _ ⦄
              rw [ho2, bind_ok, spec_ok]
              refine ⟨W3, out2, ps3, rd3, rfl, hS3, hl3, hrd3, ho2v, fun ρ => ?_⟩
              have hxa' : IdSetRep rd1 xa := hxa
              rw [holds_insert (s := rd3) (a := rd1) (fun x => by
                rw [idsOf_eq hxb, idsOf_eq hxa']; exact hxab x) hi3, holds_iff hS3.pre hrd1ok, hh1,
                hτ3]
              simp only [Thunk.reads, List.mem_singleton]
              tauto
          · rintro x ⟨W2, out2, ps2, rd, rfl, hS2, hl2, hrd, ho2, hhrd⟩
            show (do
              let j1 ← j + 1#usize
              ok (cont (tup W2 (s, out2, j1)))) ⦃ _ ⦄
            rw [hj1, bind_ok, spec_ok]
            have hJ2 : InstanceRep nodes heap i5.val J := hJ
            refine ⟨⟨W2, out2, j1, ps2, new ++ [{ «instance» := i5, reads := rd }], rfl, by omega,
              hS.trans hS2, by omega, fun y hy => ?_, by rw [ho2, hov, List.append_assoc], ?_,
              fun i y J' hi hy' hJ' hr => ?_, by simp; omega, fun y hy ρ => ?_⟩,
              show fs.val.length + 1 - j1.val < fs.val.length + 1 - j.val by omega⟩
            · rw [ho2] at hy
              rcases List.mem_append.mp hy with hy | hy
              · exact readsOk_mono hS2.pre (hrs y hy)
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
              · have hyo : y ∈ out'.val := by rw [hov]; exact List.mem_append_right _ hy
                rw [holds_iff hS2.pre (hrs y hyo)]
                exact hhr y hy ρ
              · simp only [List.mem_singleton] at hy
                subst hy
                exact hhrd ρ
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hje : j.val = fs.val.length := by
          have : ¬ j.val < fs.val.length := by simpa using hlt
          omega
        refine ⟨W', out', ps', new, rfl, hS, by omega, hrs, hov, hnew, fun J' hJf' hr => ?_,
          by omega, hhr⟩
        obtain ⟨y, hy, hyJ⟩ := hf2 J' hJf'
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
        exact hcov i y J' (by rw [hje]; exact (List.getElem?_eq_some_iff.mp hi).1) hi hyJ hr
    · exact ⟨W, out, 0#usize, ps, [], rfl, by simp, Stp.refl hw h, by simp, hout, by simp,
        fun y hy => by simp at hy, fun i y J hi => by simp at hi, by simp,
        fun y hy => by simp at hy⟩
  · rintro x ⟨W', out', ps', new, rfl, hS, hl, hrs, hov, hnew, hcov, hnl, hhr⟩
    show (ok (W', heap, out') : Result _) ⦃ _ ⦄
    rw [spec_ok]
    exact ⟨ps', hS, rfl, hl, hrs, new, hov, hnew, hcov, hnl, hhr⟩

end Lemma.Link.QueryWorld

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-! ## `row_children` -/

/-- The load after one element of `row_children`: `forced_insts`, then an id for each instance. -/
def elF (g : Nat → Nat) (n : Nat) : Nat := 2 * recF g n

theorem grows_elF {g : Nat → Nat} (hg : Grows g) : Grows (elF g) :=
  ⟨fun a b h => by unfold elF; have := (grows_recF hg).1 h; omega,
    fun n => by unfold elF; have := (grows_recF hg).2 n; omega⟩

/-- The invariant of the loop of `row_children` over the elements `ts` of the list (their thunks
`τs`): the rows of the elements before `i`, or the place of an element whose record is not known. -/
abbrev RowLoopInv (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (g : Nat → Nat) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (τs : List Thunk) (K : Key) (k : Option Usize) (B : Nat) (is : eval.query.table.IdSet)
    (lp : Place) (lid : Nat)
    (q : eval.query.world.World × eval.heap.Heap × alloc.vec.Vec eval.query.world.Reached ×
      Option eval.outcome.Place × Usize) : Prop :=
  ∃ ps', q.2.2.2.2.val ≤ τs.length ∧ Stp nodes w wid T W0 heap0 ps0 q.1 q.2.1 ps' ∧
    load q.1 q.2.1 ps' ≤ (elF g)^[q.2.2.2.2.val] (load W0 heap0 ps0) ∧ ReadsAll ps' q.2.2.1.val ∧
    (∀ y ∈ q.2.2.1.val, ∃ J, InstanceRep nodes q.2.1 y.«instance».val J ∧
      (∃ τ ∈ τs, ForceOut w τ (.val (.inst J)) ∧
        ∀ ρ, Holds ps' y.reads ρ ↔ Holds ps0 is ρ ∨ ρ = lp ∨ ρ ∈ τ.reads) ∧ RowAt K k J) ∧
    (q.2.2.2.1 = none → ∀ i τ J, i < q.2.2.2.2.val → τs[i]? = some τ →
      ForceOut w τ (.val (.inst J)) → RowAt K k J →
      ∃ z ∈ q.2.2.1.val, InstanceRep nodes q.2.1 z.«instance».val J ∧
        ∀ ρ, Holds ps' z.reads ρ ↔ Holds ps0 is ρ ∨ ρ = lp ∨ ρ ∈ τ.reads) ∧
    (∀ p, q.2.2.2.1 = some p → ∃ x Ψ, Thunk.pending x Ψ ∈ τs ∧
      PlaceRep nodes q.2.1 p ⟨Ψ, x⟩ ∧ Unfin q.1 ps' ⟨Ψ, x⟩) ∧
    q.2.2.1.val.length ≤ q.2.2.2.2.val * B ∧ (CellsSmall heap0 → CellsSmall q.2.1) ∧
    (W0.finished.val[lid]? = some true → ∀ y ∈ q.2.2.1.val, ReadsFrom q.1 is y.reads)

/-- What the loop of `row_children` gives. -/
abbrev RowLoopDone (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (τs : List Thunk) (K : Key) (k : Option Usize) (B : Nat) (is : eval.query.table.IdSet)
    (lp : Place) (lid : Nat)
    (r : WTup (eval.heap.Heap × alloc.vec.Vec eval.query.world.Reached ×
      Option eval.outcome.Place)) : Prop :=
  ∃ (W' : eval.query.world.World) (heap' : eval.heap.Heap)
    (out : alloc.vec.Vec eval.query.world.Reached) (need : Option eval.outcome.Place) (ps' : List Place),
    r = tup W' (heap', out, need) ∧ Stp nodes w wid T W0 heap0 ps0 W' heap' ps' ∧
    load W' heap' ps' ≤ B ∧ ReadsAll ps' out.val ∧
    (∀ y ∈ out.val, ∃ J, InstanceRep nodes heap' y.«instance».val J ∧
      (∃ τ ∈ τs, ForceOut w τ (.val (.inst J)) ∧
        ∀ ρ, Holds ps' y.reads ρ ↔ Holds ps0 is ρ ∨ ρ = lp ∨ ρ ∈ τ.reads) ∧ RowAt K k J) ∧
    (need = none → ∀ τ ∈ τs, ∀ J, ForceOut w τ (.val (.inst J)) → RowAt K k J →
      ∃ z ∈ out.val, InstanceRep nodes heap' z.«instance».val J ∧
        ∀ ρ, Holds ps' z.reads ρ ↔ Holds ps0 is ρ ∨ ρ = lp ∨ ρ ∈ τ.reads) ∧
    (∀ p, need = some p → ∃ x Ψ, Thunk.pending x Ψ ∈ τs ∧
      PlaceRep nodes heap' p ⟨Ψ, x⟩ ∧ Unfin W' ps' ⟨Ψ, x⟩) ∧
    out.val.length ≤ τs.length * B ∧ (CellsSmall heap0 → CellsSmall heap') ∧
    (W0.finished.val[lid]? = some true → ∀ y ∈ out.val, ReadsFrom W' is y.reads)

/-- **The loop of `row_children`**: the rows of every element, in order, until an element whose
record is not known. -/
theorem row_loop_spec {nodes : List ir.program.Node} {w : World} {A : Annotations} {L : Limits}
    (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g) (hK : KidsSpec nodes g)
    (hwe : WfExprs nodes) {W0 : eval.query.world.World} {heap0 : eval.heap.Heap}
    {ps0 : List Place} {T : List Key} (hw0 : WfHeap nodes heap0)
    (h0 : WorldRep nodes heap0 W0 w wid ps0 T) {r : eval.query.table.Record} {ts : List Nat}
    {τs : List Thunk} (hts : IdSetRep r.elems ts)
    (hτ : List.Forall₂ (fun i t => ThunkRep nodes heap0 i t) ts τs)
    {inst : Usize} {is : eval.query.table.IdSet} (his : ReadsOk ps0 is) {lid key : Usize}
    {K : Key} {lp : Place} (hlid : ps0[lid.val]? = some lp) (hkey : PathRep heap0 key.val K)
    (k : Option Usize)
    (hroom : (elF g)^[τs.length] (load W0 heap0 ps0) * (τs.length + 2) + 3 ≤ Usize.max) :
    eval.query.world.World.row_children_loop W0 heap0 inst is k (alloc.vec.Vec.new _) r lid key
      none 0#usize ⦃ RowLoopDone nodes w wid T W0 heap0 ps0 τs K k
        ((elF g)^[τs.length] (load W0 heap0 ps0)) is lp lid.val ⦄ := by
  have hF := grows_elF hg
  set B := (elF g)^[τs.length] (load W0 heap0 ps0) with hB
  have hlen : r.elems.items.val.length = τs.length := by
    rw [← hτ.length_eq, ← hts.1, List.length_map]
  unfold eval.query.world.World.row_children_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.world.World × eval.heap.Heap ×
      alloc.vec.Vec eval.query.world.Reached × Option eval.outcome.Place × Usize =>
      if q.2.2.2.1.isSome then 0 else τs.length + 1 - q.2.2.2.2.val)
    (inv := RowLoopInv nodes w wid T g W0 heap0 ps0 τs K k B is lp lid.val)
  · rintro ⟨W1, heap1, out, need, i⟩ ⟨ps1, hi, hS1, hl1, hrs, hsnd, hcmp, hneed, hol, hsm1, hrf⟩
    dsimp only at hi hS1 hl1 hrs hsnd hcmp hneed hol hsm1 hrf ⊢
    unfold eval.query.world.World.row_children_loop.body
    cases need with
    | some p =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      refine ⟨W1, heap1, out, some p, ps1, rfl, hS1, hl1.trans (iterate_le_iterate hF hi _), hrs,
        hsnd, fun h => (nomatch h), hneed, hol.trans (Nat.mul_le_mul_right _ hi), hsm1, hrf⟩
    | none =>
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
        have hB1 : elF g (load W1 heap1 ps1) ≤ B :=
          ((hF.1 hl1).trans (by rw [← Function.iterate_succ_apply' (elF g)])).trans
            (iterate_le_iterate hF (by omega) _)
        have hrec : recF g (load W1 heap1 ps1) ≤ elF g (load W1 heap1 ps1) := by unfold elF; omega
        have hBm : B ≤ B * (τs.length + 2) := Nat.le_mul_of_pos_right _ (by omega)
        have htu : ThunkRep nodes heap1 u.val τ := hut ▸ heapExtends_thunk hS1.ext htτ
        step with forced_insts_walk E hg hK hwe hS1.wf hS1.rep htu (by omega) as
          ⟨q, W2, heap2, ps2, hS2, hl2, hok, herr, hsm2, hfr⟩
        cases q with
        | Ok fs =>
          dsimp only
          have hfs := hok fs rfl
          have hdv : (alloc.vec.Vec.deref fs).val = fs.val := by simp [alloc.vec.Vec.deref]
          have hpre : ps1 <+: ps2 := hS2.pre
          have hfl : fs.val.length ≤ load W2 heap2 ps2 := by have := hfs.2.2.2; unfold load; omega
          have hiB : i.val * B ≤ τs.length * B := Nat.mul_le_mul_right _ hlt'.le
          have hBB : B * (τs.length + 2) = τs.length * B + 2 * B := by
            rw [Nat.mul_add, Nat.mul_comm B τs.length]; omega
          step with rows_of_element_spec (s := { «instance» := inst, reads := is }) (fs := alloc.vec.Vec.deref fs) (τ := τ)
            (ra := { lid := lid, key := key, k := k }) hwe hS2.wf hS2.rep
            (readsOk_mono ((hS1.pre).trans hpre) his)
            (gv_pathRep_ext (heapExtends_trans hS1.ext hS2.ext) hkey)
            (getElem?_of_prefix ((hS1.pre).trans hpre) hlid) (by rw [hdv]; exact hfs)
            (readsAll_mono hpre hrs) (by rw [hdv]; omega) as
            ⟨x3, ps3, hS3, hh3, hl3, hrs3, new, ho2, hnew, hcov, hnl, hhr⟩
          obtain ⟨W3, heap3, out2⟩ := x3
          dsimp only at hS3 hh3 hl3 hrs3 ho2 hnew hcov hhr
          have his1 : ∀ ρ, Holds ps2 is ρ ↔ Holds ps0 is ρ := fun ρ =>
            holds_iff (hS1.pre.trans hpre) his
          have hp23 : ps1 <+: ps3 := hpre.trans hS3.pre
          subst hh3
          rw [hdv] at hl3 hnl
          show (do
            let (self2, heap2, out1, need1) ← (ok (W3, heap3, out2, none) : Result _)
            let i4 ← i + 1#usize
            ok (cont (self2, heap2, out1, need1, i4))) ⦃ _ ⦄
          rw [bind_ok]
          show (do
            let i4 ← i + 1#usize
            ok (cont (W3, heap3, out2, none, i4))) ⦃ _ ⦄
          obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize)
            (by have := alloc.vec.Vec.len_ineq r.elems.items; simp; omega)
          have hi2' : i2.val = i.val + 1 := by simpa using hi2v
          rw [hi2, bind_ok, spec_ok]
          have hext : HeapExtends heap1 heap3 := hS2.ext
          have hl2B : load W2 heap3 ps2 ≤ B := by omega
          have hi1B : (i.val + 1) * B = i.val * B + B := Nat.succ_mul _ _
          refine ⟨⟨ps3, show i2.val ≤ τs.length by omega, (hS1.trans hS2).trans hS3, ?_, hrs3, fun y hy => ?_, fun _ i' τ' J hi' hτ' hJ hr => ?_,
            fun p hp => (nomatch hp), ?_, fun h => hsm2 (hsm1 h), fun hlf y hy => ?_⟩, ?_⟩
          pick_goal 5
          · have hk3 : ∀ j : Nat, W1.finished.val[j]? = some true →
                W3.finished.val[j]? = some true := fun j h =>
              hS3.keeps.1.1.1 j (hS2.keeps.1.1.1 j h)
            rw [ho2] at hy
            rcases List.mem_append.mp hy with hy | hy
            · exact readsFrom_mono hk3 (hrf hlf y hy)
            · have hyo : y ∈ out2.val := by rw [ho2]; exact List.mem_append_right _ hy
              refine readsFrom_of_holds hS3.rep.table.2.1 (hrs3 y hyo) fun ρ hρ => ?_
              rcases (hhr y hy ρ).mp hρ with h1 | rfl | h1
              · exact Or.inl (holds_mono hS3.pre h1)
              · refine Or.inr ⟨lid.val, getElem?_of_prefix (hS1.pre.trans hp23) hlid, ?_⟩
                exact hk3 _ (hS1.keeps.1.1.1 _ hlf)
              · cases τ with
                | ready v => simp [Thunk.reads] at h1
                | pending x Ψ =>
                  simp only [Thunk.reads, List.mem_singleton] at h1
                  subst h1
                  obtain ⟨a, ha⟩ := hfr fs rfl x Ψ rfl
                  exact Or.inr (pFin_mono hS3.keeps.1.1.1 hS3.pre (pFin_of_finRec ha))
          · show load W3 heap3 ps3 ≤ (elF g)^[i2.val] (load W0 heap0 ps0)
            rw [hi2', Function.iterate_succ_apply']
            have : load W3 heap3 ps3 ≤ elF g (load W1 heap1 ps1) := by unfold elF; omega
            exact this.trans (hF.1 hl1)
          · rw [ho2] at hy
            rcases List.mem_append.mp hy with hy | hy
            · obtain ⟨J, hJ, ⟨τ1, hτ1, hτJ, hhy⟩, hr⟩ := hsnd y hy
              refine ⟨J, gv_instanceRep_ext hext hJ, ⟨τ1, hτ1, hτJ, fun ρ => ?_⟩, hr⟩
              rw [holds_iff hp23 (hrs y hy)]
              exact hhy ρ
            · obtain ⟨J, hJ, hτJ, hr⟩ := hnew y hy
              refine ⟨J, hJ, ⟨τ, List.mem_of_getElem? hτi, hτJ, fun ρ => ?_⟩, hr⟩
              rw [hhr y hy ρ, his1 ρ]
          · change i' < i2.val at hi'
            rw [ho2]
            by_cases hii : i' < i.val
            · obtain ⟨z, hz, hzr, hzh⟩ := hcmp rfl i' τ' J hii hτ' hJ hr
              refine ⟨z, List.mem_append_left _ hz, gv_instanceRep_ext hext hzr, fun ρ => ?_⟩
              rw [holds_iff hp23 (hrs z hz)]
              exact hzh ρ
            · have : i' = i.val := by omega
              subst this
              rw [hτi] at hτ'
              cases hτ'
              obtain ⟨z, hz, hzr⟩ := hcov J hJ hr
              refine ⟨z, List.mem_append_right _ hz, hzr, fun ρ => ?_⟩
              rw [hhr z hz ρ, his1 ρ]
          · show out2.val.length ≤ i2.val * B
            rw [ho2, List.length_append, hi2', hi1B]
            omega
          · show (if (none : Option eval.outcome.Place).isSome = true then 0
              else τs.length + 1 - i2.val) < (if (none : Option eval.outcome.Place).isSome = true
              then 0 else τs.length + 1 - i.val)
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            omega
        | Err e =>
          dsimp only
          rw [bind_ok]
          show (do
            let i4 ← i + 1#usize
            ok (cont (W2, heap2, out, some e, i4))) ⦃ _ ⦄
          obtain ⟨x, Ψ, hτx, hpe, hun⟩ := herr e rfl
          obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize)
            (by have := alloc.vec.Vec.len_ineq r.elems.items; simp; omega)
          have hi2' : i2.val = i.val + 1 := by simpa using hi2v
          rw [hi2, bind_ok, spec_ok]
          have hext : HeapExtends heap1 heap2 := hS2.ext
          have hi1B : (i.val + 1) * B = i.val * B + B := Nat.succ_mul _ _
          refine ⟨⟨ps2, show i2.val ≤ τs.length by omega, hS1.trans hS2, ?_, readsAll_mono hS2.pre hrs, fun y hy => ?_,
            fun h => (nomatch h), fun p hp => ?_, ?_, fun h => hsm2 (hsm1 h),
            fun hlf y hy => readsFrom_mono hS2.keeps.1.1.1 (hrf hlf y hy)⟩, ?_⟩
          · show load W2 heap2 ps2 ≤ (elF g)^[i2.val] (load W0 heap0 ps0)
            rw [hi2', Function.iterate_succ_apply']
            have : load W2 heap2 ps2 ≤ elF g (load W1 heap1 ps1) := by omega
            exact this.trans (hF.1 hl1)
          · obtain ⟨J, hJ, ⟨τ1, hτ1, hτJ, hhy⟩, hr⟩ := hsnd y hy
            refine ⟨J, gv_instanceRep_ext hext hJ, ⟨τ1, hτ1, hτJ, fun ρ => ?_⟩, hr⟩
            rw [holds_iff hS2.pre (hrs y hy)]
            exact hhy ρ
          · cases hp
            exact ⟨x, Ψ, hτx ▸ List.mem_of_getElem? hτi, hpe, hun⟩
          · show out.val.length ≤ i2.val * B
            rw [hi2', hi1B]
            omega
          · show (if (some e).isSome = true then 0 else τs.length + 1 - i2.val) <
              (if (none : Option eval.outcome.Place).isSome = true then 0 else τs.length + 1 - i.val)
            simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            omega
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hie : i.val = τs.length := by
          have : ¬ i.val < τs.length := by rw [← hlen]; simpa using hlt
          omega
        refine ⟨W1, heap1, out, none, ps1, rfl, hS1, hl1.trans (iterate_le_iterate hF hie.le _),
          hrs, hsnd, fun _ τ hτm J hJ hr => ?_, fun p hp => (nomatch hp),
          hol.trans (Nat.mul_le_mul_right _ hie.le), hsm1, hrf⟩
        obtain ⟨n, hn⟩ := List.getElem?_of_mem hτm
        exact hcmp rfl n τ J (by rw [hie]; exact (List.getElem?_eq_some_iff.mp hn).1) hn hJ hr
  · refine ⟨ps0, by simp, Stp.refl hw0 h0, by simp, fun y hy => by simp at hy,
      fun y hy => by simp at hy, fun _ i τ J hi => by simp at hi, fun p hp => (nomatch hp), by simp,
      id, fun _ y hy => by simp at hy⟩

/-- The ids of thunk cells lie in the heap. -/
theorem thunks_lt {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ts : List Nat}
    {τs : List Thunk} (h : List.Forall₂ (fun i t => ThunkRep nodes heap i t) ts τs) :
    ∀ x ∈ ts, x < heap.cells.val.length := by
  induction h with
  | nil => simp
  | cons hr _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · cases hr with
      | ready hc _ => exact (List.getElem?_eq_some_iff.mp hc).1
      | pending hc _ _ => exact (List.getElem?_eq_some_iff.mp hc).1
    · exact ih x hx

/-- An instance at a position of the list `l` of the instance `I`: an element of the list forces to
it (`AInstanceAt.row`), at the position `k` when one is given. -/
def RowOf (w : World) (I : Instance) (l : Nat) (k : Option Usize) (J : Instance) : Prop :=
  ∃ D m t, w.ctx.prog.definitions[I.definition]? = some D ∧ D.member l = some m ∧
    w.RowsRead I l m ∧ ElemFrom w ⟨I.frame l, m.expr⟩ t ∧ ForceOut w t (.val (.inst J)) ∧
    RowAt (I.path ++ [.label l]) k J

/-- What the rows of the list `l` of the instance `I` demand: the list, or an element of it
(`WalkDem.list`, `WalkDem.elem`). -/
def RowDem (w : World) (I : Instance) (l : Nat) (σ : Place) : Prop :=
  ∃ D m, w.ctx.prog.definitions[I.definition]? = some D ∧ D.member l = some m ∧
    w.RowsRead I l m ∧ (σ = ⟨I.frame l, m.expr⟩ ∨
      ∃ e Ψ, ElemFrom w ⟨I.frame l, m.expr⟩ (.pending e Ψ) ∧ σ = ⟨Ψ, e⟩)

/-- What a way through a row at a position of the list `l` of the instance `I` to the instance `J`
reads: what the way to `I` reads (`B`), the list, and the place forcing the element. -/
def RowRd (w : World) (I : Instance) (l : Nat) (k : Option Usize) (B : Place → Prop)
    (J : Instance) (ρ : Place) : Prop :=
  ∃ D m t, w.ctx.prog.definitions[I.definition]? = some D ∧ D.member l = some m ∧
    w.RowsRead I l m ∧ ElemFrom w ⟨I.frame l, m.expr⟩ t ∧ ForceOut w t (.val (.inst J)) ∧
    RowAt (I.path ++ [.label l]) k J ∧ (B ρ ∨ ρ = ⟨I.frame l, m.expr⟩ ∨ ρ ∈ t.reads)

/-- The bound of the loop of `row_children`. -/
def rowB (g : Nat → Nat) (n : Nat) : Nat := loopF (elF g) (recF g (n + 4) + 3)

/-- The load after `row_children`, and the number of its states. -/
def rowF (g : Nat → Nat) (n : Nat) : Nat := rowB g n * (rowB g n + 2)

theorem grows_rowB {g : Nat → Nat} (hg : Grows g) : Grows (rowB g) := by
  have hL := grows_loopF (grows_elF hg)
  have hR := grows_recF hg
  refine ⟨fun a b h => hL.1 (by have := hR.1 (Nat.add_le_add_right h 4); omega), fun n => ?_⟩
  have := hR.2 (n + 4)
  have := hL.2 (recF g (n + 4) + 3)
  unfold rowB; omega

theorem grows_rowF {g : Nat → Nat} (hg : Grows g) : Grows (rowF g) := by
  have hB := grows_rowB hg
  refine ⟨fun a b h => Nat.mul_le_mul (hB.1 h) (Nat.add_le_add_right (hB.1 h) 2), fun n => ?_⟩
  have := hB.2 n
  unfold rowF
  exact this.trans (Nat.le_mul_of_pos_right _ (by omega))

/-- **`World::row_children`**: the instances at a position of the list `l` of the instance of a
state (all positions, or the position `k`), each reading what the state reads, the list and the
places forcing it; or the list or an element of it, when its record is not known. -/
theorem row_children_spec {nodes : List ir.program.Node} {w : World} {A : Annotations}
    {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W : eval.query.world.World}
    (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap} (hreq : RequestRep heap W.ctx.request w.ctx.req)
    {ps : List Place} {T : List Key} (hw : WfHeap nodes heap)
    (h : WorldRep nodes heap W w wid ps T) {s : eval.query.world.Reached} {I : Instance}
    (hs : InstanceRep nodes heap s.«instance».val I) (hsr : ReadsOk ps s.reads) {l : Usize}
    (hl : l.val < nameLimit) (k : Option Usize) (hroom : rowF g (load W heap ps) + 3 ≤ Usize.max) :
    eval.query.world.World.row_children W heap s l k ⦃ q =>
      WalkPost nodes w wid T (rowF g) W heap ps
        (fun heap' ps' (out : alloc.vec.Vec eval.query.world.Reached) =>
          Covers nodes heap' ps' (RowOf w I l.val k) out.val ∧
            out.val.length ≤ rowF g (load W heap ps) ∧
            (∀ y ∈ out.val, ∀ J, InstanceRep nodes heap' y.«instance».val J → ∀ ρ,
              Holds ps' y.reads ρ → RowRd w I l.val k (Holds ps s.reads) J ρ) ∧
            (∀ J ρ, RowRd w I l.val k (Holds ps s.reads) J ρ →
              ∃ y ∈ out.val, InstanceRep nodes heap' y.«instance».val J ∧ Holds ps' y.reads ρ))
        (RowDem w I l.val) q ∧
      (∀ r, q.1 = .Ok r → ∀ y ∈ r.val, ReadsFrom q.2.1 s.reads y.reads) ⦄ := by
  have hR := grows_recF hg
  have hF := grows_elF hg
  set L0 := load W heap ps with hL0
  have hL0c : heap.cells.val.length + kidsSum heap heap.cells.val.length + ps.length ≤ L0 := by
    rw [hL0]; unfold load; omega
  set b := rowB g L0 with hb
  have hbM : recF g (L0 + 4) + 3 ≤ b := (grows_loopF hF).2 _
  have hRL := hR.2 (L0 + 4)
  have hbF : b ≤ rowF g L0 := by
    unfold rowF; rw [← hb]; exact Nat.le_mul_of_pos_right _ (by omega)
  unfold eval.query.world.World.row_children
  step with rows_place_spec hwe hc.nodes hc.agree hw hreq hs hl (by omega) as ⟨o, heap1, hG, hsm1, hRP⟩
  obtain ⟨hS1, hl1⟩ := Stp.heap h hG
  rw [← hL0] at hl1
  cases o with
  | none =>
    dsimp only
    rw [spec_ok]
    refine ⟨?_, fun r hr y hy => by
      injection hr with hr; subst hr; simp [alloc.vec.Vec.new] at hy⟩
    unfold WalkPost
    dsimp only
    refine ⟨ps, hS1, by rw [← hL0]; omega, fun r hr => ?_, fun e he => (by cases he), hsm1⟩
    injection hr with hr
    subst hr
    refine ⟨⟨fun x hx => by simp at hx, fun x hx => by simp at hx, fun J hJ => ?_⟩, by simp,
      fun y hy => by simp at hy, fun J ρ hJ => ?_⟩
    · obtain ⟨D, m, t, hD, hm, hRR, -⟩ := hJ
      exact absurd hRR (hRP D m hD hm)
    · obtain ⟨D, m, t, hD, hm, hRR, -⟩ := hJ
      exact absurd hRR (hRP D m hD hm)
  | some p =>
    dsimp only
    obtain ⟨D, m, hD, hm, hRR, hpp⟩ := hRP
    have hr1 : recF g (load W heap1 ps) + 2 ≤ Usize.max := by
      have := hR.1 hl1; omega
    step with recall_walk E hg hK hwe hG.2.1 hS1.rep hpp hr1 as
      ⟨r, W2, heap2, ps2, hS2, hmem2, hl2, hok, herr, _, hsm2⟩
    have hl2' : load W2 heap2 ps2 ≤ recF g (L0 + 4) := hl2.trans (hR.1 hl1)
    cases r with
    | Err q =>
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      refine ⟨?_, fun r hr => by cases hr⟩
      unfold WalkPost
      dsimp only
      obtain ⟨rfl, hu⟩ := herr _ rfl
      refine ⟨ps2, hS1.trans hS2, by rw [← hL0]; omega, fun r hr => (by cases hr), fun e' he' => ?_,
        fun h => hsm2 (hsm1 h)⟩
      injection he' with he'
      subst he'
      exact ⟨_, gv_placeRep_ext hS2.ext hpp, ⟨D, m, hD, hm, hRR, Or.inl rfl⟩, hu⟩
    | Ok val =>
      rw [branch_ok', bind_ok]
      obtain ⟨a, hra, har, hfin⟩ := hok val rfl
      obtain ⟨-, ⟨ts, hts, hτ⟩, -⟩ := hra
      have hp2 := gv_placeRep_ext hS2.ext hpp
      have hL2 : heap2.cells.val.length + ps2.length ≤ load W2 heap2 ps2 := by unfold load; omega
      step with id_walk hwe hS2.wf hS2.rep hp2 (by omega) as ⟨lid, W3, ps3, hS3, hlid, hps3, hl3⟩
      have hs2 := gv_instanceRep_ext (heapExtends_trans hG.1 hS2.ext) hs
      step with gv_instance_path hs2 as ⟨base, hbase⟩
      obtain ⟨key, heap4, hpush, hst4, hkey⟩ := path_push_step (s := .Label l)
        (g := .label l.val) hwe hS3.wf (by omega) hbase ⟨rfl, hl⟩
      have hsm4 := path_push_small hS3.wf (by omega) hbase hpush
      rw [hpush, bind_ok]
      obtain ⟨hS4, hl4⟩ := Stp.heap hS3.rep hst4
      have hτ4 : List.Forall₂ (fun i t => ThunkRep nodes heap4 i t) ts a.elems :=
        hτ.imp fun _ _ ht => heapExtends_thunk hst4.1 ht
      have hsr4 : ReadsOk ps3 s.reads := readsOk_mono ((hS1.trans hS2).trans hS3).pre hsr
      have hts_len : a.elems.length ≤ load W3 heap4 ps3 := by
        rw [← hτ.length_eq]
        have := nodup_length_le hts.2.1 (thunks_lt hτ)
        have : heap2.cells.val.length ≤ heap4.cells.val.length := hst4.1.1.length_le
        unfold load; omega
      have hL4 : load W3 heap4 ps3 ≤ recF g (L0 + 4) + 3 := by omega
      have hBb : (elF g)^[a.elems.length] (load W3 heap4 ps3) ≤ b :=
        (loop_le hF hts_len).trans ((grows_loopF hF).1 hL4)
      have hroomL : (elF g)^[a.elems.length] (load W3 heap4 ps3) * (a.elems.length + 2) + 3 ≤
          Usize.max := by
        have := Nat.mul_le_mul hBb (show a.elems.length + 2 ≤ b + 2 by omega)
        unfold rowF at hroom; rw [← hb] at hroom; omega
      refine spec_bind (row_loop_spec E hg hK hwe hst4.2.1 hS4.rep hts hτ4 hsr4 hlid hkey k
        hroomL) ?_
      rintro _ ⟨W5, heap5, out, need, ps5, rfl, hS5, hl5, hrs, hsnd, hcmp, hneed, hol, hsm5, hrf5⟩
      have hlf : W3.finished.val[lid.val]? = some true := by
        obtain ⟨i0, hi0, hf0⟩ := pFin_of_finRec hfin
        have hi0' := getElem?_of_prefix hS3.pre hi0
        have hil : i0 < ps3.length := (List.getElem?_eq_some_iff.mp hi0').1
        have e : i0 = lid.val := (List.Nodup.getElem?_inj hil hS3.rep.table.2.1).mp
          (hi0'.trans hlid.symm)
        subst e
        exact hS3.keeps.1.1.1 _ hf0
      have hsm : CellsSmall heap → CellsSmall heap5 := fun h => hsm5 (hsm4 (hsm2 (hsm1 h)))
      have hS := (((hS1.trans hS2).trans hS3).trans hS4).trans hS5
      have hlb : load W5 heap5 ps5 ≤ rowF g (load W heap ps) := by
        rw [← hL0]; exact hl5.trans (hBb.trans hbF)
      cases need with
      | none =>
        show (ok (core.result.Result.Ok out, W5, heap5) : Result _) ⦃ _ ⦄
        rw [spec_ok]
        refine ⟨?_, fun r hr y hy => by
          injection hr with hr; subst hr; exact hrf5 hlf y hy⟩
        unfold WalkPost
        dsimp only
        refine ⟨ps5, hS, hlb, fun r hr => ?_, fun e he => (by cases he), hsm⟩
        injection hr with hr
        subst hr
        have hsx : ∀ ρ, Holds ps3 s.reads ρ ↔ Holds ps s.reads ρ := fun ρ =>
          holds_iff ((hS1.trans hS2).trans hS3).pre hsr
        refine ⟨⟨hrs, fun y hy => ?_, fun J hJ => ?_⟩, ?_, fun y hy J hJ ρ hρ => ?_,
          fun J ρ hJ => ?_⟩
        · obtain ⟨J, hJ, ⟨τ, hτm, hτJ, -⟩, hra⟩ := hsnd y hy
          exact ⟨J, hJ, D, m, τ, hD, hm, hRR, (har.elems τ).mpr (Or.inl hτm), hτJ, hra⟩
        · obtain ⟨D', m', t, hD', hm', -, hEF, hFO, hra⟩ := hJ
          rw [hD] at hD'
          cases hD'
          rw [hm] at hm'
          cases hm'
          rcases (har.elems t).mp hEF with ht | ⟨σ, -, v, ts', x, -, -, rfl, -⟩
          · obtain ⟨z, hz, hzr, -⟩ := hcmp rfl t ht J hFO hra
            exact ⟨z, hz, hzr⟩
          · cases hFO
            rcases har.readyCovered _ hEF with hrig | ⟨t', ht', hFO'⟩
            · exact absurd rfl (Value.Rigid.ne_inst hrig J)
            · obtain ⟨z, hz, hzr, -⟩ := hcmp rfl t' ht' J hFO' hra
              exact ⟨z, hz, hzr⟩
        rotate_left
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
          · obtain ⟨z, hz, hzr, hzh⟩ := hcmp rfl t ht J hFO hra
            refine ⟨z, hz, hzr, (hzh ρ).mpr ?_⟩
            rcases hρ with h1 | h1 | h1
            · exact Or.inl ((hsx ρ).mpr h1)
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr h1)
          · cases hFO
            rcases har.readyCovered _ hEF with hrig | ⟨t', ht', hFO'⟩
            · exact absurd rfl (Value.Rigid.ne_inst hrig J)
            · obtain ⟨z, hz, hzr, hzh⟩ := hcmp rfl t' ht' J hFO' hra
              refine ⟨z, hz, hzr, (hzh ρ).mpr ?_⟩
              rcases hρ with h1 | h1 | h1
              · exact Or.inl ((hsx ρ).mpr h1)
              · exact Or.inr (Or.inl h1)
              · simp [Thunk.reads] at h1
        · have := Nat.mul_le_mul hts_len (hl5.trans hBb)
          have h2 := Nat.mul_le_mul (show a.elems.length ≤ b by
            have := (hR.2 (L0 + 4)); omega) (hBb)
          have h3 : b * b ≤ rowF g L0 := by
            unfold rowF; rw [← hb]; exact Nat.mul_le_mul_left _ (by omega)
          omega
      | some q =>
        show (ok (core.result.Result.Err q, W5, heap5) : Result _) ⦃ _ ⦄
        rw [spec_ok]
        refine ⟨?_, fun r hr => by cases hr⟩
        unfold WalkPost
        dsimp only
        refine ⟨ps5, hS, hlb, fun r hr => (by cases hr), fun e he => ?_, hsm⟩
        injection he with he
        subst he
        obtain ⟨x, Ψ, hxm, hpx, hux⟩ := hneed _ rfl
        exact ⟨_, hpx, ⟨D, m, hD, hm, hRR, Or.inr ⟨x, Ψ, (har.elems _).mpr (Or.inl hxm), rfl⟩⟩, hux⟩

end Lemma.Link.QueryWorld
