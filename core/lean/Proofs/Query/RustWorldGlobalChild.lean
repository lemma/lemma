module
public import Proofs.Query.RustWorldGlobalReads

/-! Part C9d of goal 5: `World::canonical_child`, one step of the global walk from a canonical
instance to a child one part below it. When the part makes a root deeper than the innermost root
of the parent (a row at the position `0`), `class_root` meets it (`GlobalRootAt`, so the roots met
grow within `G`), and the representative row instance is interned with no arguments; the
edge of `Globals` is the parent's innermost root, the parts from it to the new root, and the first
root. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-- **`path_of` in a world**: the path of the parts, within one `stepF` of the load. -/
theorem path_of_step {nodes : List ir.program.Node} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} (hw : WfHeap nodes heap) (segs : Slice eval.heap.Seg) (k : Key)
    (hs : List.Forall₂ SegRep segs.val k) (hl : segs.val.length ≤ load W heap ps)
    (hroom : stepF g (load W heap ps) + 2 ≤ Usize.max) :
    eval.query.canon.path_of heap segs ⦃ r => HeapExtends heap r.2 ∧ WfHeap nodes r.2 ∧
      PathRep r.2 r.1.val k ∧ (CellsSmall heap → CellsSmall r.2) ∧
      load W r.2 ps ≤ stepF g (load W heap ps) ⦄ := by
  have hsg := stepF_ge g (load W heap ps)
  have hc : heap.cells.val.length ≤ load W heap ps := by unfold load; omega
  refine spec_mono (spec_and (path_of_small_spec heap hw segs k hs (by omega))
    (hK.1 heap segs k hw hs (by omega))) ?_
  rintro ⟨p, heap1⟩ ⟨⟨he, hw1, hp, hlen, hcs⟩, hk⟩
  refine ⟨he, hw1, hp, hcs, ?_⟩
  have hgk : g (heap.cells.val.length + kidsSum heap heap.cells.val.length) ≤
      g (load W heap ps) := hg.1 (by unfold load; omega)
  simp only at hlen hk
  show heap1.cells.val.length + kidsSum heap1 heap1.cells.val.length +
    W.renamer.memo.entries.val.length + ps.length ≤ stepF g (load W heap ps)
  unfold load stepF at *
  omega

/-- What `canonical_child` gives at the parent path `Kp` and the child instance `I`: when the
child's innermost root (`cb`) is no deeper than the parent's (`pb`), the child and no edge; else
the child swapped for the first root of the class of its innermost root under `T'`, and the edge
(the parent's innermost root, the parts from it to the new root, the first root). -/
def ChildOut (nodes : List ir.program.Node) (w : World) (T' : List Key) (Kp : Key) (I : Instance)
    (heap : eval.heap.Heap) (x : Usize × Option (Usize × Usize × Usize)) : Prop :=
  ∃ pb cb, Innermost Kp pb ∧ Innermost I.path cb ∧
    (cb ≤ pb → x.2 = none ∧ InstanceRep nodes heap x.1.val I) ∧
    (pb < cb → InT w T' (I.path.take cb) ∧
      InstanceRep nodes heap x.1.val
        (if firstMet w T' (I.path.take cb) = I.path.take cb then I
          else rI (swapK (I.path.take cb) (firstMet w T' (I.path.take cb))) I) ∧
      ∃ a b c, x.2 = some (a, b, c) ∧ PathRep heap a.val (I.path.take pb) ∧
        PathRep heap b.val ((I.path.drop pb).take (cb - pb)) ∧
        PathRep heap c.val (firstMet w T' (I.path.take cb)))

theorem innermost_of_spec {k : Key} {n : Nat} (h0 : n = 0 → ∀ n', ¬ RootAt k n')
    (h1 : n ≠ 0 → RootAt k n) (h2 : ∀ n', RootAt k n' → n' ≤ n) : Innermost k n := by
  by_cases hn : n = 0
  · exact Or.inl ⟨hn, h0 hn⟩
  · exact Or.inr ⟨h1 hn, h2⟩

theorem innermost_max {k : Key} {n m : Nat} (h : Innermost k n) (hm : RootAt k m) : m ≤ n := by
  rcases h with ⟨-, h0⟩ | ⟨-, h1⟩
  · exact (h0 m hm).elim
  · exact h1 m hm

/-- **A child one part below its parent has a deeper innermost root only at a row at the position
`0`**: the whole path of the child is then the root, and its shorter roots are the parent's. -/
theorem child_root {Kp : Key} {I : Instance}
    (hstep : (∃ n, I.path = Kp ++ [.application n]) ∨ ∃ l j, I.path = Kp ++ [.label l, .position j])
    {pb cb : Nat} (hp : Innermost Kp pb) (hc : Innermost I.path cb) (hlt : pb < cb) :
    RootAt I.path cb ∧ cb = I.path.length ∧
      ∀ n', RootAt I.path n' → n' < cb → RootAt Kp n' ∧ I.path.take n' = Kp.take n' := by
  have hr : RootAt I.path cb := by
    rcases hc with ⟨h0, -⟩ | ⟨h1, -⟩
    · omega
    · exact h1
  rcases hstep with ⟨n, he⟩ | ⟨l, j, he⟩
  · have hr' : RootAt (Kp ++ [.application n] ++ ([] : List Nat).map Segment.position) cb := by
      simpa [he] using hr
    have := innermost_max hp (rootAt_app hr').2
    omega
  · rw [he] at hr
    rcases rootAt_row hr with ⟨-, hk⟩ | ⟨-, hcb⟩
    · have := innermost_max hp hk
      omega
    · refine ⟨by rw [he]; exact hr, by rw [he]; simp; omega, fun n' hn' hlt' => ?_⟩
      rw [he] at hn' ⊢
      rcases rootAt_row hn' with ⟨hle, hk⟩ | ⟨-, h2⟩
      · exact ⟨hk, List.take_append_of_le_length hle⟩
      · omega

/-- A reached row at a whole-path root has no arguments. The Rust guard checks its
interned path and argument span. Interning the instance at the representative gives its rename. -/
theorem rowChild_rep {nodes : List ir.program.Node} {w : World} {A : Annotations} {L : Limits}
    (E : Demand.Env w A L) {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    {I : Instance} {rs : List Place} {dd : Nat} {R : Key} (hR : IsRoot w R dd)
    (hai : AInstanceAt w R I rs) {root child : Usize} (hr : PathRep heap root.val R)
    (hi : InstanceRep nodes heap child.val I) :
    ∃ d args, heap.cells.val[child.val]? = some (.Instance d root args) ∧ args.len = 0#usize ∧
      NatRep d I.definition ∧ ∀ rep, rI (swapK R rep) I = .mk I.definition rep [] := by
  obtain rfl := root_inst E.hyp hR E.openKey hai
  cases hi with
  | mk hc hd hp hs ha =>
    have he := usize_ext (hw.2.2.1 _ _ _ hp hr)
    subst he
    refine ⟨_, _, hc, usize_ext ?_, hd, fun rep => ?_⟩
    · simpa using
        (spanOf_length hs).symm.trans (Lemma.Link.Apply.instArgs_length ha)
    · simp [rI, rArgs, swap_root, Instance.definition]

/-- The bound of the load of `canonical_child`. -/
def childF (g : Nat → Nat) (n : Nat) : Nat := (stepF g)^[7] n

/-- **`World::canonical_child`** at the path `Kp` of a canonical instance of the global walk of the
member `l` of `d` and a child `I` one part below it that `AInstanceAt` reaches at a sited key on the
way to a unit named by the shape of the member. The roots of `Kp` are the first of `T` with their
keys (the parent is canonical). The roots met grow within `G` (one root at most, `GlobalRootAt`),
`reached` by at most one; an `Ok` is `ChildOut`, an `Err` a place the global walk demands, not
finished. -/
theorem canonical_child_spec {nodes : List ir.program.Node} (hn : WfExprs nodes) {w : World}
    {A : Annotations} {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat}
    (hg : Grows g) (hK : KidsSpec nodes g) {G : List Key → Prop}
    {d l : Nat}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    (hwalk : WalkSpec nodes W.ctx w wid g) (hreq : RequestRep heap W.ctx.request w.ctx.req)
    (hsite : SiteSpec nodes W.ctx w) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WorldRep nodes heap W w wid ps T) (hG : G T)
    (hGc : ∀ T' R, G T' → GlobalRootAt w d l T' R → G (ins w T' R))
    (hReach : wid = true → WorldCheck w A (Reach w))
    {parent child : Usize} {Kp : Key} {I : Instance} {rs : List Place}
    (hp : PathRep heap parent.val Kp) (hi : InstanceRep nodes heap child.val I)
    (hai : AInstanceAt w I.path I rs) (hsI : Sited w I.path)
    (hstep : (∃ n, I.path = Kp ++ [.application n]) ∨ ∃ l j, I.path = Kp ++ [.label l, .position j])
    (hfxP : ∀ n, RootAt Kp n →
      T.find? (fun y => decide (SameKey w (Kp.take n) y)) = some (Kp.take n))
    (hnamed : ∃ f, NamedUnit w d l f ∧ ToUnit f.1 I.path)
    (hroom : childF g (load W heap ps) + 2 ≤ Usize.max)
    (hroomR : W.reached.entries.val.length + 2 ≤ Usize.max)
    (hroomT : T.length + 2 ≤ Usize.max) :
    eval.query.world.World.canonical_child W heap parent child ⦃ r =>
      HeapExtends heap r.2.2 ∧ WfHeap nodes r.2.2 ∧ CellsSmall r.2.2 ∧ r.2.1.ctx = W.ctx ∧
      KeepsR W r.2.1 ∧ r.2.1.reached.entries.val.length ≤ W.reached.entries.val.length + 1 ∧
      ∃ ps' T', ps <+: ps' ∧ T <+: T' ∧ T'.length ≤ T.length + 1 ∧ G T' ∧
        WorldRep nodes r.2.2 r.2.1 w wid ps' T' ∧ load r.2.1 r.2.2 ps' ≤ childF g (load W heap ps) ∧
        match r.1 with
        | .Ok x => ChildOut nodes w T' Kp I r.2.2 x
        | .Err q => ∃ σ, PlaceRep nodes r.2.2 q σ ∧ GlobalDem w d l σ ∧ Unfin r.2.1 ps' σ ⦄ := by
  have hS := grows_stepF hg
  have hL := fun k => (grows_iterate hS k).2 (load W heap ps)
  have hc0 : heap.cells.val.length ≤ load W heap ps := by unfold load; omega
  unfold eval.query.world.World.canonical_child
  step with gv_instance_path hi as ⟨ip, hip⟩
  step with Encode.path_segments_spec heap hw ip _ hip as ⟨segs, hsegs, hsegl⟩
  step with Encode.path_segments_spec heap hw parent _ hp as ⟨v, hv, hvl⟩
  have hIl : I.path.length < heap.cells.val.length :=
    lt_of_le_of_lt (pathRep_length_le hw hip) hip.lt
  have hKl : Kp.length < heap.cells.val.length :=
    lt_of_le_of_lt (pathRep_length_le hw hp) hp.lt
  have hcap : heap.cells.val.length ≤ Usize.max := heap.cells.property
  have hv' : List.Forall₂ SegRep (alloc.vec.Vec.deref v).val Kp := by
    simpa [alloc.vec.Vec.deref] using hv
  have hsegs' : List.Forall₂ SegRep (alloc.vec.Vec.deref segs).val I.path := by
    simpa [alloc.vec.Vec.deref] using hsegs
  have hvlen := hv.length_eq
  have hslen := hsegs.length_eq
  step with innermost_root_spec hv' (by simp [alloc.vec.Vec.deref]; omega) as
    ⟨pb, hpb0, hpb1, hpb2⟩
  step with innermost_root_spec hsegs' (by simp [alloc.vec.Vec.deref]; omega) as
    ⟨cb, hcb0, hcb1, hcb2⟩
  have hpbI : Innermost Kp pb.val := innermost_of_spec hpb0 hpb1 hpb2
  have hcbI : Innermost I.path cb.val := innermost_of_spec hcb0 hcb1 hcb2
  by_cases hle : cb ≤ pb
  · simp only [hle, ↓reduceIte]
    rw [spec_ok]
    have hle' : cb.val ≤ pb.val := hle
    refine ⟨heapExtends_refl _, hw, hcs, rfl, keepsR_refl W, Nat.le_succ _, ps, T,
      List.prefix_refl _, List.prefix_refl _, Nat.le_succ _, hG, h, hL 7, pb.val, cb.val, hpbI, hcbI,
      fun _ => ⟨rfl, hi⟩, fun h' => by omega⟩
  · have hlt : pb.val < cb.val := by
      have : ¬ cb.val ≤ pb.val := hle
      omega
    simp only [hle, ↓reduceIte]
    obtain ⟨hrR, hcbl, hsh⟩ := child_root hstep hpbI hcbI hlt
    have hRI : I.path.take cb.val = I.path := by rw [hcbl, List.take_length]
    obtain ⟨f, hf, hu⟩ := hnamed
    have hGR : GlobalRootAt w d l T (I.path.take cb.val) :=
      ⟨f, I.path, I, rs, cb.val, hf, hai, hsI, hrR, hu, fun n' hn' hlt' => by
        obtain ⟨hk, he⟩ := hsh n' hn' hlt'
        rw [he]
        exact hfxP n' hk, rfl⟩
    obtain ⟨⟨dd, hIsR⟩, -, -⟩ := globalRoot_good E hai hsI hrR
    have hex : ∃ dd, w.ctx.evidence.site (Demand.zeroToOne (I.path.take cb.val)) = some dd :=
      ⟨dd, isRoot_site E hIsR⟩
    have hwid : wid = true → ∀ dd', w.ctx.evidence.site (Demand.zeroToOne (I.path.take cb.val)) =
        some dd' → Ren.Reached w (I.path.take cb.val) dd' := by
      intro hwd dd' hsd
      obtain ⟨dd'', hR'', hre⟩ := ((aInst_hold E (hReach hwd) hai hsI).1.holds).2.2 cb.val hrR
      have e := (isRoot_site E hR'').symm.trans hsd
      cases e
      exact hre
    step with alloc.vec.Vec.index_RangeTo_spec segs { «end» := cb } (by simp; omega) as
      ⟨s2, hs2v, hs2l⟩
    have hs2 : List.Forall₂ SegRep s2.val (I.path.take cb.val) := by
      rw [hs2v]
      simpa [List.slice] using List.forall₂_take cb.val hsegs
    have hs2len : s2.val.length = cb.val := by simpa using hs2l
    have hB1 : stepF g (load W heap ps) + 2 ≤ Usize.max := by
      have : stepF g (load W heap ps) ≤ childF g (load W heap ps) :=
        iterate_le_iterate hS (show 1 ≤ 7 by omega) _
      omega
    refine spec_bind (path_of_step hg hK (W := W) (ps := ps) hw s2 _ hs2 (by omega) hB1) ?_
    rintro ⟨root, heap1⟩ ⟨hext1, hw1, hroot, hcs1, hld1⟩
    simp only [uncurry_apply_pair] at hext1 hw1 hroot hcs1 hld1 ⊢
    have h1 := worldRep_mono hext1 h
    have hB4 : stepF g (stepF g (stepF g (load W heap1 ps))) ≤
        (stepF g)^[4] (load W heap ps) := hS.1 (hS.1 (hS.1 hld1))
    have hB4c : (stepF g)^[4] (load W heap ps) ≤ childF g (load W heap ps) :=
      iterate_le_iterate hS (show 4 ≤ 7 by omega) _
    step with class_root_small_spec hn hg hK hw1 hwalk (gv_requestRep_ext hext1 hreq) hsite h1
      hroot hex hwid (by omega) hroomR hroomT as ⟨r2, self, heap2, hext2, hw2, hcs2, hctx2, hkp2,
        hrl2, ps', hps', hlen2, hres⟩
    have hcs2' := hcs2 (hcs1 hcs)
    have hhe2 := heapExtends_trans hext1 hext2
    cases r2 with
    | Err q =>
      obtain ⟨h2, σ, hσ, hwd, hun⟩ := hres
      simp only [branch_err', bind_ok, from_residual_err']
      rw [spec_ok]
      exact ⟨hhe2, hw2, hcs2', hctx2, hkp2, hrl2, ps', T, hps', List.prefix_refl _, Nat.le_succ _, hG,
        h2, le_trans (le_trans hlen2 hB4) hB4c, σ, hσ, globalDem_toRoot hGR hwd, hun⟩
    | Ok val =>
      obtain ⟨h2, hval⟩ := hres
      simp only [branch_ok', bind_ok]
      have hG' : G (ins w T (I.path.take cb.val)) := hGc T _ hG hGR
      have hroot2 := heapExtends_path hext2 hroot
      have hpbl : pb.val ≤ cb.val := by omega
      have hcbs : cb.val ≤ segs.val.length := by
        have := hrR.le_length
        omega
      -- the edge: the paths of the parts up to `pb` and from `pb` to `cb`
      have edge : ∀ (W3 : eval.query.world.World) (heap3 : eval.heap.Heap) (c : Usize),
          HeapExtends heap heap3 → WfHeap nodes heap3 →
          (stepF g)^[5] (load W heap ps) ≥ load W3 heap3 ps' →
          ∀ (Q : eval.heap.Heap → Usize → Usize → Prop),
          (∀ heap6 fr rel, HeapExtends heap3 heap6 → WfHeap nodes heap6 →
            (CellsSmall heap3 → CellsSmall heap6) → PathRep heap6 fr.val (I.path.take pb.val) →
            PathRep heap6 rel.val ((I.path.drop pb.val).take (cb.val - pb.val)) →
            load W3 heap6 ps' ≤ childF g (load W heap ps) → Q heap6 fr rel) →
          (do
            let s3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
              eval.heap.Seg) segs { «end» := pb }
            let (fr, heap4) ← eval.query.canon.path_of heap3 s3
            let s4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
              eval.heap.Seg) segs { start := pb, «end» := cb }
            let (rel, heap5) ← eval.query.canon.path_of heap4 s4
            ok (core.result.Result.Ok (c, some (fr, rel, val)), W3, heap5) :
            Result ((core.result.Result (Usize × Option (Usize × Usize × Usize))
              eval.outcome.Place) × eval.query.world.World × eval.heap.Heap)) ⦃ r =>
            ∃ heap6 fr rel, r = (core.result.Result.Ok (c, some (fr, rel, val)), W3, heap6) ∧
              Q heap6 fr rel ⦄ := by
        intro W3 heap3 c he3 hw3 hl3 Q hQ
        have hc3 : heap.cells.val.length ≤ heap3.cells.val.length := he3.1.length_le
        have hc3l : heap3.cells.val.length ≤ load W3 heap3 ps' := by unfold load; omega
        have h6 : (stepF g)^[6] (load W heap ps) ≤ childF g (load W heap ps) :=
          iterate_le_iterate hS (show 6 ≤ 7 by omega) _
        have hst : stepF g (load W3 heap3 ps') ≤ (stepF g)^[6] (load W heap ps) := by
          have := hS.1 hl3
          rwa [← Function.iterate_succ_apply' (stepF g) 5] at this
        step with alloc.vec.Vec.index_RangeTo_spec segs { «end» := pb } (by simp; omega) as
          ⟨s3, hs3v, hs3l⟩
        have hs3 : List.Forall₂ SegRep s3.val (I.path.take pb.val) := by
          rw [hs3v]
          simpa [List.slice] using List.forall₂_take pb.val hsegs
        have hs3len : s3.val.length = pb.val := by simpa using hs3l
        refine spec_bind (path_of_step hg hK (W := W3) (ps := ps') hw3 s3 _ hs3 (by omega)
          (by omega)) ?_
        rintro ⟨fr, heap4⟩ ⟨hext4, hw4, hfr, hcs4, hld4⟩
        simp only [uncurry_apply_pair] at hext4 hw4 hfr hcs4 hld4 ⊢
        step with alloc.vec.Vec.index_Range_spec segs { start := pb, «end» := cb } (by simp; omega)
          (by simp; omega) as ⟨s4, hs4v, hs4l⟩
        have hs4 : List.Forall₂ SegRep s4.val ((I.path.drop pb.val).take (cb.val - pb.val)) := by
          rw [hs4v]
          simpa [List.slice] using List.forall₂_take (cb.val - pb.val) (List.forall₂_drop pb.val hsegs)
        have hs4len : s4.val.length = cb.val - pb.val := by simpa using hs4l
        have hc4 : heap3.cells.val.length ≤ heap4.cells.val.length := hext4.1.length_le
        have hc4l : heap4.cells.val.length ≤ load W3 heap4 ps' := by unfold load; omega
        have hl4 : load W3 heap4 ps' ≤ (stepF g)^[6] (load W heap ps) := hld4.trans hst
        have hst4 : stepF g (load W3 heap4 ps') ≤ childF g (load W heap ps) := by
          have := hS.1 hl4
          unfold childF
          rwa [← Function.iterate_succ_apply' (stepF g) 6] at this
        refine spec_bind (path_of_step hg hK (W := W3) (ps := ps') hw4 s4 _ hs4 (by omega)
          (by omega)) ?_
        rintro ⟨rel, heap5⟩ ⟨hext5, hw5, hrel, hcs5, hld5⟩
        simp only [uncurry_apply_pair] at hext5 hw5 hrel hcs5 hld5 ⊢
        rw [spec_ok]
        exact ⟨heap5, fr, rel, rfl, hQ heap5 fr rel (heapExtends_trans hext4 hext5) hw5
          (fun h => hcs5 (hcs4 h)) (heapExtends_path hext5 hfr) hrel (hld5.trans hst4)⟩
      have hlen2' : load self heap2 ps' ≤ (stepF g)^[4] (load W heap ps) := hlen2.trans hB4
      have hinsT := ins_prefix w T (I.path.take cb.val)
      have hinsl := ins_length_le w T (I.path.take cb.val)
      have hval0 := heapExtends_path (heapExtends_refl heap2) hval
      by_cases hrep : firstMet w (ins w T (I.path.take cb.val)) (I.path.take cb.val) =
          I.path.take cb.val
      · have hvr : val = root := usize_ext (hw2.2.2.1 _ _ _ hval (by rw [hrep]; exact hroot2))
        subst hvr
        simp only [↓reduceIte, bind_ok]
        have hb5 : (stepF g)^[5] (load W heap ps) ≥ load self heap2 ps' :=
          hlen2'.trans (iterate_le_iterate hS (show 4 ≤ 5 by omega) _)
        refine spec_mono (edge self heap2 child hhe2 hw2 hb5
          (fun heap6 fr rel => HeapExtends heap2 heap6 ∧ WfHeap nodes heap6 ∧
            (CellsSmall heap2 → CellsSmall heap6) ∧ PathRep heap6 fr.val (I.path.take pb.val) ∧
            PathRep heap6 rel.val ((I.path.drop pb.val).take (cb.val - pb.val)) ∧
            load self heap6 ps' ≤ childF g (load W heap ps))
          (fun _ _ _ a b c d e f => ⟨a, b, c, d, e, f⟩)) ?_
        rintro r ⟨heap6, fr, rel, rfl, he6, hw6, hcs6, hfr, hrel, hl6⟩
        refine ⟨heapExtends_trans hhe2 he6, hw6, hcs6 hcs2', hctx2, hkp2, hrl2, ps',
          ins w T (I.path.take cb.val), hps', hinsT, hinsl, hG', worldRep_mono he6 h2, hl6,
          pb.val, cb.val, hpbI, hcbI, fun h => absurd h (by omega), fun _ => ⟨inT_ins_self _ _, ?_, fr, rel, val,
          rfl, hfr, hrel, heapExtends_path he6 hval⟩⟩
        rw [hrep]
        simp only [↓reduceIte]
        exact heapExtends_instance (heapExtends_trans hhe2 he6) hi
      · have hvr : val ≠ root := by
          intro e
          subst e
          exact hrep (Lists.pathFun hval _ hroot2)
        simp only [hvr, ↓reduceIte]
        obtain ⟨d, args, hcell, hargs, hd, hrename⟩ := rowChild_rep E hw2 hIsR
          (hRI ▸ hai) hroot2 (heapExtends_instance hhe2 hi)
        have hidx := (vec_index_usize_eq_ok_iff _ _ _).mpr hcell
        have hB5 : stepF g (load self heap2 ps') ≤ (stepF g)^[5] (load W heap ps) := by
          have := hS.1 hlen2'
          rwa [← Function.iterate_succ_apply' (stepF g) 4] at this
        have hB5c : (stepF g)^[5] (load W heap ps) ≤ childF g (load W heap ps) :=
          iterate_le_iterate hS (show 5 ≤ 7 by omega) _
        have hc2 : heap2.cells.val.length ≤ load self heap2 ps' := by unfold load; omega
        have hcap2 : heap2.cells.val.length + 2 ≤ Usize.max := by
          have := stepF_ge g (load self heap2 ps')
          omega
        obtain ⟨c1, heap4, hmk, hstep, hc1⟩ := make_instance_step hn hw2 hcap2 hd hval
        have hext4 := hstep.1
        have hw4 := hstep.2.1
        have hcs4 := make_instance_small hn hw2 hcap2 hd hval hmk
        have hld4 : load self heap4 ps' ≤ stepF g (load self heap2 ps') := by
          have := hstep.2.2
          have := stepF_ge g (load self heap2 ps')
          have := hroot2.lt
          unfold load at *
          omega
        simp only [hidx, bind_ok, hargs, massert, ↓reduceIte, hmk]
        simp only [uncurry_apply_pair, bind_ok]
        refine spec_mono (edge self heap4 c1 (heapExtends_trans hhe2 hext4) hw4
          (hld4.trans hB5)
          (fun heap6 fr rel => HeapExtends heap4 heap6 ∧ WfHeap nodes heap6 ∧
            (CellsSmall heap4 → CellsSmall heap6) ∧ PathRep heap6 fr.val (I.path.take pb.val) ∧
            PathRep heap6 rel.val ((I.path.drop pb.val).take (cb.val - pb.val)) ∧
            load self heap6 ps' ≤ childF g (load W heap ps))
          (fun _ _ _ a b c d e f => ⟨a, b, c, d, e, f⟩)) ?_
        rintro r ⟨heap6, fr, rel, rfl, he6, hw6, hcs6, hfr, hrel, hl6⟩
        refine ⟨heapExtends_trans (heapExtends_trans hhe2 hext4) he6, hw6, hcs6 (hcs4 hcs2'),
          hctx2, hkp2, hrl2, ps',
          ins w T (I.path.take cb.val), hps', hinsT, hinsl, hG',
          worldRep_mono (heapExtends_trans hext4 he6) h2, hl6,
          pb.val, cb.val, hpbI, hcbI, fun h => absurd h (by omega), fun _ => ⟨inT_ins_self _ _, ?_, fr, rel, val,
          rfl, hfr, hrel, heapExtends_path (heapExtends_trans hext4 he6) hval⟩⟩
        simp only [hrep, ↓reduceIte]
        rw [hrename]
        exact heapExtends_instance he6 hc1

end Lemma.Link.QueryWorld
