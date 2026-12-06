module
public import Proofs.Steps.GivenAccess
public import Proofs.Steps.GivenOps
public import Proofs.Steps.HeapReads

/-! Package S2: `instance_at` (Lean `InstanceAt`): the instance at a path, with the
places read to find it, or the first place that the memo has no outcome of. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- What the loop of `instance_at` keeps after a number of parts of the key: the heap extends the
heap, the instance, the path and the places read stand for the instance at the first parts of the
key (in the memo), and the rest of the key is read from it in an extension of the memo. -/
structure AtInv (nodes : List ir.program.Node) (c : Ctx) (es : List Entry) (k : Key) (M' : Memo)
    (K : Instance) (heap : eval.heap.Heap) (segs : alloc.vec.Vec eval.heap.Seg)
    (st : eval.heap.Heap × Usize × Usize × alloc.vec.Vec eval.outcome.Place × Usize) : Prop where
  le : st.2.2.2.2.val ≤ segs.val.length
  ext : HeapExtends heap st.1
  len : st.1.cells.val.length ≤ heap.cells.val.length + 3 * st.2.2.2.2.val + 1
  wf : WfHeap nodes st.1
  ex : ∃ (pre rest : Key) (I : Instance) (rs0 rsR : List Place),
    k = pre ++ rest ∧ pre.length = st.2.2.2.2.val ∧
    InstanceAt c (Memo.ofEntries es) pre I rs0 ∧
    InstanceRep nodes st.1 st.2.1.val I ∧ PathRep st.1 st.2.2.1.val pre ∧
    List.Forall₂ (PlaceRep nodes st.1) st.2.2.2.1.val rs0 ∧
    st.2.2.2.1.val.length ≤ st.2.2.2.2.val ∧ ReadFrom c M' I rest K rsR

/-- What `instance_at` ends with. -/
def AtPost (nodes : List ir.program.Node) (c : Ctx) (es : List Entry) (k : Key) (M' : Memo)
    (K : Instance) (heap : eval.heap.Heap) (r : eval.given.InstanceAt × eval.heap.Heap) : Prop :=
  HeapExtends heap r.2 ∧ r.2.cells.val.length ≤ heap.cells.val.length + 3 * k.length + 1 ∧
    WfHeap nodes r.2 ∧
    match r.1 with
    | .Found j rs' => ∃ (I : Instance) (rs'' : List Place),
        InstanceRep nodes r.2 j.val I ∧
        List.Forall₂ (PlaceRep nodes r.2) rs'.val rs'' ∧
        InstanceAt c (Memo.ofEntries es) k I rs''
    | .Need p => (∃ πp, PlaceRep nodes r.2 p πp) ∧
        ∀ πp, PlaceRep nodes r.2 p πp →
          NeedOfReads (Memo.ofEntries es) (fun M'' rs => InstanceAt c M'' k K rs) πp ∧
            ∃ rs1, InstanceAt c M' k K rs1 ∧ πp ∈ rs1

/-- The part of the key at a position, and the rest of the key. -/
theorem gv_seg_split {segs : List eval.heap.Seg} {k pre rest : Key}
    (hs : List.Forall₂ SegRep segs k) (hk : k = pre ++ rest) {i : Nat} (hi : pre.length = i) :
    (rest = [] ∧ segs.length = i) ∨
      ∃ (s : eval.heap.Seg) (g : Segment) (rest' : Key), segs[i]? = some s ∧ SegRep s g ∧
        rest = g :: rest' ∧ ∃ rest'' , rest'' = rest' := by
  have hlen := hs.length_eq
  have h1 := given_forall₂_getElem? hs i
  subst hk
  cases rest with
  | nil => left; simp at hlen; exact ⟨rfl, by omega⟩
  | cons g rest' =>
    right
    have hg : (pre ++ g :: rest')[i]? = some g := by
      rw [List.getElem?_append_right (by omega)]; simp [hi]
    rw [hg] at h1
    cases hsi : segs[i]? with
    | none => rw [hsi] at h1; simp at h1
    | some s =>
      rw [hsi] at h1
      exact ⟨s, g, rest', rfl, h1, rfl, rest', rfl⟩

theorem gv_index_ok {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, h]

/-- The loop that appends the places that a thunk read to the places read. -/
theorem gv_places_loop (reads rt : alloc.vec.Vec eval.outcome.Place) (r : Usize)
    (hr : r.val ≤ rt.val.length) (hroom : reads.val.length + (rt.val.length - r.val) ≤ Usize.max) :
    eval.given.instance_at_loop0_loop0 reads rt r ⦃ out => out.val = reads.val ++ rt.val.drop r.val ⦄ := by
  unfold eval.given.instance_at_loop0_loop0 eval.given.instance_at_loop0_loop0.body
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec eval.outcome.Place × Usize) =>
      rt.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rt.val.length ∧
      q.1.val.length + (rt.val.length - q.2.val) ≤ Usize.max ∧
      q.1.val ++ rt.val.drop q.2.val = reads.val ++ rt.val.drop r.val)
  · rintro ⟨rd, j⟩ ⟨hj, hl, he⟩
    simp only at hj hl he ⊢
    by_cases hlt : j.val < rt.val.length
    · have hcmp : j < alloc.vec.Vec.len rt := by simp [alloc.vec.Vec.len]; scalar_tac
      simp only [hcmp, ↓reduceIte]
      have hx : rt.val[j.val]? = some rt.val[j.val] := List.getElem?_eq_getElem hlt
      rw [gv_index_ok hx]
      simp only [bind_ok]
      have hpush : rd.val.length < Usize.max := by omega
      step as ⟨rd1, hrd1⟩
      step as ⟨j1, hj1⟩
      have hl1 : rd1.val.length = rd.val.length + 1 := by rw [hrd1]; simp
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [hrd1, ← he, hj1]
      have : rt.val.drop j.val = rt.val[j.val] :: rt.val.drop (j.val + 1) := by
        exact List.drop_eq_getElem_cons hlt
      rw [this]; simp
    · have hcmp : ¬ (j < alloc.vec.Vec.len rt) := by simp [alloc.vec.Vec.len]; scalar_tac
      simp only [hcmp, ↓reduceIte, spec_ok]
      have : j.val = rt.val.length := by omega
      rw [← he, this]; simp
  · exact ⟨hr, by omega, rfl⟩

theorem gv_at_body (hApp : GvApplication)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {k : Key} {M' : Memo} {K : Instance}
    {segs : alloc.vec.Vec eval.heap.Seg}
    (hE : StepEnvCore ctx heap c L memo es) (hsegs : List.Forall₂ SegRep segs.val k)
    (hroom : heap.cells.val.length + 3 * k.length + 8 < Usize.max)
    (hM : ∀ x v, Memo.ofEntries es x = some v → M' x = some v)
    (heap1 : eval.heap.Heap) (inst path : Usize) (reads : alloc.vec.Vec eval.outcome.Place)
    (i : Usize)
    (hinv : AtInv ctx.program.exprs.nodes.val c es k M' K heap segs (heap1, inst, path, reads, i)) :
    eval.given.instance_at_loop0.body ctx.program.exprs ctx.program.definitions
      ctx.program.measures ctx.program.root ctx.annotations ctx.tables ctx.request memo segs heap1 inst path
      reads i ⦃ r =>
      match r with
      | .done y => AtPost ctx.program.exprs.nodes.val c es k M' K heap y
      | .cont st' => AtInv ctx.program.exprs.nodes.val c es k M' K heap segs st' ∧
          segs.val.length - st'.2.2.2.2.val < segs.val.length - i.val ⦄ := by
  have hE' := hE
  obtain ⟨hCtx, hWf, hRepr, hδ, hSet, hMemo, hAns⟩ := hE
  obtain ⟨hP, hAnn, hReq⟩ := hCtx
  obtain ⟨hWP, hWA, hWH, hWR, hT⟩ := hWf
  have hI : GvInternAt ctx.program.exprs.nodes.val := gvInternAt_of hWP.1
  obtain ⟨hle, hext, hlen, hwf, pre, rest, I, rs0, rsR, hk, hpre, hat, hinst, hpath, hreads, hrl, hrf⟩ :=
    hinv
  simp only at hle hext hlen hwf hpre hinst hpath hreads hrl
  unfold eval.given.instance_at_loop0.body
  by_cases hlt : i.val < segs.val.length
  · have hcmp : i < alloc.vec.Vec.len segs := by simp [alloc.vec.Vec.len]; scalar_tac
    simp only [hcmp, ↓reduceIte]
    have hseg := gv_seg_split hsegs hk hpre
    rcases hseg with ⟨hrest, hl⟩ | ⟨s, g, rest', hs, hsr, hrest, -⟩
    · omega
    · rw [gv_index_ok hs]
      simp only [bind_ok]
      rw [hrest] at hrf
      cases hrf with
      | @app I' J K' n l e rest'' rs'' he h hp hr =>
        have hik : i.val + 1 ≤ k.length := by rw [hk, hrest]; simp [hpre]
        have hr1 : heap1.cells.val.length + 2 ≤ Usize.max := by omega
        have hrfull := ReadFrom.app he h hp hr
        have hatM : InstanceAt c M' pre I rs0 := InstanceAt.of_readFrom (hat.readFrom.mono hM)
        have hIA : InstanceAt c M' k K (rs0 ++ (⟨I.frameOf l, e⟩ :: rs'')) := by
          have := InstanceAt.append hatM hrfull
          rw [hk, hrest]; exact this
        cases s with
        | Label _ => simp [SegRep] at hsr
        | Position _ => simp [SegRep] at hsr
        | Application u =>
          simp only [SegRep] at hsr
          step with gv_instance_definition hinst as ⟨d, hd⟩
          have hap := hApp ctx heap c L memo es d u hE'
          step with hap as ⟨o, ho⟩
          have e1 : d.val = I.definition := hd.1
          have e2 : u.val = n := hsr.1
          rw [e1, e2] at ho
          cases o with
          | none => rw [he] at ho; simp at ho
          | some x1 =>
            obtain ⟨owner, e1'⟩ := x1
            obtain ⟨ol, x, hol, hex, hev⟩ := ho
            rw [he] at hev
            obtain ⟨rfl, rfl⟩ : l = ol ∧ e = x := by
              have := Option.some.inj hev
              simpa using this
            obtain ⟨frame, heap2, hmk, hext2, hlen2, hwf2, hfr, -⟩ :=
              gv_make_frame hI hwf hr1 hinst hol
            dsimp only
            show (do let p ← eval.cells.make_frame heap1 inst owner; _) ⦃ _ ⦄
            simp only [hmk, bind_ok]
            have hpl : PlaceRep ctx.program.exprs.nodes.val heap2
                ({ frame := frame, expr := e1' } : eval.outcome.Place) ⟨I.frameOf l, e⟩ :=
              ⟨by simpa [Instance.frameOf] using hfr, hex⟩
            have hext02 : HeapExtends heap heap2 := HeapSpec.heapExtends_trans hext hext2
            have hMemo2 := gv_memoRep_ext hext02 hMemo
            have hg := gv_get hwf2 hWP.1 hMemo2 hAns.1 hpl
            step with hg as ⟨o1, ho1⟩
            cases o1 with
            | none =>
              simp only [spec_ok]
              refine ⟨hext02, by dsimp only; omega, hwf2, ⟨_, hpl⟩, ?_⟩
              intro πp hπ
              obtain rfl := Lists.placeFun hpl hπ
              refine ⟨⟨ho1, M', rs0 ++ (⟨I.frameOf l, e⟩ :: rs''), hM, hIA, rs0, rs'', rfl, ?_, ?_⟩,
                rs0 ++ (⟨I.frameOf l, e⟩ :: rs''), hIA, by simp⟩
              · intro hmem
                exact hat.in_memo _ hmem ho1
              · exact hat.in_memo
            | some o2 =>
              obtain ⟨o', hor, hmo⟩ := ho1
              have hM1 := hM _ _ hmo
              rw [h] at hM1
              obtain rfl : o' = Outcome.val (Value.inst J) := (Option.some.inj hM1).symm
              cases o2 with
              | Violation a => cases hor
              | Val v2 =>
                cases hor with
                | val hv =>
                  step with gv_instance_of_value hv as ⟨o3, j, ho3, hj⟩
                  subst ho3
                  dsimp only
                  have hrr : reads.val.length < Usize.max := by
                    have := segs.property; omega
                  step as ⟨reads1, hreads1⟩
                  have hr2 : heap2.cells.val.length + 2 ≤ Usize.max := by omega
                  obtain ⟨path1, heap3, hpp, hext3, hlen3, hwf3, hpr, -⟩ :=
                    gv_path_push hI hwf2 hr2 (gv_pathRep_ext hext2 hpath)
                      (show SegRep (eval.heap.Seg.Application u) (Segment.application n) from hsr)
                  simp only [hpp, bind_ok]
                  have hjext3 := gv_instanceRep_ext hext3 hj
                  step with gv_instance_path hjext3 as ⟨i3, hi3⟩
                  have hJp : J.path = pre ++ [Segment.application n] := by rw [hp, hat.path]
                  have heq : i3 = path1 := by
                    rw [hJp] at hi3
                    exact UScalar.eq_of_val_eq (hwf3.2.2.1 _ _ _ hi3 hpr)
                  have hmas : ¬ (i3 != path1) = true := by simp [heq]
                  step with massert_spec _ hmas as ⟨⟩
                  have hi4 : i.val + 1 ≤ Usize.max := by have := segs.property; omega
                  step as ⟨i4, hi4'⟩
                  have hext03 : HeapExtends heap heap3 := HeapSpec.heapExtends_trans hext02 hext3
                  refine ⟨⟨by dsimp only; omega, hext03, by dsimp only; omega, hwf3, pre ++ [Segment.application n], rest', J,
                    rs0 ++ [⟨I.frameOf l, e⟩], rs'', ?_, ?_, ?_, hjext3, hpr, ?_, ?_, hr⟩, by omega⟩
                  · rw [hk, hrest]; simp
                  · simp [hpre, hi4']
                  · exact InstanceAt.app hat he hmo hJp rfl
                  · rw [hreads1]
                    exact List.rel_append (gv_placesRep_ext (HeapSpec.heapExtends_trans hext2 hext3) hreads)
                      (.cons (gv_placeRep_ext hext3 hpl) .nil)
                  · simp [hreads1, hi4']; omega
      | @row I' R K' l k0 D m ts t rt rest'' rs'' hD hmm hm ht h hp hr =>
        have hik : i.val + 2 ≤ k.length := by rw [hk, hrest]; simp [hpre]
        have hr1 : heap1.cells.val.length + 2 ≤ Usize.max := by omega
        have hrfull := ReadFrom.row hD hmm hm ht h hp hr
        have hatM : InstanceAt c M' pre I rs0 := InstanceAt.of_readFrom (hat.readFrom.mono hM)
        have hIA : InstanceAt c M' k K (rs0 ++ (⟨I.frame l, m.expr⟩ :: (rt ++ rs''))) := by
          have := InstanceAt.append hatM hrfull
          rw [hk, hrest]; exact this
        have h1 := given_forall₂_getElem? hsegs (i.val + 1)
        have hkk : k[i.val + 1]? = some (Segment.position (k0 + 1)) := by
          rw [hk, hrest, List.getElem?_append_right (by omega)]
          simp [hpre]
        rw [hkk] at h1
        cases hs1 : segs.val[i.val + 1]? with
        | none => rw [hs1] at h1; simp at h1
        | some s1 =>
          rw [hs1] at h1
          cases s with
          | Application _ => simp [SegRep] at hsr
          | Position _ => simp [SegRep] at hsr
          | Label ul =>
            simp only [SegRep] at hsr
            have hi3 : i.val + 1 < segs.val.length := by
              have := hsegs.length_eq; omega
            have hi3m : i.val + 1 ≤ Usize.max := by have := segs.property; omega
            step as ⟨i3, hi3'⟩
            have hcmp3 : i3 < alloc.vec.Vec.len segs := by simp [alloc.vec.Vec.len]; scalar_tac
            step with massert_spec _ hcmp3 as ⟨⟩
            have hs1' : segs.val[i3.val]? = some s1 := by rw [hi3']; exact hs1
            have hidx : alloc.vec.Vec.index_usize segs i3 = ok s1 := by
              simp [alloc.vec.Vec.index_usize, hs1']
            rw [hidx]
            cases s1 with
            | Label _ => simp [SegRep] at h1
            | Application _ => simp [SegRep] at h1
            | Position uj =>
              simp only [SegRep] at h1
              simp only [bind_ok]
              have hj1 : uj ≥ 1#usize := by have := h1.1; scalar_tac
              step with massert_spec _ hj1 as ⟨⟩
              step with gv_instance_definition hinst as ⟨d, hd⟩
              have hmem := given_member hP hT d ul
              step with hmem as ⟨o, ho⟩
              have e1 : d.val = I.definition := hd.1
              have e2 : ul.val = l := hsr.1
              simp only [e1, e2, hD, hmm] at ho
              obtain ⟨mm, rfl, hmr⟩ := ho
              dsimp only
              simp only [eval.cells.member_place]
              have hol : OptNatRep (some ul) (some l) := hsr
              obtain ⟨frame, heap2, hmk, hext2, hlen2, hwf2, hfr, -⟩ :=
                gv_make_frame hI hwf hr1 hinst hol
              simp only [hmk, bind_ok]
              have hpl : PlaceRep ctx.program.exprs.nodes.val heap2
                  ({ frame := frame, expr := mm.expr } : eval.outcome.Place) ⟨I.frame l, m.expr⟩ :=
                ⟨by simpa [Instance.frame] using hfr, hmr.2.2.2⟩
              have hext02 : HeapExtends heap heap2 := HeapSpec.heapExtends_trans hext hext2
              have hMemo2 := gv_memoRep_ext hext02 hMemo
              have hg := gv_get hwf2 hWP.1 hMemo2 hAns.1 hpl
              step with hg as ⟨o1, ho1⟩
              cases o1 with
              | none =>
                simp only [spec_ok]
                refine ⟨hext02, by dsimp only; omega, hwf2, ⟨_, hpl⟩, ?_⟩
                intro πp hπ
                obtain rfl := Lists.placeFun hpl hπ
                refine ⟨⟨ho1, M', rs0 ++ (⟨I.frame l, m.expr⟩ :: (rt ++ rs'')), hM, hIA, rs0,
                  rt ++ rs'', rfl, ?_, ?_⟩, rs0 ++ (⟨I.frame l, m.expr⟩ :: (rt ++ rs'')), hIA, by simp⟩
                · intro hmem
                  exact hat.in_memo _ hmem ho1
                · exact hat.in_memo
              | some o2 =>
                obtain ⟨o', hor, hmo⟩ := ho1
                have hM1 := hM _ _ hmo
                rw [hm] at hM1
                obtain rfl : o' = Outcome.val (Value.list ts) := (Option.some.inj hM1).symm
                cases o2 with
                | Violation a => cases hor
                | Val v2 =>
                  cases hor with
                  | val hv =>
                    cases hv with
                    | @list _ tsv _ hcell hsp hts0 =>
                      have hc : heap2.cells.index_usize v2 = ok (eval.heap.Cell.List tsv) := by
                        simp [alloc.vec.Vec.index_usize, hcell]
                      dsimp only
                      simp only [hc, bind_ok]
                      have hio : eval.heap.Heap.ids_of heap2 tsv
                          ⦃ r => r.val = spanOf heap2.ids.val tsv ⦄ := by
                        unfold eval.heap.Heap.ids_of
                        exact range_of_deref_spec _ _ hsp
                      have hk0 : k0 < ts.length := by
                        have := (List.getElem?_eq_some_iff.mp ht).1; exact this
                      have hjk : uj.val = k0 + 1 := h1.1
                      have hlts : ts.length = tsv.len.val := by
                        have := hts0.length_eq
                        simp only [spanIds, List.length_map] at this
                        rw [← this]; exact HeapSpec.spanOf_length hsp
                      have hcmpj : ¬ uj > tsv.len := by scalar_tac
                      step with massert_spec _ hcmpj as ⟨⟩
                      step with hio as ⟨s3, hs3⟩
                      have hts : List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heap2)
                          (s3.val.map (·.val)) ts := by
                        simpa [spanIds, hs3] using hts0
                      step as ⟨i6, hi6⟩
                      have hxk := given_forall₂_getElem? hts k0
                      rw [ht] at hxk
                      cases hxs : (s3.val.map (·.val))[k0]? with
                      | none => rw [hxs] at hxk; simp at hxk
                      | some x =>
                        rw [hxs] at hxk
                        cases htid : s3.val[k0]? with
                        | none => simp [htid] at hxs
                        | some tid =>
                          have hxe : tid.val = x := by simpa [htid] using hxs
                          rw [← hxe] at hxk
                          have hti : s3.val[i6.val]? = some tid := by
                            have : i6.val = k0 := by omega
                            rw [this]; exact htid
                          have hidx7 : Slice.index_usize s3 i6 = ok tid := by
                            simp [Slice.index_usize, hti]
                          rw [hidx7]
                          simp only [bind_ok]
                          have hfo := gv_force hwf2 hWP.1 hMemo2 hAns.1 hxk
                          step with hfo as ⟨f, hf⟩
                          cases f with
                          | Need p =>
                            obtain ⟨e', Φ', πq, hteq, hpq, hπ, hnone⟩ := hf
                            simp only [spec_ok]
                            refine ⟨hext02, by dsimp only; omega, hwf2, ⟨_, hpq⟩, ?_⟩
                            intro πp hπp
                            obtain rfl := Lists.placeFun hpq hπp
                            subst hteq
                            subst hπ
                            cases h with
                            | pending hmem =>
                              refine ⟨⟨hnone, M', rs0 ++ (⟨I.frame l, m.expr⟩ :: ([⟨Φ', e'⟩] ++ rs'')),
                                hM, hIA, rs0 ++ [⟨I.frame l, m.expr⟩], rs'', by simp, ?_, ?_⟩,
                                rs0 ++ (⟨I.frame l, m.expr⟩ :: ([⟨Φ', e'⟩] ++ rs'')), hIA, by simp⟩
                              · intro hmem2
                                simp only [List.mem_append, List.mem_singleton] at hmem2
                                rcases hmem2 with h2 | h2
                                · exact hat.in_memo _ h2 hnone
                                · rw [h2, hmo] at hnone; simp at hnone
                              · intro r hr2
                                simp only [List.mem_append, List.mem_singleton] at hr2
                                rcases hr2 with h2 | h2
                                · exact hat.in_memo _ h2
                                · rw [h2]; simp [hmo]
                          | Got rt' o3 =>
                            obtain ⟨rs', o'', ⟨hrt, hoc⟩, hF⟩ := hf
                            have hFM : Forces M' t rs' o'' := hF.mono hM
                            obtain ⟨rfl, hov⟩ := Forces.fun h hFM
                            subst hov
                            cases o3 with
                            | Violation a => cases hoc
                            | Val v3 =>
                              cases hoc with
                              | val hv3 =>
                                step with gv_instance_of_value hv3 as ⟨o4, j1, ho4, hj1⟩
                                subst ho4
                                dsimp only
                                have hrr : reads.val.length < Usize.max := by
                                  have := segs.property; omega
                                step as ⟨reads1, hreads1⟩
                                have hrl1 : reads1.val.length = reads.val.length + 1 := by
                                  rw [hreads1]; simp
                                have hrt1 : rt'.val.length ≤ 1 := by
                                  have := hrt.length_eq; have := h.length_le; omega
                                have hpl2 := gv_places_loop reads1 rt' 0#usize (by simp)
                                  (by have := segs.property; show reads1.val.length + (rt'.val.length - 0) ≤ Usize.max; omega)
                                step with hpl2 as ⟨reads2, hreads2⟩
                                have hr2 : heap2.cells.val.length + 2 ≤ Usize.max := by omega
                                obtain ⟨path1, heap3, hpp1, hext3, hlen3, hwf3, hpr1, -⟩ :=
                                  gv_path_push hI hwf2 hr2 (gv_pathRep_ext hext2 hpath)
                                    (show SegRep (eval.heap.Seg.Label ul) (Segment.label l) from hsr)
                                have hr3 : heap3.cells.val.length + 2 ≤ Usize.max := by omega
                                obtain ⟨path2, heap4, hpp2, hext4, hlen4, hwf4, hpr2, -⟩ :=
                                  gv_path_push hI hwf3 hr3 hpr1
                                    (show SegRep (eval.heap.Seg.Position uj) (Segment.position (k0 + 1))
                                      from h1)
                                simp only [hpp1, bind_ok]
                                show (do let p ← eval.cells.path_push heap3 path1 (eval.heap.Seg.Position uj); _) ⦃ _ ⦄
                                simp only [hpp2, bind_ok]
                                have hjext := gv_instanceRep_ext (HeapSpec.heapExtends_trans hext3 hext4) hj1
                                step with gv_instance_path hjext as ⟨i8, hi8⟩
                                have hRp : R.path = pre ++ [Segment.label l, Segment.position (k0 + 1)] := by
                                  rw [hp, hat.path]
                                have heq : i8 = path2 := by
                                  rw [hRp] at hi8
                                  have hpr2' : PathRep heap4 path2.val
                                      (pre ++ [Segment.label l, Segment.position (k0 + 1)]) := by
                                    simpa using hpr2
                                  exact UScalar.eq_of_val_eq (hwf4.2.2.1 _ _ _ hi8 hpr2')
                                have hmas : ¬ (i8 != path2) = true := by simp [heq]
                                step with massert_spec _ hmas as ⟨⟩
                                have hi9m : i.val + 2 ≤ Usize.max := by have := segs.property; omega
                                step as ⟨i9, hi9⟩
                                have hext04 : HeapExtends heap heap4 :=
                                  (HeapSpec.heapExtends_trans hext02 (HeapSpec.heapExtends_trans hext3 hext4))
                                have hRat : InstanceAt c (Memo.ofEntries es)
                                    (pre ++ [Segment.label l, Segment.position (k0 + 1)]) R
                                    (rs0 ++ [⟨I.frame l, m.expr⟩] ++ rt) :=
                                  InstanceAt.row hat hD hmm hmo ht hF hRp rfl
                                refine ⟨⟨by dsimp only; omega, hext04, by dsimp only; omega, hwf4,
                                  pre ++ [Segment.label l, Segment.position (k0 + 1)], rest'', R,
                                  rs0 ++ [⟨I.frame l, m.expr⟩] ++ rt, rs'', ?_, ?_, hRat, hjext, ?_, ?_, ?_, hr⟩,
                                  by omega⟩
                                · rw [hk, hrest]; simp
                                · simp [hpre, hi9]
                                · simpa using hpr2
                                · rw [hreads2, hreads1]
                                  simp only [List.drop_zero]
                                  exact List.rel_append
                                    (List.rel_append
                                      (gv_placesRep_ext (HeapSpec.heapExtends_trans hext2 (HeapSpec.heapExtends_trans hext3 hext4)) hreads)
                                      (.cons (gv_placeRep_ext (HeapSpec.heapExtends_trans hext3 hext4) hpl) .nil))
                                    (gv_placesRep_ext (HeapSpec.heapExtends_trans hext3 hext4) hrt)
                                · rw [hreads2, hreads1]
                                  simp only [List.drop_zero, List.length_append, List.length_singleton]
                                  omega
  · have hle' : i.val = segs.val.length := by omega
    have hcmp : ¬ (i < alloc.vec.Vec.len segs) := by simp [alloc.vec.Vec.len]; scalar_tac
    simp only [hcmp, ↓reduceIte, spec_ok]
    have hseg := gv_seg_split hsegs hk hpre
    rcases hseg with ⟨hrest, _⟩ | ⟨s, g, rest', hs, _⟩
    · subst hrest
      refine ⟨hext, ?_, hwf, I, rs0, hinst, hreads, ?_⟩
      · have : pre.length = k.length := by simp [hk]
        dsimp only
        omega
      · simpa [hk] using hat
    · exfalso
      have := hsegs.length_eq
      have := (List.getElem?_eq_some_iff.mp hs).1
      omega

/-- The loop of `instance_at`. -/
theorem gv_at_loop (hApp : GvApplication)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {k : Key} {M' : Memo} {K : Instance}
    {segs : alloc.vec.Vec eval.heap.Seg}
    (hE : StepEnvCore ctx heap c L memo es) (hsegs : List.Forall₂ SegRep segs.val k)
    (hroom : heap.cells.val.length + 3 * k.length + 8 < Usize.max)
    (hM : ∀ x v, Memo.ofEntries es x = some v → M' x = some v)
    (heap1 : eval.heap.Heap) (inst path : Usize) (reads : alloc.vec.Vec eval.outcome.Place)
    (i : Usize)
    (hinv : AtInv ctx.program.exprs.nodes.val c es k M' K heap segs (heap1, inst, path, reads, i)) :
    eval.given.instance_at_loop0 ctx.program.exprs ctx.program.definitions
      ctx.program.measures ctx.program.root ctx.annotations ctx.tables ctx.request heap1 memo segs inst path
      reads i ⦃ r => AtPost ctx.program.exprs.nodes.val c es k M' K heap r ⦄ := by
  unfold eval.given.instance_at_loop0
  apply loop.spec_decr_nat
    (measure := fun (st : eval.heap.Heap × Usize × Usize × alloc.vec.Vec eval.outcome.Place × Usize) =>
      segs.val.length - st.2.2.2.2.val)
    (inv := fun st => AtInv ctx.program.exprs.nodes.val c es k M' K heap segs st)
  · rintro ⟨h1, inst1, path1, reads1, i1⟩ hinv1
    dsimp only
    refine spec_mono (gv_at_body hApp hE hsegs hroom hM h1 inst1 path1 reads1 i1 hinv1) ?_
    intro r hr
    cases r <;> exact hr
  · exact hinv

/-- `instance_at` of the path of a key, in a memo, for an instance that an extension of the memo has
at the key. -/
theorem gv_instance_at_need (hSegs : GvPathSegments) (hApp : GvApplication)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {q : Usize} {k : Key} {M' : Memo}
    {K : Instance} {rs : List Place}
    (hE : StepEnvCore ctx heap c L memo es) (hq : PathRep heap q.val k)
    (hroom : heap.cells.val.length + 3 * k.length + 8 < Usize.max)
    (hM : ∀ x v, Memo.ofEntries es x = some v → M' x = some v) (hK : InstanceAt c M' k K rs) :
    eval.given.instance_at ctx heap memo q ⦃ r => AtPost ctx.program.exprs.nodes.val c es k M' K heap r ⦄ := by
  have hE' := hE
  obtain ⟨⟨hP, hAnn, hReq⟩, ⟨hWP, hWA, hWH, hWR, hT⟩, hRepr, hδ, hSet, hMemo, hAns⟩ := hE
  have hI : GvInternAt ctx.program.exprs.nodes.val := gvInternAt_of hWP.1
  unfold eval.given.instance_at
  have hs := hSegs _ heap q k hWH hq
  step with hs as ⟨segs, hsegs⟩
  have hr0 : heap.cells.val.length + 2 ≤ Usize.max := by omega
  have hp0 : PathRep heap (0#usize).val [] := .nil hWH.1
  obtain ⟨inst, heap1, hmk, hext1, hlen1, hwf1, hinst, -⟩ :=
    gv_make_instance hI hWH hr0 hP.2.2.1 hp0
  simp only [hmk, bind_ok]
  have hrf := hK.readFrom
  have hinv : AtInv ctx.program.exprs.nodes.val c es k M' K heap segs
      (heap1, inst, 0#usize, alloc.vec.Vec.new eval.outcome.Place, 0#usize) := by
    refine ⟨by simp, hext1, by simpa using hlen1, hwf1, [], k, .mk c.prog.root [] [], [], rs,
      by simp, by simp, InstanceAt.root rfl, hinst, gv_pathRep_ext hext1 hp0, .nil, by simp, hrf⟩
  have hl := gv_at_loop hApp hE' hsegs hroom hM heap1 inst 0#usize
    (alloc.vec.Vec.new eval.outcome.Place) 0#usize hinv
  exact hl

end Lemma.Link
