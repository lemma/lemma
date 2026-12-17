module
public import Proofs.Steps.GivenPathReadAt

/-! `instance_at` is sound, the part of a key that is a row of a list. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- The body of the loop of `instance_at` at the part of a key that is a label (a row). -/
theorem gv_atS_row
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {k : Key}
    {segs : alloc.vec.Vec eval.heap.Seg}
    (hE : StepEnvCore ctx heap c L memo es) (hsegs : List.Forall₂ SegRep segs.val k)
    (hroom : heap.cells.val.length + 3 * k.length + 8 < Usize.max)
    (heap1 : eval.heap.Heap) (inst path : Usize) (reads : alloc.vec.Vec eval.outcome.Place)
    (i : Usize) (ul : Usize)
    (hinv : AtSInv ctx.program.exprs.nodes.val c es k heap segs (heap1, inst, path, reads, i))
    (hs : segs.val[i.val]? = some (eval.heap.Seg.Label ul))
    (r : ControlFlow (eval.heap.Heap × Usize × Usize × alloc.vec.Vec eval.outcome.Place × Usize)
      (eval.given.InstanceAt × eval.heap.Heap))
    (hr : eval.given.instance_at_loop0.body ctx.program.exprs ctx.program.definitions
      ctx.program.measures ctx.program.root ctx.annotations ctx.tables ctx.request memo segs heap1 inst path
      reads i = ok r) :
    AtSStep ctx.program.exprs.nodes.val c es k heap segs i r := by
  have hE' := hE
  obtain ⟨⟨hP, hAnn, hReq⟩, ⟨hWP, hWA, hWH, hWR, hT⟩, hRepr, hδ, hSet, hMemo, hAns⟩ := hE
  have hI : GvInternAt ctx.program.exprs.nodes.val := gvInternAt_of hWP.1
  obtain ⟨hle, hext, hlen, hwf, hsm, hgr, pre, rest, I, rs0, hk, hpre, hat, hinst, hpath, hreads,
    hrl⟩ := hinv
  simp only at hle hext hlen hwf hsm hgr hpre hinst hpath hreads hrl
  have hseg := gv_seg_split hsegs hk hpre
  rcases hseg with ⟨hrest, hl⟩ | ⟨s, g, rest', hs', hsr, hrest, -⟩
  · have := (List.getElem?_eq_some_iff.mp hs).1
    omega
  rw [hs] at hs'
  obtain rfl := Option.some.inj hs'
  obtain ⟨l0, rfl⟩ : ∃ l0, g = Segment.label l0 := by
    cases g with
    | application _ => simp [SegRep] at hsr
    | position _ => simp [SegRep] at hsr
    | label l0 => exact ⟨l0, rfl⟩
  have hl0 : ul.val = l0 := hsr.1
  subst hl0
  have hlt : i.val < segs.val.length := (List.getElem?_eq_some_iff.mp hs).1
  have hcmp : i < alloc.vec.Vec.len segs := by simp [alloc.vec.Vec.len]; scalar_tac
  unfold eval.given.instance_at_loop0.body at hr
  simp only [hcmp, ↓reduceIte] at hr
  rw [gv_index_ok hs] at hr
  simp only [bind_ok] at hr
  -- the next part
  have hsl : segs.val.length ≤ Usize.max := segs.property
  obtain ⟨i3, hi3e, hi3v⟩ := gv_add1 i (by omega)
  rw [hi3e] at hr
  simp only [bind_ok] at hr
  obtain ⟨hlt3, hr⟩ := gv_massert_elim hr
  have hlt3' : i3.val < segs.val.length := by simpa [alloc.vec.Vec.len] using hlt3
  obtain ⟨s1, hs1⟩ : ∃ s1, segs.val[i3.val]? = some s1 := ⟨_, List.getElem?_eq_getElem hlt3'⟩
  rw [gv_index_ok hs1] at hr
  simp only [bind_ok] at hr
  have hlen_eq := hsegs.length_eq
  cases s1 with
  | Label _ => simp at hr
  | Application _ => simp at hr
  | Position uj =>
    obtain ⟨hj1, hr⟩ := gv_massert_elim hr
    have hj1' : 1 ≤ uj.val := by scalar_tac
    -- the part after the label in the key
    obtain ⟨g1, rest'', hrest'⟩ : ∃ g1 rest'', rest' = g1 :: rest'' := by
      cases rest' with
      | nil =>
        exfalso
        have : k.length = i.val + 1 := by rw [hk, hrest]; simp [hpre]
        omega
      | cons g1 rest'' => exact ⟨g1, rest'', rfl⟩
    have hkk : k[i.val + 1]? = some g1 := by
      rw [hk, hrest, hrest', List.getElem?_append_right (by omega)]
      simp [hpre]
    have h1 := given_forall₂_getElem? hsegs (i.val + 1)
    rw [hkk, ← hi3v, hs1] at h1
    simp only [SegRep] at h1
    obtain ⟨j', rfl⟩ : ∃ j', g1 = Segment.position j' := by
      cases g1 with
      | label _ => simp at h1
      | application _ => simp at h1
      | position j' => exact ⟨j', rfl⟩
    have hj' : uj.val = j' := h1.1
    subst hj'
    have hik : i.val + 2 ≤ k.length := by rw [hk, hrest, hrest']; simp [hpre]
    have hr1 : heap1.cells.val.length + 2 ≤ Usize.max := by omega
    obtain ⟨d, hd1, hd2⟩ := gv_spec_ok (gv_instance_definition hinst)
    rw [hd1] at hr
    simp only [bind_ok] at hr
    obtain ⟨o, ho1, ho⟩ := gv_spec_ok (given_member hP hT d ul)
    rw [ho1] at hr
    simp only [bind_ok] at hr
    have hdI : d.val = I.definition := hd2.1
    rw [hdI] at ho
    cases hD : c.prog.definitions[I.definition]? with
    | none => simp only [hD] at ho; subst ho; simp at hr
    | some D =>
      simp only [hD] at ho
      cases hmm : D.member ul.val with
      | none => simp only [hmm] at ho; subst ho; simp at hr
      | some md =>
        simp only [hmm] at ho
        obtain ⟨mm, rfl, hmr⟩ := ho
        have hol : OptNatRep (some ul) (some ul.val) := hsr
        obtain ⟨frame, heap2, hmk, hext2, hlen2, hwf2, hfr, hsm2⟩ :=
          gv_make_frame_small hI hwf hr1 hinst hol
        have hmp : eval.cells.member_place heap1 inst ul mm.expr =
            ok ({ frame := frame, expr := mm.expr }, heap2) := by
          simp [eval.cells.member_place, hmk]
        simp only [hmp, bind_ok, uncurry] at hr
        have hkk : k = pre ++ Segment.label ul.val :: Segment.position uj.val :: rest'' := by
          rw [hk, hrest, hrest']
        have hgr2 : AtGrow ctx.program.exprs.nodes.val c (Memo.ofEntries es) k heap heap2 := by
          refine hgr.trans fun hIOk S hS => ?_
          have hip := hIOk pre _ I rs0 hkk hat
          exact grow_at (make_frame_grow hwf hr1 hinst hol
            (hS _ (seg_mem_walkObjs c hkk (segObj_label (l := ul.val) hip)))) hmk
        have hpl : PlaceRep ctx.program.exprs.nodes.val heap2
            ({ frame := frame, expr := mm.expr } : eval.outcome.Place) ⟨I.frame ul.val, md.expr⟩ :=
          ⟨by simpa [Instance.frame] using hfr, hmr.2.2.2⟩
        have hext02 : HeapExtends heap heap2 := HeapSpec.heapExtends_trans hext hext2
        have hMemo2 := gv_memoRep_ext hext02 hMemo
        obtain ⟨o1, ho1e, ho1⟩ := gv_spec_ok (gv_get hwf2 hWP.1 hMemo2 hAns.1 hpl)
        rw [ho1e] at hr
        simp only [bind_ok] at hr
        cases o1 with
        | none =>
          simp only [ok.injEq] at hr
          subst hr
          exact ⟨⟨hext02, (by show heap2.cells.val.length ≤ _; omega), hwf2, _, hpl⟩,
            fun hc => hsm2 (hsm hc), hgr2⟩
        | some o2 =>
          obtain ⟨o', hor, hmo⟩ := ho1
          cases o2 with
          | Violation a => simp at hr
          | Val v2 =>
            cases hor with
            | val hv =>
              rename_i w
              simp only at hr
              cases hv with
              | bool h => rw [gv_index_ok h] at hr; simp at hr
              | num h _ _ => rw [gv_index_ok h] at hr; simp at hr
              | amt h _ _ _ => rw [gv_index_ok h] at hr; simp at hr
              | radical h | pair h => rw [gv_index_ok h] at hr; simp at hr
              | text h _ => rw [gv_index_ok h] at hr; simp at hr
              | range h _ _ => rw [gv_index_ok h] at hr; simp at hr
              | inst h _ => rw [gv_index_ok h] at hr; simp at hr
              | keyed h _ => rw [gv_index_ok h] at hr; simp at hr
              | @list _ tsv ts hcell hsp hts0 =>
                rw [gv_index_ok hcell] at hr
                simp only [bind_ok] at hr
                obtain ⟨hnj, hr⟩ := gv_massert_elim hr
                have hio : eval.heap.Heap.ids_of heap2 tsv
                    ⦃ r => r.val = spanOf heap2.ids.val tsv ⦄ := by
                  unfold eval.heap.Heap.ids_of
                  exact range_of_deref_spec _ _ hsp
                obtain ⟨s3, hs3e, hs3⟩ := gv_spec_ok hio
                rw [hs3e] at hr
                simp only [bind_ok] at hr
                have hts : List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heap2)
                    (s3.val.map (·.val)) ts := by
                  simpa [spanIds, hs3] using hts0
                have hlenid : (s3.val.map (·.val)).length = ts.length := hts.length_eq
                have hidl : (s3.val.map (·.val)).length = s3.val.length := by simp
                have hjn : uj.val ≤ s3.val.length := by
                  have hsl : s3.val.length = tsv.len.val := by rw [hs3]; exact HeapSpec.spanOf_length hsp
                  have : ¬ uj.val > tsv.len.val := fun h => hnj (by scalar_tac)
                  omega
                obtain ⟨i6, hi6e, hi6⟩ := gv_sub1 uj hj1'
                rw [hi6e] at hr
                simp only [bind_ok] at hr
                have hk0 : uj.val - 1 < s3.val.length := by omega
                have hti : s3.val[i6.val]? = some s3.val[uj.val - 1] := by
                  rw [hi6]; exact List.getElem?_eq_getElem hk0
                have hidx7 : Slice.index_usize s3 i6 = ok s3.val[uj.val - 1] := by
                  simp [Slice.index_usize, hti]
                rw [hidx7] at hr
                simp only [bind_ok] at hr
                have hxk := given_forall₂_getElem? hts (uj.val - 1)
                have hk0' : uj.val - 1 < ts.length := by omega
                rw [List.getElem?_eq_getElem hk0'] at hxk
                have hids : (s3.val.map (·.val))[uj.val - 1]? = some s3.val[uj.val - 1].val := by
                  simp [List.getElem?_map, List.getElem?_eq_getElem hk0]
                rw [hids] at hxk
                simp only at hxk
                have hfo := gv_force hwf2 hWP.1 hMemo2 hAns.1 hxk
                obtain ⟨f, hfe, hf⟩ := gv_spec_ok hfo
                rw [hfe] at hr
                simp only [bind_ok] at hr
                cases f with
                | Need p =>
                  obtain ⟨e', Φ', πq, hteq, hpq, hπ, hnone⟩ := hf
                  simp only [ok.injEq] at hr
                  subst hr
                  exact ⟨⟨hext02, (by show heap2.cells.val.length ≤ _; omega), hwf2, _, hpq⟩,
                    fun hc => hsm2 (hsm hc), hgr2⟩
                | Got rt o3 =>
                  obtain ⟨rs', o'', ⟨hrt, hoc⟩, hF⟩ := hf
                  cases o3 with
                  | Violation a => simp at hr
                  | Val v3 =>
                    cases hoc with
                    | val hv3 =>
                      rename_i w3
                      simp only at hr
                      rcases gv_instance_of_value_cases hv3 with ⟨j1, J1, hw3, hj1e, hj1r⟩ | ⟨hj1e, -⟩
                      · subst hw3
                        rw [hj1e] at hr
                        simp only [bind_ok] at hr
                        have hrr : reads.val.length < Usize.max := by omega
                        obtain ⟨reads1, hreads1e, hreads1⟩ := gv_push_ok reads _ hrr
                        rw [hreads1e] at hr
                        simp only [bind_ok] at hr
                        have hrt1 : rt.val.length ≤ 1 := by
                          have := hrt.length_eq; have := hF.length_le; omega
                        have hpl2 := gv_places_loop reads1 rt 0#usize (by simp)
                          (by
                            show reads1.val.length + (rt.val.length - 0) ≤ Usize.max
                            rw [hreads1]; simp; omega)
                        obtain ⟨reads2, hreads2e, hreads2⟩ := gv_spec_ok hpl2
                        rw [hreads2e] at hr
                        simp only [bind_ok] at hr
                        have hr2 : heap2.cells.val.length + 2 ≤ Usize.max := by omega
                        obtain ⟨path1, heap3, hpp1, hext3, hlen3, hwf3, hpr1, hsm3⟩ :=
                          gv_path_push_imp hI hwf2 hr2 (gv_pathRep_ext hext2 hpath)
                            hsr
                        rw [hpp1] at hr
                        simp only [bind_ok, uncurry] at hr
                        have hr3 : heap3.cells.val.length + 2 ≤ Usize.max := by omega
                        obtain ⟨path2, heap4, hpp2, hext4, hlen4, hwf4, hpr2, hsm4⟩ :=
                          gv_path_push_imp hI hwf3 hr3 hpr1
                            (show SegRep (eval.heap.Seg.Position uj) (Segment.position uj.val)
                              from h1)
                        have hgr4 : AtGrow ctx.program.exprs.nodes.val c (Memo.ofEntries es) k
                            heap heap4 := by
                          refine hgr2.trans fun hIOk S hS => ?_
                          have g3 := (spec_at (Apply.path_push_grow hwf2 hr2
                            (gv_pathRep_ext hext2 hpath) hsr (hS _ (key_mem_walkObjs c
                              (show k = (pre ++ [Segment.label ul.val]) ++
                                Segment.position uj.val :: rest'' by rw [hkk]; simp)))) hpp1).2.2
                          have g4 := (spec_at (Apply.path_push_grow hwf3 hr3 hpr1
                            (show SegRep (eval.heap.Seg.Position uj) (Segment.position uj.val)
                              from h1) (hS _ (key_mem_walkObjs c
                              (show k = (pre ++ [Segment.label ul.val] ++
                                [Segment.position uj.val]) ++ rest'' by rw [hkk]; simp)))) hpp2).2.2
                          exact grow_trans g3 g4
                        rw [hpp2] at hr
                        simp only [bind_ok, uncurry] at hr
                        have hjext := gv_instanceRep_ext (HeapSpec.heapExtends_trans hext3 hext4) hj1r
                        obtain ⟨i8, hi8e, hi8⟩ := gv_spec_ok (gv_instance_path hjext)
                        rw [hi8e] at hr
                        simp only [bind_ok] at hr
                        obtain ⟨hmas, hr⟩ := gv_massert_elim hr
                        have heq : i8 = path2 := UScalar.eq_of_val_eq (by simpa using hmas)
                        have hpr2' : PathRep heap4 path2.val
                            (pre ++ [Segment.label ul.val, Segment.position uj.val]) := by
                          simpa using hpr2
                        have hRp : J1.path = pre ++ [Segment.label ul.val, Segment.position uj.val] := by
                          rw [heq] at hi8
                          exact Lists.pathFun hi8 _ hpr2'
                        have hi9m : i.val + 2 ≤ Usize.max := by omega
                        obtain ⟨i9, hi9e, hi9⟩ := gv_add2 i hi9m
                        rw [hi9e] at hr
                        simp only [bind_ok, ok.injEq] at hr
                        subst hr
                        have hext04 : HeapExtends heap heap4 :=
                          (HeapSpec.heapExtends_trans hext02 (HeapSpec.heapExtends_trans hext3 hext4))
                        have hujk : uj.val = (uj.val - 1) + 1 := by omega
                        have hts' : ts[uj.val - 1]? = some ts[uj.val - 1] :=
                          List.getElem?_eq_getElem hk0'
                        have hF' : Forces (Memo.ofEntries es) ts[uj.val - 1] rs'
                            (Outcome.val (Value.inst J1)) := hF
                        have hmo' : Memo.ofEntries es ⟨I.frame ul.val, md.expr⟩ =
                            some (Outcome.val (Value.list ts)) := hmo
                        have hRat : InstanceAt c (Memo.ofEntries es)
                            (pre ++ [Segment.label ul.val, Segment.position (uj.val - 1 + 1)]) J1
                            (rs0 ++ [⟨I.frame ul.val, md.expr⟩] ++ rs') := by
                          have hRp' : J1.path = pre ++ [Segment.label ul.val,
                              Segment.position (uj.val - 1 + 1)] := by rw [← hujk]; exact hRp
                          exact InstanceAt.row hat hD hmm hmo' hts' hF' hRp' rfl
                        refine ⟨⟨by dsimp only; omega, hext04, by dsimp only; omega, hwf4,
                          fun hc => hsm4 (hsm3 (hsm2 (hsm hc))), hgr4,
                          pre ++ [Segment.label ul.val, Segment.position (uj.val - 1 + 1)],
                          rest'', J1, rs0 ++ [⟨I.frame ul.val, md.expr⟩] ++ rs', ?_, ?_, hRat,
                          hjext, ?_, ?_, ?_⟩, by dsimp only; omega⟩
                        · rw [hk, hrest, hrest', ← hujk]; simp
                        · simp [hpre, hi9]
                        · rw [← hujk]; simpa using hpr2
                        · rw [hreads2, hreads1]
                          exact List.rel_append
                            (List.rel_append
                              (gv_placesRep_ext (HeapSpec.heapExtends_trans hext2 (HeapSpec.heapExtends_trans hext3 hext4)) hreads)
                              (.cons (gv_placeRep_ext (HeapSpec.heapExtends_trans hext3 hext4) hpl) .nil))
                            (gv_placesRep_ext (HeapSpec.heapExtends_trans hext3 hext4) hrt)
                        · rw [hreads2, hreads1]
                          have h0 : (0#usize).val = 0 := by simp
                          simp only [h0, List.drop_zero, List.length_append,
                            List.length_singleton]
                          omega
                      · rw [hj1e] at hr
                        simp at hr

end Lemma.Link
