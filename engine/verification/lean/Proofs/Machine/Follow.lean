module
public import Proofs.Machine.NamedWalk
public import Proofs.Steps.GivenCtxAgree
public import Proofs.Steps.GivenAt
public import Proofs.Paths.Above
public import Generated.Funs
public import Proofs.CommonRust

/-! One part of a path that a supplied value names, followed in a memo: the instance that an
application makes (`application_at`) and the row of a list (`row_of`). A memo that has more finds the
instance (the reference); from it, the memo of the Rust has the instance, or it has not the place
that is read next. No panic is reached. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.Encode

/-- `application_at`: the instance that an application makes in an instance, when the memo has its
place, and the place when it has not. What the memo has at the place is an instance (`href`). -/
theorem application_at_ok {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c memo es)
    {inst n : Usize} {I : Instance}
    (hinst : InstanceRep ctx.program.exprs.nodes.val heap inst.val I)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) {ol : Option Nat} {x : Expr}
    (hev : c.evidence.application I.definition n.val = some (ol, x))
    (href : ∀ o, Memo.ofEntries es ⟨I.frameOf ol, x⟩ = some o → ∃ J, o = .val (.inst J)) :
    ∃ r heap', eval.given.application_at ctx heap memo inst n = ok (r, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap ctx.program.exprs.nodes.val heap' ∧ (CellsSmall heap → CellsSmall heap') ∧
      match r with
      | .Ok (j, p) => ∃ J, InstanceRep ctx.program.exprs.nodes.val heap' j.val J ∧
          PlaceRep ctx.program.exprs.nodes.val heap' p ⟨I.frameOf ol, x⟩ ∧
          Memo.ofEntries es ⟨I.frameOf ol, x⟩ = some (.val (.inst J))
      | .Err p => PlaceRep ctx.program.exprs.nodes.val heap' p ⟨I.frameOf ol, x⟩ ∧
          Memo.ofEntries es ⟨I.frameOf ol, x⟩ = none := by
  have hE' := hE
  obtain ⟨⟨hP, hAnn, hReq⟩, ⟨hWP, hWA, hWH, hWR, hT⟩, hRepr, hδ, hSet, hMemo, hAns⟩ := hE
  have hI : GvInternAt ctx.program.exprs.nodes.val := gvInternAt_of hWP.1
  obtain ⟨d, hd1, hd2⟩ := Lemma.Link.s1_spec_exists (gv_instance_definition hinst)
  obtain ⟨o, ho1, ho⟩ := Lemma.Link.s1_spec_exists (gvApplication_proof ctx heap c memo es d n hE')
  have hdI : d.val = I.definition := hd2.1
  cases o with
  | none =>
    simp only [hdI, hev] at ho
    cases ho
  | some x1 =>
    obtain ⟨owner, e1⟩ := x1
    obtain ⟨ol', x', hol, hex, hev'⟩ := ho
    rw [hdI, hev] at hev'
    simp only [Option.some.injEq, Prod.mk.injEq] at hev'
    obtain ⟨rfl, rfl⟩ := hev'
    obtain ⟨frame, heap2, hmk, hext2, hlen2, hwf2, hfr, hsm2⟩ :=
      gv_make_frame_small hI hWH hroom hinst hol
    have hpl : PlaceRep ctx.program.exprs.nodes.val heap2
        ({ frame := frame, expr := e1 } : eval.outcome.Place) ⟨I.frameOf ol, x⟩ :=
      ⟨by simpa [Instance.frameOf] using hfr, hex⟩
    have hMemo2 := gv_memoRep_ext hext2 hMemo
    obtain ⟨o1, ho1e, ho1'⟩ := Lemma.Link.s1_spec_exists (gv_get hwf2 hWP.1 hMemo2 hAns.1 hpl)
    unfold eval.given.application_at
    simp only [hd1, bind_ok, ho1, hmk, uncurry_apply_pair, ho1e]
    cases o1 with
    | none =>
      exact ⟨_, _, rfl, hext2, hlen2, hwf2, hsm2, hpl, ho1'⟩
    | some o2 =>
      obtain ⟨o', hor, hmo⟩ := ho1'
      obtain ⟨J, rfl⟩ := href _ hmo
      cases hor with
      | val hv =>
        obtain ⟨j, hje, jj, hjj, hj⟩ := Lemma.Link.s1_spec_exists (gv_instance_of_value hv)
        subst hjj
        simp only [hje, bind_ok]
        exact ⟨_, _, rfl, hext2, hlen2, hwf2, hsm2, J, hj, hpl, hmo⟩

/-- `row_of`: the row at a position of the list of a member of an instance, when the memo has the
list and what the row reads, and the place that it has not otherwise. A memo that has more
(`M'`) has the list and the row, which is an instance. -/
theorem row_of_ok {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c memo es)
    {inst l k : Usize} {I : Instance} {ln : Nat}
    (hinst : InstanceRep ctx.program.exprs.nodes.val heap inst.val I)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) (hl : NatRep l ln)
    {D : Definition} {m : MemberDecl} (hD : c.prog.definitions[I.definition]? = some D)
    (hmm : D.member ln = some m) {M' : Memo} (hle : (Memo.ofEntries es).Le M')
    {ts : List Thunk} {t : Thunk} {rt : List Place} {R : Instance} {j : Nat}
    (hk : k.val = j + 1) (hm' : M' ⟨I.frame ln, m.expr⟩ = some (.val (.list ts)))
    (ht : ts[j]? = some t) (hF : Forces M' t rt (.val (.inst R))) :
    ∃ r heap', eval.given.row_of ctx heap memo inst l k = ok (r, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap ctx.program.exprs.nodes.val heap' ∧ (CellsSmall heap → CellsSmall heap') ∧
      match r with
      | .Ok (jj, reads) => InstanceRep ctx.program.exprs.nodes.val heap' jj.val R ∧
          List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap') reads.val
            (⟨I.frame ln, m.expr⟩ :: rt) ∧
          Memo.ofEntries es ⟨I.frame ln, m.expr⟩ = some (.val (.list ts)) ∧
          Forces (Memo.ofEntries es) t rt (.val (.inst R))
      | .Err p => ∃ πp, PlaceRep ctx.program.exprs.nodes.val heap' p πp ∧
          Memo.ofEntries es πp = none ∧
          (πp = ⟨I.frame ln, m.expr⟩ ∨
            (Memo.ofEntries es ⟨I.frame ln, m.expr⟩ = some (.val (.list ts)) ∧
              ∃ e Φ, t = .pending e Φ ∧ πp = ⟨Φ, e⟩)) := by
  obtain ⟨⟨hP, hAnn, hReq⟩, ⟨hWP, hWA, hWH, hWR, hT⟩, hRepr, hδ, hSet, hMemo, hAns⟩ := hE
  have hI : GvInternAt ctx.program.exprs.nodes.val := gvInternAt_of hWP.1
  have hlv : l.val = ln := hl.1
  have hms : massert (¬ k = 0#usize) = ok () := (massert_ok _).mpr (by
    intro h; rw [h] at hk; simp at hk)
  obtain ⟨d, hd1, hd2⟩ := Lemma.Link.s1_spec_exists (gv_instance_definition hinst)
  have hdI : d.val = I.definition := hd2.1
  obtain ⟨o, hmemE, ho⟩ := Lemma.Link.s1_spec_exists (given_member hP hT d l)
  simp only [hdI, hD, hlv, hmm] at ho
  obtain ⟨mm, rfl, hmr⟩ := ho
  have hol : OptNatRep (some l) (some ln) := hl
  obtain ⟨frame, heap2, hmk, hext2, hlen2, hwf2, hfr, hsm2⟩ :=
    gv_make_frame_small hI hWH hroom hinst hol
  have hmp : eval.cells.member_place heap inst l mm.expr =
      ok ({ frame := frame, expr := mm.expr }, heap2) := by
    simp [eval.cells.member_place, hmk]
  have hpl : PlaceRep ctx.program.exprs.nodes.val heap2
      ({ frame := frame, expr := mm.expr } : eval.outcome.Place) ⟨I.frame ln, m.expr⟩ :=
    ⟨by simpa [Instance.frame] using hfr, hmr.2.2.2⟩
  have hMemo2 := gv_memoRep_ext hext2 hMemo
  obtain ⟨o1, ho1e, ho1⟩ := Lemma.Link.s1_spec_exists (gv_get hwf2 hWP.1 hMemo2 hAns.1 hpl)
  unfold eval.given.row_of
  simp only [hms, bind_ok, hd1, hmemE, hmp, uncurry_apply_pair, ho1e]
  cases o1 with
  | none =>
    exact ⟨_, _, rfl, hext2, hlen2, hwf2, hsm2, _, hpl, ho1, .inl rfl⟩
  | some o2 =>
    obtain ⟨o', hor, hmo⟩ := ho1
    have hoo : o' = .val (.list ts) := by
      have h1 := hle _ _ hmo
      rw [hm'] at h1
      exact (Option.some.inj h1).symm
    subst hoo
    cases hor with
    | val hv =>
      cases hv with
      | @list _ tsv _ hcell hsp hts0 =>
        simp only [Lemma.Link.HeapSpec.vec_index_ok hcell, bind_ok]
        have hio : eval.heap.Heap.ids_of heap2 tsv
            ⦃ r => r.val = spanOf heap2.ids.val tsv ⦄ := by
          unfold eval.heap.Heap.ids_of
          exact range_of_deref_spec _ _ hsp
        obtain ⟨s3, hs3e, hs3⟩ := Lemma.Link.s1_spec_exists hio
        have hts : List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heap2)
            (s3.val.map (·.val)) ts := by
          simpa [spanIds, hs3] using hts0
        have hlenid : (s3.val.map (·.val)).length = ts.length := hts.length_eq
        have hidl : (s3.val.map (·.val)).length = s3.val.length := by simp
        have hjt : j < ts.length := (List.getElem?_eq_some_iff.mp ht).1
        have hsl : s3.val.length = tsv.len.val := by
          rw [hs3]; exact HeapSpec.spanOf_length hsp
        have hms2 : massert (¬ k > tsv.len) = ok () := (massert_ok _).mpr (by
          intro h
          have : tsv.len.val < k.val := by scalar_tac
          omega)
        obtain ⟨i6, hi6e, hi6⟩ := gv_sub1 k (by omega)
        have hk0 : j < s3.val.length := by omega
        have hti : s3.val[i6.val]? = some s3.val[j] := by
          rw [hi6, hk]; exact List.getElem?_eq_getElem hk0
        have hidx7 : Slice.index_usize s3 i6 = ok s3.val[j] := by
          simp [Slice.index_usize, hti]
        have hxk := given_forall₂_getElem? hts j
        rw [ht] at hxk
        have hids : (s3.val.map (·.val))[j]? = some s3.val[j].val := by
          simp [List.getElem?_map, List.getElem?_eq_getElem hk0]
        rw [hids] at hxk
        simp only at hxk
        obtain ⟨f, hfe, hf⟩ := Lemma.Link.s1_spec_exists (gv_force hwf2 hWP.1 hMemo2 hAns.1 hxk)
        simp only [hms2, bind_ok, hs3e, hi6e, hidx7, hfe]
        cases f with
        | Need p =>
          obtain ⟨e', Φ', πq, hteq, hpq, hπ, hnone⟩ := hf
          exact ⟨_, _, rfl, hext2, hlen2, hwf2, hsm2, πq, hpq, hnone,
            .inr ⟨hmo, e', Φ', hteq, hπ⟩⟩
        | Got rt' o3 =>
          obtain ⟨rs', o'', ⟨hrt, hoc⟩, hF'⟩ := hf
          obtain ⟨rfl, rfl⟩ := Forces.fun (Lemma.Ir.Forces.lift hle hF') hF
          cases hoc with
          | val hv3 =>
            obtain ⟨jo, hje, jj, hjj, hj⟩ := Lemma.Link.s1_spec_exists (gv_instance_of_value hv3)
            subst hjj
            have hrl : rt'.val.length ≤ 1 := by
              have := hrt.length_eq; have := hF.length_le; omega
            obtain ⟨reads1, hreads1e, hreads1⟩ := gv_push_ok
              (alloc.vec.Vec.new eval.outcome.Place)
              ({ frame := frame, expr := mm.expr } : eval.outcome.Place) (by simp; scalar_tac)
            obtain ⟨reads2, hreads2e, hreads2⟩ := Lemma.Link.s1_spec_exists
              (extend_places_spec reads1 (alloc.vec.Vec.deref rt') (by
                rw [hreads1]; simp; scalar_tac))
            simp only [hje, bind_ok, hreads1e, hreads2e]
            refine ⟨_, _, rfl, hext2, hlen2, hwf2, hsm2, hj, ?_, hmo, hF'⟩
            rw [hreads2, hreads1]
            simpa using List.Forall₂.cons hpl hrt

/-- A path of an instance that ends in a position is a row of a list of a member. -/
theorem _root_.Lemma.Ir.InstanceAt.inv_pos {c : Ctx} {M : Memo} {P : Key} {j : Nat} {r : Instance}
    {rs : List Place} (h : InstanceAt c M (P ++ [.position j]) r rs) :
    ∃ p l, P = p ++ [.label l] := by
  generalize hq : P ++ [Segment.position j] = q at h
  cases h with
  | root hq' => subst hq'; simp at hq
  | app _ _ _ _ hq' =>
    have := congrArg List.getLast? (hq.trans hq'); simp at this
  | @row _ p' i _ l' k D m ts t R rt hi hD hmm hm ht hf hp hq' =>
    have h3 : P ++ [Segment.position j] =
        (p' ++ [Segment.label l']) ++ [Segment.position (k + 1)] := by
      simpa using hq.trans hq'
    obtain ⟨h4, -⟩ := List.append_inj' h3 rfl
    exact ⟨p', l', h4⟩

/-- `NamedPaths::follow`: one part `g` of a path, after the path `P` whose instance is found. A
memo that has more finds the instance at a path `K` through it (`href`): the memo of the Rust finds
the instance at the path with the part, with the places read, or it has not a place that every
memo that finds the instance at `K` reads. -/
theorem follow_ok {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c memo es)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    {self : eval.paths.NamedPaths} {k : Usize} {f : eval.paths.Found}
    (hf : self.found.val[k.val]? = some f) {P : Key} {I : Instance} {R : List Place}
    {g : Segment} (hat : InstanceAt c (Memo.ofEntries es) (instKey P) I R)
    (hinst : InstanceRep ctx.program.exprs.nodes.val heap f.instance.val I)
    {path before : Usize} {s : eval.heap.Seg} (hpath : PathRep heap path.val (P ++ [g]))
    (hbefore : PathRep heap before.val P) (hs : SegRep s g) {M' : Memo}
    (hle : (Memo.ofEntries es).Le M') {K : Key} {Iref : Instance} {Rref : List Place}
    (href : InstanceAt c M' K Iref Rref) (hpre : P ++ [g] <+: K) :
    ∃ r heap', eval.paths.NamedPaths.follow self ctx heap memo k (path, before, s) =
        ok (r, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap ctx.program.exprs.nodes.val heap' ∧ (CellsSmall heap → CellsSmall heap') ∧
      match r with
      | .Ok fn => fn.above = k ∧ ∃ J rr,
          InstanceAt c (Memo.ofEntries es) (instKey (P ++ [g])) J (R ++ rr) ∧
          InstanceRep ctx.program.exprs.nodes.val heap' fn.instance.val J ∧
          List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap') fn.reads.val rr
      | .Err p => ∃ πp, PlaceRep ctx.program.exprs.nodes.val heap' p πp ∧
          Memo.ofEntries es πp = none ∧
          ∀ M2, (Memo.ofEntries es).Le M2 → ∀ i2 r2, InstanceAt c M2 K i2 r2 → πp ∈ r2 := by
  have hWH : WfHeap ctx.program.exprs.nodes.val heap := hE.2.1.2.2.1
  obtain ⟨i', rs', hab, -⟩ := href.above _ hpre
  unfold eval.paths.NamedPaths.follow
  simp only [Lemma.Link.HeapSpec.vec_index_ok hf, bind_ok]
  cases g with
  | label l =>
    cases s with
    | Application _ => exact hs.elim
    | Position _ => exact hs.elim
    | Label lu =>
      rw [instKey_label] at hab
      have hPi : instKey P = P := instKey_of_instanceAt hab
      rw [hPi] at hat
      exact ⟨_, _, rfl, heapExtends_refl _, by omega, hWH, id, rfl, I, [],
        by simpa using hat, hinst, .nil⟩
  | application n =>
    cases s with
    | Label _ => exact hs.elim
    | Position _ => exact hs.elim
    | Application nu =>
      have hn : nu.val = n := hs.1
      subst hn
      rw [instKey_application] at hab
      obtain ⟨i0, R0, ol, e, hi0, hev, hm0, hjp, -⟩ := hab.inv_app
      have hPi : instKey P = P := instKey_of_instanceAt hi0
      rw [hPi] at hat
      obtain ⟨rfl, rfl⟩ := InstanceAt.fun (hat.mono hle) hi0
      obtain ⟨r, heap', hrun, hext, hlen, hwf, hsm, hres⟩ := application_at_ok hE hinst hroom hev
        (fun o ho => ⟨i', by
          have := hle _ _ ho
          rw [hm0] at this
          exact (Option.some.inj this).symm⟩)
      simp only [hrun, bind_ok, uncurry_apply_pair]
      cases r with
      | Err p =>
        obtain ⟨hpl, hnone⟩ := hres
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        refine ⟨.Err p, heap', by simp, hext, hlen, hwf, hsm, _, hpl, hnone, ?_⟩
        intro M2 hM2 i2 r2 h2
        obtain ⟨i3, rs3, h3, hpre3⟩ := h2.above _ hpre
        rw [instKey_application] at h3
        obtain ⟨i4, R4, ol4, e4, hi4, hev4, -, -, hrs4⟩ := h3.inv_app
        obtain ⟨rfl, -⟩ := InstanceAt.fun (hat.mono hM2) hi4
        rw [hev] at hev4
        simp only [Option.some.injEq, Prod.mk.injEq] at hev4
        obtain ⟨rfl, rfl⟩ := hev4
        exact hpre3.subset (by rw [hrs4]; simp)
      | Ok jp =>
        obtain ⟨j, p⟩ := jp
        obtain ⟨J, hj, hpl, hmo⟩ := hres
        have hJ : J = i' := by
          have := hle _ _ hmo
          rw [hm0] at this
          simpa using (Option.some.inj this).symm
        subst hJ
        obtain ⟨ip, hipe, hip⟩ := Lemma.Link.s1_spec_exists (gv_instance_path hj)
        rw [hjp] at hip
        have hipp : ip = path := UScalar.eq_of_val_eq
          (given_pathRep_inj hwf hip (gv_pathRep_ext hext hpath))
        subst hipp
        have hms : massert (¬ (ip != ip) = true) = ok () := (massert_ok _).mpr (by simp)
        obtain ⟨v, hve, hv⟩ := Lemma.Link.s1_spec_exists (Lemma.Link.s1_one_place p)
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair, hipe, hms,
          hve]
        refine ⟨_, _, rfl, hext, hlen, hwf, hsm, rfl, J, [⟨I.frameOf ol, e⟩], ?_, hj, ?_⟩
        · rw [instKey_application]
          exact InstanceAt.app hat hev hmo hjp rfl
        · rw [hv]
          exact .cons hpl .nil
  | position jn =>
    cases s with
    | Label _ => exact hs.elim
    | Application _ => exact hs.elim
    | Position ju =>
      have hju : ju.val = jn := hs.1
      subst hju
      rw [instKey_position] at hab
      obtain ⟨p0, l, rfl⟩ := hab.inv_pos
      obtain ⟨bp, bs, hbc, -, hbs⟩ := pathRep_snoc_inv hbefore
      cases bs with
      | Application _ => exact hbs.elim
      | Position _ => exact hbs.elim
      | Label lu =>
        have hab2 : InstanceAt c M' (p0 ++ [Segment.label l, Segment.position ju.val]) i' rs' := by
          simpa using hab
        obtain ⟨i0, R0, k0, D, m, ts, t, rt, hjk, hi0, hD, hmm, hm0, ht, hF, hrp, -⟩ :=
          hab2.inv_row
        rw [instKey_label] at hat
        obtain ⟨rfl, rfl⟩ := InstanceAt.fun (hat.mono hle) hi0
        obtain ⟨r, heap', hrun, hext, hlen, hwf, hsm, hres⟩ :=
          row_of_ok hE hinst hroom hbs hD hmm hle hjk hm0 ht hF
        simp only [Lemma.Link.HeapSpec.vec_index_ok hbc, bind_ok, hrun, uncurry_apply_pair]
        cases r with
        | Err p =>
          obtain ⟨πp, hpl, hnone, hwhich⟩ := hres
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          refine ⟨.Err p, heap', by simp, hext, hlen, hwf, hsm, πp, hpl, hnone, ?_⟩
          intro M2 hM2 i2 r2 h2
          obtain ⟨i3, rs3, h3, hpre3⟩ := h2.above _ hpre
          rw [instKey_position] at h3
          have h3' : InstanceAt c M2 (p0 ++ [Segment.label l, Segment.position ju.val]) i3 rs3 := by
            simpa using h3
          obtain ⟨i4, R4, k4, D4, m4, ts4, t4, rt4, hjk4, hi4, hD4, hmm4, hm4, ht4, hF4, -, hrs4⟩ :=
            h3'.inv_row
          obtain ⟨rfl, -⟩ := InstanceAt.fun (hat.mono hM2) hi4
          rw [hD] at hD4
          obtain rfl := Option.some.inj hD4
          rw [hmm] at hmm4
          obtain rfl := Option.some.inj hmm4
          refine hpre3.subset ?_
          rw [hrs4]
          rcases hwhich with rfl | ⟨hml, e, Φ, rfl, rfl⟩
          · simp
          · have h5 := hM2 _ _ hml
            rw [hm4] at h5
            simp only [Option.some.injEq, Outcome.val.injEq, Value.list.injEq] at h5
            subst h5
            have hk4 : k4 = k0 := by omega
            subst hk4
            rw [ht] at ht4
            obtain rfl := Option.some.inj ht4
            cases hF4 with
            | pending _ => simp
        | Ok jr =>
          obtain ⟨j, reads⟩ := jr
          obtain ⟨hj, hreads, hml, hFm⟩ := hres
          obtain ⟨ip, hipe, hip⟩ := Lemma.Link.s1_spec_exists (gv_instance_path hj)
          rw [hrp] at hip
          have hipp : ip = path := UScalar.eq_of_val_eq
            (given_pathRep_inj hwf hip (by simpa using gv_pathRep_ext hext hpath))
          subst hipp
          have hms : massert (¬ (ip != ip) = true) = ok () := (massert_ok _).mpr (by simp)
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair, hipe,
            hms]
          refine ⟨_, _, rfl, hext, hlen, hwf, hsm, rfl, i', ⟨I.frame l, m.expr⟩ :: rt, ?_, hj,
            hreads⟩
          rw [instKey_position]
          have hk : ju.val = k0 + 1 := hjk
          have := InstanceAt.row hat hD hmm hml ht hFm (by rw [hrp, hk]) rfl
          simpa [hk] using this

end Lemma.Machine
