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

abbrev directFrames : eval.cells.FrameBuffer plan.occurrences.Direct :=
  plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer

/-- A position reads the list before it can read a pending element. -/
def _root_.Lemma.eval.paths.SegmentReads.val : eval.paths.SegmentReads → List eval.outcome.Place
  | .Empty => []
  | .One p => [p]
  | .Two p q => [p,q]

variable {S : Type} {frames : eval.cells.FrameBuffer S}
    {live : S → Prop} {stopped : S → eval.storage.Stop → Prop} {state : S}

/-- A refused frame insertion leaves the heap as it was. A cache hit
can return the frame without requesting any storage. -/
def FrameAt (frames : eval.cells.FrameBuffer S) (live : S → Prop)
    (stopped : S → eval.storage.Stop → Prop) (state : S) (heap : eval.heap.Heap) : Prop :=
  ∀ inst owner f out, eval.cells.make_frame heap inst owner = ok (f,out) →
    ∃ t, (frames.frame state heap inst owner = ok (.Ok f,t,out) ∧ live t) ∨
      ∃ reason, frames.frame state heap inst owner = ok (.Err reason,t,heap) ∧ stopped t reason

def FrameReturn {T : Type} (live : S → Prop) (stopped : S → eval.storage.Stop → Prop)
    (heap : eval.heap.Heap) (call : Result (core.result.Result T eval.storage.Stop × eval.heap.Heap × S))
    (result : T) (out : eval.heap.Heap) : Prop :=
  ∃ t, (call = ok (.Ok result,out,t) ∧ live t) ∨
    ∃ reason, call = ok (.Err reason,heap,t) ∧ stopped t reason

/-- `application_at`: the instance that an application makes in an instance, when the memo has its
place, and the place when it has not. What the memo has at the place is an instance (`href`). -/
theorem application_at_ok {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c memo es)
    {inst n : Usize} {I : Instance}
    (hinst : InstanceRep ctx.program.exprs.nodes.val heap inst.val I)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) {ol : Option Nat} {x : Expr}
    (hev : c.evidence.application I.definition n.val = some (ol, x))
    (href : ∀ o, Memo.ofEntries es ⟨I.frameOf ol, x⟩ = some o → ∃ J, o = .val (.inst J)) :
    FrameAt frames live stopped state heap →
    ∃ r heap', eval.given.application_at directFrames ctx heap memo inst n () = ok (.Ok r, heap', ()) ∧
      FrameReturn live stopped heap (eval.given.application_at frames ctx heap memo inst n state) r heap' ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap ctx.program.exprs.nodes.val heap' ∧ (CellsSmall heap → CellsSmall heap') ∧
      match r with
      | .Ok (j, p) => ∃ J, InstanceRep ctx.program.exprs.nodes.val heap' j.val J ∧
          PlaceRep ctx.program.exprs.nodes.val heap' p ⟨I.frameOf ol, x⟩ ∧
          Memo.ofEntries es ⟨I.frameOf ol, x⟩ = some (.val (.inst J))
      | .Err p => PlaceRep ctx.program.exprs.nodes.val heap' p ⟨I.frameOf ol, x⟩ ∧
          Memo.ofEntries es ⟨I.frameOf ol, x⟩ = none := by
  intro replay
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
    simp only [hd1, bind_ok, ho1,
      plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer.frame,hmk,uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry.branch,ho1e]
    cases o1 with
    | none =>
      refine ⟨_, _, rfl, ?_, hext2, hlen2, hwf2, hsm2, hpl, ho1'⟩
      obtain ⟨step,⟨grant,alive⟩ | ⟨reason,deny,stop⟩⟩ := replay _ _ _ _ hmk
      · refine ⟨step,.inl ⟨?_,alive⟩⟩
        simp only [grant,uncurry,bind_ok,ho1e]
      · refine ⟨step,.inr ⟨reason,?_,stop⟩⟩
        simp [deny,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    | some o2 =>
      obtain ⟨o', hor, hmo⟩ := ho1'
      obtain ⟨J, rfl⟩ := href _ hmo
      cases hor with
      | val hv =>
        obtain ⟨j, hje, jj, hjj, hj⟩ := Lemma.Link.s1_spec_exists (gv_instance_of_value hv)
        subst hjj
        simp only [hje, bind_ok]
        refine ⟨_, _, rfl, ?_, hext2, hlen2, hwf2, hsm2, J, hj, hpl, hmo⟩
        obtain ⟨step,⟨grant,alive⟩ | ⟨reason,deny,stop⟩⟩ := replay _ _ _ _ hmk
        · refine ⟨step,.inl ⟨?_,alive⟩⟩
          simp only [grant,uncurry,bind_ok,ho1e,hje]
        · refine ⟨step,.inr ⟨reason,?_,stop⟩⟩
          simp [deny,uncurry,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]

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
    FrameAt frames live stopped state heap →
    ∃ r heap', eval.given.row_of directFrames ctx heap memo inst l k () = ok (.Ok r, heap', ()) ∧
      FrameReturn live stopped heap (eval.given.row_of frames ctx heap memo inst l k state) r heap' ∧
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
  intro replay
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
  have hpl : PlaceRep ctx.program.exprs.nodes.val heap2
      ({ frame := frame, expr := mm.expr } : eval.outcome.Place) ⟨I.frame ln, m.expr⟩ :=
    ⟨by simpa [Instance.frame] using hfr, hmr.2.2.2.1⟩
  have hMemo2 := gv_memoRep_ext hext2 hMemo
  obtain ⟨o1, ho1e, ho1⟩ := Lemma.Link.s1_spec_exists (gv_get hwf2 hWP.1 hMemo2 hAns.1 hpl)
  unfold eval.given.row_of
  simp only [hms, bind_ok, hd1, hmemE,
    plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer.frame,hmk,uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch,ho1e]
  cases o1 with
  | none =>
    refine ⟨_, _, rfl, ?_, hext2, hlen2, hwf2, hsm2, _, hpl, ho1, .inl rfl⟩
    obtain ⟨step,⟨grant,alive⟩ | ⟨reason,deny,stop⟩⟩ := replay _ _ _ _ hmk
    · refine ⟨step,.inl ⟨?_,alive⟩⟩
      simp only [grant,uncurry,bind_ok,ho1e]
    · refine ⟨step,.inr ⟨reason,?_,stop⟩⟩
      simp [deny,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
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
        simp only [hms2,bind_ok,hs3e,hi6e,hidx7,eval.reads.thunk_read]
        cases hxk with
        | ready cell value =>
          cases hF
          obtain ⟨jo,hje,jj,rfl,hj⟩ := Lemma.Link.s1_spec_exists (gv_instance_of_value value)
          simp only [Lemma.Link.HeapSpec.vec_index_ok cell,bind_ok,hje]
          refine ⟨_,_,rfl,?_,hext2,hlen2,hwf2,hsm2,hj,.cons hpl .nil,hmo,.ready⟩
          obtain ⟨step,⟨grant,alive⟩ | ⟨reason,deny,stop⟩⟩ := replay _ _ _ _ hmk
          · refine ⟨step,.inl ⟨?_,alive⟩⟩
            simp only [grant,uncurry,bind_ok,ho1e,Lemma.Link.HeapSpec.vec_index_ok hcell,hms2,hs3e,hidx7,Lemma.Link.HeapSpec.vec_index_ok cell,hje]
          · refine ⟨step,.inr ⟨reason,?_,stop⟩⟩
            simp [deny,uncurry,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
        | @pending _ expr fr x Φ cell code frameRep =>
          let p : eval.outcome.Place := {frame := fr,expr := expr}
          have item : PlaceRep ctx.program.exprs.nodes.val heap2 p ⟨Φ,x⟩ := ⟨frameRep,code⟩
          obtain ⟨read,call,post⟩ := Lemma.Link.s1_spec_exists (gv_get hwf2 hWP.1 hMemo2 hAns.1 item)
          unfold p at call
          simp only [Lemma.Link.HeapSpec.vec_index_ok cell,bind_ok,call]
          cases read with
          | none =>
            refine ⟨_,_,rfl,?_,hext2,hlen2,hwf2,hsm2,_,item,post,.inr ⟨hmo,x,Φ,rfl,rfl⟩⟩
            obtain ⟨step,⟨grant,alive⟩ | ⟨reason,deny,stop⟩⟩ := replay _ _ _ _ hmk
            · refine ⟨step,.inl ⟨?_,alive⟩⟩
              simp only [grant,uncurry,bind_ok,ho1e,Lemma.Link.HeapSpec.vec_index_ok hcell,hms2,hs3e,hidx7,Lemma.Link.HeapSpec.vec_index_ok cell,call]
            · refine ⟨step,.inr ⟨reason,?_,stop⟩⟩
              simp [deny,uncurry,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from]
          | some o =>
            obtain ⟨answer,rep,present⟩ := post
            obtain ⟨rfl,rfl⟩ := Forces.fun (Forces.pending (hle _ _ present)) hF
            cases rep with
            | val value =>
              obtain ⟨jo,hje,jj,rfl,hj⟩ := Lemma.Link.s1_spec_exists (gv_instance_of_value value)
              simp only [hje,bind_ok]
              refine ⟨_,_,rfl,?_,hext2,hlen2,hwf2,hsm2,hj,.cons hpl (.cons item .nil),hmo,.pending present⟩
              obtain ⟨step,⟨grant,alive⟩ | ⟨reason,deny,stop⟩⟩ := replay _ _ _ _ hmk
              · refine ⟨step,.inl ⟨?_,alive⟩⟩
                simp only [grant,uncurry,bind_ok,ho1e,Lemma.Link.HeapSpec.vec_index_ok hcell,hms2,hs3e,hidx7,Lemma.Link.HeapSpec.vec_index_ok cell,call,hje]
              · refine ⟨step,.inr ⟨reason,?_,stop⟩⟩
                simp [deny,uncurry,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from]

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
    live state → FrameAt frames live stopped state heap →
    ∃ r heap', eval.paths.NamedPaths.follow directFrames self ctx heap memo k (path, before, s) () =
        ok (.Ok r, heap', ()) ∧
      FrameReturn live stopped heap (eval.paths.NamedPaths.follow frames self ctx heap memo k
        (path,before,s) state) r heap' ∧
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
  intro active replay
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
      exact ⟨_, _, rfl, ⟨state,.inl ⟨rfl,active⟩⟩, heapExtends_refl _, by omega, hWH, id, rfl, I, [],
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
      obtain ⟨r, heap', hrun, delivered, hext, hlen, hwf, hsm, hres⟩ := application_at_ok hE hinst hroom hev
        (fun o ho => ⟨i', by
          have := hle _ _ ho
          rw [hm0] at this
          exact (Option.some.inj this).symm⟩) replay
      simp only [hrun, bind_ok, uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch]
      cases r with
      | Err p =>
        obtain ⟨hpl, hnone⟩ := hres
        refine ⟨.Err p, heap', rfl, ?_, hext, hlen, hwf, hsm, _, hpl, hnone, ?_⟩
        ·
            obtain ⟨step,grant | ⟨reason,deny,stop⟩⟩ := delivered
            · refine ⟨step,.inl ⟨?_,grant.2⟩⟩
              simp only [grant.1,uncurry,bind_ok]
            · refine ⟨step,.inr ⟨reason,?_,stop⟩⟩
              simp [deny,uncurry,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from]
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
        simp only [uncurry,bind_ok,hipe,hms]
        refine ⟨_, _, rfl, ?_, hext, hlen, hwf, hsm, rfl, J, [⟨I.frameOf ol, e⟩], ?_, hj, ?_⟩
        ·
            obtain ⟨step,grant | ⟨reason,deny,stop⟩⟩ := delivered
            · refine ⟨step,.inl ⟨?_,grant.2⟩⟩
              simp only [grant.1,uncurry,bind_ok,hipe,hms]
            · refine ⟨step,.inr ⟨reason,?_,stop⟩⟩
              simp [deny,uncurry,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from]
        · rw [instKey_application]
          exact InstanceAt.app hat hev hmo hjp rfl
        · exact .cons hpl .nil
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
        obtain ⟨r, heap', hrun, delivered, hext, hlen, hwf, hsm, hres⟩ :=
          row_of_ok hE hinst hroom hbs hD hmm hle hjk hm0 ht hF replay
        simp only [Lemma.Link.HeapSpec.vec_index_ok hbc, bind_ok, hrun, uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch]
        cases r with
        | Err p =>
          obtain ⟨πp, hpl, hnone, hwhich⟩ := hres
          refine ⟨.Err p, heap', rfl, ?_, hext, hlen, hwf, hsm, πp, hpl, hnone, ?_⟩
          ·
              obtain ⟨step,grant | ⟨reason,deny,stop⟩⟩ := delivered
              · refine ⟨step,.inl ⟨?_,grant.2⟩⟩
                simp only [grant.1,uncurry,bind_ok]
              · refine ⟨step,.inr ⟨reason,?_,stop⟩⟩
                simp [deny,uncurry,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from]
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
          simp only [uncurry,bind_ok,hipe,hms]
          refine ⟨_, _, rfl, ?_, hext, hlen, hwf, hsm, rfl, i', ⟨I.frame l, m.expr⟩ :: rt, ?_, hj,
            hreads⟩
          ·
              obtain ⟨step,grant | ⟨reason,deny,stop⟩⟩ := delivered
              · refine ⟨step,.inl ⟨?_,grant.2⟩⟩
                simp only [grant.1,uncurry,bind_ok,hipe,hms]
              · refine ⟨step,.inr ⟨reason,?_,stop⟩⟩
                simp [deny,uncurry,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from]
          rw [instKey_position]
          have hk : ju.val = k0 + 1 := hjk
          have := InstanceAt.row hat hD hmm hml ht hFm (by rw [hrp, hk]) rfl
          simpa [hk] using this

end Lemma.Machine
