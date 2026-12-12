module
public import Proofs.Steps.GivenPathReadMade
public import Proofs.Steps.GivenArg

/-! Package F2-C1: `path_read` of a path that passes through a row of a list nobody gives, which may
yet be given (`PathClass::Pending`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- The places read to find an instance are at most twice the parts of its key. -/
theorem gv_instanceAt_length {c : Ctx} {M : Memo} {q : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c M q i rs) : rs.length ≤ 2 * q.length := by
  induction h with
  | root hq => simp
  | app hi he hm hp hq ih => subst hq; simp; omega
  | row hi hD hmm hm ht hf hp hq ih =>
    subst hq
    have := hf.length_le
    simp
    omega

/-- A row of a list that the request makes is not the first row that it does not give. -/
theorem gv_pending_lt {c : Ctx} {q' q'' rest rest'' : Key} {l l'' j j'' : Nat}
    (h : q' ++ [Segment.label l, Segment.position j] ++ rest =
      q'' ++ [Segment.label l'', Segment.position j''] ++ rest'')
    (hlen : q'.length < q''.length) (hm'' : c.PathMade q'')
    (hr' : c.req (q' ++ [Segment.label l]) = none) : False := by
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  rcases List.append_eq_append_iff.mp h with ⟨a', hq'', ha⟩ | ⟨c', hq', hc'⟩
  · cases a' with
    | nil =>
      simp only [List.append_nil] at hq''
      subst hq''
      omega
    | cons x a'' =>
      simp only [List.cons_append, List.cons.injEq] at ha
      obtain ⟨rfl, ha⟩ := ha
      cases a'' with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at ha
        obtain ⟨hh, -⟩ := ha
        cases hh
      | cons y a''' =>
        simp only [List.cons_append, List.cons.injEq] at ha
        obtain ⟨rfl, -⟩ := ha
        obtain ⟨n, hn, -⟩ := hm'' q' l j a''' (by rw [hq'']; simp)
        rw [hr'] at hn
        simp at hn
  · have := congrArg List.length hq'
    simp at this
    omega

/-- The first row of a list that the request does not give is determined. -/
theorem gv_pending_unique {c : Ctx} {q' q'' rest rest'' : Key} {l l'' j j'' : Nat}
    (h : q' ++ [Segment.label l, Segment.position j] ++ rest =
      q'' ++ [Segment.label l'', Segment.position j''] ++ rest'')
    (hm' : c.PathMade q') (hm'' : c.PathMade q'')
    (hr' : c.req (q' ++ [Segment.label l]) = none)
    (hr'' : c.req (q'' ++ [Segment.label l'']) = none) :
    q' = q'' ∧ l = l'' ∧ j = j'' := by
  rcases lt_trichotomy q'.length q''.length with hlt | heq | hgt
  · exact (gv_pending_lt h hlt hm'' hr').elim
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at h
    obtain ⟨hq, h2⟩ := List.append_inj h heq
    simp only [List.cons.injEq, Segment.label.injEq, Segment.position.injEq] at h2
    exact ⟨hq, h2.1, h2.2.1⟩
  · exact (gv_pending_lt h.symm hgt hm' hr'').elim


/-- The member of a pending list has the violation `present` (`PendingOk`). -/
theorem gv_pending_member {c : Ctx} {es : List Entry} (hP : PendingOk c (Memo.ofEntries es))
    {I : Instance} {p : Key} {l : Nat} {m : MemberDecl} {o : Outcome} (hpath : I.path = p)
    (hg : m.expr = .given l none) (hb : I.argument l = none) (hr : c.req (p ++ [.label l]) = none)
    (h : Memo.ofEntries es ⟨I.frame l, m.expr⟩ = some o) : o = c.raise (I.frame l) .present := by
  rw [hg] at h
  rw [← hpath] at hr
  exact hP (I.frame l) l o h hb hr

/-- `path_read` of a pending path is sound. -/
theorem gv_pending_sound (hSegs : GvPathSegments) (hApp : GvApplication)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {q : Usize} {k : Key}
    {b lb : Usize} {q' rest : Key} {l j : Nat}
    (hE : StepEnvCore ctx heap c L memo es) (hPd : PendingOk c (Memo.ofEntries es))
    (hb : PathRep heap b.val q')
    (hlb : NatRep lb l) (hk : k = q' ++ [Segment.label l, Segment.position j] ++ rest)
    (hmade : c.PathMade q') (hreq : c.req (q' ++ [Segment.label l]) = none)
    (hpend : c.PathPending k)
    (hroom : heap.cells.val.length + 3 * k.length + 8 < Usize.max) :
    ∀ r heap', eval.given.path_read ctx heap memo q (.Pending b lb) = .ok (r, heap') →
      PrSoundG ctx heap c es k r heap' := by
  intro r heap' hr
  have hE' := hE
  obtain ⟨⟨hP, hAnn, hReq⟩, ⟨hWP, hWA, hWH, hWR, hT⟩, hRepr, hδ, hSet, hMemo, hAns⟩ := hE
  have hI : GvInternAt ctx.program.exprs.nodes.val := gvInternAt_of hWP.1
  obtain ⟨q2, l2, j2, rest2, d, D, m, hk2, hm2, hreq2, hsite, hD, hmem, hg, hns⟩ := hpend
  obtain ⟨rfl, rfl, rfl⟩ := gv_pending_unique (hk.symm.trans hk2) hmade hm2 hreq hreq2
  have hroom' : heap.cells.val.length + 3 * q'.length + 8 < Usize.max := by
    have : q'.length ≤ k.length := by rw [hk]; simp
    omega
  unfold eval.given.path_read at hr
  obtain ⟨⟨ia, heap1⟩, hia, hr⟩ := gv_bind_elim hr
  obtain ⟨⟨hext, hlen, hwf, hnodes⟩, hsm, hgr⟩ := gv_instance_at_sound_small hSegs hApp hE' hb hroom' _ hia
  have hk1 : k = q' ++ ([Segment.label l, Segment.position j] ++ rest) := by rw [hk]; simp
  have hk2 : k = q' ++ Segment.label l :: (Segment.position j :: rest) := by rw [hk]; simp
  have hio : IOk c (Memo.ofEntries es) q' :=
    iOk_of_site hSet hAns ((Ctx.sitesRight c q' d).mp hsite) hmade
  have hg1 : (∃ d, c.evidence.site k = some d) → ∀ S : List RoomLedger.SObj,
      (∀ x ∈ RoomCount.factorObjs c k, x ∈ S) → Grow ctx.program.exprs.nodes.val S 0 heap heap1 :=
    fun _ S hS => hgr hio S fun x hx =>
      hS x (walkObjs_sub_factorObjs c k x (walkObjs_prefix c hk1 x hx))
  simp only [uncurry] at hr
  cases ia with
  | Need p =>
    simp only [ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hql : q'.length ≤ k.length := by rw [hk]; simp
    exact ⟨⟨hext, hwf, hnodes⟩, by simp only at hlen; omega, hsm, hg1⟩
  | Found jj reads =>
    obtain ⟨I, rs'', hI', hrs, hat, hrl⟩ := hnodes
    have hext : HeapExtends heap heap1 := hext
    have hlen : heap1.cells.val.length ≤ heap.cells.val.length + 3 * q'.length + 1 := hlen
    have hwf : WfHeap ctx.program.exprs.nodes.val heap1 := hwf
    have hI' : InstanceRep ctx.program.exprs.nodes.val heap1 jj.val I := hI'
    have hrs : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1) reads.val rs'' := hrs
    simp only at hr
    obtain ⟨hdef, hseal⟩ := gv_instanceAt_site hSet hAns hat
      ((Ctx.sitesRight c q' d).mp hsite) hmade
    have hbn : I.argument l = none := by
      cases ha : I.argument l with
      | none => rfl
      | some t => exact absurd (hseal l t ha) hns
    have hDI : c.prog.definitions[I.definition]? = some D := by rw [hdef]; exact hD
    obtain ⟨d', hd1, hd2⟩ := gv_spec_ok (gv_instance_definition hI')
    rw [hd1] at hr
    simp only [bind_ok] at hr
    obtain ⟨o, ho1, ho⟩ := gv_spec_ok (given_member hP hT d' lb)
    rw [ho1] at hr
    simp only [bind_ok] at hr
    have hdI : d'.val = I.definition := hd2.1
    have hlbv : lb.val = l := hlb.1
    simp only [hdI, hDI, hlbv, hmem] at ho
    obtain ⟨mm, rfl, hmr⟩ := ho
    simp only at hr
    obtain ⟨o1, ho1e, ho1⟩ := gv_spec_ok (gv_instance_argument hI' lb)
    rw [ho1e] at hr
    simp only [bind_ok] at hr
    cases o1 with
    | some t =>
      obtain ⟨T, hT, -⟩ := ho1
      rw [hlbv, hbn] at hT
      simp at hT
    | none =>
      obtain ⟨-, hr⟩ := gv_massert_elim hr
      have hr1 : heap1.cells.val.length + 2 ≤ Usize.max := by omega
      have hol : OptNatRep (some lb) (some l) := hlb
      obtain ⟨frame, heap2, hmk, hext2, hlen2, hwf2, hfr, hsm2⟩ :=
        gv_make_frame_small hI hwf hr1 hI' hol
      have hmp : eval.cells.member_place heap1 jj lb mm.expr =
          ok ({ frame := frame, expr := mm.expr }, heap2) := by
        simp [eval.cells.member_place, hmk]
      have hg2 : (∃ d, c.evidence.site k = some d) → ∀ S : List RoomLedger.SObj,
          (∀ x ∈ RoomCount.factorObjs c k, x ∈ S) → Grow ctx.program.exprs.nodes.val S 0 heap heap2 :=
        fun hs S hS => grow_trans (hg1 hs S hS) (grow_at (make_frame_grow hwf hr1 hI' hol
          (hS _ (walkObjs_sub_factorObjs c k _ (seg_mem_walkObjs c hk2
            (segObj_label (l := l) (hio q' [] I rs'' (by simp) hat)))))) hmk)
      rw [hmp] at hr
      simp only [bind_ok, uncurry] at hr
      have hpl : PlaceRep ctx.program.exprs.nodes.val heap2
          ({ frame := frame, expr := mm.expr } : eval.outcome.Place) ⟨I.frame l, m.expr⟩ :=
        ⟨by simpa [Instance.frame] using hfr, hmr.2.2.2⟩
      have hext02 : HeapExtends heap heap2 := HeapSpec.heapExtends_trans hext hext2
      have hMemo2 := gv_memoRep_ext hext02 hMemo
      obtain ⟨o2, ho2e, ho2⟩ := gv_spec_ok (gv_get hwf2 hWP.1 hMemo2 hAns.1 hpl)
      rw [ho2e] at hr
      simp only [bind_ok] at hr
      cases o2 with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have hql : q'.length ≤ k.length := by rw [hk]; simp
        exact ⟨⟨hext02, hwf2, _, hpl⟩, by omega, fun hc => hsm2 (hsm hc), hg2⟩
      | some o3 =>
        obtain ⟨o', hor, hmo⟩ := ho2
        have hrr : reads.val.length < Usize.max := by
          have : q'.length ≤ k.length := by rw [hk]; simp
          omega
        obtain ⟨reads1, hreads1e, hreads1⟩ := gv_push_ok reads _ hrr
        rw [hreads1e] at hr
        simp only [bind_ok, ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have hpath := hat.path
        have hoo : o' = c.raise (I.frame l) .present :=
          gv_pending_member hPd hpath hg hbn hreq hmo
        subst hoo
        have hrs' := gv_placesRep_ext hext2 hrs
        have hdone : DoneRep ctx.program.exprs.nodes.val heap2 reads1 o3
            (rs'' ++ [⟨I.frame l, m.expr⟩]) (c.raise (I.frame l) .present) :=
          ⟨by rw [hreads1]; exact List.rel_append hrs' (.cons hpl .nil), hor⟩
        have hql : q'.length ≤ k.length := by rw [hk]; simp
        refine ⟨⟨hext02, hwf2, ⟨_, _, hdone⟩, ?_⟩, by omega, fun hc => hsm2 (hsm hc), hg2⟩
        intro rs' o' hd
        obtain rfl := Lists.placesFun hdone.1 hd.1
        obtain rfl := Lists.outcomeFun hdone.2 hd.2
        exact PathRead.missing hat hmade hDI hmem hg hbn hreq hk hmo


/-- `path_read` of a pending path is complete. -/
theorem gv_pending_complete (hSegs : GvPathSegments) (hApp : GvApplication)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {q : Usize} {k : Key}
    {b lb : Usize} {q' rest : Key} {l j : Nat}
    (hE : StepEnvCore ctx heap c L memo es) (hb : PathRep heap b.val q')
    (hlb : NatRep lb l) (hk : k = q' ++ [Segment.label l, Segment.position j] ++ rest)
    (hmade : c.PathMade q') (hreq : c.req (q' ++ [Segment.label l]) = none)
    (hroom : heap.cells.val.length + 3 * k.length + 8 < Usize.max) :
    PrComplete ctx c es k (eval.given.path_read ctx heap memo q (.Pending b lb)) := by
  intro M' rs' o' hext hpr
  have hE' := hE
  obtain ⟨⟨hP, hAnn, hReq⟩, ⟨hWP, hWA, hWH, hWR, hT⟩, hRepr, hδ, hSet, hMemo, hAns⟩ := hE
  have hI : GvInternAt ctx.program.exprs.nodes.val := gvInternAt_of hWP.1
  have hroom' : heap.cells.val.length + 3 * q'.length + 8 < Usize.max := by
    have : q'.length ≤ k.length := by rw [hk]; simp
    omega
  cases hpr with
  | inst hia hmk =>
    exfalso
    obtain ⟨n, hn, -⟩ := hmk q' l j rest hk
    rw [hreq] at hn
    simp at hn
  | @missing p i rest2 l2 j2 D m rs hi hm hD hmm hg hb' hr hq' h =>
    obtain ⟨hpq, hll, hjj⟩ := gv_pending_unique (hk.symm.trans hq') hmade hm hreq hr
    subst hll; subst hjj
    rw [← hpq] at hi
    obtain ⟨⟨s, heap1⟩, hrun, hext1, hlen1, hwf1, hnodes⟩ :=
      gv_spec_ok (gv_instance_at_need hSegs hApp hE' hb hroom' hext hi)
    unfold eval.given.path_read
    simp only [hrun, bind_ok, uncurry]
    cases s with
    | Need pn =>
      obtain ⟨⟨πp, hπ⟩, hall⟩ := hnodes
      obtain ⟨⟨hnone, M'', rs0, hext'', hM'', pre0, post0, hrs0, hnotin, hpre0⟩, rs1, hrs1, hmem⟩ :=
        hall πp hπ
      obtain ⟨-, rfl⟩ := InstanceAt.fun hrs1 hi
      have hmem' : πp ∈ rs1 ++ [⟨i.frame l, m.expr⟩] := List.mem_append_left _ hmem
      refine ⟨fun hall' => absurd hnone (hall' _ hmem'), fun _ => ?_⟩
      obtain ⟨pre, post, hsplit, hpre⟩ :=
        gv_first_missing hext hext'' (InstanceAt.div hi hM'') hrs0 hpre0
      refine ⟨pn, heap1, πp, rfl, hπ, pre, post ++ [⟨i.frame l, m.expr⟩], ?_, hnone, hpre⟩
      rw [hsplit]; simp
    | Found jj reads =>
      simp only
      obtain ⟨I, rs'', hI', hrs, hat⟩ := hnodes
      have hext1 : HeapExtends heap heap1 := hext1
      have hlen1 : heap1.cells.val.length ≤ heap.cells.val.length + 3 * q'.length + 1 := hlen1
      have hwf1 : WfHeap ctx.program.exprs.nodes.val heap1 := hwf1
      have hI' : InstanceRep ctx.program.exprs.nodes.val heap1 jj.val I := hI'
      have hrs : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1) reads.val
        rs'' := hrs
      have hat' : InstanceAt c M' q' I rs'' := InstanceAt.of_readFrom (hat.readFrom.mono hext)
      obtain ⟨e1, e2⟩ := InstanceAt.fun hat' hi
      subst e1; subst e2
      obtain ⟨d', hd1, hd2⟩ := gv_spec_ok (gv_instance_definition hI')
      rw [hd1]
      simp only [bind_ok]
      obtain ⟨o, ho1, ho⟩ := gv_spec_ok (given_member hP hT d' lb)
      rw [ho1]
      simp only [bind_ok]
      have hdI : d'.val = I.definition := hd2.1
      have hlbv : lb.val = l := hlb.1
      simp only [hdI, hD, hlbv, hmm] at ho
      obtain ⟨mm, rfl, hmr⟩ := ho
      simp only
      obtain ⟨o1, ho1e, ho1⟩ := gv_spec_ok (gv_instance_argument hI' lb)
      rw [ho1e]
      simp only [bind_ok]
      cases o1 with
      | some t =>
        obtain ⟨T, hT, -⟩ := ho1
        rw [hlbv, hb'] at hT
        simp at hT
      | none =>
        have hms : massert (¬ core.option.Option.is_some (none : Option Usize) = true) = ok () :=
          (massert_ok _).mpr (by simp [core.option.Option.is_some])
        simp only [hms, bind_ok]
        have hr1 : heap1.cells.val.length + 2 ≤ Usize.max := by omega
        have hol : OptNatRep (some lb) (some l) := hlb
        obtain ⟨frame, heap2, hmk, hext2, hlen2, hwf2, hfr, -⟩ :=
          gv_make_frame hI hwf1 hr1 hI' hol
        have hmp : eval.cells.member_place heap1 jj lb mm.expr =
            ok ({ frame := frame, expr := mm.expr }, heap2) := by
          simp [eval.cells.member_place, hmk]
        rw [hmp]
        simp only [bind_ok, uncurry]
        have hpl : PlaceRep ctx.program.exprs.nodes.val heap2
            ({ frame := frame, expr := mm.expr } : eval.outcome.Place) ⟨I.frame l, m.expr⟩ :=
          ⟨by simpa [Instance.frame] using hfr, hmr.2.2.2⟩
        have hext02 : HeapExtends heap heap2 := HeapSpec.heapExtends_trans hext1 hext2
        have hMemo2 := gv_memoRep_ext hext02 hMemo
        obtain ⟨o2, ho2e, ho2⟩ := gv_spec_ok (gv_get hwf2 hWP.1 hMemo2 hAns.1 hpl)
        rw [ho2e]
        simp only [bind_ok]
        have hrs' := gv_placesRep_ext hext2 hrs
        cases o2 with
        | none =>
          refine ⟨fun hall => ?_, fun _ => ?_⟩
          · exact absurd ho2 (hall _ (List.mem_append_right _ (List.mem_singleton_self _)))
          · refine ⟨_, heap2, _, rfl, hpl, rs'', [], by simp, ho2, fun r hr => hat.in_memo r hr⟩
        | some o3 =>
          obtain ⟨o'', hor, hmo⟩ := ho2
          have hrr : reads.val.length < Usize.max := by
            have : q'.length ≤ k.length := by rw [hk]; simp
            have h1 := hrs.length_eq
            have h2 := gv_instanceAt_length hat
            omega
          obtain ⟨reads1, hreads1e, hreads1⟩ := gv_push_ok reads _ hrr
          rw [hreads1e]
          simp only [bind_ok]
          have hoo : o'' = c.raise (I.frame l) .present := by
            have h1 := hext _ _ hmo
            rw [h] at h1
            exact (Option.some.inj h1).symm
          subst hoo
          refine ⟨fun _ => ⟨reads1, o3, heap2, rfl, ?_, hor⟩, fun hn => absurd ?_ hn⟩
          · rw [hreads1]; exact List.rel_append hrs' (.cons hpl .nil)
          · intro r hr
            rcases List.mem_append.mp hr with hr | hr
            · exact hat.in_memo r hr
            · rw [List.mem_singleton.mp hr]; simp [hmo]

end Lemma.Link
