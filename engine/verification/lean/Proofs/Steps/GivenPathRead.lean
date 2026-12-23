module
public import Proofs.Steps.GivenPathReadSite
public import Proofs.Steps.GivenPathReadAtBase
public import Proofs.Steps.GivenArg
public import Proofs.Steps.GivenContext
public import Proofs.Steps.ListsIntern

/-! `Helper.pathRead`: `path_read` of a path that the caller knows (`KnownPathRep`), with the
instance on it found in the memo. -/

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

/-- `path_read` of a known path that is read: what it gives is a `PathRead` of the memo (and no
other), and it gives every `PathRead` of an extension of the memo, with the first place that the
memo has not when it has not every place that it reads. -/
theorem helper_pathRead_proof : Helper.pathRead := by
  intro ctx heap c memo es kp k hE hPd hK hMP hroom hrd
  have hE' := hE
  obtain ⟨⟨hP, hAnn, hReq⟩, ⟨hWP, hWA, hWH, hWR, hT⟩, hRepr, hδ, hSet, hMemo, hAns⟩ := hE
  have hI : GvInternAt ctx.program.exprs.nodes.val := gvInternAt_of hWP.1
  obtain ⟨path, site, cls, inst, reads⟩ := kp
  obtain ⟨hpath, hcls, -, hfol⟩ := hK
  have hfol := hfol trivial
  simp only at hpath hcls hfol
  obtain ⟨cp, hcpe, hcp⟩ := s1_spec_exists (copy_places_spec (alloc.vec.Vec.deref reads))
  have hcp : cp.val = reads.val := by rw [hcp, deref_val]
  cases cls with
  | Wrong => exact absurd hMP hcls
  | Made =>
    simp only at hcls hfol
    obtain ⟨j, I, rs, rfl, hat, hI', hrs⟩ := hfol
    obtain ⟨⟨i1, heap2⟩, hvi, hgrew, hvr⟩ :=
      s1_spec_exists (Lists.value_inst_spec heap j I hWH (by omega) hI')
    have hrs' : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap2) cp.val rs := by
      rw [hcp]; exact gv_placesRep_ext hgrew.1 hrs
    have hrun : eval.given.path_read ctx heap memo
        { path := path, site := site, «class» := .Made, «instance» := some j, reads := reads } =
        ok (.Ok (cp, .Val i1), heap2) := by
      unfold eval.given.path_read
      simp only [hcpe, bind_ok, hvi]
      rfl
    constructor
    · intro r heap' hr
      rw [hrun] at hr
      simp only [ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine ⟨hgrew.1, hgrew.2.1, ⟨rs, .val (.inst I), hrs', .val hvr⟩, ?_⟩
      intro rs' o' ⟨hrs2, ho2⟩
      obtain rfl := Lists.placesFun hrs' hrs2
      obtain rfl := Lists.outcomeFun (.val hvr) ho2
      exact PathRead.inst hat hcls
    · intro M' rs' o' hext hpr
      cases hpr with
      | missing hi hm hD hmm hg hb hr hq' h =>
        exfalso
        obtain ⟨n, hn, -⟩ := hcls _ _ _ _ hq'
        rw [hr] at hn
        simp at hn
      | inst hia hmade =>
        have hat' : InstanceAt c M' k I rs := InstanceAt.of_readFrom (hat.readFrom.mono hext)
        obtain ⟨e1, e2⟩ := InstanceAt.fun hat' hia
        subst e1; subst e2
        exact ⟨fun _ => ⟨cp, .Val i1, heap2, hrun, hrs', .val hvr⟩,
          fun hn => absurd (fun r hr => hat.in_memo r hr) hn⟩
  | Pending b lb =>
    simp only at hcls hfol
    obtain ⟨q', l, j, rest, hb, hlb, hk, hmade, hreq, hpend⟩ := hcls
    obtain ⟨jj, q'', I, rs, rfl, hb', hat, hI', hrs⟩ := hfol
    obtain rfl := Lists.pathFun hb _ hb'
    obtain ⟨q2, l2, j2, rest2, d, D, m, hk2, hm2, hreq2, hsite, hD, hmem, hg, hns⟩ := hpend
    obtain ⟨rfl, rfl, rfl⟩ := gv_pending_unique (hk.symm.trans hk2) hmade hm2 hreq hreq2
    obtain ⟨hdef, hseal⟩ := gv_instanceAt_site hSet hAns hat
      ((Ctx.sitesRight c q' d).mp hsite) hmade
    have hbn : I.argument l = none := by
      cases ha : I.argument l with
      | none => rfl
      | some t => exact absurd (hseal l t ha) hns
    have hDI : c.prog.definitions[I.definition]? = some D := by rw [hdef]; exact hD
    obtain ⟨d', hd1, hd2⟩ := s1_spec_exists (gv_instance_definition hI')
    obtain ⟨o, hmemE, ho⟩ := s1_spec_exists (given_member hP hT d' lb)
    have hdI : d'.val = I.definition := hd2.1
    have hlbv : lb.val = l := hlb.1
    simp only [hdI, hDI, hlbv, hmem] at ho
    obtain ⟨mm, rfl, hmr⟩ := ho
    obtain ⟨o1, ho1e, ho1⟩ := s1_spec_exists (gv_instance_argument hI' lb)
    have ho1n : o1 = none := by
      cases o1 with
      | none => rfl
      | some t =>
        obtain ⟨T, hT', -⟩ := ho1
        rw [hlbv, hbn] at hT'
        simp at hT'
    subst ho1n
    have hms : massert (¬ core.option.Option.is_some (none : Option Usize) = true) = ok () :=
      (massert_ok _).mpr (by simp [core.option.Option.is_some])
    have hol : OptNatRep (some lb) (some l) := hlb
    obtain ⟨frame, heap2, hmk, hext2, hlen2, hwf2, hfr, -⟩ :=
      gv_make_frame hI hWH (by omega) hI' hol
    have hmp : eval.cells.member_place heap jj lb mm.expr =
        ok ({ frame := frame, expr := mm.expr }, heap2) := by
      simp [eval.cells.member_place, hmk]
    have hpl : PlaceRep ctx.program.exprs.nodes.val heap2
        ({ frame := frame, expr := mm.expr } : eval.outcome.Place) ⟨I.frame l, m.expr⟩ :=
      ⟨by simpa [Instance.frame] using hfr, hmr.2.2.2.1⟩
    have hMemo2 := gv_memoRep_ext hext2 hMemo
    obtain ⟨o2, ho2e, ho2⟩ := s1_spec_exists (gv_get hwf2 hWP.1 hMemo2 hAns.1 hpl)
    have hrs' : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap2) cp.val rs := by
      rw [hcp]; exact gv_placesRep_ext hext2 hrs
    have hrr : cp.val.length < Usize.max := by rw [hcp]; exact hrd
    obtain ⟨reads1, hreads1e, hreads1⟩ := gv_push_ok cp
      ({ frame := frame, expr := mm.expr } : eval.outcome.Place) hrr
    have hrun : eval.given.path_read ctx heap memo
        { path := path, site := site, «class» := .Pending b lb, «instance» := some jj,
          reads := reads } =
        (do
          let o2 ← eval.reads.get memo { frame := frame, expr := mm.expr }
          match o2 with
          | none => ok (.Err { frame := frame, expr := mm.expr }, heap2)
          | some o3 => do
            let reads1 ← alloc.vec.Vec.push cp { frame := frame, expr := mm.expr }
            ok (.Ok (reads1, o3), heap2)) := by
      unfold eval.given.path_read
      simp only [eval.given.pending_member, hcpe, bind_ok, hd1, hmemE, ho1e, hms, hmp]
      rfl
    rw [ho2e] at hrun
    simp only [bind_ok] at hrun
    constructor
    · intro r heap' hr
      cases o2 with
      | none =>
        rw [hrun] at hr
        simp only [ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨hext2, hwf2, _, hpl⟩
      | some o3 =>
        simp only [hreads1e, bind_ok] at hrun
        rw [hrun] at hr
        simp only [ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨o', hor, hmo⟩ := ho2
        have hoo : o' = c.raise (I.frame l) .present :=
          gv_pending_member hPd hat.path_eq hg hbn hreq hmo
        subst hoo
        have hdone : DoneRep ctx.program.exprs.nodes.val heap2 reads1 o3
            (rs ++ [⟨I.frame l, m.expr⟩]) (c.raise (I.frame l) .present) :=
          ⟨by rw [hreads1]; exact List.rel_append hrs' (.cons hpl .nil), hor⟩
        refine ⟨hext2, hwf2, ⟨_, _, hdone⟩, ?_⟩
        intro rs' o' hd
        obtain rfl := Lists.placesFun hdone.1 hd.1
        obtain rfl := Lists.outcomeFun hdone.2 hd.2
        exact PathRead.missing hat hmade hDI hmem hg hbn hreq hk hmo
    · intro M' rs' o' hext hpr
      cases hpr with
      | inst hia hmk' =>
        exfalso
        obtain ⟨n, hn, -⟩ := hmk' q' l j rest hk
        rw [hreq] at hn
        simp at hn
      | @missing p i rest2 l2 j2 D2 m2 rs2 hi hm hD2 hmm hg2 hb2 hr hq' h =>
        obtain ⟨hpq, hll, hjj⟩ := gv_pending_unique (hk.symm.trans hq') hmade hm hreq hr
        subst hll; subst hjj
        rw [← hpq] at hi
        have hat' : InstanceAt c M' q' I rs := InstanceAt.of_readFrom (hat.readFrom.mono hext)
        obtain ⟨e1, e2⟩ := InstanceAt.fun hat' hi
        subst e1; subst e2
        rw [hDI] at hD2
        obtain rfl := Option.some.inj hD2
        rw [hmem] at hmm
        obtain rfl := Option.some.inj hmm
        cases o2 with
        | none =>
          rw [hrun]
          refine ⟨fun hall => ?_, fun _ => ?_⟩
          · exact absurd ho2 (hall _ (List.mem_append_right _ (List.mem_singleton_self _)))
          · exact ⟨_, heap2, _, rfl, hpl, rs, [], by simp, ho2, fun r hr => hat.in_memo r hr⟩
        | some o3 =>
          simp only [hreads1e, bind_ok] at hrun
          rw [hrun]
          obtain ⟨o'', hor, hmo⟩ := ho2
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
