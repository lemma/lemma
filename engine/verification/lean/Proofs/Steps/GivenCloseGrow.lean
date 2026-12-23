module
public import Proofs.Steps.GivenPathRead
public import Proofs.Steps.GivenAmountBase

/-! The growth of the heap by `path_read`: at most one cell, the cells staying small, and the
places it gives are those known to be read on the path and at most one more. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- `path_read` of a known path that is read adds at most one cell, and the cells stay small. It
gives the places that are known to be read on the path, and at most one more. -/
theorem gvPathReadGrow_proof : GvPathReadGrow := by
  intro ctx heap c memo es kp k hE hPd hK hMP hroom hrd hsm r heap' hr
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
    rw [hrun] at hr
    simp only [ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨hgrew.2.2.1, hgrew.2.2.2 hsm, ?_⟩
    intro rs0 o0 h0
    simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at h0
    obtain ⟨rfl, -⟩ := h0
    show cp.val.length ≤ reads.val.length + 1
    rw [hcp]
    omega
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
    obtain ⟨frame, heap2, hmk, hext2, hlen2, hwf2, hfr, hsm2, -⟩ :=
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
    cases o2 with
    | none =>
      rw [hrun] at hr
      simp only [ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨hlen2, hsm2 hsm, fun rs0 o0 h0 => by simp at h0⟩
    | some o3 =>
      simp only [hreads1e, bind_ok] at hrun
      rw [hrun] at hr
      simp only [ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine ⟨hlen2, hsm2 hsm, ?_⟩
      intro rs0 o0 h0
      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at h0
      obtain ⟨rfl, -⟩ := h0
      show reads1.val.length ≤ reads.val.length + 1
      simp only [hreads1, hcp, List.length_append, List.length_cons, List.length_nil]
      omega

end Lemma.Link
