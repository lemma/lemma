module
public import Proofs.Steps.GivenPathRead
public import Proofs.Steps.GivenAmountBase

/-! Package R6: the growth of the heap by `classify` (none) and by `path_read` (at most three cells
for each part of the key and three more, the cells staying small). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- `classify` leaves the heap as it is: every prefix of a path of the heap is in the heap. -/
theorem gvClassifyGrow_proof (hSite : GvSite) (hSealed : GvSealed) : GvClassifyGrow := by
  intro ctx heap c L memo es q k hE hq _ hroom cls heap' hcl
  have hE' := hE
  obtain ⟨⟨hP, hAnn, hReq⟩, ⟨hWP, hWA, hWH, hWR, hT⟩, hRepr, hδ, hSet, hMemo, hAns⟩ := hE
  unfold eval.given.classify at hcl
  have hs := gvPathSegments_proof _ heap q k hWH hq
  obtain ⟨segs, hseq, hsegs⟩ := gv_spec_ok hs
  rw [hseq] at hcl
  simp only [bind_ok] at hcl
  have hr : heap.cells.val.length + 2 ≤ Usize.max := by omega
  have hinv : ClInv ctx heap c k segs (ctx.request, heap, 0#usize, 0#usize) :=
    ⟨rfl, rfl, by simp, by simpa using PathRep.nil hWH.1, fun _ _ _ _ _ h => absurd h (by simp)⟩
  have hl := gvc_loop hSite hSealed hE' hq hsegs hr 0#usize 0#usize hinv
  obtain ⟨⟨cls0, heap0⟩, hrun, hpost⟩ := gv_spec_ok hl
  obtain ⟨rfl, -⟩ := hpost
  rw [hrun] at hcl
  simp only [ok.injEq, Prod.mk.injEq] at hcl
  exact hcl.2.symm

/-- `path_read` of a classified path that is read adds at most three cells for each part of the key
and three more, and the cells stay small; at the path of a site, no cell besides `factorObjs`. -/
theorem gvPathReadGrow_proof (hSegs : GvPathSegments) (hApp : GvApplication) : GvPathReadGrow := by
  intro ctx heap c L memo es q k cls hE hP hq hCls hMP hsm hroom r heap' hr
  have hroom' : heap.cells.val.length + 3 * k.length + 8 < Usize.max := by omega
  cases cls with
  | Made =>
    obtain ⟨-, hlen, hsmall, hgr⟩ := gv_made_sound hSegs hApp hE hq hroom' hCls r heap' hr
    exact ⟨hlen, hsmall hsm, hgr⟩
  | Pending b lb =>
    obtain ⟨q', l, j, rest, hb, hlb, hk, hmade, hreq, hpend⟩ := hCls
    obtain ⟨-, hlen, hsmall, hgr⟩ :=
      gv_pending_sound hSegs hApp hE hP hb hlb hk hmade hreq hpend hroom' r heap' hr
    exact ⟨hlen, hsmall hsm, hgr⟩
  | Wrong =>
    exact absurd hMP hCls

end Lemma.Link
