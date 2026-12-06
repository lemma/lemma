module
public import Proofs.Steps.GivenPathReadPending
public import Proofs.Steps.GivenPathReadClassify

/-! Package F2-C1: `Helper.classify` and `Helper.pathRead`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- `path_read` of a classified path that is read: what it gives is a `PathRead` of the memo (and no
other), and it gives every `PathRead` of an extension of the memo, with the first place that the
memo has not when it has not every place that it reads. -/
theorem helper_pathRead_proof (hSegs : GvPathSegments) (hApp : GvApplication) :
    Helper.pathRead := by
  intro ctx heap c L memo es q k cls hE hP hq hCls hMP hroom
  have hroom' : heap.cells.val.length + 3 * k.length + 8 < Usize.max := by omega
  cases cls with
  | Made =>
    exact ⟨fun r heap' hr => (gv_made_sound hSegs hApp hE hq hroom' hCls r heap' hr).1,
      gv_made_complete hSegs hApp hE hq hroom' hCls⟩
  | Pending b lb =>
    obtain ⟨q', l, j, rest, hb, hlb, hk, hmade, hreq, hpend⟩ := hCls
    exact ⟨fun r heap' hr => (gv_pending_sound hSegs hApp hE hP hb hlb hk hmade hreq hpend hroom' r heap' hr).1,
      gv_pending_complete hSegs hApp hE hb hlb hk hmade hreq hroom'⟩
  | Wrong =>
    exact absurd hMP hCls

end Lemma.Link
