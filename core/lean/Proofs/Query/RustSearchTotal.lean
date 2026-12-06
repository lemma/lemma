module
public import Proofs.Query.RustSearchHyp
public import Proofs.Query.RustSearchTotalWit

/-! Part C7a of goal 5: **`SearchTotal`** of the tree of a search, from the step over the extension of
the memo of every node (`witnesses_ext_step`). -/

@[expose] public section

namespace Lemma.Link.QuerySearch

open Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.TS
open Classical

variable {w : World} {A : Annotations} {L : Limits}

/-- **Every node of the tree of a search has a step over an extension of its memo**, of bounded
dimension: the records exact at the places with a set (`hA`), which are good (`hg`), the place good
(`hgπ`), no unknown element, of the families `search` steps, in its mode (`hst`), a size in the frame
of sizes with its unit (`hsize`), and the world fixes the rows (`RowsFixed`). -/
theorem searchTotal_witnesses (H : Hyp w A L) (hRF : RowsFixed w) {R : Place → ARec}
    {ps : List Place} {m : Mode} {π : Place} (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ))
    (hg : ∀ ρ ∈ ps, GoodP w A ρ) (hgπ : GoodP w A π) (hel : ¬ π.IsElement)
    (hfam : Searched π.expr ∨ Folded π.expr)
    (hst : m = .cond → (∃ os, π.expr = .and os ∨ π.expr = .or os) ∨
      ∃ d bs ty, π.expr = .choose d bs ty)
    (hsize : ∀ mm u, π.expr = .sizeOf mm u → π.frame = π.frame.instance.sizeFrame ∧
      ∃ (D : Definition) (e : Expr), w.ctx.prog.definitions[π.frame.instance.definition]? = some D ∧
        D.size mm u = some e) :
    SearchTotal w.ctx π (SK w.ctx R ps m π) [] := by
  intro fs hr
  obtain ⟨hW, hdom⟩ := node_wit hr
  obtain ⟨rs, o, h, hd⟩ :=
    witnesses_ext_step H hRF hW hdom hA hg hgπ hel hfam hst hsize
  exact ⟨extend w.ctx _, rs, o, fun x v hx => extend_of w.ctx hx, h, hd⟩

end Lemma.Link.QuerySearch
