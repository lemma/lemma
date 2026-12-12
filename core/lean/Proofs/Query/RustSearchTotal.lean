module
public import Proofs.Query.RustSearchLeaves
public import Proofs.Query.RustSearchTotalWit

/-! Part C7a of goal 5: **`SearchTotal`** of the tree of a search, from the step over the extension of
the memo of every node (`witnesses_ext_step`), and the done leaves of the tree with it discharged.

- `node_wit`: the memo of a node is a memo of witnesses of places of `ps`.
- `searchTotal_witnesses`: every node of the tree `SK` has a step over an extension of its memo.
- `leaves_witOut`, `leaves_witRead`: with records `R` exact at the places of `ps`, the done outcomes
  within the depth limit and their reads are `WitOut` and `WitRead`. -/

@[expose] public section

namespace Lemma.Link.QuerySearch

open Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.TS
open Classical

/-- **The memo of a node is a memo of witnesses** of places of `ps`. -/
theorem node_wit {c : Ctx} {R : Place → ARec} {ps : List Place} {m : Mode}
    {S : List Entry → SRes} {fs : List LFrame} (hr : Reach (kindOf c R ps m S []) fs) :
    WitMemo c R m ps (Memo.ofEntries (nodeEntries [] fs)) ∧
      ∀ ρ x, Memo.ofEntries (nodeEntries [] fs) ρ = some x → ρ ∈ ps := by
  have hfr := reachFrom_frames hr
  rw [nodeEntries_nil]
  refine ⟨fun ρ _ x hx => ?_, fun ρ x hx => ?_⟩
  · obtain ⟨f, hf, rfl, hfx⟩ := ofEntries_chosen hx
    rw [← (hfr f hf).2.1]
    exact List.mem_of_getElem? hfx
  · obtain ⟨f, hf, rfl, -⟩ := ofEntries_chosen hx
    exact (hfr f hf).1

variable {w : World} {A : Annotations} {L : Limits}

/-- **Every node of the tree of a search has a step over an extension of its memo**, of bounded
dimension: the records exact at the places with a set (`hA`), which are good (`hg`), the place good
(`hgπ`), no unknown element, of the families `search` steps (`SearchFam`), in the mode `cond` only for
`and`, `or` and `choose` (`hst`), a size in the frame of sizes of an instance whose table has the
unit (`hsize`), and the world fixes the rows (`RowsFixed`). -/
theorem searchTotal_witnesses (H : Hyp w A L) (hRF : RowsFixed w) {R : Place → ARec}
    {ps : List Place} {m : Mode} {π : Place} (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ))
    (hg : ∀ ρ ∈ ps, GoodP w A ρ) (hgπ : GoodP w A π) (hel : ¬ π.IsElement)
    (hfam : SearchFam π.expr)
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

/-! ## The done leaves in the world -/

section World

variable {R : Place → ARec} {ps : List Place} {m : Mode} {π : Place}

/-- **The done outcomes of the reachable leaves are `WitOut`.** -/
theorem leaves_witOut (H : Hyp w A L) (hRF : RowsFixed w) (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ))
    (hg : ∀ ρ ∈ ps, GoodP w A ρ) (hgπ : GoodP w A π) (hel : ¬ π.IsElement)
    (hfam : SearchFam π.expr)
    (hst : m = .cond → (∃ os, π.expr = .and os ∨ π.expr = .or os) ∨
      ∃ d bs ty, π.expr = .choose d bs ty)
    (hsize : ∀ mm u, π.expr = .sizeOf mm u → π.frame = π.frame.instance.sizeFrame ∧
      ∃ (D : Definition) (e : Expr), w.ctx.prog.definitions[π.frame.instance.definition]? = some D ∧
        D.size mm u = some e)
    (hnm : ∀ fs q, Reach (SK w.ctx R ps m π) fs → SK w.ctx R ps m π fs ≠ .leaf (.miss q))
    (o : Outcome) :
    DoneOut (SK w.ctx R ps m π) w.depthLimit
        (fun gs => Reach (SK w.ctx R ps m π) gs ∧ (SK w.ctx R ps m π gs).IsLeaf) o ↔
      WitOut w R m π o := by
  have hTot := searchTotal_witnesses H hRF hA hg hgπ hel hfam hst hsize
  constructor
  · rintro ⟨gs, rs, ⟨hr, -⟩, hk, hd⟩
    obtain ⟨M, hW, hps, hs, -⟩ := leaf_done_sound hr hk
    exact ⟨hel, M, rs, hW, fun ρ h => hA ρ (hps ρ h), hs, hd⟩
  · rintro ⟨-, M, rs, hW, -, hs, hd⟩
    obtain ⟨gs, hr, hk⟩ := leaf_done_complete hTot hnm hW hs
    exact ⟨gs, rs, ⟨hr, by rw [hk]; trivial⟩, hk, hd⟩

/-- **Their reads are `WitRead`.** -/
theorem leaves_witRead (H : Hyp w A L) (hRF : RowsFixed w) (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ))
    (hg : ∀ ρ ∈ ps, GoodP w A ρ) (hgπ : GoodP w A π) (hel : ¬ π.IsElement)
    (hfam : SearchFam π.expr)
    (hst : m = .cond → (∃ os, π.expr = .and os ∨ π.expr = .or os) ∨
      ∃ d bs ty, π.expr = .choose d bs ty)
    (hsize : ∀ mm u, π.expr = .sizeOf mm u → π.frame = π.frame.instance.sizeFrame ∧
      ∃ (D : Definition) (e : Expr), w.ctx.prog.definitions[π.frame.instance.definition]? = some D ∧
        D.size mm u = some e)
    (hnm : ∀ fs q, Reach (SK w.ctx R ps m π) fs → SK w.ctx R ps m π fs ≠ .leaf (.miss q))
    (ρ : Place) :
    DoneRead (SK w.ctx R ps m π) w.depthLimit
        (fun gs => Reach (SK w.ctx R ps m π) gs ∧ (SK w.ctx R ps m π gs).IsLeaf) ρ ↔
      WitRead w R m π ρ := by
  have hTot := searchTotal_witnesses H hRF hA hg hgπ hel hfam hst hsize
  constructor
  · rintro ⟨gs, rs, o, ⟨hr, -⟩, hk, hd, hρ⟩
    obtain ⟨M, hW, hps, hs, -⟩ := leaf_done_sound hr hk
    exact ⟨hel, M, rs, o, hW, fun ρ h => hA ρ (hps ρ h), hs, hd, hρ⟩
  · rintro ⟨-, M, rs, o, hW, -, hs, hd, hρ⟩
    obtain ⟨gs, hr, hk⟩ := leaf_done_complete hTot hnm hW hs
    exact ⟨gs, rs, o, ⟨hr, by rw [hk]; trivial⟩, hk, hd, hρ⟩

end World

end Lemma.Link.QuerySearch
