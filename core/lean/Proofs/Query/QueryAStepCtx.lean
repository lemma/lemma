module

public import Proofs.Query.MustEntry
public import Proofs.Query.RustAStepAdd

/-! sl-run-3: **the facts of the context that `AbstractStepSpecA` needs** (`AStepCtx`), in the world
of `query` (`c.widening` on `ctx`) and in the world of `must` (`c.accepting` on `mustCtx ctx`), from
`CtxFacts`. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Lemma.Link Lemma.Ir Lemma.Link.QueryAStep

theorem aStepCtx_widening {ctx : eval.context.Ctx} {c : Ctx} (F : CtxFacts ctx c) (A : Annotations)
    (L : Limits) : AStepCtx ctx (c.widening A L) :=
  ⟨F.prog, F.ann, F.wfProg, F.wfAnn, F.tables, F.repr, F.δ⟩

theorem aStepCtx_accepting {ctx : eval.context.Ctx} {c : Ctx} (F : CtxFacts ctx c)
    (A : Annotations) (L : Limits) : AStepCtx (mustCtx ctx) (c.accepting A L) :=
  ⟨F.prog, F.ann, F.wfProg, F.wfAnn, F.tables, representable_none F.repr, F.δ⟩

end Lemma.Link.QueryTop
