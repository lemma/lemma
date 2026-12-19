module
public import Proofs.QueryFiniteReadsGiven

/-! In the world of the requests that widen a request and in the
world of the requests that a plan may accept, a good place whose places below are finite reads
finitely many places by its rule (`finStepReads`) and by reading a supplied value
(`finSupReads`), when the chains of `AInstanceAt` that a good place reads are finitely many
(`finChains`, part (c)). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

theorem fin_stepReads_widening {c : Ctx} {A : Annotations} (hS : Setup c A)
    (hC : finChains (c.widening A) A) : finStepReads (c.widening A) A :=
  finB_stepReads (ranked_widening hS _) hC

theorem fin_supReads_widening {c : Ctx} {A : Annotations}
    (hC : finChains (c.widening A) A) : finSupReads (c.widening A) A :=
  finB_supReads hC

theorem fin_supReads_accepting {c : Ctx} {A : Annotations}
    (hC : finChains (c.accepting A) A) : finSupReads (c.accepting A) A :=
  finB_supReads hC

end Rank

end QueryDepthW

end Lemma.Ir
