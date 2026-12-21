module
public import Proofs.Reasons.RankingChildren
public import Proofs.Reasons.InferenceCalls

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.DiscoveryWriter

open DiscoveryWrite plan.ranking_reasons plan.reports

variable {α β M : Type} {w : DiscoveryWriter M}

theorem Checks.selects {run : ReadCall α} {x : α} (call : Checks run x)
    (writer : DiscoveryWriter M) :
    writer.Selects x (run (ReportBuffer.Blanket writer.host)) := by
  exact call.scratch writer Walked plan.ranking_reasons.Found

end Lemma.Link.SC.DiscoveryWriter
