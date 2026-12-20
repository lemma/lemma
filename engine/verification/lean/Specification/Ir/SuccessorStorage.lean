module
public import Specification.Ir.VectorGrowth
public import Specification.Ir.FactStorage

@[expose] public section

namespace Lemma.Ir.Execution

/-- Only applications of actual definitions enter the reachability graph.
Each source retains its own row, including duplicate edges. -/
def Growth.successorWrites (g : Growth) (n word : Nat) (counts : Nat → Nat) :
    List (Nat × Nat × List (Nat × Expr) × Bool × Ann) → List Event
  | [] => []
  | a :: rest =>
    if a.2.1 < n then
      g.push word (counts a.1) ++
        g.successorWrites n word (fun i => counts i + if i = a.1 then 1 else 0) rest
    else g.successorWrites n word counts rest

noncomputable def successorEvents (P : Program) (A : Annotations) (g : Growth)
    (header word : Nat) : List Event :=
  freshEvents P.definitions.length header ++
    g.successorWrites P.definitions.length word (fun _ => 0) (P.applications A)


/-- The graph is built before marking the definitions with an open application
and writing one sealing decision per definition. Each start reuses the
visited marks and queue. Marking before enqueueing bounds both by the definition count. -/
noncomputable def sealEvents (P : Program) (A : Annotations) (g : Growth)
    (header word : Nat) : List Event :=
  successorEvents P A g header word ++ freshEvents P.definitions.length 1 ++
    freshEvents P.definitions.length 1 ++ freshEvents P.definitions.length 1 ++
    freshEvents P.definitions.length word

end Lemma.Ir.Execution
