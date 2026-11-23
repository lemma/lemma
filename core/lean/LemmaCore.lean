import LemmaCore.Basic
import LemmaCore.Typing

/-!
# LemmaCore: the Lean specification of the Lemma IR (`core/CORE.md`)

The specification is the minimal semantics of the IR. Surface constructs are lowered by
the front end (`core/SUGAR.md`) and are not part of it.

- `LemmaCore.Basic`: labels (`CORE.md` 2); values, bases, outcomes, reasons, families,
  owners, origins and paths (3.1, 3.2, 3.3); types (4.1); programs and terms (5.1, 5.2);
  thunks, implicit bindings, instances and frames (7.1); request values and requests
  (7.2); the primitive interface, its contract and the operator table (8.1, 8.2).
- `LemmaCore.Typing`: subsumption (4.2); well-formed types (4.3); scopes and indices
  (5.1, 6.1); the ranking and the heights (6.2); the typing judgment, with origins inside
  measure types (6.3); program well-formedness (6.4); acceptance, `Accepted` (6.5);
  instance sites and well-formed requests, `ReqOK` (7.2); the typing of values, thunks,
  instances, implicit bindings and frames (7.13).

Build with `nix develop -c lake build` in this directory.
-/
