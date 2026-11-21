import Lake
open Lake DSL

/-! Refinement proofs of `lemma-ir` (`core/VERIFIED.md`): the Lean that Charon and
Aeneas produce from `core/ir` (`Generated`, rebuilt by `cargo run -p xtask --
verified`) equals the model in `core/lean` (`LemmaVerified`). -/

require LemmaCore from "../lean"

require aeneas from git "https://github.com/AeneasVerif/aeneas" @
  "2e3d4488280bb8a95411db81019a7854a784861f" / "backends/lean"

package LemmaVerified

/-- The Aeneas translation of `core/ir`: tool output, never edited. -/
@[default_target] lean_lib Generated where
  globs := #[.submodules `Generated]

@[default_target] lean_lib LemmaVerified
