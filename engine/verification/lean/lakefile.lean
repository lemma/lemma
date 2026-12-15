import Lake
open Lake DSL

/-! What is proven of `engine/verification/extraction`. `Generated` is the Lean that Charon and Aeneas make from the Rust
(rebuilt by `cargo run -p xtask -- verified`), `Specification` is what must hold of it, and
`Proofs` proves that it does. -/

require aeneas from git "https://github.com/AeneasVerif/aeneas" @
  "2e3d4488280bb8a95411db81019a7854a784861f" / "backends/lean"

package LemmaCore

/-- The Aeneas translation of `engine/verification/extraction`: tool output, never edited. -/
@[default_target] lean_lib Generated where
  globs := #[.submodules `Generated]

/-- The definitions and propositions: what must hold. -/
@[default_target] lean_lib Specification where
  globs := #[.submodules `Specification]

/-- The proofs that the propositions hold. -/
@[default_target] lean_lib Proofs where
  globs := #[.submodules `Proofs]
