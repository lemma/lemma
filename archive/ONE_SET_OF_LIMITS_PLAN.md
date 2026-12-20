# Plan: one set of limits, and a clean code base

This plan is finished (commit `73bd1bb7`, 2026-12-20). The user approved it on 2026-12-19. The earlier plans are in `archive/`;
of [the plan to prove the core without limits](NO_LIMITS_PLAN.md), the decisions (section 6)
and the list of what to report (section 8) still count.

**Rule for limits:** a limit stays only if it is a deliberate language rule, part of the data format,
or protection for a server. Each appears once, is the same on every machine, and is documented.

**Rule for cleanup:** it removes only what nothing uses. No theorem, test or guarantee gets weaker.

**Order:** steps in sequence. Every commit after `52d452ff` needs the user's permission. No push.

## How the work is done

- A change of meaning starts in `engine/verification/lean/Specification`; then the Rust, then the
  proofs. A missing proof is `sorry`, and the axiom check stays red on it.
- One branch and one directory: `lemma-core`. No fuzz tests. No raised time bounds.
- `engine/verification/VERIFIED.md` is the list of what is proven.

## 1. Documentation

- `cli/documentation/reference/cli.md` ("Resource Limits"): remove the limits that no longer exist
  (`max_list_*`, `max_data_value_bytes`, `max_sources`, `max_loaded_bytes`, and the old defaults that
  users do not get). `cli/documentation/learn/lists.md`: correct `"maxItems": 1024`.
- List only the limits that the code has.
- Done when: every documented limit can be pointed to in the code, and the reverse.

## 2. Finish the proofs

- `queryWork` and `mustWork` proven with a named formula. Report up to what size the proof guarantees
  an answer; 1,000,000 lines is the minimum, not the goal.
- The one commit that the user allowed. It also keeps the old proof files in the git history.
- Done when: no `sorry` is left and the axiom check passes.

State: done in `52d452ff`. How far the bound reaches, also for lists with a declared key, `lookup` and
`unique`, is in `engine/verification/VERIFIED.md` ("When a run completes"). Weakest case: a lookup whose
key is missing, in a table with as many rows as the invoice has lines: about 70,000 lines.

## 3. Remove dead proofs

- Delete the files that can not compile. Check the others that the final theorems do not use for
  anything worth keeping, then delete them.
- Done when: every proof file left is used by the final theorems, and a full Lean build passes.

## 4. One program limit: 2^32

Specification first, then Rust, then proofs.

- Take `partRoom` (2^28 on 32 bits) out of `Program.Counted` (`Specification/Ir/Representable.lean`;
  `EXPRESSION_LIMIT` in `engine/src/runtime/representation.rs`). A machine that is too small stops for
  lack of room; the program stays valid.
- Find out whether 2^32 can count stored expressions instead of expanded occurrences (`UNNUMBERED`).
  If the proofs or the data format need the expanded count, report why before changing anything.
- Done when: the same program is valid or invalid on every machine.

## 5. Language rules

| Rule | Now | Becomes |
|---|---|---|
| Numbers in specs and on the command line | `Decimal`: about 7.9 * 10^28, 28 decimals | the range of calculations (32,768 bits) |
| Unit exponents | 64 written, 1,024 derived | 1,024 for both |
| Text in a spec | 1,024 bytes | no separate limit |
| Names | 128 (spec) or 256 (data, rule) bytes | 256 characters for all |

- The exponent bounds 2^31 (data format) and 2^40 (proofs) stay internal.
- Done when: each rule has tests at and just above its limit, and the documentation matches.

## 6. Clean up what remains

- Proofs: merge the surplus exact copies (335 on 2026-12-19, 3,442 lines). Check the definitions whose
  names appear nowhere else (567, 5,711 lines); delete only those that Lean builds without.
- Rust: remove the old defaults (`ResourceLimits::default`), so that tests and users get the same
  limits. Report the tests that relied on them; do not change them quietly. Make the 10 MB MCP limit
  (`MAX_REQUEST_BYTES`, `cli/src/mcp/server.rs`) a setting with 10 MB as default. Give each
  machine-room margin (1/8, 1/16, 1/64, 1/128) one named definition with its reason; merge only where
  nothing is weakened.
- Outside the repository: move what is still needed from the notes that the archived plan refers to
  (`3c7c419b/...`) into the repository and remove those references.
- Done when: no unused limit or exact duplicate proof is left, and the Lean build passes.

## 7. Final check and report

- Search again for limits, dead files and duplicates. Run the full gate and the axiom check once.
  Bring `VERIFIED.md` up to date.
- The report names: every remaining limit and its reason; every change to the specification; why each
  of the 74 removed tests could go; every test that still fails; that the title of commit `5c53f014`
  claimed too much (`queryWork` and `mustWork` were open).

## Progress

- **Step 1** (2026-12-20): done. The web servers of the CLI had a limit that was not written down: the
  web library refuses a request body above 2 MB, so the 10 MB of `MAX_REQUEST_BYTES` is reached on
  stdin only. It is documented; step 6 settles it.
- **Step 3** (2026-12-20): done. 428 files deleted. 1,312 are left, all used by the final theorems, and
  `cargo run -p xtask -- verified` passes.
- **Step 4** (2026-12-20): done. `partRoom` is no longer part of `Program.Counted`. The room of the
  machine is a premise (`ExprRoom`), which on 64 bits follows from the counts; the Rust checks it for
  each rule. `EXPRESSION_LIMIT` is 2^32 on every machine. The count stays the expanded one
  (`UNNUMBERED`): the data format holds one source range for each occurrence
  (`Declaration.occurrences`), and the annotations of the specification are trees with one piece of
  evidence for each occurrence (`Annotations.spotNodes`). The full Lean build passes.
- **Step 5** (2026-12-20): done. Number literals have the range of calculations
  (`engine/src/compiler/decimal_number.rs`), unit exponents go to 1,024, every name to 256 characters, and
  text in a spec has no limit of its own. Each limit has tests at and just above it, and the
  documentation matches.
- **Step 6** (2026-12-20): done. Proofs: what the final theorems do not use and the second copies of a
  statement are gone, 348,586 lines in 1,312 files became 329,025 in 1,284. What still has the same
  statement twice is a final statement or an interface that forwards to its proof (8). What the final
  theorems do not use but stays is named by a macro, by another proof or by a `simp` list, or is cited
  in the Rust. Rust: `ResourceLimits::default` is gone. `--max-request-bytes` (10 MB by default) sets the
  size of a request of `lemma mcp` and `lemma server`. The margins of the machine have one definition
  each (`Specification/Link/Numbers.lean`). The archived plan no longer refers to notes outside the
  repository.
- **Step 7** (2026-12-20): done. `cargo run -p xtask -- verified` passes: 311 reports, only the three
  axioms of Lean. The steps of the gate pass, without fuzz and coverage, except for the tests of the
  loading time: 4,880 tests run, 4,877 pass. `load_wide_5000_under_bound` takes 33 s alone, above its
  bound of 21 s. `load_deep_5000_under_bound` (4 s, bound 6 s) and
  `load_nested_catalog_scales_with_unique_rows` (6 s, bound 11 s) pass alone and fail in the full run.
