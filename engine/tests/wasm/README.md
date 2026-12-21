# Native and WebAssembly runtime tests

Run `node engine/tests/wasm/smoke.mjs` from the workspace root in the Nix shell. Add `--release` to check the optimized WebAssembly module. The test compiles an artifact natively and loads the same bytes in a runtime-only WebAssembly module. Both hosts check repeated rows, counts above the 32-bit index range, explanations, dependency graphs, mandatory keys, repeated requests and the calculation clock one microsecond before, at and after a deadline.
