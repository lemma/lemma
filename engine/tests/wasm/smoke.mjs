import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { parseArgs } from "node:util";

function cargo(command, ...args) {
  return execFileSync(
    "cargo",
    [command, "--locked", "-p", "lemma-wasm-smoke", ...args],
    { cwd: new URL(".", import.meta.url), stdio: ["ignore", "pipe", "inherit"] },
  );
}

const { values } = parseArgs({ options: { release: { type: "boolean" } } });
const build = cargo(
  "build",
  "--target", "wasm32-unknown-unknown",
  "--lib",
  ...(values.release ? ["--release"] : []),
  "--message-format=json-render-diagnostics",
);
const artifacts = build.toString().trim().split("\n").map(line => JSON.parse(line))
  .filter(event => event.reason === "compiler-artifact");
const engine = artifacts.find(event => event.target.name === "lemma_engine");
assert.deepEqual(engine.features.toSorted(), ["core", "runtime"]);
const library = artifacts.find(event => event.target.name === "lemma_wasm_smoke");
const file = library.filenames.find(name => name.endsWith(".wasm"));
const { instance } = await WebAssembly.instantiate(readFileSync(file));
const { memory, artifact_buffer, run_smoke } = instance.exports;
for (const large of [false, true]) {
  const args = large ? ["--large"] : [];
  const bytes = cargo("run", "--features", "compiler", "--bin", "compile-smoke", "--", ...args);
  const address = artifact_buffer(bytes.length);
  new Uint8Array(memory.buffer, address, bytes.length).set(bytes);
  run_smoke(large);
}
console.log("Native and wasm32 payroll evaluation, explanations, query and must passed.");
