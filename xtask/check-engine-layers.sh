#!/usr/bin/env bash
# Run from the workspace root inside nix develop.
set -euo pipefail

version=$(cargo metadata --format-version 1 --no-deps | python3 -c '
import json, sys
public = {p["name"]: p["version"] for p in json.load(sys.stdin)["packages"] if p["publish"] != []}
if set(public) != {"lemma", "lemma-engine"} or len(set(public.values())) != 1:
    sys.exit(f"Expected matching engine and CLI releases, got {public}")
print(public["lemma-engine"])')
case "$#" in
    0) cargo package --locked --allow-dirty -p lemma-engine ;;
    1) [[ "$1" == "--use-packaged" ]] || exit 2 ;;
    *) exit 2 ;;
esac
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
tar -xzf "target/package/lemma-engine-$version.crate" -C "$scratch"
consumers="$PWD/xtask/engine-layers"
cd "$scratch"
export CARGO_TARGET_DIR="$scratch/target"
for layer in compiler runtime core; do
    case "$layer" in
        compiler) sample=compile_tax; options="" ;;
        runtime) sample=run_tax; options=', default-features = false, features = ["runtime"]' ;;
        core) sample=core_tax; options=', default-features = false, features = ["core"]' ;;
    esac
    mkdir -p "$layer/src"
    cp "$consumers/$sample.rs" "$layer/src/main.rs"
    cat > "$layer/Cargo.toml" <<MANIFEST
[workspace]
[package]
name = "$sample"
version = "0.1.0"
edition = "2021"
[dependencies]
lemma-engine = { path = "../lemma-engine-$version"$options }
[profile.release]
overflow-checks = true
strip = "symbols"
MANIFEST
    cargo build --manifest-path "$layer/Cargo.toml" --release
    cargo tree --manifest-path "$layer/Cargo.toml" --locked -p lemma-engine -e normal --prefix none --format '{p}' |
        sed -E 's/ \(\*\)$//' | tail -n +2 | sort -u > "$layer/dependencies"
    if [[ $layer == core && -s $layer/dependencies ]]; then
        cat "$layer/dependencies" >&2
        exit 1
    fi
    if [[ $layer == runtime ]] && grep -E '^(rust_decimal|clap|tokio) ' "$layer/dependencies"; then
        exit 1
    fi
    binary="$CARGO_TARGET_DIR/release/$sample"
    "$binary" "$scratch/tax.artifact" > "$layer/result"
    printf '%s: %d external dependencies, %d release bytes\n' "$layer" "$(wc -l < "$layer/dependencies")" "$(wc -c < "$binary")"
done
diff -u compiler/result runtime/result
diff -u compiler/result core/result
