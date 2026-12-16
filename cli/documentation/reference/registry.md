---
nav_title: LemmaBase
nav_order: 30
---

# LemmaBase

A repository qualified with `@`, such as `@iso/countries`, identifies a LemmaBase repository. The CLI and SDKs use [the same registry address and bundle checks](../../../cli/src/deps.rs). They download source from `https://lemmabase.com` and reject bundles that declare a different repository.

## Resolve first, then load

The engine performs no network I/O. Load the required sources before planning. Missing references are reported when the engine plans the selected spec.

- Run `lemma install --all` or `lemma install @iso/countries` to populate `lemma_deps/`. Commit that directory to pin the source used by the workspace.
- In the JavaScript and Elixir SDKs, call `install` to download a bundle. Pass its returned ID and source to `load`.
- In Rust, supply the source to `Engine::load_in`. The repository argument identifies unnamed sections. The document label identifies the source for diagnostics and replacement.

```rust
use lemma_engine::Engine;

fn load_rates(engine: &mut Engine, source: &str) -> Result<(), lemma_engine::Error> {
    engine.load_in("@acme/finance", ("rates.lemma", source))
}
```

## Per-host transports

| Host | Socket | Corporate configuration |
|------|--------|-------------------------|
| CLI | reqwest (`rustls` + `system-proxy`) | `HTTPS_PROXY` / `HTTP_PROXY` / `NO_PROXY`, OS trust store |
| npm | host `fetch` (wasm binding) | browser settings; Node `NODE_EXTRA_CA_CERTS`, undici dispatchers |
| Hex | `Lemma.Transport.get/2` (Req) or injected fun | application Req / Finch / cert config |
| LSP | no fetch; hover uses `navigation_url` | n/a |

## Bundle requirements

A bundle is Lemma source. It may omit its repository declaration or declare the requested repository, for example `repo @iso/countries`.

Within a bundle, spec names are ordinary identifiers, such as `spec billing`. Import a spec across repositories with `uses rates: @acme/finance rates`. An unqualified import such as `uses x: rates` resolves inside the current repository. Local repository declarations omit the `@`, as in `repo finance`.
