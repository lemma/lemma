---
nav_title: CLI benchmarks
parent: Reference
nav_order: 50
---

# CLI benchmarks

Numbers are produced by `cargo benchmarks cli`. Measures the `lemma` binary and in-process engine wrappers used by the CLI.

## Methodology

### HTTP evaluate (`http_evaluate`)

- Spawns `lemma server --path cli/documentation/mcp/examples` on `127.0.0.1:19877` once per Criterion group.
- Each iteration: blocking `reqwest` POST with `application/x-www-form-urlencoded` body (coffee order, library fees, Dutch net salary) or GET for show-only retrieval.
- Examples loaded from [`cli/documentation/mcp/examples`](https://github.com/lemma/lemma/tree/adae559ceb5b3b5b94be0e7e4c2111ef62d0abf0/cli/documentation/mcp/examples).
- Latency: Criterion (3s warmup, 10s measurement for evaluate group, 5s for show). Median and standard deviation reported.

### Engine profile (`engine_profile`)

- In-process: loads all `.lemma` files from `cli/documentation/mcp/examples` into one `Engine`.
- Fixture: Dutch net salary (`net_salary`) with `gross_salary=5000 eur`, `pay_period=month`, `income_source=employment`, `pension_contribution=150 eur`, `payroll_tax_credit=true`; the plan selects the version active at `2026`.
- Breakdown benches isolate all rules, a single rule, and JSON serialization paths.
- Latency: Criterion (3s warmup, 5s measurement). Median and standard deviation reported.

## Environment

- Host: `Linux 7.2.15-1-omarchy x86_64`
- Lemma git SHA: `adae559ceb5b3b5b94be0e7e4c2111ef62d0abf0`
- Generated (UTC): `2026-12-29T22:53:47Z`
- Rustc:

```
rustc 1.92.0 (ded5c06cf 2025-12-08)
binary: rustc
commit-hash: ded5c06cf21d2b93bffd5d884aa6e96934ee4234
commit-date: 2025-12-08
host: x86_64-unknown-linux-gnu
release: 1.92.0
LLVM version: 21.1.3
```

## HTTP evaluate latency

| Case | Median | Std dev |
|------|-------:|--------:|
| POST `/coffee_order` | 1.861 ms | 598.38 us |
| POST `/library_fees` | 2.345 ms | 44.11 us |
| POST `/net_salary` | 7.234 ms | 2.405 ms |
| GET `/net_salary` (show only) | 507.50 us | 118.75 us |

## Engine profile latency (Dutch net salary)

| Case | Median | Std dev |
|------|-------:|--------:|
| All rule values on a prepared plan | 79.97 us | 2.82 us |
| Single-rule evaluate (`periods_per_year`) | 12.59 us | 854 ns |
| Envelope JSON serialize | 236.20 us | 4.03 us |
| Raw response JSON serialize | 13.64 us | 233 ns |

