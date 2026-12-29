---
nav_title: Engine benchmarks
parent: Reference
nav_order: 60
---

# Engine evaluation benchmarks

Numbers are produced by `cargo benchmarks engine`. Hand-written Lemma specs and hand-written Python ports of the same business rules are measured on identical inline inputs.

## Methodology

- Hand-written Lemma specs vs hand-written Python ports of the same rules, on identical inline inputs.
- Lemma compiles the source and loads the resulting artifact once per fixture. Each timed request constructs its inputs, runs `ExecutionPlan::evaluate` and reads the terminal rule. Shipping and pricing use `total`. The order pipeline uses `grand_total`.
- Python: import module once before measurement; timed loop = inline input literals + `build_inputs(raw)` + `compute_terminal(inputs)`. `compute_terminal` evaluates only the terminal rule's dependency closure, using the same terminal rule.
- Literal constants are parsed once: Lemma at plan time, Python at import time (module-level `Fraction` constants). Rounding number types (`Decimal`, `float`) are out of scope; the comparison is exact arithmetic vs exact arithmetic.
- No disk I/O, no JSON input sidecars, no pre-built input maps outside the timed loop.
- Effective pinned to `2026-01-01T00:00:00Z` on the Lemma side; Python rules carry no temporal logic.
- Latency: Criterion (3s warmup, 30s measurement) for Lemma; 100 warmup + 10_000 measured `time.perf_counter_ns()` samples with `gc.disable()` bracketing for Python. Median and standard deviation reported.
- Numerical precision: a separate untimed pass compares all rule outputs. Lemma's `outputs` bench evaluates every local rule with explanations; Python's `compute(inputs)` returns a full `Outputs` dataclass. Both sides use exact rational arithmetic (`RationalInteger` / `fractions.Fraction`) and commit to decimal strings at the output boundary. The accuracy table compares both sides via `rust_decimal::Decimal` (28-digit precision).
- Memory: `stats_alloc` over 100 warmup + 1_000 measured eval-only `evaluate` calls per fixture (`cargo bench -p lemma-engine --bench memory`). Engine loaded once per fixture; each iteration wraps inline inputs + `ExecutionPlan::evaluate` in a fresh region. Plan memory: same bench, 5 warmup + 50 measured compiles (source compilation and artifact loading) per fixture, each in a fresh region.

## Environment

- Host: `Linux 7.2.15-1-omarchy x86_64`
- Lemma git SHA: `adae559ceb5b3b5b94be0e7e4c2111ef62d0abf0`
- Generated (UTC): `2026-12-29T22:49:48Z`
- Python: `Python 3.14.10`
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

## Compile and load

One-time cost per spec load. Not included in the Python/Lemma latency ratio; amortized across requests in production.

| Spec | Median | Std dev |
|------|-------:|--------:|
| `bench_shipping` | 244.75 us | 6.79 us |
| `bench_pricing` | 541.65 us | 6.92 us |
| `bench_order_pipeline` | 1.192 ms | 14.91 us |

## Latency

| Spec | Terminal rule | Lemma median | Lemma std dev | Python median | Python iter | Python std dev | Python / Lemma |
|------|---------------|-------------:|--------------:|--------------:|------------:|---------------:|---------------:|
| `bench_shipping` | `total` | 7.21 us | 169 ns | 6.33 us | 10000 | 1.01 us | 0.8774 |
| `bench_pricing` | `total` | 19.27 us | 432 ns | 20.00 us | 10000 | 1.70 us | 1.038 |
| `bench_order_pipeline` | `grand_total` | 41.96 us | 811 ns | 35.48 us | 10000 | 3.70 us | 0.8454 |

## Explain latency (`evaluate_explain`)

Same fixtures and terminal rules as the latency table, with `Answer::explain` on the terminal rule. Ratio is explain median divided by `evaluate` median on the same machine run.

| Spec | Terminal rule | `evaluate` median | `evaluate_explain` median | Explain / `evaluate` |
|------|---------------|------------------:|--------------------------:|---------------------:|
| `bench_shipping` | `total` | 7.21 us | 15.93 us | 2.210 |
| `bench_pricing` | `total` | 19.27 us | 43.23 us | 2.243 |
| `bench_order_pipeline` | `grand_total` | 41.96 us | 100.34 us | 2.391 |

## Memory (per `evaluate` call)

| Spec | Iterations | Allocations/eval | Bytes allocated/eval | Reallocations/eval |
|------|-----------:|-----------------:|---------------------:|-------------------:|
| `bench_shipping` | 1000 | 35.00 | 9234 | 10.00 |
| `bench_pricing` | 1000 | 72.00 | 22033 | 18.00 |
| `bench_order_pipeline` | 1000 | 118.00 | 44329 | 25.00 |

## Memory with an explanation

| Spec | Iterations | Allocations/evaluate_explain | Bytes allocated/evaluate_explain | Reallocations/evaluate_explain |
|------|-----------:|-----------------:|---------------------:|-------------------:|
| `bench_shipping` | 1000 | 80.00 | 20578 | 23.00 |
| `bench_pricing` | 1000 | 178.00 | 47929 | 35.00 |
| `bench_order_pipeline` | 1000 | 297.00 | 94209 | 47.00 |


## Memory per compile and load

| Spec | Iterations | Allocations/plan | Bytes allocated/plan | Reallocations/plan |
|------|-----------:|-----------------:|---------------------:|-------------------:|
| `bench_shipping` | 50 | 1343.00 | 217052 | 192.00 |
| `bench_pricing` | 50 | 3111.00 | 526240 | 388.00 |
| `bench_order_pipeline` | 50 | 7081.00 | 1179312 | 827.00 |

## Numerical accuracy

60 rule outputs compared across the three fixtures; 0 deviations.

## Python implementation

Hand-written ports of the three Lemma specs live in [`engine/benches/python/business_rules`](https://github.com/lemma/lemma/tree/adae559ceb5b3b5b94be0e7e4c2111ef62d0abf0/engine/benches/python/business_rules). Each module exports `Inputs`, `Outputs`, `TERMINAL_RULE`, `build_inputs(raw)`, `compute_terminal(inputs)`, and `compute(inputs)`. Standard library only (`fractions`, `dataclasses`, `importlib`, `time`, `gc`, `pathlib`, `statistics`). The Python benchmark harness is [`engine/benches/python/benchmark.py`](https://github.com/lemma/lemma/blob/adae559ceb5b3b5b94be0e7e4c2111ef62d0abf0/engine/benches/python/benchmark.py).

## Inputs

All fixtures share `effective = 2026-01-01T00:00:00Z`. Input values are inline string literals built inside every timed iteration on both sides.

### `bench_shipping`

Lemma source: [`engine/benches/specs/shipping.lemma`](https://github.com/lemma/lemma/blob/adae559ceb5b3b5b94be0e7e4c2111ef62d0abf0/engine/benches/specs/shipping.lemma). Python module: `business_rules.shipping`.

| Field | Value |
|-------|-------|
| `weight` | `3` |
| `destination` | `domestic` |
| `is_member` | `false` |

### `bench_pricing`

Lemma source: [`engine/benches/specs/pricing.lemma`](https://github.com/lemma/lemma/blob/adae559ceb5b3b5b94be0e7e4c2111ef62d0abf0/engine/benches/specs/pricing.lemma). Python module: `business_rules.pricing`.

| Field | Value |
|-------|-------|
| `product_type` | `premium` |
| `quantity` | `25` |
| `unit_price` | `100` |
| `coupon_percent` | `5` |
| `loyalty_years` | `2` |
| `is_member` | `true` |
| `is_loyalty` | `true` |
| `is_tax_exempt` | `false` |

### `bench_order_pipeline`

Lemma source: [`engine/benches/specs/order_pipeline.lemma`](https://github.com/lemma/lemma/blob/adae559ceb5b3b5b94be0e7e4c2111ef62d0abf0/engine/benches/specs/order_pipeline.lemma). Python module: `business_rules.order_pipeline`.

| Field | Value |
|-------|-------|
| `customer_tier` | `gold` |
| `payment_method` | `credit` |
| `shipping_zone` | `national` |
| `quantity` | `12` |
| `unit_price` | `85` |
| `package_weight` | `3.5` |
| `delivery_distance` | `180` |
| `loyalty_points` | `6500` |
| `coupon_percent` | `10` |
| `is_fragile` | `true` |
| `is_express` | `true` |
| `is_hazardous` | `false` |
| `is_gift` | `false` |
| `is_first_time` | `false` |

