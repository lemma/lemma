---
nav_title: Core benchmarks
parent: Reference
nav_order: 65
---

# Core evaluation benchmarks

These measurements cover shipping, pricing and order processing. Each evaluation starts with a loaded plan, builds the request from inline inputs and reads the terminal rule. Planning and explanation costs are reported separately.

## Prepared evaluation on 29 December 2026

On these three exact-rational workloads, Lemma and hand-written Python had comparable latency. Lemma took about 5% less time for pricing, 13% more for shipping and 18% more for order processing. All 60 rule outputs agreed.

| Workload | Lemma | Python |
| --- | ---: | ---: |
| Shipping | 7.40 µs | 6.54 µs |
| Pricing | 19.71 µs | 20.77 µs |
| Order processing | 43.34 µs | 36.60 µs |

Each figure is the median of seven run medians on logical CPU 6, with 100 warmups and 10,000 individually timed calls per run. The two implementations alternated which ran first. Lemma used the optimized benchmark build of the working tree based on `17fcd63a`. Both sides constructed inputs inside the timed call. Lemma evaluated all root members and read the terminal result. Python computed the terminal rule’s dependencies.

### Public dependency queries

These timings include evaluation with a prepared plan and reading both `open()` and `known()` on the terminal result. The growth benchmark checks the result after timing. The 10,000-item column gives the median of three runs. The smaller sizes each had one run.

| Workload | 1,000 items | 2,000 items | 10,000 items |
| --- | ---: | ---: | ---: |
| Invoice total | 32 ms | 60 ms | 363 ms |
| Recursive component chain | 55 ms | 112 ms | 580 ms |
| Rate lookup | 67 ms | 139 ms | 741 ms |
| Missing rate key | 63 ms | 131 ms | 778 ms |

## Detailed measurements from 14 December 2026

The remaining sections describe the earlier run, including its own latency baseline for the explanation comparison.

### Evaluation latency

Times are in microseconds per request. Core evaluates all root members. Python computes the dependencies of the terminal rule. Both use exact rational arithmetic for these fixtures. A Python / Core ratio below 1 means Python took less time.

| Spec | Terminal rule | Core median (µs) | Core std dev (µs) | Python median (µs) | Python std dev (µs) | Python / Core |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `bench_shipping` | `total` | 8.52 | 0.16 | 6.61 | 4.15 | 0.776 |
| `bench_pricing` | `total` | 22.43 | 0.29 | 20.26 | 8.20 | 0.903 |
| `bench_order_pipeline` | `grand_total` | 49.88 | 1.19 | 35.87 | 12.25 | 0.719 |

## Explanation latency

The `evaluate_explain` benchmark calls `evaluate` and then `answer.explain` for the terminal rule. The multiplier compares the combined median with evaluation alone.

| Spec | Evaluate (µs) | Evaluate and explain (µs) | Multiplier |
| --- | ---: | ---: | ---: |
| `bench_shipping` | 8.52 | 19.64 | 2.31× |
| `bench_pricing` | 22.43 | 53.14 | 2.37× |
| `bench_order_pipeline` | 49.88 | 122.90 | 2.46× |

## Bytes allocated per evaluation

Each row gives the mean per call over 1,000 iterations after 100 warmups. Bytes measure cumulative heap allocation, including growth. Peak live memory and stack space are separate metrics.

| Spec | Iterations | Allocations/eval | Bytes allocated/eval | Reallocations/eval |
|------|-----------:|-----------------:|---------------------:|-------------------:|
| bench_shipping | 1000 | 78.00 | 10954 | 16.00 |
| bench_pricing | 1000 | 170.00 | 26953 | 26.00 |
| bench_order_pipeline | 1000 | 349.00 | 55425 | 48.00 |

### Evaluation and explanation

| Spec | Iterations | Allocations/evaluate_explain | Bytes allocated/evaluate_explain | Reallocations/evaluate_explain |
|------|-----------:|-----------------:|---------------------:|-------------------:|
| bench_shipping | 1000 | 165.00 | 28762 | 72.00 |
| bench_pricing | 1000 | 371.00 | 65833 | 101.00 |
| bench_order_pipeline | 1000 | 712.00 | 133425 | 158.00 |

## Compilation

The default path compiles the source into an artifact and loads it. The direct path uses `compile_plan` to prepare an execution plan in one call. Median times are in milliseconds and standard deviations are in microseconds.

| Spec | Compile and load (ms) | Std dev (µs) | Direct plan (ms) | Std dev (µs) |
| --- | ---: | ---: | ---: | ---: |
| `bench_shipping` | 0.573 | 52.19 | 0.347 | 4.33 |
| `bench_pricing` | 1.317 | 17.47 | 0.793 | 19.20 |
| `bench_order_pipeline` | 3.272 | 52.34 | 1.944 | 58.62 |

### Bytes allocated per compile and load

The allocation benchmark measures 50 fresh compiles per spec after five warmups.

| Spec | Iterations | Allocations/plan | Bytes allocated/plan | Reallocations/plan |
|------|-----------:|-----------------:|---------------------:|-------------------:|
| bench_shipping | 50 | 5741.00 | 1144203 | 1427.00 |
| bench_pricing | 50 | 14407.00 | 3000303 | 3069.00 |
| bench_order_pipeline | 50 | 30988.00 | 8122751 | 7640.00 |

## Planning across imports

Run `nix develop -c cargo bench -p lemma-engine --bench planning` to measure planning from parsed sources. Each iteration builds fresh plans, including Core's resource checks. Parsing, file I/O and evaluation are outside the timed loop.

| Case | Work timed |
| --- | --- |
| `standard_import` | Plan a radio spec that imports `lemma std` for frequency units. |
| `keyed_catalog` | Plan a seven-row catalog with a two-field key and a lookup. |
| `nested_imports` | Plan a subscription that reads the selected radio through a network and its catalog. |
| `workspace` | Run `Engine::validate` across all four specs, as `lemma specs` does before listing dependencies. |

For a local comparison, append `-- --save-baseline before` to the command before changing the planner, then append `-- --baseline before` after the change.

## Numerical accuracy

All 60 rule outputs matched the [Python reference implementations](https://github.com/lemma/lemma/tree/8ac8fa88aee0d5f49a07a465ac948307cf486c06/engine/benches/python/business_rules). The untimed check compared rule names and values, using exact signed numerators and denominators for numbers and ratios.

## Methodology

- The selection instant is `2026-01-01T00:00:00Z`. The plan allows 5,000 steps and five rows.
- Core constructs typed inputs and resolves their keys inside each timed iteration. The terminal label is resolved once before timing.
- Criterion measured 50 samples per operation with a one-second warmup and a five-second measurement target. The tables report medians and sample standard deviations.
- The Python harness imports each module once and times inline inputs, `build_inputs` and `compute_terminal` with garbage collection disabled. It uses 100 warmups and 10,000 measured iterations.
- The allocation benchmark uses `stats_alloc` in a separate run. Source and input file I/O are outside the timed loops.

## Environment

- Generated 2026-12-14 11:02 UTC
- Linux 7.2.15-1-omarchy x86_64
- Intel Core i9-9900K at 3.60 GHz, pinned to logical CPU 2
- Workspace based on `8ac8fa88aee0d5f49a07a465ac948307cf486c06` with uncommitted evaluation optimizations
- Rust 1.92.0 (ded5c06cf), LLVM 21.1.3, optimized bench profile
- Python 3.14.10

## Reproduce the measurements

Run from the repository root with the same working tree.

```sh
nix develop
taskset -c 2 cargo bench -p lemma-engine --bench evaluate -- --noplot --sample-size 50 --measurement-time 5 --warm-up-time 1 --nresamples 10000
taskset -c 2 cargo bench -p lemma-engine --bench memory
taskset -c 2 python3 -B engine/benches/python/benchmark.py
```

## Inputs

### `bench_shipping`

[Spec source](https://github.com/lemma/lemma/blob/8ac8fa88aee0d5f49a07a465ac948307cf486c06/compiler/benches/specs/shipping.lemma)

| Field | Value |
|---|---|
| `weight` | `3` |
| `destination` | `domestic` |
| `is_member` | `false` |

### `bench_pricing`

[Spec source](https://github.com/lemma/lemma/blob/8ac8fa88aee0d5f49a07a465ac948307cf486c06/compiler/benches/specs/pricing.lemma)

| Field | Value |
|---|---|
| `product_type` | `premium` |
| `quantity` | `25` |
| `unit_price` | `100` |
| `coupon_percent` | `5` |
| `loyalty_years` | `2` |
| `is_member` | `true` |
| `is_loyalty` | `true` |
| `is_tax_exempt` | `false` |

### `bench_order_pipeline`

[Spec source](https://github.com/lemma/lemma/blob/8ac8fa88aee0d5f49a07a465ac948307cf486c06/compiler/benches/specs/order_pipeline.lemma)

| Field | Value |
|---|---|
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
