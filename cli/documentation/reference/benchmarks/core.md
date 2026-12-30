---
nav_title: Core benchmarks
parent: Reference
nav_order: 65
---

# Core evaluation benchmarks

These measurements cover shipping, pricing and order processing. Each evaluation starts with a loaded plan, builds the request from inline inputs and reads the terminal rule. Planning and explanation costs are reported separately.

## Prepared evaluation

Both sides construct inputs inside the timed call. Lemma evaluates all root properties and reads the terminal rule. Python computes the dependencies of that rule. Both use exact rational arithmetic for these fixtures. A Python / Lemma ratio below 1 means Python took less time.

| Spec | Terminal rule | Lemma median | Lemma std dev | Python median | Python iter | Python std dev | Python / Lemma |
|------|---------------|-------------:|--------------:|--------------:|------------:|---------------:|---------------:|
| `bench_shipping` | `total` | 7.21 µs | 169 ns | 6.33 µs | 10000 | 1.01 µs | 0.8774 |
| `bench_pricing` | `total` | 19.27 µs | 432 ns | 20.00 µs | 10000 | 1.70 µs | 1.038 |
| `bench_order_pipeline` | `grand_total` | 41.96 µs | 811 ns | 35.48 µs | 10000 | 3.70 µs | 0.8454 |

All 60 rule outputs matched the [Python implementations](https://github.com/lemma/lemma/tree/adae559ceb5b3b5b94be0e7e4c2111ef62d0abf0/engine/benches/python/business_rules) in a separate comparison of the reported values.

## Explanation latency

Same fixtures and terminal rules as the latency table, with `Answer::explain` on the terminal rule. Ratio is explain median divided by `evaluate` median on the same machine run.

| Spec | Terminal rule | `evaluate` median | `evaluate_explain` median | Explain / `evaluate` |
|------|---------------|------------------:|--------------------------:|---------------------:|
| `bench_shipping` | `total` | 7.21 µs | 15.93 µs | 2.210 |
| `bench_pricing` | `total` | 19.27 µs | 43.23 µs | 2.243 |
| `bench_order_pipeline` | `grand_total` | 41.96 µs | 100.34 µs | 2.391 |

## Public dependency queries

Each measurement includes evaluation with a prepared plan and reading both `open()` and `known()` on the terminal result. The growth benchmark checks the result after timing. Each cell gives the median of three separate processes.

| Workload | 1,000 items | 2,000 items | 10,000 items |
| --- | ---: | ---: | ---: |
| Invoice total | 27.3 ms | 54.4 ms | 313.2 ms |
| Recursive component chain | 46.4 ms | 92.3 ms | 516.1 ms |
| Rate lookup | 53.9 ms | 110.5 ms | 637.7 ms |
| Missing rate key | 55.2 ms | 112.9 ms | 682.9 ms |

## Compilation

Compile and load creates a portable artifact and loads it. Direct planning uses `compile_plan` to prepare an execution plan in one call. Times are in microseconds.

| Spec | Compile and load | Std dev | Direct plan | Std dev |
| --- | ---: | ---: | ---: | ---: |
| `bench_shipping` | 244.75 | 6.79 | 206.10 | 5.04 |
| `bench_pricing` | 541.65 | 6.92 | 453.16 | 7.43 |
| `bench_order_pipeline` | 1191.81 | 14.91 | 1004.52 | 42.72 |

## Planning across imports

The [radio network](https://github.com/lemma/lemma/blob/adae559ceb5b3b5b94be0e7e4c2111ef62d0abf0/engine/benches/specs/radio_network.lemma) imports standard units and uses a seven-row catalog with a two-field key. Cold measurements use freshly parsed sources. Warm measurements reuse a validated engine. Both exclude parsing and file I/O. The workspace case validates all four specs.

| Case | Cold median | Warm median |
| --- | ---: | ---: |
| `standard_import` | 2299.222 µs | 0.091 µs |
| `keyed_catalog` | 4900.910 µs | 0.085 µs |
| `nested_imports` | 5277.872 µs | 0.094 µs |
| `workspace` | 17335.211 µs | 0.010 µs |

## Heap allocations

The tables show mean counts and cumulative allocated bytes per call, including growth. Evaluation uses 100 warmups and 1,000 measured iterations. Compilation uses 5 warmups and 50 measured iterations.

### Evaluation

| Spec | Iterations | Allocations/eval | Bytes allocated/eval | Reallocations/eval |
|------|-----------:|-----------------:|---------------------:|-------------------:|
| `bench_shipping` | 1000 | 35.00 | 9234 | 10.00 |
| `bench_pricing` | 1000 | 72.00 | 22033 | 18.00 |
| `bench_order_pipeline` | 1000 | 118.00 | 44329 | 25.00 |

### Evaluation and explanation

| Spec | Iterations | Allocations/evaluate_explain | Bytes allocated/evaluate_explain | Reallocations/evaluate_explain |
|------|-----------:|-----------------:|---------------------:|-------------------:|
| `bench_shipping` | 1000 | 80.00 | 20578 | 23.00 |
| `bench_pricing` | 1000 | 178.00 | 47929 | 35.00 |
| `bench_order_pipeline` | 1000 | 297.00 | 94209 | 47.00 |

### Compile and load

| Spec | Iterations | Allocations/plan | Bytes allocated/plan | Reallocations/plan |
|------|-----------:|-----------------:|---------------------:|-------------------:|
| `bench_shipping` | 50 | 1343.00 | 217052 | 192.00 |
| `bench_pricing` | 50 | 3111.00 | 526240 | 388.00 |
| `bench_order_pipeline` | 50 | 7081.00 | 1179312 | 827.00 |

## Methodology

The [Engine report](engine.md) records the machine, commit, toolchain and Python harness for this run. Criterion used 100 samples with a 3-second warmup and a 30-second measurement target for each evaluation and compilation case. Planning across imports used 10 samples with a 1-second warmup and a 20-second target.

Run from the repository root. Repeat each growth case three times.

```sh
nix develop
cargo benchmarks engine
cargo bench -p lemma-engine --bench planning -- '^planning/(warm_)?(standard_import|keyed_catalog|nested_imports|workspace)$'
for n in 1000 2000 10000; do
  for workload in invoice_total component_chain rate_lookup missing_rate_key; do
    for trial in 1 2 3; do
      cargo bench -p lemma-engine --bench growth -- --measure-one "$workload" "$n" public_query
    done
  done
done
```

## Inputs

### `bench_shipping`

[Spec source](https://github.com/lemma/lemma/blob/adae559ceb5b3b5b94be0e7e4c2111ef62d0abf0/engine/benches/specs/shipping.lemma)

| Field | Value |
|---|---|
| `weight` | `3` |
| `destination` | `domestic` |
| `is_member` | `false` |

### `bench_pricing`

[Spec source](https://github.com/lemma/lemma/blob/adae559ceb5b3b5b94be0e7e4c2111ef62d0abf0/engine/benches/specs/pricing.lemma)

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

[Spec source](https://github.com/lemma/lemma/blob/adae559ceb5b3b5b94be0e7e4c2111ef62d0abf0/engine/benches/specs/order_pipeline.lemma)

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
