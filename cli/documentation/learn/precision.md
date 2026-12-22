---
nav_title: Numeric precision
nav_order: 70
---

# Numeric precision

Lemma stores and computes numbers as exact rationals. This chapter explains how that works, where decimal appears, and what Spec authors and API clients need to know.

## How Lemma handles numbers

Lemma uses three layers:

1. **Compute (ℚ):** magnitudes stored as exact rationals (`BigInt` numerator/denominator of at most 32,768 bits each). Arithmetic, comparisons, and unit conversions run in ℚ. No per-step decimal rounding.
2. **Boundary (decimal):** a single conversion to decimal text where a number leaves Lemma: API/JSON output and show.
3. **Output (decimal string):** API responses send magnitudes as JSON strings (`"37"`, `"99.50"`), never JSON number literals.

```
spec → parse (decimal text → ℚ) → plan → evaluate (ℚ) → decimal string
```

An input number is exact, however many digits it has within the [limits](#limits). An output number is written in full when its decimals end, and otherwise rounded to 28 decimal digits. The exact fraction is in the response too, as a numerator and a denominator.

## Limits

| Layer | Constraint |
|-------|------------|
| Numbers in specs and in input | The same as calculated numbers: every integer of up to 9,864 digits, and up to 9,864 digits after the decimal point |
| Calculated numbers (ℚ) | Numerator and denominator of every operator result at most 32,768 bits each (up to 9,865 decimal digits) |

A result may be used as input again. It is rounded only when it is written as a decimal, never while calculating.

The result of every operator (`+`, `-`, `*`, `/`, `mod`, `^` on numbers, ratios and quantities) is checked against the 32,768-bit limit. A result beyond it is a violation: "The result exceeds the exact arithmetic limit." With `data base: number` bound to `2`, `base ^ 32767` (32,768 bits) evaluates exactly and `base ^ 32768` is a violation. A power whose result provably exceeds the limit is refused before it is computed, so `2 ^ years` with a huge `years` fails immediately. A constant expression that exceeds the limit is an error when planning, like `1 / 0`.

JSON/API output never emits fraction strings (`"37/47"`) or scientific notation.

## Display vs API output

The CLI and the API write the same decimal strings. A large result is written in full.

## Exact paths

These stay in ℚ end-to-end (no mid-pipeline decimal):

- `+`, `-`, `*`, `/` on numbers, ratios, quantities, and `mod` on numbers
- Unit conversion (`as <unit>`): `magnitude × from_factor ÷ to_factor`
- Comparisons
- Integer powers whose result stays within the 32,768-bit limit; rational powers when the result is exact (e.g. `4 ^ 0.5` → `2`)
- `x -> floor` (toward −∞), `x -> ceil` (toward +∞), and `x -> round` on a number. `round` takes the nearer integer, and an exact half goes away from zero (`5 / 2 -> round` is `3`, `-5 / 2 -> round` is `-3`).
- Rounding to a step: `x -> round <step>`, `x -> floor <step>` and `x -> ceil <step>` on a number, a measure, or a ratio. The quotient `x / step` is rounded to an integer and multiplied back by the step, all in ℚ, so `price -> round 0.05 eur` is an exact multiple of 5 cent.

Long conversion chains telescope in ℚ. Example: `37 base` through fourteen prime units forward and back stays exactly `37`; stepwise decimal at fixed precision drifts to `36.999…`.

## Approximation paths

| Case | Behavior |
|------|----------|
| `^` on irrationals (e.g. `2 ^ 0.5`, `1.04 ^ (28 / 365)`) | The nearest multiple of 10⁻²⁸ when no exact root. Non-half exponents use `exp(b · ln(a))` for non-negative bases. Negative base with a non-integer exponent vetoes (not real-valued). Equivalent rewrite: `exp(log(1 + r) * t / 365)` (`log` is natural log) |
| `sqrt`, `sin`, `cos`, `tan`, `log`, `exp`, … | Exact when the result is rational (`sqrt 16` is 4). Otherwise the nearest multiple of 10⁻²⁸. Later steps compute exactly with that rounded number, so `sqrt 2 * sqrt 2` is not exactly 2. A `tan` so close to a pole that the cosine is below 10⁻⁷⁶ may have no value |
| ℚ result beyond 32,768 bits | Violation ("The result exceeds the exact arithmetic limit."); planning Error for constant number expressions; no decimal fallback |
| Division by zero | Literal zero divisor in a Rule (e.g. `1 / 0`) → planning Error. Zero from runtime Data → Veto (never approximated) |

## Boundary number contract

All API surfaces enforce a uniform rule for numeric data inputs:

| Input type | Accepted? | Rationale |
|-----------|-----------|-----------|
| Integer (npm) | Digit **string** or **`bigint`** | A JS `number` is always a double, so it is rejected whatever its value |
| Integer (JSON / HTTP) | **Rejected** | JSON numbers have no exact native type; pass `"42"` |
| Integer (JS `bigint`, Elixir integer) | Yes | Exact decimal text |
| Decimal / float (JS `number`, Elixir float) | **Rejected** | IEEE 754 f64 cannot represent most decimals exactly |
| String `"0.1"`, `"99.50"` | Yes | Parsed as exact decimal → ℚ |

Non-integer numeric values and JSON numbers are rejected with `pass as string: "84"`. Rust callers using `Engine::evaluate` pass `EvaluateDataValue`.

## Clients (JavaScript / HTTP)

**Sending data:** decimals as strings. On npm, integers as digit strings or `bigint` (JS `number` is rejected):

```javascript
engine.evaluate({
  spec: 'pricing',
  data: {
    quantity: 42n,
    rate: '0.075',
    account_id: '79228162514264337593543950335', // or 79228162514264337593543950335n
  },
});
```

HTTP/JSON rejects numbers; pass decimal strings.

**Reading results:** parse numeric fields as decimal strings, not floats:

```javascript
import Decimal from "decimal.js";
const n = new Decimal(json.results.price.number);
```

Never `Number()` / `parseFloat()` / `float()`. Precision breaks above ~9×10¹⁵. The same string magnitudes appear in HTTP JSON responses; parse them with a decimal library in your language.

## Spec authors

- Money, units, ratios: exact by default; define unit factors as clean literals.
- `precision <step>` (number, measure, ratio): a Data value is rounded to the nearest whole multiple of the step before any rule reads it, like `-> round <step>`. `precision 0.01` keeps two decimals, `precision 0.05 eur` rounds to 5 cent from any unit of the measure, and `precision 0.1 percent` rounds to tenths of a percent. It does not round internal ℚ compute or intermediate Rule steps; round those in a rule (`price -> round 0.01 eur`).

## Related

- [Reference: primitive types](../reference/readme.md#primitive-types)
- [Veto](types_and_units.md#veto): when results exceed limits or division by zero occurs at runtime

You have completed the Learn guide. For exhaustive syntax and operators, see the [Language reference](../reference/readme.md). To embed Lemma, see [Tools & SDKs](../tools/readme.md).
