# Plan: clean outcomes

Today one word, veto, stands for two opposite things: "there is no answer" and "I can't tell yet". Data that is invalid is either of them, or rejects the whole request. This plan gets the rules straight.

It is a design for the core IR and for what surrounds it. Lemma 0.11.4 does not bind it. Steps 1 to 4 are done.

## 1. The rules

1. **An outcome is a value or a veto.** Both are final. A veto has a message: for this data there is no value. An author's `veto` and a failed calculation are the same; they differ only in who wrote the message.
2. **Without usable data there is no outcome yet.** A term **waits** for the keys it needs. Each of them is missing, or has a value that is no valid input.
3. **A term that needs the outcome of another waits with it, unless it is determined without it.** Section 3 says for each construct when it is.

What follows:

> **More data never changes what has been determined.**

- Missing data is not a veto. `is veto` asks whether an outcome is a veto; of a term that waits there is no outcome, so it waits too. This is no exception.
- What to ask the caller is what is waited for.
- A request error is not an outcome either: the request asks no question about this program, and nothing is evaluated.

| | Final | Who acts |
|---|---|---|
| Value | Yes | Nobody |
| Veto | Yes | Nobody |
| Waiting, for a non-empty set of keys | No outcome yet | The caller |

An element of the set is a key with what is wrong there: missing, not of the type, or refused with the message of a predicate.

## 2. The data of a request

A key has one of these states:

| State | When | The parameter |
|---|---|---|
| Given | The value has the shape of the parameter, and its predicates hold | The value |
| Invalid | The value has not the shape, or a predicate is false for it and none vetoes | Waits for this key, with the message |
| Given, and a predicate vetoes | | That veto |
| Not given, with a default | The spec gives data a value (`data is_vip: false`), or a list its rows | The default |
| Not given, a list without declared rows | | The empty list |
| Not given, otherwise | | Waits for this key |

- **A key with a default has a value.** A caller that gives another value asks another question; that is not more data. The same holds for a list.
- **An invalid value never becomes the default,** and it is no veto: it is no input yet.
- **Nothing is assumed silently.** An answer lists the defaults and the empty lists it used, and the data that was given and not used.
- **All data needs a value, from the caller or from the author.** There is no "given as absent". Optionality that rules reason about is data of its own, such as `data has_discount: boolean`.

**More data.** A request `σ'` has more data than `σ` when both have the same instant and differ only at keys that every reader waits for under `σ`: missing keys are given, invalid ones are corrected. Anything else is another request.

## 3. When a term is determined

| Construct | Determined |
|---|---|
| A strict operator (arithmetic, comparison, sums, sorting, the checks of predicates) | A veto of any operand: that veto, the first in order. All are values: the value. Else it waits for all that its operands wait for |
| `and`, `or`, `any`, `all` | An operand that decides: that value. All have outcomes: the first veto, else the other value. Else it waits for all that its operands wait for |
| `choose`, `find` | Conditions in order, as now. A condition that vetoes: that veto. A condition that waits: it waits with it |
| `is veto` | Of a veto: true. Of a value: false. Else it waits |
| A projection, `first`, `last`, an owner, a scale | Of an operand without a value: the same as the operand |
| A predicate, false for a given value | The parameter waits for the key of that value |
| A predicate, false for another value (an argument, a default) | A veto with its message |
| A calculation that fails while a value is read (a scale, an order of range ends) | A veto |
| Elements of lists, fields of instances | Outcomes of their own, as now |

**Options.** A value is accepted when it is one of the options that have a value. An option that vetoes is not available. When no option matches and one still waits, the key waits for that; when all are known, the value is refused. The front end lowers options to `any` of the options that are no veto and equal the value.

A construct is determined without an operand only where this table says so. It is not always as early as possible: `x unless m then x` waits for `m`.

That a term is a veto is determined. **Its message is part of the explanation**: more data may make an earlier operand veto too, with another message. No rule can see a message: there is no `is veto "..."`. A rule that cares why something has no value asks for the reason itself, as in `rule country_known: country is "NL"`.

## 4. Requests

A request error is one of these, and nothing else:

1. A key that is not in the interface, or that may not be given (sealed by `-> with`).
2. The same key twice.
3. No version of the spec in force at the instant, or an instant that is no date.
4. More rows and elements than the limit of the plan.

**The interface** is the data of the spec at the instant of the request, whether a rule reads it or not. It is what `lemma show` gives for that date.

| Use | The version |
|---|---|
| The root, an unpinned use | The one in force at the instant |
| A literal pin | Fixed |
| A dynamic pin | Every version it can select; data of the others is listed as not used |

- A request is valid by the program and the instant, never by values.
- When versions behind one key disagree on its type, the version that reads it judges it.
- A key below a row that is not given is not used. A list longer than its type is invalid at its key.
- The instant is part of the question. It is always there and is never missing.

## 5. The core

In the IR a key belongs to one parameter of one application, so each version judges its own. The layer before it delivers one key of the caller to each version that has it.

**The rules.**

| Part | Change |
|---|---|
| Reasons | Gone as a type. A term has a value, a veto with a message, or waits for a set |
| `veto` terms | One kind: `veto(m)`. `VetoKind` goes |
| The rules of section 3 | Level 2, level 3, the Rust |
| `intake` | Marks a value without the shape of its parameter as invalid instead of rejecting the request. It rejects only parts, keys and rows that do not fit, and the limits |
| Defaults, parameters, lists, types, ranking, numbering, `plan` | As they are |

**What says nothing any more.** It goes together with the rules, so there is no form in between.

| Part | Change |
|---|---|
| Open and asked keys | Gone. A term is settled when it does not wait, and asks for what it waits for |
| Demanded reads | Gone. Everything that is read is demanded |
| Branches of a choice whose condition waits | No longer read |

After it the analysis of a term is its outcome, or what it waits for.

## 6. The guarantees

| # | Guarantee | After |
|---|---|---|
| 1 | Answering | The same |
| 2 | Acceptance | Programs: the same. Requests: `intake` accepts every request whose keys and rows fit, within the limits; never by a value |
| 3 | Termination | The same bound |
| 4 | Soundness | A value has its type. A veto, and waiting, have every type |
| 5 | Provenance | A veto has a site among what is read. So has every key that is waited for: not given, not of the shape, or refused by a predicate |
| 6 | Stability | **More data:** a value stays the same value, and a veto stays a veto. No condition on keys or settledness |
| 7 | Explanations | What is read is determined by the outcomes of what is read |
| 8 | Units and owners | The same |
| 9 | Precision | The same |
| 10 | Determinism | The same |
| 11 | List keys | The same |

Guarantee 6 becomes the principle itself. One of the agents that checked the design proved it in a scratch file in Lean, for the whole language of `Meaning.lean` with these rules. That proof relates two derivations, has no defaults in it, and says nothing of totality. The condition on defaults in section 2 is the one that `Extends` already has.

## 7. Steps

Each step ends with what builds. The gate runs after steps 2 and 4.

1. **The text.** `CORE.md` 3.2, 5.2, 7.2 to 7.10, 10, 12; `SUGAR.md` 2, 3, 7, 9. You read it before anything else starts.
2. **The rules at level 2.** `Meaning.lean`, `Analysis.lean`, `Guarantees.lean`, `Types.lean` and their proofs. The principle is proven here first.
3. **The rules at level 3 and in the Rust.** Values, choices, junctions, walks, parameters, intake; the rules of `Core.lean`; `PlanLaw` stays, `IntakeLaw` and `EvalLaw` change.
4. **The link and the guarantees.** `Written.lean`, `Trees.lean` and their proofs; the guarantees at both levels. With this the rules hold everywhere, and nothing of open keys, asked keys and demanded reads is left.

## 8. What this changes of what exists

Rule 4 of `plan-ir.md` says that nothing existing changes without your decision. Approving this plan approves these changes, and no others:

- The definitions and rules named in sections 1 to 5, at all levels, in the Rust and in `CORE.md` and `SUGAR.md`.
- The statements of guarantees 2 (requests), 5, 6 and 7, and the theorems on open and asked keys, which go.
- The proofs about these. Arithmetic, dates, approximate functions, units, types, ranking, numbering and `plan` keep theirs, but for the cases that name reasons.

## 9. Outside this plan

The front end and the layers around the IR: names and dates of keys, what an answer says it assumed or did not use, `show`, messages, and how a form writes an empty list. Sections 2 and 4 say what they must do. Static questions about a program, such as which data a rule needs, are not in it either.

## 10. Known costs

- A choice whose condition waits asks only for that condition. Looking ahead is done with the interface.
- Data may be asked for although it makes no difference, as in `x unless m then x`.
- Rules that used `is veto` to handle absent data must model it: a default, or data that says whether it is there.
- Callers that send unknown keys get an error. A payload for several dates must be fitted to each.

## 11. Found while checking, not part of this plan

- `SUGAR.md` 7 gives the versions of a spec one application name; `CORE.md` 5.1 and the Rust require distinct names. Section 5 takes distinct names, with the layer before the IR delivering the key to each. `SUGAR.md` is corrected in step 1.
- `SUGAR.md` 3 and the language reference disagree on whether a named instance used as a row is a copy.

## Decided

On 2026-11-25: missing data is not a veto. All data needs a value from the caller or the author; there is no "given as absent". An unknown key is an error, against the interface at the date. Data with a value stays an overridable default. A list without declared rows is empty when it is not given. Rules cannot target the message of a veto, so the message is part of the explanation. A constraint that vetoes leads to a veto, also when another constraint refuses the value. An option that vetoes is not an option; the others are. A list of options that vetoes is a constraint that vetoes.
