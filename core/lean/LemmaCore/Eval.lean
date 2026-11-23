module

public import LemmaCore.Typing

/-!
# Dynamic semantics of the Lemma IR

Transcribes `CORE.md`:
- 7.1: the fuel-indexed evaluation `eval`, whose result is an analysis (10.2), `stuck`
  (7.3), or `none` when the fuel runs out; the judgment `P, σ, Φ ⊢ e ⇓ out`;
- 7.2: the root, its implicit bindings and its provider frame;
- 7.3: the demand order and `stuck`;
- 7.4: strict operators; 7.5: `and` and `or`; 7.6: `choose`; 7.7: veto and the veto
  probe; 7.8: reading a parameter, request values and refinement; 7.9: reads, paths,
  projection and application; 7.10: lists; 7.11: owners, scales, measures and
  primitives; 7.12: ranges;
- 7.13: reachable occurrences;
- 8.2: the decision of the operator table;
- 10.2 and 10.3: the analysis combinators and the analysis of every term, which is the
  result of `eval`.

Every occurrence a rule demands (7.3) or analyzes (10.2) is evaluated at the fuel below
(7.1), and recorded as an entry of the result, with a flag that says whether the rule
demands it (10.1). `demanded` and `analyzed` (10.1, 10.2) read these entries
(`LemmaCore.Analysis`).
-/

@[expose] public section
namespace LemmaCore

deriving instance DecidableEq for Kind
deriving instance DecidableEq for RKind
deriving instance DecidableEq for NKind
deriving instance DecidableEq for BKind
deriving instance DecidableEq for Op
deriving instance DecidableEq for KeySeg

variable {C : Carrier}

/-! ## The operator table as a decision (`CORE.md` 8.2) -/

/-- The rows of the operator table, one entry `(op, operand kinds, result kind)` per row
and per kind it admits (`CORE.md` 8.2). `OpRow.iff_mem` proves that it is `OpRow`. -/
def opRows : List (Op × List BKind × BKind) :=
  let n : BKind := .scalar .number
  let r : BKind := .scalar .ratio
  let d : BKind := .scalar .date
  let t : BKind := .scalar .time
  let x : BKind := .scalar .text
  let b : BKind := .boolean
  [ (.add, [n, n], n), (.add, [r, r], r), (.sub, [n, n], n), (.sub, [r, r], r),
    (.mod, [n, n], n), (.mod, [r, r], r),
    (.mul, [n, n], n), (.mul, [n, r], n), (.mul, [r, n], n), (.mul, [r, r], r),
    (.div, [n, n], n), (.div, [n, r], n), (.div, [r, n], r), (.div, [r, r], r),
    (.pow, [n, n], n), (.pow, [n, r], n), (.pow, [r, n], r), (.pow, [r, r], r),
    (.abs, [n], n), (.abs, [r], r),
    (.round, [n], n), (.round, [r], r), (.round, [n, n], n), (.round, [r, r], r),
    (.floor, [n], n), (.floor, [r], r), (.floor, [n, n], n), (.floor, [r, r], r),
    (.ceil, [n], n), (.ceil, [r], r), (.ceil, [n, n], n), (.ceil, [r, r], r),
    (.sqrt, [n], n), (.sin, [n], n), (.cos, [n], n), (.tan, [n], n), (.asin, [n], n),
    (.acos, [n], n), (.atan, [n], n), (.log, [n], n), (.exp, [n], n),
    (.lt, [n, n], b), (.lt, [r, r], b), (.lt, [d, d], b), (.lt, [t, t], b),
    (.le, [n, n], b), (.le, [r, r], b), (.le, [d, d], b), (.le, [t, t], b),
    (.gt, [n, n], b), (.gt, [r, r], b), (.gt, [d, d], b), (.gt, [t, t], b),
    (.ge, [n, n], b), (.ge, [r, r], b), (.ge, [d, d], b), (.ge, [t, t], b),
    (.is, [b, b], b), (.is, [n, n], b), (.is, [r, r], b), (.is, [x, x], b),
    (.is, [d, d], b), (.is, [t, t], b),
    (.not, [b], b),
    (.toNumber, [r], n), (.toRatio, [n], r), (.toTime, [d], t), (.textLength, [x], n),
    (.shiftDuration, [d, n], d), (.shiftCalendar, [d, n], d),
    (.spanDuration, [.range .date], n), (.spanCalendar, [.range .date], n),
    (.calendarYear, [d], .range .date), (.calendarMonth, [d], .range .date),
    (.calendarWeek, [d], .range .date) ]

theorem OpRow.mem {op : Op} {ks : List BKind} {b : BKind} (h : OpRow op ks b) :
    (op, ks, b) ∈ opRows := by
  cases h with
  | addSubMod hop =>
      rename_i k
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
      rcases hop with rfl | rfl | rfl <;> cases k <;> decide
  | mulNumber hab =>
      rename_i a b
      simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  | mulRatio => decide
  | divNumber => rename_i b; cases b <;> decide
  | divRatio => rename_i b; cases b <;> decide
  | powNumber => rename_i b; cases b <;> decide
  | powRatio => rename_i b; cases b <;> decide
  | abs => rename_i k; cases k <;> decide
  | round hop hks =>
      rename_i k
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
      rcases hks with rfl | rfl <;> rcases hop with rfl | rfl | rfl <;> cases k <;> decide
  | approx hop =>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
      rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | order hop =>
      rename_i k
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
      rcases hop with rfl | rfl | rfl | rfl <;> cases k <;> decide
  | isBool => decide
  | isScalar => rename_i k; cases k <;> decide
  | «not» => decide
  | toNumber => decide
  | toRatio => decide
  | toTime => decide
  | textLength => decide
  | shift hop =>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
      rcases hop with rfl | rfl <;> decide
  | span hop =>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
      rcases hop with rfl | rfl <;> decide
  | calendar hop =>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
      rcases hop with rfl | rfl | rfl <;> decide

theorem OpRow.of_mem {op : Op} {ks : List BKind} {b : BKind} (h : (op, ks, b) ∈ opRows) :
    OpRow op ks b := by
  simp only [opRows, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact .addSubMod (k := .number) (by decide)
  · exact .addSubMod (k := .ratio) (by decide)
  · exact .addSubMod (k := .number) (by decide)
  · exact .addSubMod (k := .ratio) (by decide)
  · exact .addSubMod (k := .number) (by decide)
  · exact .addSubMod (k := .ratio) (by decide)
  · exact .mulNumber (a := .number) (b := .number) (by decide)
  · exact .mulNumber (a := .number) (b := .ratio) (by decide)
  · exact .mulNumber (a := .ratio) (b := .number) (by decide)
  · exact .mulRatio
  · exact .divNumber (b := .number)
  · exact .divNumber (b := .ratio)
  · exact .divRatio (b := .number)
  · exact .divRatio (b := .ratio)
  · exact .powNumber (b := .number)
  · exact .powNumber (b := .ratio)
  · exact .powRatio (b := .number)
  · exact .powRatio (b := .ratio)
  · exact .abs (k := .number)
  · exact .abs (k := .ratio)
  all_goals first
    | exact .round (k := .number) (by decide) (by simp [NKind.kind])
    | exact .round (k := .ratio) (by decide) (by simp [NKind.kind])
    | exact .approx (by decide)
    | exact .order (k := .number) (by decide)
    | exact .order (k := .ratio) (by decide)
    | exact .order (k := .date) (by decide)
    | exact .order (k := .time) (by decide)
    | exact .isBool
    | exact .isScalar
    | exact .not
    | exact .toNumber
    | exact .toRatio
    | exact .toTime
    | exact .textLength
    | exact .shift (by decide)
    | exact .span (by decide)
    | exact .calendar (by decide)

/-- `opRows` is the operator table `OpRow` (`CORE.md` 8.2). -/
theorem OpRow.iff_mem {op : Op} {ks : List BKind} {b : BKind} :
    OpRow op ks b ↔ (op, ks, b) ∈ opRows :=
  ⟨OpRow.mem, OpRow.of_mem⟩

/-- `op` admits base operands of kinds `ks`: some row of the operator table matches
(`CORE.md` 7.3, 8.2). -/
def admits (op : Op) (ks : List BKind) : Bool := opRows.any (fun r => r.1 == op && r.2.1 == ks)

/-- The kind of a range end; the ends of a range are of `number`, `ratio`, `date` or
`time` (`CORE.md` 4.1). -/
def RKind.ofKind? : Kind → Option RKind
  | .number => some .number
  | .ratio => some .ratio
  | .date => some .date
  | .time => some .time
  | .text => none

/-- The base kind of a base value: a boolean, a scalar, or a range of two scalars of one
kind (`CORE.md` 8.2). -/
def Value.bkind? : Value C → Option BKind
  | .bool _ => some .boolean
  | .range lo hi =>
      match lo.kind?, hi.kind? with
      | some a, some b => if a = b then (RKind.ofKind? a).map BKind.range else none
      | _, _ => none
  | v => v.kind?.map BKind.scalar

/-! ## Evaluation results (`CORE.md` 7.1, 10.2) -/

/-- The result of `eval`: `none` when the fuel runs out, `stuck` (`CORE.md` 7.3), or a
result `a` (`CORE.md` 7.1). It is a monad: a rule that reads a `none` or a `stuck` has
the first such, in the order it reads them. -/
inductive Ev (α : Type) where
  | none
  | stuck
  | ok (a : α)

namespace Ev

def bind {α β : Type} : Ev α → (α → Ev β) → Ev β
  | .none, _ => .none
  | .stuck, _ => .stuck
  | .ok a, f => f a

instance : Monad Ev where
  pure := .ok
  bind := Ev.bind

end Ev

/-- An analysis `(out, K, A)`: the outcome, the open keys and the asked keys
(`CORE.md` 10.2). Key sets are written as lists without duplicates. -/
structure Ana (C : Carrier) where
  out : Outcome C
  K : List Key
  A : List Key

mutual
  /-- The result of evaluating an occurrence (`CORE.md` 7.1): its analysis (10.2) and the
  entries of the occurrences its rule reads, in order (10.2). -/
  inductive Res (C : Carrier) where
    | mk (ana : Ana C) (reads : List (Entry C))

  /-- An occurrence read by a rule: a frame, a term and the result of evaluating it at the
  fuel below. `demanded` holds when the rule demands it (`CORE.md` 7.3, 10.1); otherwise
  the rule only analyzes it (10.2). -/
  inductive Entry (C : Carrier) where
    | mk (demanded : Bool) (Φ : Frame C) (e : Term C) (node : Res C)
end

def Res.ana : Res C → Ana C | .mk a _ => a
def Res.reads : Res C → List (Entry C) | .mk _ rs => rs

def Entry.demanded : Entry C → Bool | .mk d _ _ _ => d
def Entry.node : Entry C → Res C | .mk _ _ _ nd => nd

/-! ## Outcomes, reasons and key sets (`CORE.md` 3.2, 10.2) -/

def Outcome.isVal : Outcome C → Bool
  | .val _ => true
  | .veto _ => false

def Reason.isMissing : Reason → Bool
  | .missing _ => true
  | _ => false

/-- A veto with a reason other than `missing`. -/
def Outcome.isDefVeto : Outcome C → Bool
  | .veto r => !r.isMissing
  | .val _ => false

/-- The keys of a `missing` veto. -/
def Outcome.missingKeys : Outcome C → List Key
  | .veto (.missing K) => K
  | _ => []

/-- The outcome is `val(bool(β))`. -/
def Outcome.isBool (β : Bool) : Outcome C → Bool
  | .val (.bool b) => b == β
  | _ => false

/-- The union of two key sets. -/
def kunion (a b : List Key) : List Key := a ++ b.filter (fun k => !a.contains k)

/-- The union of key sets, in order. -/
def kunions (l : List (List Key)) : List Key := l.foldl kunion []

namespace Ana

/-- `mk(out, K, A)`: the analysis with `A` replaced by `∅` when `out` is a value
(`CORE.md` 10.2). -/
def mk' (out : Outcome C) (K A : List Key) : Ana C := ⟨out, K, if out.isVal then [] else A⟩

/-- Settled: `K = ∅` (`CORE.md` 10.2). -/
def settled (a : Ana C) : Bool := a.K.isEmpty

/-- Settled definitive: settled, with a veto of a reason other than `missing`
(`CORE.md` 10.2). -/
def settledDef (a : Ana C) : Bool := a.K.isEmpty && a.out.isDefVeto

/-- `askOrOpen(a)`: `K` for a value and `A` for a veto (`CORE.md` 10.2). -/
def askOrOpen (a : Ana C) : List Key := if a.out.isVal then a.K else a.A

/-- Can yield: the outcome is a value or `A ≠ ∅` (`CORE.md` 10.2). -/
def canYield (a : Ana C) : Bool := a.out.isVal || !a.A.isEmpty

end Ana

/-! ## The combinators of the analysis (`CORE.md` 10.2) -/

/-- `settled(v) = (val(v), ∅, ∅)`; it reads nothing. -/
def settledN (v : Value C) : Res C := .mk ⟨.val v, [], []⟩ []

/-- `fixed(r) = (veto(r), ∅, ∅)`; it reads nothing. -/
def fixedN (r : Reason) : Res C := .mk ⟨.veto r, [], []⟩ []

/-- The entries of an argument the rule reads but does not demand. -/
def Entry.demote : Entry C → Entry C
  | .mk _ Φ e nd => .mk false Φ e nd

def Res.demote : Res C → Res C
  | .mk a rs => .mk a (rs.map Entry.demote)

/-- The operands `strict` reads: up to the first settled definitive one, or all
(`CORE.md` 10.2). -/
def readStrict : List (Ev (Res C)) → Ev (List (Res C))
  | [] => pure []
  | x :: xs => do
      let a ← x
      if a.ana.settledDef then pure [a] else do
        let as ← readStrict xs
        pure (a :: as)

/-- The outcome of a strict operator (`CORE.md` 7.4): the first veto with a reason other
than `missing`; otherwise the union of the `missing` keys; otherwise `f` of the values. -/
def strictOut (outs : List (Outcome C)) (f : List (Value C) → Ev (Outcome C)) :
    Ev (Outcome C) :=
  match outs.find? (·.isDefVeto) with
  | some o => pure o
  | none =>
      if outs.any (!·.isVal) then pure (.veto (.missing (kunions (outs.map (·.missingKeys)))))
      else f (outs.filterMap (fun | .val v => some v | .veto _ => none))

/-- A strict operator demands its operands up to and including the first veto that is
not `missing` (`CORE.md` 7.4, 10.1). -/
def markStrict : List (Res C) → List (Res C)
  | [] => []
  | a :: as => if a.ana.out.isDefVeto then a :: as.map Res.demote else a :: markStrict as

/-- `strict(a₁ … aₙ, f) = mk(out, K, A)` (`CORE.md` 10.2): `out` by 7.4; `K` the union of
the open keys of the operands before the first settled definitive one (whose own open
keys are empty), or of all; `A = ∅` when some operand is settled definitive, else the
union of `askOrOpen`. -/
def strict (args : List (Ev (Res C))) (f : List (Value C) → Ev (Outcome C)) : Ev (Res C) := do
  let as ← readStrict args
  let out ← strictOut (as.map (·.ana.out)) f
  let K := kunions (as.map (·.ana.K))
  let A := if as.any (·.ana.settledDef) then [] else kunions (as.map (·.ana.askOrOpen))
  pure (.mk (Ana.mk' out K A) ((markStrict as).flatMap Res.reads))

/-- `dependent(a, b)` (`CORE.md` 10.2): `b` is computed from the value of `a`, and is `a`
when `a` vetoes; `mk(out_b, K_a ∪ K_b, K_a ∪ A_b)` when `a` is a value. It reads `a`, then
`b` when `a` is a value; both are demanded. -/
def dependent (a : Res C) (b : Value C → Ev (Res C)) : Ev (Res C) :=
  match a.ana.out with
  | .veto _ => pure a
  | .val v => do
      let nb ← b v
      pure (.mk (Ana.mk' nb.ana.out (kunion a.ana.K nb.ana.K) (kunion a.ana.K nb.ana.A))
        (a.reads ++ nb.reads))

/-- The operands `junction(β, …)` reads: up to the first one settled with outcome
`val(bool(β))`, or all (`CORE.md` 10.2). -/
def readJunction (β : Bool) : List (Ev (Res C)) → Ev (List (Res C))
  | [] => pure []
  | x :: xs => do
      let a ← x
      if a.ana.settled && a.ana.out.isBool β then pure [a] else do
        let as ← readJunction β xs
        pure (a :: as)

/-- The outcome of a junction with `β` absorbing (`CORE.md` 7.5): the operands in order
until the first `val(bool(β))`; `val(bool(β))` if there is one; `val(bool(¬β))` if every
operand is that; otherwise the veto of the first operand that is not `val(bool(¬β))`. An
operand it demands that is a value other than a boolean is `stuck` (7.3). -/
def junctionOut (β : Bool) : List (Outcome C) → Ev (Outcome C)
  | [] => pure (.val (.bool (!β)))
  | o :: os =>
      match o with
      | .val (.bool b) => if b == β then pure (.val (.bool β)) else junctionOut β os
      | .val _ => .stuck
      | .veto r => do
          let rest ← junctionOut β os
          if rest.isBool β then pure rest else pure (.veto r)

/-- A junction demands its operands up to and including the first absorbing value
(`CORE.md` 7.5, 10.1). -/
def markJunction (β : Bool) : List (Res C) → List (Res C)
  | [] => []
  | a :: as => if a.ana.out.isBool β then a :: as.map Res.demote else a :: markJunction β as

/-- `junction(β, a₁ … aₙ) = mk(out, K, K)` (`CORE.md` 10.2): `out` by 7.5 with `β`
absorbing; `K = ∅` when some operand is settled with outcome `val(bool(β))`, else the
union of the open keys. -/
def junction (β : Bool) (args : List (Ev (Res C))) : Ev (Res C) := do
  let as ← readJunction β args
  let out ← junctionOut β (as.map (·.ana.out))
  let K := if as.any (fun a => a.ana.settled && a.ana.out.isBool β) then []
    else kunions (as.map (·.ana.K))
  pure (.mk (Ana.mk' out K K) ((markJunction β as).flatMap Res.reads))

/-- `branch(c, b, d)`, for one condition `c` with body `b` and continuation `d`
(`CORE.md` 10.2): when `c` is settled, `b` for `val(bool(true))`, `d` for
`val(bool(false))`, `fixed(r)` for `veto(r)`; otherwise `mk(out, K_c ∪ K_b ∪ K_d, A)` with
`out` by 7.6 and `A = K_c ∪ (A_b if b can yield) ∪ (A_d if d can yield)` when `b` or `d` can
yield, else `∅`. It reads `c`, then the selected one when `c` is settled, else `b` and
then `d`. It demands `c` and the part 7.6 selects (10.1). -/
def branch (c b d : Ev (Res C)) : Ev (Res C) := do
  let c ← c
  if c.ana.settled then
    match c.ana.out with
    | .val (.bool true) => do
        let b ← b
        pure (.mk b.ana (c.reads ++ b.reads))
    | .val (.bool false) => do
        let d ← d
        pure (.mk d.ana (c.reads ++ d.reads))
    | .veto r => pure (.mk ⟨.veto r, [], []⟩ c.reads)
    | .val _ => .stuck
  else do
    let b ← b
    let d ← d
    let sel ← (match c.ana.out with
      | .val (.bool true) => pure (b.ana.out, b.reads, d.demote.reads)
      | .val (.bool false) => pure (d.ana.out, b.demote.reads, d.reads)
      | .veto r => pure (.veto r, b.demote.reads, d.demote.reads)
      | .val _ => .stuck : Ev (Outcome C × List (Entry C) × List (Entry C)))
    let yb := b.ana.canYield
    let yd := d.ana.canYield
    let A := if yb || yd then
        kunion c.ana.K (kunion (if yb then b.ana.A else []) (if yd then d.ana.A else []))
      else []
    pure (.mk (Ana.mk' sel.1 (kunion c.ana.K (kunion b.ana.K d.ana.K)) A)
      (c.reads ++ sel.2.1 ++ sel.2.2))

/-- `probe(a) = (val(bool(out_a is a veto)), K_a, ∅)` (`CORE.md` 10.2). -/
def probe (a : Res C) : Res C := .mk ⟨.val (.bool (!a.ana.out.isVal)), a.ana.K, []⟩ a.reads

/-! ## The evaluation context -/

/-- What evaluation is relative to: the primitives (`CORE.md` 8.1), the program and the
request (`CORE.md` 7.1). -/
structure Cx (C : Carrier) where
  pr : Prim C
  P : Program C
  σ : Request C

/-- `E₀` binds every implicit parameter of the program to `root` (`CORE.md` 7.2). -/
def Program.rootEnv (P : Program C) : List (ImplId × IBind C) :=
  (List.range P.implicits.length).map (fun g => (g, .root))

/-- The root instance `i₀ = inst(f₀, [], [], E₀)` (`CORE.md` 7.2). -/
def rootInst (P : Program C) (σ : Request C) : Inst C := .mk σ.root [] [] P.rootEnv

/-- The root's provider frame `Φ₀ = (i₀, E₀, [])` (`CORE.md` 7.2). -/
def rootFrame (P : Program C) (σ : Request C) : Frame C := .mk (rootInst P σ) P.rootEnv []

/-- The current frame with `y` bound to `ℓ` (`CORE.md` 7.8, 7.10). -/
def Frame.bindY (Φ : Frame C) (y : Label) (ℓ : Thunk C) : Frame C :=
  .mk Φ.inst Φ.env (Φ.binders ++ [(y, ℓ)])

/-- The term that reads field `l` of a definition: the parameter or the result `l`. -/
def Def.fieldTerm? (d : Def C) (l : Label) : Option (Term C) :=
  match d.param? l, d.result? l with
  | some _, _ => some (.param l)
  | none, some _ => some (.result l)
  | none, none => none

namespace Cx
variable (X : Cx C)

/-- The request's offset: the offset of its instant (`CORE.md` 7.2). -/
def offset : Option C.Offset := X.pr.dateOffset X.σ.instant

/-- The value of a literal: a date or a time without an offset is placed in the request's
offset (`CORE.md` 3.4, 7.9). Placing needs the request's offset, which `ReqOK` provides. -/
def placeLit : Lit C → Ev (Value C)
  | .date d =>
      match X.pr.dateOffset d, X.offset with
      | some _, _ => pure (.date d)
      | none, some o => pure (.date (X.pr.placeDate o d))
      | none, none => .stuck
  | .time t =>
      match X.pr.timeOffset t, X.offset with
      | some _, _ => pure (.time t)
      | none, some o => pure (.time (X.pr.placeTime o t))
      | none, none => .stuck
  | c => pure c.toValue

/-- `apply(op, v̄)` on base values that match a row of the operator table, as an outcome
(`CORE.md` 7.11, 8.1); base operands that match no row are `stuck` (7.3). -/
def applyPrim (op : Op) (vs : List (Value C)) : Ev (Outcome C) :=
  match vs.mapM Value.bkind? with
  | some ks =>
      if admits op ks then
        match X.pr.apply op vs with
        | .val v => pure (.val v)
        | .computation m => pure (.veto (.computation m))
      else .stuck
  | none => .stuck

/-- Range construction on two values (`CORE.md` 7.12): the ends ordered by their bases,
stored unchanged; `computation("the values have no ordering")` when they have none. -/
def rangeOf : List (Value C) → Ev (Outcome C)
  | [v₁, v₂] =>
      match X.pr.compare v₁.base v₂.base with
      | some .gt => pure (.val (.range v₂ v₁))
      | some _ => pure (.val (.range v₁ v₂))
      | none => pure (.veto (.computation msgNoOrdering))
  | _ => .stuck

/-- `member` on a value and a range (`CORE.md` 7.12). -/
def memberOf : List (Value C) → Ev (Outcome C)
  | [x, .range lo hi] =>
      match X.pr.compare lo.base x.base, X.pr.compare x.base hi.base with
      | some o₁, some o₂ => pure (.val (.bool (o₁ != .gt && o₂ == .lt)))
      | _, _ => pure (.veto (.computation msgNoOrdering))
  | _ => .stuck

/-- The left fold of a primitive from a first base (`CORE.md` 7.10): the first primitive
veto is the result. -/
def foldPrim (op : Op) : Value C → List (Value C) → Ev (Outcome C)
  | a, [] => pure (.val a)
  | a, v :: vs => do
      let o ← X.applyPrim op [a, v.base]
      match o with
      | .val a' => foldPrim op a' vs
      | .veto r => pure (.veto r)

end Cx

/-- Wrap a primitive result `num(q)` (`CORE.md` 7.11); any other value cannot be wrapped
(7.3). -/
def numWrap (o : Outcome C) (f : Rat → Value C) : Ev (Outcome C) :=
  match o with
  | .val (.num q) => pure (.val (f q))
  | .val _ => .stuck
  | .veto r => pure (.veto r)

/-- The result descriptor `ρ` of a primitive (`CORE.md` 7.11): `plain` returns the
primitive's result; `keep(j)` gives `meas(q, F, wⱼ)` with `F` and `wⱼ` of operand `j`;
`loose(F)` gives `meas(q, F, none)`; `fresh(G, ω)` gives `meas(q, G, w)`. An operand `j`
that is not a measure is `stuck` (7.3). -/
def wrap (ρ : Desc) (w : Option (Inst C)) (vs : List (Value C)) (r : Ev (Outcome C)) :
    Ev (Outcome C) :=
  match ρ with
  | .plain => r
  | .keep j =>
      match vs[j - 1]? with
      | some (.meas _ F wj) => if j = 0 then .stuck else do numWrap (← r) (fun q => .meas q F wj)
      | _ => .stuck
  | .loose F => do numWrap (← r) (fun q => .meas q F none)
  | .fresh G _ => do numWrap (← r) (fun q => .meas q G w)

/-- `filter` keeps the thunks whose condition is `val(bool(true))`, in order
(`CORE.md` 7.10). -/
def keepTrue : List (Thunk C) → List (Value C) → Ev (List (Thunk C))
  | [], [] => pure []
  | ℓ :: ℓs, .bool b :: vs => do
      let rest ← keepTrue ℓs vs
      pure (if b then ℓ :: rest else rest)
  | _, _ => .stuck

/-- Every pair of elements at two positions satisfies `p` (`CORE.md` 7.10, `sort`). -/
def allPairs {α : Type} (p : α → α → Bool) : List α → Bool
  | [] => true
  | a :: as => as.all (p a) && allPairs p as

/-- Insert a thunk with its key into a list sorted by `before`, after every element it
does not strictly precede: thunks with equal keys keep their order. -/
def insertKey (before : Value C → Value C → Bool) (x : Thunk C × Value C) :
    List (Thunk C × Value C) → List (Thunk C × Value C)
  | [] => [x]
  | y :: ys => if before x.2 y.2 then x :: y :: ys else y :: insertKey before x ys

/-- `sort` on its thunks and key values (`CORE.md` 7.10): `computation("the values have no
ordering")` when two keys have no ordering; otherwise the thunks ordered by the bases of
their keys, ascending or descending, stable. -/
def sortOf (pr : Prim C) (dir : Dir) (ℓs : List (Thunk C)) (keys : List (Value C)) :
    Ev (Outcome C) :=
  if allPairs (fun a b => (pr.compare a.base b.base).isSome) keys then
    let before : Value C → Value C → Bool := fun a b =>
      match dir with
      | .asc => pr.compare a.base b.base == some .lt
      | .desc => pr.compare a.base b.base == some .gt
    pure (.val (.list (((ℓs.zip keys).foldl (fun acc x => insertKey before x acc) []).map
      (·.1))))
  else pure (.veto (.computation msgNoOrdering))

/-- `top` on a list and a count (`CORE.md` 7.10). -/
def topOf : List (Value C) → Ev (Outcome C)
  | [.list ℓs, .num c] =>
      if c.den = 1 ∧ 0 ≤ c then pure (.val (.list (ℓs.take c.num.toNat)))
      else pure (.veto (.computation msgCount))
  | _ => .stuck

/-- The fold of a non-empty `sum` by its descriptor `ζ` (`CORE.md` 7.10): for `ζ = k` the
fold; for `own(F, ω)` `meas(q, F, w₁)` with `w₁` the owner of the first body value; for
`loose(F)` `meas(q, F, none)`. -/
def sumOf (X : Cx C) (ζ : SumDesc) : List (Value C) → Ev (Outcome C)
  | [] => .stuck
  | v₁ :: vs =>
      match ζ with
      | .kind _ => X.foldPrim .add v₁.base vs
      | .own F _ =>
          match v₁ with
          | .meas _ _ w₁ => do numWrap (← X.foldPrim .add v₁.base vs) (fun q => .meas q F w₁)
          | _ => .stuck
      | .loose F => do numWrap (← X.foldPrim .add v₁.base vs) (fun q => .meas q F none)

/-- The fold of a non-empty `product` (`CORE.md` 7.10). -/
def productOf (X : Cx C) : List (Value C) → Ev (Outcome C)
  | [] => .stuck
  | v₁ :: vs => X.foldPrim .mul v₁.base vs

/-- The zero of a sum descriptor for `ζ = k` (`CORE.md` 7.10). -/
def NKind.zero : NKind → Value C
  | .number => .num 0
  | .ratio => .ratio 0

/-! ## The rules of evaluation (`CORE.md` 7.3 to 7.12, 10.3)

Each function below takes `ev`, the evaluation at the fuel below (`CORE.md` 7.1). -/

section Rules
variable (X : Cx C) (ev : Frame C → Term C → Ev (Res C))

/-- An occurrence `(Φ, e)` as an argument of a combinator: its analysis, contributing
itself as a demanded entry (`CORE.md` 10.2). -/
def occ (Φ : Frame C) (e : Term C) : Ev (Res C) := do
  let nd ← ev Φ e
  pure (.mk nd.ana [.mk true Φ e nd])

/-- Forcing a thunk (`CORE.md` 7.1): a ready value is `settled` and needs no fuel; a term
with its frame is that occurrence. -/
def force : Thunk C → Ev (Res C)
  | .ready v => pure (settledN v)
  | .term e Φ => occ ev Φ e

/-- The instance frame of an instance (`CORE.md` 7.1). -/
def instFrame (i : Inst C) : Ev (Frame C) :=
  match X.P.def? i.def_ with
  | some d => pure (i.frame d)
  | none => .stuck

/-- A path `π` as the owner of what `k` computes (`CORE.md` 7.9, 7.11): `self` is the
frame's instance and demands nothing; `r.l̄` is the term it spells, demanded, with `k`
dependent on its value `inst(w)`. -/
def ownerOf (Φ : Frame C) (π : Path) (k : Inst C → Ev (Res C)) : Ev (Res C) :=
  match π with
  | .self => k Φ.inst
  | .read r segs => do
      let a ← occ ev Φ (Path.spell r segs)
      dependent a (fun v => match v with
        | .inst j => k j
        | _ => .stuck)

/-- The owner of `ω` in frame `Φ` (`CORE.md` 7.11): none for `none`, else the path's. -/
def ownerW (Φ : Frame C) (ω : Owner) (k : Option (Inst C) → Ev (Res C)) : Ev (Res C) :=
  match ω with
  | .none => k none
  | .path π => ownerOf ev Φ π (fun j => k (some j))

/-- The scale of unit `u` of `F` for owner `w` (`CORE.md` 7.11): a literal unit's literal,
settled; for a dynamic unit, the scale term that the definition of `w` gives `u`, in the
instance frame of `w`, which must be an instance of a declarer of `u` (7.3). -/
def scaleN (F : FamId) (u : UnitIdx) (w : Option (Inst C)) : Ev (Res C) :=
  match X.P.fam? F with
  | none => .stuck
  | some fam =>
      match fam.scale? u with
      | none => .stuck
      | some (.lit s) => pure (settledN (.num s))
      | some (.dyn ds) =>
          match w with
          | some j =>
              match ds.lookup j.def_ with
              | some e => do occ ev (← instFrame X j) e
              | none => .stuck
          | none => .stuck

/-- The measure literal of magnitude `n` in unit `u` of `F` with owner `w` (`CORE.md` 7.11):
strict over the scale `s`; `s ≤ 0` vetoes; the result is `meas(n · s, F, w)`, with the
product by the primitive `mul`. -/
def measN (n : Rat) (F : FamId) (u : UnitIdx) (w : Option (Inst C)) : Ev (Res C) :=
  strict [scaleN X ev F u w] (fun vs => match vs with
    | [.num s] =>
        if s ≤ 0 then pure (.veto (.computation msgScale)) else do
          numWrap (← X.applyPrim .mul [.num n, .num s]) (fun q => .meas q F w)
    | _ => .stuck)

/-- A literal argument `κ` read in instance frame `Φᵢ` for a parameter of declared type `T`
(`CORE.md` 7.8, case 2): the owner `w` is the outcome of the path of `T`'s origin
`one(π)`, demanded once; `n u` is the measure literal with owner `w`;
`range(n₁ u₁, n₂ u₂)` the range construction of two such literals. -/
def litArgN (Φi : Frame C) (T : Ty) (κ : LitArg) : Ev (Res C) :=
  match T, κ with
  | .measure F _ (.one π), .lit n u => ownerOf ev Φi π (fun w => measN X ev n F u (some w))
  | .range (.measure F _ (.one π)), .range n₁ u₁ n₂ u₂ =>
      ownerOf ev Φi π (fun w =>
        strict [measN X ev n₁ F u₁ (some w), measN X ev n₂ F u₂ (some w)] X.rangeOf)
  | _, _ => .stuck

mutual
  /-- Reading a request value as the shape of `T`, with owner `w` and key `k`
  (`CORE.md` 7.8): a boolean or a scalar, placed; a magnitude in a unit of the type's unit
  set, as the measure literal with owner `w`; a range, strict over its two ends and ordered by range construction; a list,
  strict over its elements, as ready thunks; a row count `n` for `list(inst([d]))`, the
  ready instances `inst(d, k ++ [j], [], E(Φᵢ))`; anything else is `stuck`. -/
  def readVal (Φi : Frame C) (k : Key) (w : Option (Inst C)) : Ty → ReqVal C → Ev (Res C)
    | .boolean, .lit (.bool b) => pure (settledN (.bool b))
    | .scalar kd, .lit c =>
        if c.kind? = some kd then do pure (settledN (← X.placeLit c)) else .stuck
    | .measure F U _, .mag n u => if u ∈ U then measN X ev n F u w else .stuck
    | .range R, .range a b => strict [readVal Φi k w R.toTy a, readVal Φi k w R.toTy b] X.rangeOf
    | .list T, .list vs =>
        if T.hasInst then .stuck
        else strict (readList Φi k w T vs) (fun vals => pure (.val (.list (vals.map .ready))))
    | .list (.inst [d]), .rows n =>
        pure (settledN (.list ((List.range n).map (fun j =>
          .ready (.inst (.mk d (k ++ [.pos (j + 1)]) [] Φi.env))))))
    | _, _ => .stuck

  def readList (Φi : Frame C) (k : Key) (w : Option (Inst C)) (T : Ty) :
      List (ReqVal C) → List (Ev (Res C))
    | [] => []
    | v :: vs => readVal Φi k w T v :: readList Φi k w T vs
end

/-- Reading the request value `rv` at key `k` for a parameter of type `T` (`CORE.md` 7.8,
case 3): the owner is none for origins `·` and `several`, and for `one(π)` the outcome of
`π` in `Φᵢ`, demanded once for the whole value. -/
def reqN (Φi : Frame C) (k : Key) (T : Ty) (rv : ReqVal C) : Ev (Res C) :=
  match T.origins with
  | .one π :: _ => ownerOf ev Φi π (fun w => readVal X ev Φi k (some w) T rv)
  | _ => readVal X ev Φi k none T rv

/-- One check of a refinement (`CORE.md` 7.8): `c` in `Φᵢ` with `y` bound to the ready value
`v`; a condition with outcome `val(bool(false))` and open keys `K` becomes
`(veto(fk(m)), K, K)` (10.3). -/
def checkN (Φi : Frame C) (v : Value C) (fk : String → Reason) (q : Pred C) :
    Ev (Res C) := do
  let c ← occ ev (Φi.bindY q.binder (.ready v)) q.cond
  match c.ana.out with
  | .val (.bool true) => pure c
  | .val (.bool false) => pure (.mk ⟨.veto (fk q.msg), c.ana.K, c.ana.K⟩ c.reads)
  | .veto _ => pure c
  | .val _ => .stuck

/-- Refinement by the predicates `φ` with failure kind `fk` (`CORE.md` 7.8, 10.3): `a` when
it vetoes or `φ` is empty; otherwise `dependent(a, strict(check₁ … checkₙ, ↦ val(v)))`. -/
def refineN (Φi : Frame C) (φ : List (Pred C)) (fk : String → Reason) (a : Ev (Res C)) :
    Ev (Res C) := do
  let a ← a
  match a.ana.out with
  | .veto _ => pure a
  | .val _ =>
      if φ.isEmpty then pure a
      else dependent a (fun v => strict (φ.map (checkN ev Φi v fk)) (fun _ => pure (.val v)))

/-- Reading parameter `x` in frame `Φ` (`CORE.md` 7.8, 10.3), in the instance
`i = inst(f, p, A, E)` of `Φ`, with instance frame `Φᵢ` and key `k = p ++ [x]`, by the first
case that applies: bound by an argument thunk; bound by a literal argument; unbound and
provided; unbound with a default term; unbound of a list type; required. -/
def paramN (Φ : Frame C) (x : Label) : Ev (Res C) :=
  let i := Φ.inst
  match X.P.def? i.def_ with
  | none => .stuck
  | some d =>
      match d.param? x with
      | none => .stuck
      | some p =>
          let Φi := i.frame d
          let k : Key := i.path ++ [.label x]
          match i.args.lookup x with
          | some (.thunk ℓ) => refineN ev Φi p.refine .computation (force ev ℓ)
          | some (.lit κ) => refineN ev Φi p.refine .computation (litArgN X ev Φi p.ty κ)
          | none =>
              match X.σ.values.lookup k with
              | some rv => refineN ev Φi p.refine (.invalidData k) (reqN X ev Φi k p.ty rv)
              | none =>
                  match p.default with
                  | some ed => refineN ev Φi p.refine .computation (occ ev Φi ed)
                  | none =>
                      match p.ty with
                      | .list _ => refineN ev Φi p.refine .computation (pure (settledN (.list [])))
                      | _ => pure (.mk ⟨.veto (.missing [k]), [k], [k]⟩ [])

/-- A result `r` of the frame's instance: its body in the instance frame (`CORE.md` 7.9). -/
def resultN (Φ : Frame C) (r : Label) : Ev (Res C) :=
  match X.P.def? Φ.inst.def_ with
  | none => .stuck
  | some d =>
      match d.result? r with
      | some res => occ ev (Φ.inst.frame d) res.body
      | none => .stuck

/-- `?g`: force the nearest binding of `g` (`CORE.md` 7.9); the binding `root` is the
request's instant for the root binding `instant`, and the root binding term in `Φ₀`
otherwise (7.2). -/
def implN (Φ : Frame C) (g : ImplId) : Ev (Res C) :=
  match Φ.implicit? g with
  | some (.thunk ℓ) => force ev ℓ
  | some .root =>
      match X.P.impl? g with
      | some ι =>
          match ι.root with
          | .instant => pure (settledN (.date X.σ.instant))
          | .term e => occ ev (rootFrame X.P X.σ) e
      | none => .stuck
  | none => .stuck

/-- Field `l` of instance `j`: the read of the parameter or result `l` in `j`'s instance
frame (`CORE.md` 7.9); a label the definition lacks is `stuck` (7.3). -/
def fieldN (j : Inst C) (l : Label) : Ev (Res C) :=
  match X.P.def? j.def_ with
  | none => .stuck
  | some d =>
      match d.fieldTerm? l with
      | some t => occ ev (j.frame d) t
      | none => .stuck

/-- A list operator first demands its list (`CORE.md` 7.10): `dependent(e, rest)`. -/
def withList (Φ : Frame C) (e : Term C) (k : List (Thunk C) → Ev (Res C)) : Ev (Res C) := do
  let a ← occ ev Φ e
  dependent a (fun v => match v with
    | .list ℓs => k ℓs
    | _ => .stuck)

/-- `prim(op, ē, ρ)` (`CORE.md` 7.11, 10.3): for `fresh(G, ω)` first the owner of `ω`; then
strict over `ē`, applying `op` to the bases, the result wrapped by `ρ`. -/
def primN (Φ : Frame C) (op : Op) (es : List (Term C)) (ρ : Desc) : Ev (Res C) :=
  let body : Option (Inst C) → Ev (Res C) := fun w =>
    strict (es.map (occ ev Φ)) (fun vs => wrap ρ w vs (X.applyPrim op (vs.map Value.base)))
  match ρ with
  | .fresh _ ω => ownerW ev Φ ω body
  | _ => body none

/-- One step of evaluation: the rule of each term (`CORE.md` 7.3 to 7.12), with the
analysis of 10.3. -/
def step (Φ : Frame C) : Term C → Ev (Res C)
  | .lit c => do pure (settledN (← X.placeLit c))
  | .measLit n F u ω => ownerW ev Φ ω (fun w => measN X ev n F u w)
  | .param x => paramN X ev Φ x
  | .result r => resultN X ev Φ r
  | .binder y =>
      match Φ.binder? y with
      | some ℓ => force ev ℓ
      | none => .stuck
  | .implicit g => implN X ev Φ g
  | .project e l _ => do
      let a ← occ ev Φ e
      dependent a (fun v => match v with
        | .inst j => fieldN X ev j l
        | _ => .stuck)
  | .apply f n args lits provs =>
      pure (settledN (.inst (.mk f (Φ.inst.path ++ [.label n])
        (args.map (fun a => (a.1, .thunk (.term a.2 Φ))) ++ lits.map (fun z => (z.1, .lit z.2)))
        (provs.map (fun q => (q.1, .thunk (.term q.2 Φ))) ++ Φ.env))))
  | .prim op es ρ => primN X ev Φ op es ρ
  | .inUnit e u => do
      let a ← occ ev Φ e
      dependent a (fun v => match v with
        | .meas q F w =>
            if F = u.fam then
              strict [scaleN X ev F u.idx w] (fun vs => match vs with
                | [.num s] =>
                    if s ≤ 0 then pure (.veto (.computation msgScale))
                    else X.applyPrim .div [.num q, .num s]
                | _ => .stuck)
            else .stuck
        | _ => .stuck)
  | .range a b => strict [occ ev Φ a, occ ev Φ b] X.rangeOf
  | .lower e => strict [occ ev Φ e] (fun vs => match vs with
      | [.range lo _] => pure (.val lo)
      | _ => .stuck)
  | .upper e => strict [occ ev Φ e] (fun vs => match vs with
      | [.range _ hi] => pure (.val hi)
      | _ => .stuck)
  | .member a b => strict [occ ev Φ a, occ ev Φ b] X.memberOf
  | .and es => junction false (es.map (occ ev Φ))
  | .or es => junction true (es.map (occ ev Φ))
  | .choose e₀ bs =>
      bs.foldl (fun acc b => branch (occ ev Φ b.1) (occ ev Φ b.2) acc) (occ ev Φ e₀)
  | .veto vk m =>
      pure (fixedN (match vk with
        | .user => .user m
        | .computation => .computation m))
  | .isVeto e => do pure (probe (← occ ev Φ e))
  | .list es => pure (settledN (.list (es.map (fun e => .term e Φ))))
  | .append a b => strict [occ ev Φ a, occ ev Φ b] (fun vs => match vs with
      | [.list l₁, .list l₂] =>
          if l₁.length + l₂.length ≤ maxList then pure (.val (.list (l₁ ++ l₂)))
          else pure (.veto (.computation msgList))
      | _ => .stuck)
  | .map e y b => withList ev Φ e (fun ℓs =>
      pure (settledN (.list (ℓs.map (fun ℓ => .term b (Φ.bindY y ℓ))))))
  | .filter e y c => withList ev Φ e (fun ℓs =>
      strict (ℓs.map (fun ℓ => occ ev (Φ.bindY y ℓ) c))
        (fun vs => do pure (.val (.list (← keepTrue ℓs vs)))))
  | .sort e y k dir => withList ev Φ e (fun ℓs =>
      strict (ℓs.map (fun ℓ => occ ev (Φ.bindY y ℓ) k)) (sortOf X.pr dir ℓs))
  | .find e y c => withList ev Φ e (fun ℓs =>
      ℓs.foldr (fun ℓ acc => branch (occ ev (Φ.bindY y ℓ) c) (force ev ℓ) acc)
        (pure (fixedN (.computation msgNoMatch))))
  | .any e y c => withList ev Φ e (fun ℓs => junction true (ℓs.map (fun ℓ => occ ev (Φ.bindY y ℓ) c)))
  | .all e y c => withList ev Φ e (fun ℓs => junction false (ℓs.map (fun ℓ => occ ev (Φ.bindY y ℓ) c)))
  | .sum e y b ζ => withList ev Φ e (fun ℓs =>
      match ℓs with
      | [] =>
          match ζ with
          | .kind k => pure (settledN k.zero)
          | .own F ω => ownerW ev Φ ω (fun w => pure (settledN (.meas 0 F w)))
          | .loose F => pure (settledN (.meas 0 F none))
      | _ => strict (ℓs.map (fun ℓ => occ ev (Φ.bindY y ℓ) b)) (sumOf X ζ))
  | .product e y b => withList ev Φ e (fun ℓs =>
      match ℓs with
      | [] => pure (fixedN (.computation msgEmpty))
      | _ => strict (ℓs.map (fun ℓ => occ ev (Φ.bindY y ℓ) b)) (productOf X))
  | .top a b => strict [occ ev Φ a, occ ev Φ b] topOf
  | .first e => withList ev Φ e (fun ℓs =>
      match ℓs.head? with
      | some ℓ => force ev ℓ
      | none => pure (fixedN (.computation msgEmpty)))
  | .last e => withList ev Φ e (fun ℓs =>
      match ℓs.getLast? with
      | some ℓ => force ev ℓ
      | none => pure (fixedN (.computation msgEmpty)))

end Rules

/-! ## Fuel-indexed evaluation (`CORE.md` 7.1) -/

/-- `eval_n(P, σ, Φ, e)` with primitives `pr` (`CORE.md` 7.1): `none` at fuel `0`; at fuel
`n + 1` the rule of `e`, every occurrence it reads evaluated at fuel `n`. -/
def eval (pr : Prim C) (P : Program C) (σ : Request C) : Nat → Frame C → Term C → Ev (Res C)
  | 0, _, _ => .none
  | n + 1, Φ, e => step ⟨pr, P, σ⟩ (eval pr P σ n) Φ e

/-- `P, σ, Φ ⊢ e ⇓ out` (`CORE.md` 7.1): `eval_n` is an analysis with outcome `out` for some
fuel `n`. It is the evaluation relation of value typing (7.13). -/
def Evals (pr : Prim C) (P : Program C) (σ : Request C) : EvalRel C :=
  fun Φ e out => ∃ n nd, eval pr P σ n Φ e = .ok nd ∧ nd.ana.out = out

/-! ## Swept and reachable occurrences (`CORE.md` 7.13, 10.4) -/

section
variable (pr : Prim C) (P : Program C)

mutual
  /-- The swept occurrences under `σ` (`CORE.md` 10.4): the least set that contains the root
  occurrences (7.13) and, for every swept value, each element thunk of a list that is a
  term in a frame, and the read of each field of an instance in its instance frame. -/
  inductive Swept (σ : Request C) : Frame C → Term C → Prop where
    | root {d : Def C} {r : Result C} :
        P.def? σ.root = some d → r ∈ d.results → Swept σ ((rootInst P σ).frame d) r.body
    | elem {ℓs : List (Thunk C)} {e : Term C} {Φ : Frame C} :
        SweptValue σ (.list ℓs) → Thunk.term e Φ ∈ ℓs → Swept σ Φ e
    | field {i : Inst C} {d : Def C} {l : Label} {t : Term C} :
        SweptValue σ (.inst i) → P.def? i.def_ = some d →
        d.fieldTerm? l = some t → Swept σ (i.frame d) t

  /-- A swept value (`CORE.md` 10.4): the value of a swept occurrence, or a ready element
  thunk of a swept value. -/
  inductive SweptValue (σ : Request C) : Value C → Prop where
    | occ {Φ : Frame C} {e : Term C} {v : Value C} :
        Swept σ Φ e → Evals pr P σ Φ e (.val v) → SweptValue σ v
    | ready {ℓs : List (Thunk C)} {v : Value C} :
        SweptValue σ (.list ℓs) → Thunk.ready v ∈ ℓs → SweptValue σ v
end

end

/-- The occurrences reachable under `σ` (`CORE.md` 7.13): the swept occurrences, which
contain the root occurrences; and every occurrence that `eval_{n+1}` of a reachable
occurrence evaluates at fuel `n`, which are the entries of its result (10.2). -/
inductive Reachable (pr : Prim C) (P : Program C) (σ : Request C) : Frame C → Term C → Prop where
  | swept {Φ : Frame C} {e : Term C} : Swept pr P σ Φ e → Reachable pr P σ Φ e
  | read {Φ Φ' : Frame C} {e e' : Term C} {n : Nat} {nd nd' : Res C} {b : Bool} :
      Reachable pr P σ Φ e → eval pr P σ (n + 1) Φ e = .ok nd → Entry.mk b Φ' e' nd' ∈ nd.reads →
      Reachable pr P σ Φ' e'

end LemmaCore
