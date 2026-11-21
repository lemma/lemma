import Lean.Data.Json
import LemmaCore.Eval

/-!
# Differential test oracle

Reads one JSON document on stdin, `{"cases": [case, ...]}`, evaluates every case with
`LemmaCore.evaluate` over exact rationals, and prints `{"cases": [report, ...]}`.
The Rust driver is the crate `oracle/` at the repository root, which also documents
the format.

A case is `{"defs": [...], "binders": [...], "request": [...]}`; the root is the first
definition. Terms are objects tagged by `"t"`. A report is `{"results": [...]}`, one
entry per result of the root, or `{"error": message}` when the case does not parse.
-/

open Lean (Json)
open LemmaCore

namespace Oracle

/-! ## Exact rationals -/

/-- A normalized rational: positive denominator, numerator and denominator coprime. -/
structure Q where
  num : Int
  den : Nat
  deriving BEq

namespace Q

/-- The normalized rational `n / d`, for `d ≠ 0`. -/
def make (n d : Int) : Q :=
  let n' := if d < 0 then -n else n
  let d' := d.natAbs
  let g := Nat.gcd n'.natAbs d'
  ⟨n' / (g : Int), d' / g⟩

def add (a b : Q) : Q := make (a.num * b.den + b.num * a.den) (a.den * b.den)
def sub (a b : Q) : Q := make (a.num * b.den - b.num * a.den) (a.den * b.den)
def mul (a b : Q) : Q := make (a.num * b.num) (a.den * b.den)

/-- `none` on division by zero. -/
def div (a b : Q) : Option Q :=
  if b.num == 0 then none else some (make (a.num * b.den) (a.den * b.num))

def cmp (a b : Q) : Ordering := compare (a.num * b.den) (b.num * a.den)

def render (q : Q) : String := s!"{q.num}/{q.den}"

end Q

/-- The scalar kinds of the generated programs: numbers only. -/
inductive Kind where
  | number

/-- The primitives over exact rationals, as `core/src/prim.rs` computes them for numbers. -/
def prim : Prim Q Kind where
  apply op vs :=
    match op, vs with
    | .add, [.scalar a, .scalar b] => .ok (.scalar (a.add b))
    | .sub, [.scalar a, .scalar b] => .ok (.scalar (a.sub b))
    | .mul, [.scalar a, .scalar b] => .ok (.scalar (a.mul b))
    | .div, [.scalar a, .scalar b] =>
      match a.div b with
      | some q => .ok (.scalar q)
      | none => .computation
    | .gt, [.scalar a, .scalar b] => .ok (.bool (a.cmp b == .gt))
    | .lt, [.scalar a, .scalar b] => .ok (.bool (a.cmp b == .lt))
    | .ge, [.scalar a, .scalar b] => .ok (.bool (a.cmp b != .lt))
    | .le, [.scalar a, .scalar b] => .ok (.bool (a.cmp b != .gt))
    | .is, [.scalar a, .scalar b] => .ok (.bool (a == b))
    | .is, [.bool a, .bool b] => .ok (.bool (a == b))
    | .isNot, [.scalar a, .scalar b] => .ok (.bool (a != b))
    | .isNot, [.bool a, .bool b] => .ok (.bool (a != b))
    | .not, [.bool b] => .ok (.bool !b)
    | _, _ => .bug
  compare a b :=
    match a, b with
    | .scalar x, .scalar y => some (x.cmp y)
    | _, _ => none
  equal a b :=
    match a, b with
    | .scalar x, .scalar y => some (x == y)
    | .bool x, .bool y => some (x == y)
    | _, _ => none
  place s _ := s
  ofNat n := ⟨n, 1⟩
  toNat q := if q.den == 1 && q.num ≥ 0 then some q.num.toNat else none
  fits _ k :=
    match k with
    | .number => true

/-! ## Reading a case -/

def field (j : Json) (name : String) : Except String Json := j.getObjVal? name

def arr (j : Json) (name : String) : Except String (List Json) := do
  return (← j.getObjValAs? (Array Json) name).toList

def parseQ (j : Json) : Except String Q := do
  let n ← j.getObjValAs? Int "n"
  let d ← j.getObjValAs? Int "d"
  if d == 0 then throw "a rational with a zero denominator" else return Q.make n d

def parseOp : String → Except String Op
  | "add" => pure .add
  | "sub" => pure .sub
  | "mul" => pure .mul
  | "div" => pure .div
  | "gt" => pure .gt
  | "lt" => pure .lt
  | "ge" => pure .ge
  | "le" => pure .le
  | "is" => pure .is
  | "is_not" => pure .isNot
  | "not" => pure .not
  | other => throw s!"unknown operator {other}"

def parseFold : String → Except String FoldKind
  | "sum" => pure .sum
  | "avg" => pure .avg
  | "product" => pure .product
  | "min" => pure .min
  | "max" => pure .max
  | "count" => pure .count
  | "any" => pure .any
  | "all" => pure .all
  | other => throw s!"unknown fold {other}"

def optMessage (j : Json) : Except String (Option String) :=
  match j.getObjVal? "m" with
  | .ok .null => pure none
  | .ok m => do return some (← m.getStr?)
  | .error _ => pure none

partial def parseTerm (j : Json) : Except String (Term Q) := do
  let tag ← j.getObjValAs? String "t"
  let sub (name : String) : Except String (Term Q) := do parseTerm (← field j name)
  let subs (name : String) : Except String (List (Term Q)) := do (← arr j name).mapM parseTerm
  let binder : Except String Nat := j.getObjValAs? Nat "b"
  match tag with
  | "num" => return .lit (.scalar (← parseQ j))
  | "bool" => return .lit (.bool (← j.getObjValAs? Bool "v"))
  | "veto" => return .veto (← optMessage j)
  | "param" => return .param (← j.getObjValAs? Nat "def") (← j.getObjValAs? Nat "i")
  | "result" => return .result (← j.getObjValAs? Nat "def") (← j.getObjValAs? Nat "i")
  | "bound" => return .bound (← binder)
  | "project" => return .project (← sub "record") (← j.getObjValAs? String "field")
  | "apply" =>
    let args ← (← arr j "args").mapM (fun a => do
      return ((← a.getObjValAs? Nat "i"), (← parseTerm (← field a "term"))))
    return .apply (← j.getObjValAs? Nat "def") (← j.getObjValAs? String "name") args []
  | "op" => return .op (← parseOp (← j.getObjValAs? String "op")) (← subs "args")
  | "and" => return .and (← subs "args")
  | "or" => return .or (← subs "args")
  | "choose" =>
    let branches ← (← arr j "branches").mapM (fun br => do
      return ((← parseTerm (← field br "if")), (← parseTerm (← field br "then"))))
    return .choose (← sub "default") branches
  | "is_veto" => return .isVeto (← sub "arg")
  | "list" => return .listLit (← subs "elems")
  | "empty_list" => return .emptyList
  | "map" => return .map (← sub "list") (← binder) (← sub "body")
  | "fold" =>
    let kind ← parseFold (← j.getObjValAs? String "kind")
    let zero := match kind with
      | .sum => some (Q.make 0 1)
      | _ => none
    return .fold kind (← sub "list") (← binder) (← sub "body") zero
  | "filter" => return .filter (← sub "list") (← binder) (← sub "body")
  | "find" => return .find (← sub "list") (← binder) (← sub "body")
  | "first" => return .first (← sub "list")
  | "last" => return .last (← sub "list")
  | other => throw s!"unknown term {other}"

def parseTy : String → Except String (Ty Kind)
  | "number" => pure (.scalar .number)
  | "bool" => pure .bool
  | "inner" => pure (.inst [1])
  | other => throw s!"unknown type {other}"

def parsePred (j : Json) : Except String (Pred Q) :=
  match j.getObjVal? "minimum", j.getObjVal? "maximum" with
  | .ok t, _ => do return .minimum (← parseTerm t)
  | _, .ok t => do return .maximum (← parseTerm t)
  | _, _ => throw "a predicate is a minimum or a maximum"

def parseParam (j : Json) : Except String (ParamDecl Q Kind) := do
  let default ← match j.getObjVal? "default" with
    | .ok .null => pure none
    | .ok t => do pure (some (← parseTerm t))
    | .error _ => pure none
  return {
    name := ← j.getObjValAs? String "name"
    kind := .scalar
    ty := ← parseTy (← j.getObjValAs? String "ty")
    default := default
    preds := ← (← arr j "preds").mapM parsePred }

def parseResult (j : Json) : Except String (ResultDecl Q Kind) := do
  return {
    name := ← j.getObjValAs? String "name"
    ty := ← parseTy (← j.getObjValAs? String "ty")
    body := ← parseTerm (← field j "body") }

def parseDef (j : Json) : Except String (Def Q Kind) := do
  return {
    name := ← j.getObjValAs? String "name"
    params := ← (← arr j "params").mapM parseParam
    results := ← (← arr j "results").mapM parseResult
    providers := [] }

def splitKey (k : String) : Key := k.splitOn "."

def parseEntry (j : Json) : Except String (Key × ReqVal Q) := do
  let key := splitKey (← j.getObjValAs? String "key")
  match j.getObjVal? "bool" with
  | .ok b => return (key, .value (.bool (← b.getBool?)))
  | .error _ => return (key, .value (.scalar (← parseQ (← field j "number"))))

/-! ## Writing a report -/

def joinKey (k : Key) : String := ".".intercalate k

/-- Dot-joined keys, sorted and without duplicates. -/
def keySet (ks : List Key) : Json :=
  let sorted := (ks.map joinKey).mergeSort (fun a b => decide (a ≤ b))
  Json.arr (sorted.eraseDups.map Json.str).toArray

def reasonJson : Reason → Json
  | .missing keys => Json.mkObj [("veto", "missing"), ("keys", keySet keys)]
  | .computation => Json.mkObj [("veto", "computation")]
  | .invalidData key => Json.mkObj [("veto", "invalid_data"), ("key", Json.str (joinKey key))]
  | .user m =>
    Json.mkObj [("veto", "user"), ("message", match m with | some s => Json.str s | none => Json.null)]
  | .badRequest key => Json.mkObj [("veto", "bad_request"), ("key", Json.str (joinKey key))]
  | .outOfFuel => Json.mkObj [("veto", "out_of_fuel")]
  | .bug => Json.mkObj [("veto", "bug")]

def outcomeJson : Outcome Q → Json
  | .val (.bool b) => Json.mkObj [("value", Json.bool b)]
  | .val (.scalar q) => Json.mkObj [("value", Json.str q.render)]
  | .val (.inst i) => Json.mkObj [("instance", Json.str (joinKey i.path))]
  | .val (.list _) => Json.mkObj [("list", Json.null)]
  | .veto r => reasonJson r

def fuel : Nat := 100000

def runCase (j : Json) : Except String Json := do
  let defs ← (← arr j "defs").mapM parseDef
  let binders ← (← arr j "binders").mapM (fun b => b.getStr?)
  let entries ← (← arr j "request").mapM parseEntry
  let program : Program Q Kind := { defs := defs, implicits := [], binders := binders }
  let zero := Q.make 0 1
  let ctx : Ctx Q := { root := 0, zone := 0, now := zero, effective := zero }
  let request : Request Q := fun k => (entries.find? (·.1 == k)).map (·.2)
  match evaluate program prim ctx request fuel with
  | none => throw "the root names no definition"
  | some results =>
    return Json.mkObj [("results", Json.arr (results.map (fun (name, a) =>
      Json.mkObj [
        ("name", Json.str name),
        ("outcome", outcomeJson a.outcome),
        ("open", keySet a.opn),
        ("ask", keySet a.ask)])).toArray)]

end Oracle

def main : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  match Json.parse input >>= (fun j => Oracle.arr j "cases") with
  | .error e =>
    IO.eprintln s!"oracle: {e}"
    return 1
  | .ok cases =>
    let reports := cases.map (fun c =>
      match Oracle.runCase c with
      | .ok r => r
      | .error e => Json.mkObj [("error", Json.str e)])
    IO.println (Json.mkObj [("cases", Json.arr reports.toArray)]).compress
    return 0
