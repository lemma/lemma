module
public import Specification.Ir.Representable
public import Specification.Ir.VectorGrowth

/-! Indexed input delivery before intake. An index in the path table
names a key. Two such indices may name the same key. -/

@[expose] public section

namespace Lemma.Ir.Execution

/-- A missing prefix starts at the root. A supplied prefix must already
have been resolved before this suffix. -/
def inputPrefix {α : Type} (previous : List α) (root : α)
    (parent : Option Nat) : Option α :=
  match parent with
  | none => some root
  | some i => previous[i]?

/-- One step for every path, including paths not used in an entry. -/
inductive ResolvedPaths (prefixes : List (Option Nat)) : List Key → List Key → Prop where
  | nil : ResolvedPaths prefixes [] []
  | next {parts keys parent suffix} :
    ResolvedPaths prefixes parts keys →
    inputPrefix keys [] (prefixes[parts.length]?.join) = some parent →
    Key.Named suffix →
    ResolvedPaths prefixes (parts ++ [suffix]) (keys ++ [parent ++ suffix])

/-- Excess prefix entries fail before the loop. Otherwise the accepted
prefix ends just before the first invalid parent or unnamed suffix. -/
def RejectedPath (prefixes : List (Option Nat)) (parts : List Key) (i : Nat) : Prop :=
  (parts.length < prefixes.length ∧ i = parts.length) ∨
  (prefixes.length ≤ parts.length ∧ ∃ keys suffix,
    ResolvedPaths prefixes (parts.take i) keys ∧ parts[i]? = some suffix ∧
    (inputPrefix keys [] (prefixes[i]?.join) = none ∨ ¬ Key.Named suffix))

inductive BindingError where
  | path (index : Nat)
  | duplicate (index : Nat)
  | value (index : Nat)

/-- Duplicate detection uses the resolved key. Its diagnostic reports
the index in the input, even when another spelling gave the same key. -/
def resolveBinding {α : Type} (keys : List α) (seen : α → Bool) (values path value : Nat) :
    Except BindingError (α × Nat) :=
  match keys[path]? with
  | none => .error (.path path)
  | some key =>
    if seen key then .error (.duplicate path)
    else if values ≤ value then .error (.value value)
    else .ok (key,value)

def inputPathStorage (count word : Nat) : List Event :=
  if count ≤ 32 then [] else bufferEvents 0 word count

end Lemma.Ir.Execution
