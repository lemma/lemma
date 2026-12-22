module
public import Specification.Ir.CompareStorage

@[expose] public section

namespace Lemma.Ir.Execution

/-- A percent or permille is converted by one exact multiplication.
The unit is already in lowest terms. Only the resulting ratio or the
exact-limit violation enters the heap. -/
inductive RatioWrites (amount violation : List Event → Prop) : List Event → Prop where
  | arithmetic {xs} : ProductWrites xs → RatioWrites amount violation xs
  | value {xs ys} : ProductWrites xs → amount ys → RatioWrites amount violation (xs ++ ys)
  | fault {xs ys} : ProductWrites xs → violation ys → RatioWrites amount violation (xs ++ ys)

/-- Converting a ratio interval visits the supplied endpoints from left
to right. Even if the first is outside the exact limit, the second is
read before merging the causes. Only a host stop cuts the sequence short. -/
inductive RatioRangeWrites (bound : Nat)
    (endpoint pair : Nat → List Event → Prop) : List Event → Prop where
  | left {a xs} : a ≤ bound → endpoint a xs → RatioRangeWrites bound endpoint pair xs
  | right {a b xs ys} : a ≤ b → b ≤ bound → endpoint a xs → endpoint b ys →
      RatioRangeWrites bound endpoint pair (xs ++ ys)
  | finish {a b c xs ys zs} : a ≤ b → b ≤ c → c ≤ bound →
      endpoint a xs → endpoint b ys → pair c zs →
      RatioRangeWrites bound endpoint pair (xs ++ ys ++ zs)

/-- A list of percentages or percentage ranges retains an outcome for
each item until the strict merge. Each conversion has the remaining
request budget available. The ID buffer can be reused for ready thunks
only after the merge succeeds. -/
inductive RatioListStep (bound : Nat)
    (scalar range : Nat → List Event → Prop)
    (merge : Nat → Nat → List Event → Prop) : List Event → Prop where
  | scalar {n xs} : n ≤ bound → scalar n xs → RatioListStep bound scalar range merge xs
  | interval {n xs} : n ≤ bound → range n xs → RatioListStep bound scalar range merge xs
  | results {n k xs} : n ≤ bound → k ≤ bound → merge n k xs →
      RatioListStep bound scalar range merge xs

end Lemma.Ir.Execution
