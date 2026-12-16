module

@[expose] public section

namespace Lemma.Bytes

/-- Byte limits of a target, independent of the word size of the Lean host. -/
inductive AddressWidth where
  | w32
  | w64

namespace AddressWidth

def bits : AddressWidth → Nat
  | .w32 => 32
  | .w64 => 64

def allocationLimit (w : AddressWidth) : Nat := 2 ^ (w.bits - 1) - 1

def roomLimit (w : AddressWidth) : Nat := 2 ^ (w.bits - 3)

def fits (w : AddressWidth) (n b : Nat) : Prop :=
  (2 * n + 4) * b ≤ w.allocationLimit

/-- The arithmetic scratch vectors include the full product and carry limbs. -/
def hnfLimbs : AddressWidth → Nat
  | .w32 => 2 ^ 26
  | .w64 => 2 ^ 30

def current : AddressWidth :=
  if System.Platform.numBits = 32 then .w32 else .w64

end AddressWidth
end Lemma.Bytes
