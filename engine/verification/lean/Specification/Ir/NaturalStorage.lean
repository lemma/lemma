module
public import Specification.Ir.Preparation

@[expose] public section

namespace Lemma.Ir.Execution

/-- A natural uses base 2^32 and stores four bytes per limb. A zero result
owns no limbs. The working vector is retained if already canonical. -/
def limbEvents (working significant : Nat) : List Event :=
  freshEvents working 4 ++ if significant = working then [] else freshEvents significant 4

/-- The arithmetic work vector includes the carry slot for addition and
all possible high limbs for multiplication. The representation of the
result determines whether a shorter allocation is needed. -/
def addLimbEvents (left right significant : Nat) : List Event :=
  limbEvents (max left right + 1) significant

def subtractLimbEvents (left significant : Nat) : List Event :=
  limbEvents left significant

def productLimbEvents (left right significant : Nat) : List Event :=
  limbEvents (left + right) significant

end Lemma.Ir.Execution
