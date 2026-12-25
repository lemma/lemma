module
public import Specification.Ir.WidePass

@[expose] public section

namespace Lemma.Ir

/-- A structural certificate that no pending source can end in this label.
Only scalar inputs without bindings are leaves. An amount can read named
units, and a bound input can force a caller's expression. Neither may be
ruled out just by looking at the local label. -/
inductive LabelFree (P : Program) (l : Nat × Bool) : Place → Prop where
  | input {Φ : Frame} {j D m} (definition : P.definitions[Φ.instance.definition]? = some D)
      (member : D.member j = some m) (free : Φ.instance.argument j = none)
      (scalar : m.ty = .elem .boolean ∨ m.ty = .elem .number) (different : (j,Φ.instance.path.isEmpty) ≠ l) :
      LabelFree P l ⟨Φ,.given j none⟩
  | number {Φ q} : LabelFree P l ⟨Φ,.number q⟩
  | boolean {Φ b} : LabelFree P l ⟨Φ,.boolean b⟩
  | text {Φ t} : LabelFree P l ⟨Φ,.text t⟩
  | name {Φ : Frame} {j D m} (definition : P.definitions[Φ.instance.definition]? = some D)
      (member : D.member j = some m) (child : LabelFree P l ⟨Φ.instance.frame j,m.expr⟩) :
      LabelFree P l ⟨Φ,.name j⟩
  | prim {Φ op args} (all : ∀ a ∈ args, LabelFree P l ⟨Φ,a⟩) :
      LabelFree P l ⟨Φ,.prim op args⟩
  | stated {Φ goal args ty} (all : ∀ a ∈ args, LabelFree P l ⟨Φ,a⟩) :
      LabelFree P l ⟨Φ,.violate goal args ty⟩
  | inspect {Φ x} (child : LabelFree P l ⟨Φ,x⟩) : LabelFree P l ⟨Φ,.isVeto x⟩

/-- A decision shared by paths with the same final label and root status.
Every row still needs its own selected path. Distinct bindings and
row instances continue to have distinct condition identities. -/
def LabelPass (c : Ctx) (A : Annotations) (π : Place) (guards : Set Place) (l : Nat × Bool) : Prop :=
  WidePass c A π guards fun q => ¬ LabelFree c.prog l q

def GuardedDemand (c : Ctx) (A : Annotations) (π : Place) (guards : Set Place) (k : Key) : Prop :=
  WideDemand c A π k ∧ ∀ l, k.getLast? = some (.label l) → LabelPass c A π guards (l,k.tail.isEmpty)

/-- `open`: the keys without a value that can give the place a value, as `query` returns them. No
other key without a value can. It can hold a key that cannot either (`Answering.supplied_zero_query`). -/
abbrev Open (c : Ctx) (A : Annotations) (π : Place) : Key → Prop :=
  GuardedDemand c A π Set.univ

end Lemma.Ir
