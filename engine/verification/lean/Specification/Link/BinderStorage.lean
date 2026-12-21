module
public import Specification.Link.ReportStorage

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir.Execution

namespace Lemma.Link

/-- Element sizes for the four buffers owned by a copied scope. -/
structure BinderStorage where
  word : Nat
  dimension : Nat
  key : Nat
  binder : Nat

namespace BinderStorage

open ir.syntax

def measure (s : BinderStorage) : Meas → List Event
  | .Ratio => []
  | .Dimension d => freshEvents d.val.length s.dimension

def part (s : BinderStorage) : Part → List Event
  | .Measure m => s.measure m
  | _ => []

def keyPart (s : BinderStorage) : KeyPart → List Event
  | .Plain p | .Range p => s.part p

def element (s : BinderStorage) : Elem → List Event
  | .Inst ids => freshEvents ids.val.length s.word
  | .Measure m | .Range (.Measure m) => s.measure m
  | _ => []

def typeCopy (s : BinderStorage) : Ty → List Event
  | .Elem e | .List e => s.element e
  | .Keyed ids keys => freshEvents ids.val.length s.word ++
      freshEvents keys.val.length s.key ++ keys.val.flatMap s.keyPart

/-- A cached failure has no type to copy. Each positive hit and each saved
result owns its nested buffers. -/
def cached (s : BinderStorage) (value : Option Ty) : List Event :=
  value.toList.flatMap s.typeCopy

/-- A new head moves into the reserved slot. Only inherited types require
nested storage, in nearest-binder order. -/
def scope (s : BinderStorage) (binders : List Ty) (head : Option Ty) : List Event :=
  freshEvents (head.toList.length + binders.length) s.binder ++ binders.flatMap s.typeCopy

/-- A diagnostic walk plans its requests from the scope in the language
semantics. The corresponding buffers use canonical sets and dimensions. -/
def measureEvents (s : BinderStorage) : Ir.Meas → List Event
  | .ratio => []
  | .dimension d => freshEvents d.support.card s.dimension

def partEvents (s : BinderStorage) : Ir.Part → List Event
  | .measure m => s.measureEvents m
  | _ => []

def keyEvents (s : BinderStorage) : Ir.KeyPart → List Event
  | .plain p | .range p => s.partEvents p

def elemEvents (s : BinderStorage) : Ir.Elem → List Event
  | .inst ds => freshEvents ds.card s.word
  | .measure m | .range (.measure m) => s.measureEvents m
  | _ => []

def tyEvents (s : BinderStorage) : Ir.Ty → List Event
  | .elem e | .list e => s.elemEvents e
  | .keyed ds keys => freshEvents ds.card s.word ++
      freshEvents keys.length s.key ++ keys.flatMap s.keyEvents

def inherited (s : BinderStorage) (types : List Ir.Ty) (count : Nat) : List Event :=
  freshEvents count s.binder ++ types.flatMap s.tyEvents

end BinderStorage
end Lemma.Link

namespace Lemma.Link

structure BinderLayout where
  sizes : BinderStorage
  word : sizes.word ≤ 8
  dimension : sizes.dimension ≤ 16
  key : sizes.key ≤ 128
  binder : sizes.binder ≤ 128

structure BinderRequest where
  inherited : List Ir.Ty
  count : Nat

def BinderRequest.events (r : BinderRequest) (layout : BinderLayout) : List Event :=
  layout.sizes.inherited r.inherited r.count

end Lemma.Link
