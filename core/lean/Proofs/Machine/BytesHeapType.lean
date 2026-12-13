module
public import Proofs.Machine.BytesRawGather
public import Proofs.Query.GivenTypeSpace

/-! Each component of a copied type starts its own vector. A keyed type
copies each part, including its dimension, before copying definition ids. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryWorld
open Lemma.Proofs Lemma.ir.syntax Lemma.eval.copies

namespace Lemma.Machine.GlobalBytes

abbrev copyBody {α : Type} (xs : Slice α) (z : RawCursor α) :
    Result (ControlFlow (RawCursor α) (alloc.vec.Vec α)) := do
  if z.2 < xs.len then
    let x ← Slice.index_usize xs z.2
    let v ← z.1.push x
    let j ← z.2 + 1#usize
    ok (.cont (v,j))
  else ok (.done z.1)

theorem copyPathBound {α : Type} {xs : Slice α} {out width} (fit : VecFits xs.val.length width)
    (item : width ≤ 40) (call : loop (copyBody xs) (alloc.vec.Vec.new _,0#usize) = ok out) :
    CountedPushPath (copyBody xs) xs.val.length width (alloc.vec.Vec.new _) out := by
  refine pushPathBound (by simpa using fit) (by omega) call ?_
  intro u i r body
  dsimp only [copyBody] at body
  split at body
  · obtain ⟨x,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨v,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
  · cases Result.ok_injective body
    exact ⟨by scalar_tac,rfl⟩

theorem copyPath {α : Type} {xs : Slice α} {out width} (limit : xs.val.length ≤ 2^32)
    (item : width ≤ 40) (call : loop (copyBody xs) (alloc.vec.Vec.new _,0#usize) = ok out) :
    CountedPushPath (copyBody xs) xs.val.length width (alloc.vec.Vec.new _) out :=
  copyPathBound (requestRoom limit item).1 item call

def FreshCopy {α : Type} (v : alloc.vec.Vec α) (width : Nat) :=
  CountedPushPath (copyBody v.deref) v.val.length width (alloc.vec.Vec.new _) v

def MeasureCopy : Meas → Prop
  | .Ratio => True
  | .Dimension v => FreshCopy v dimBytes

theorem measureCopy {m} (room : MeasSpace m) : MeasureCopy m := by
  cases m with
  | Ratio => trivial
  | Dimension v =>
    have eq := copy_meas_ok (.Dimension v)
    unfold copy_meas at eq
    obtain ⟨w,run,eq⟩ := (bind_eq_ok ..).mp eq
    cases Result.ok_injective eq
    simpa [MeasureCopy,FreshCopy] using copyPathBound (width := dimBytes) (xs := v.deref) (by simpa [idBytes,dimBytes] using room.1) (by decide) run

def ElementCopy : Elem → Prop
  | .Measure m | .Range (.Measure m) => MeasureCopy m
  | .Inst v => FreshCopy v idBytes
  | _ => True

theorem elementCopy {e} (room : ElemSpace e) : ElementCopy e := by
  cases e with
  | Measure m => exact measureCopy room
  | Range r => cases r with
    | Number => trivial
    | Measure m => exact measureCopy room
  | Inst v => simpa [ElementCopy,FreshCopy] using copyPathBound (width := idBytes) (xs := v.deref) (by simpa [idBytes,dimBytes] using room.1) (by decide) (copy_ids_ok v)
  | _ => trivial

def PartCopy : KeyPart → Prop
  | .Plain (.Measure m) | .Range (.Measure m) => MeasureCopy m
  | _ => True

theorem partCopy {p} (room : KeyPartSpace p) : PartCopy p := by
  cases p with
  | Plain part | Range part =>
    cases part with
    | Measure m => exact measureCopy room
    | _ => trivial

abbrev partsBody (ps : alloc.vec.Vec KeyPart) (z : RawCursor KeyPart) :=
  copy_ty_loop.body ps z.1 z.2

def TypeCopy (ty : Ty) :=
  copy_ty ty = ok ty ∧
  match ty with
  | .Elem e | .List e => ElementCopy e
  | .Keyed ds ps =>
      CountedPushPath (partsBody ps) ps.val.length 32 (alloc.vec.Vec.new _) ps ∧
      (∀ p ∈ ps.val, copy_key_part p = ok p ∧ PartCopy p) ∧ FreshCopy ds idBytes

theorem typeCopy {ty} (space : TypeSpace ty) : TypeCopy ty := by
  obtain ⟨call,room⟩ := space
  refine ⟨call,?_⟩
  cases ty with
  | Elem e | List e => exact elementCopy room
  | Keyed ds ps =>
    obtain ⟨defs,parts,each⟩ := room
    unfold copy_ty at call
    obtain ⟨v,run,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨ids,copy,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    refine ⟨pushPathBound (by simpa using parts.1) (by decide) run ?_,
      fun p mem => ⟨(each p mem).1,partCopy (each p mem).2⟩,
      by simpa [FreshCopy] using copyPathBound (width := idBytes) (xs := ds.deref) (by simpa [idBytes] using defs.1) (by decide) copy⟩
    intro u i r body
    dsimp only [partsBody,copy_ty_loop.body] at body
    split at body
    · obtain ⟨p,-,body⟩ := (bind_eq_ok ..).mp body
      rw [copy_key_part_ok,bind_ok] at body
      obtain ⟨v,push,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
    · cases Result.ok_injective body
      exact ⟨by scalar_tac,rfl⟩

end Lemma.Machine.GlobalBytes
