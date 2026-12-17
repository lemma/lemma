module
public import Proofs.Machine.BytesHeapPut
public import Proofs.Machine.BytesHeapType

/-! The arrays written by place are monotone across intern calls. Recover
the bound for each actual destination from the enclosing heap, independently
of any changes to its index or lookup tables. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryWorld
open Lemma.Proofs Lemma.eval.heap

namespace Lemma.Machine.GlobalBytes

def ArrayBytes {α : Type} (v : Chunks α) (width : Nat) :=
  VecFits v.val.length chunkBytes ∧ ChunksFit v.val width

structure StoreBytes (h : Heap) : Prop where
  cells : VecFits h.cells.val.length cellBytes
  ids : ArrayBytes h.ids idBytes
  words : ArrayBytes h.words wordBytes
  dims : ArrayBytes h.dims dimBytes
  rows : ArrayBytes h.rows rowBytes
  args : ArrayBytes h.args argBytes
  enclosings : ArrayBytes h.enclosings enclosingBytes
  types : VecFits h.types.val.length tyBytes

theorem arrayPrefix {α : Type} {v u : Chunks α} {width}
    (ext : ChunksExtend v.val u.val) (room : ArrayBytes u width) : ArrayBytes v width := by
  constructor
  · apply VecFits.mono room.1 _ le_rfl
    by_contra! gt
    obtain ⟨w,get,-⟩ := ext _ _ (List.getElem?_eq_getElem gt)
    simp at get
  intro w mem
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨y,pos,pre⟩ := ext i w get
  exact VecFits.mono (room.2 y (List.mem_of_getElem? pos)) pre.length_le le_rfl

theorem storePrefix {h last : Heap} (ext : HeapExtends h last) (bytes : HeapBytes last) :
    StoreBytes h := by
  obtain ⟨cells,ids,words,dims,rows,args,en,types,-,-,-,-,i,w,d,r,a,e,-⟩ := bytes
  exact ⟨VecFits.mono cells ext.cells.length_le le_rfl,arrayPrefix ext.ids ⟨ids,i⟩,
    arrayPrefix ext.words ⟨words,w⟩,arrayPrefix ext.dims ⟨dims,d⟩,arrayPrefix ext.rows ⟨rows,r⟩,
    arrayPrefix ext.args ⟨args,a⟩,arrayPrefix ext.enclosings ⟨en,e⟩,
    VecFits.mono types ext.types.length_le le_rfl⟩

def StoredRange {α : Type} (old : Chunks α) (a b : Slice α) (out : Chunks α) (width : Nat) :=
  (∃ inst span, put inst old a b = ok (span,out)) ∧ PutPath old a b out width

theorem storedRange {α : Type} {old out : Chunks α} {width inst a b span}
    (size : width ≤ 40) (call : put inst old a b = ok (span,out)) (room : ArrayBytes out width) :
    StoredRange old a b out width :=
  ⟨⟨inst,span,call⟩,putPath size call room.1 room.2⟩

abbrev singleRange {α : Type} (old : Chunks α) (a : Slice α) :=
  StoredRange old a (Array.to_slice (Std.Array.empty α))

def NumberPut (h hv : Heap) : NumberDraft → Prop
  | .Small _ => h.words = hv.words
  | .Large _ n d => StoredRange h.words n d hv.words wordBytes

theorem numberPut {h hv : Heap} {x n} (call : h.put_number x = ok (n,hv))
    (room : ArrayBytes hv.words wordBytes) : NumberPut h hv x ∧ h.dims = hv.dims := by
  cases x with
  | Small => cases Result.ok_injective call; exact ⟨rfl,rfl⟩
  | Large =>
    obtain ⟨⟨s,v⟩,put,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨storedRange (by decide) put room,rfl⟩

def RequirementPut (h hv : Heap) : ReqDraft → Prop
  | .Shape t => TypeCopy t ∧ h.types.push t = ok hv.types ∧ PushRoom hv.types.val.length tyBytes
  | .ScalePositive _ _ q => NumberPut h hv q
  | .InsideDomain _ vs | .PrecisionEnough _ vs | .Match vs | .KeysDistinct vs | .Stated _ vs =>
    singleRange h.ids vs hv.ids idBytes
  | _ => hv = h

theorem requirementPut {h hv : Heap} {r req} (call : h.put_req r = ok (req,hv))
    (space : ∀ t, r = .Shape t → TypeSpace t) (room : StoreBytes hv) :
    RequirementPut h hv r := by
  cases r with
  | Shape t =>
    have copy := typeCopy (space t rfl)
    simp only [Heap.put_req,copy.1,bind_ok] at call
    obtain ⟨v,push,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨i,-,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨copy,push,pushRoom room.types (by decide)⟩
  | ScalePositive =>
    obtain ⟨⟨n,y⟩,num,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact (numberPut num room.words).1
  | InsideDomain | PrecisionEnough | Match | KeysDistinct | Stated =>
    simp only [Heap.put_req,lift,bind_ok] at call
    obtain ⟨⟨s,v⟩,put,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact storedRange (by decide) put room.ids
  | _ => cases Result.ok_injective call; rfl

def ShapeSpace (d : Draft) := ∀ i t, d = .Source i (.Shape t) → TypeSpace t

def PlacePath (h hv : Heap) : Draft → Prop
  | .Num x => NumberPut h hv x
  | .Radical _ a | .Pair _ a => singleRange h.dims a hv.dims dimBytes
  | .Amount x m => NumberPut h hv x ∧
    match m with
    | .Ratio => h.dims = hv.dims
    | .Dimension a => singleRange h.dims a hv.dims dimBytes
  | .Text w => singleRange h.words w hv.words wordBytes
  | .List vs | .Violation vs => singleRange h.ids vs hv.ids idBytes
  | .Keyed rows vs => singleRange h.rows rows hv.rows rowBytes ∧ singleRange h.ids vs hv.ids idBytes
  | .Instance _ _ args => singleRange h.args args hv.args argBytes
  | .Subject _ _ en => singleRange h.enclosings en hv.enclosings enclosingBytes
  | .Source _ r => RequirementPut h hv r
  | _ => hv = h

theorem placePath {h hv : Heap} {d c} (call : h.place d = ok (c,hv))
    (space : ShapeSpace d) (room : StoreBytes hv) : PlacePath h hv d := by
  cases d with
  | Num =>
    obtain ⟨⟨n,y⟩,num,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact (numberPut num room.words).1
  | Amount x m =>
    obtain ⟨⟨n,y⟩,num,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨m1,z⟩,meas,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    cases m with
    | Ratio =>
      cases Result.ok_injective meas
      exact numberPut num room.words
    | Dimension a =>
      simp only [Heap.put_measure,lift,bind_ok] at meas
      obtain ⟨⟨s,v⟩,put,meas⟩ := (bind_eq_ok ..).mp meas
      cases Result.ok_injective meas
      obtain ⟨number,same⟩ := numberPut num room.words
      refine ⟨?_,?_⟩
      · cases x <;> exact number
      · rw [same]
        exact storedRange (by decide) put room.dims
  | Source i r =>
    obtain ⟨⟨req,y⟩,make,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact requirementPut make (by rintro t rfl; exact space i t rfl) room
  | Keyed =>
    simp only [Heap.place,lift,bind_ok] at call
    obtain ⟨⟨s,v⟩,rows,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨t,u⟩,ids,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨storedRange (by decide) rows room.rows,storedRange (by decide) ids room.ids⟩
  | Radical | Pair | Text | List | Violation | Instance | Subject =>
    simp only [Heap.place,lift,bind_ok] at call
    obtain ⟨⟨s,v⟩,put,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    first
    | exact storedRange (by decide) put room.words
    | exact storedRange (by decide) put room.dims
    | exact storedRange (by decide) put room.ids
    | exact storedRange (by decide) put room.args
    | exact storedRange (by decide) put room.enclosings
  | _ => cases Result.ok_injective call; rfl

end Lemma.Machine.GlobalBytes
