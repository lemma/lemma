module
public import Proofs.Query.RustSearchLoop
public import Proofs.Heap.Copy
public import Proofs.TypeSound.F_Read
public import Proofs.Machine.BytesCapacity

/-! A member type is copied into the shape probe, and again into a
supplied violation. Count the vectors inside the copy separately. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Machine

namespace Lemma.Link.QueryWorld

def MeasSpace : ir.syntax.Meas → Prop
  | .Ratio => True
  | .Dimension v => GraphRoom v.val.length 16

def RangeSpace : ir.syntax.RangeOf → Prop
  | .Number => True
  | .Measure m => MeasSpace m

def KeyPartSpace : ir.syntax.KeyPart → Prop
  | .Plain (.Measure m) | .Range (.Measure m) => MeasSpace m
  | _ => True

def ElemSpace : ir.syntax.Elem → Prop
  | .Measure m => MeasSpace m
  | .Range r => RangeSpace r
  | .Inst ds => GraphRoom ds.val.length 8
  | _ => True

def TypeSpace (ty : ir.syntax.Ty) : Prop :=
  eval.copies.copy_ty ty = ok ty ∧
  match ty with
  | .Elem e | .List e => ElemSpace e
  | .Keyed ds parts => GraphRoom ds.val.length 8 ∧ GraphRoom parts.val.length 32 ∧
      ∀ p ∈ parts.val, eval.copies.copy_key_part p = ok p ∧ KeyPartSpace p

theorem measureSpace {m M} (rep : MeasRep m M) : MeasSpace m := by
  cases m <;> cases M <;> try exact rep.elim
  · trivial
  have bound := dimListRep_length rep
  unfold nameLimit at bound
  exact graphRoom (by unfold VecFits isizeMax; omega) (by decide)

theorem definitionSpace {ds s} (rep : SetRep ds s) : GraphRoom ds.val.length 8 := by
  have bound := pairwise_lt_length_le rep.1 rep.2.1
  simp only [ids,List.length_map,nameLimit] at bound
  exact graphRoom (by unfold VecFits isizeMax; omega) (by decide)

theorem elementSpace {e E} (rep : ElemRep e E) : ElemSpace e := by
  cases e <;> cases E <;> try exact rep.elim
  all_goals try first | trivial | exact measureSpace rep | exact definitionSpace rep
  rename_i r R
  cases r <;> cases R <;> first | trivial | exact measureSpace rep

theorem keyPartSpace {p P} (rep : KeyPartRep p P) : KeyPartSpace p := by
  cases p <;> cases P <;> try exact rep.elim
  all_goals
    rename_i a b
    cases a <;> cases b <;> first | trivial | exact measureSpace rep

theorem memberTypeSpace {c : Ctx} {i : Nat} {D : Definition} {l : Nat} {m : MemberDecl} {ty} (repr : c.Representable)
    (defn : c.prog.definitions[i]? = some D) (member : D.member l = some m)
    (rep : TyRep ty m.ty) : TypeSpace ty := by
  have counted := (repr.1.2.2.1.2.2.2.1 D (List.mem_of_getElem? defn)).2.2.2.1 m
    (member_mem_label member).1
  refine ⟨copy_ty_ok _,?_⟩
  generalize m.ty = T at rep counted
  cases ty <;> cases T <;> try first | exact rep.elim | exact elementSpace rep
  obtain ⟨defs,parts⟩ := rep
  have len := parts.length_eq.trans_le counted.2.1.le
  unfold nameLimit at len
  refine ⟨definitionSpace defs,graphRoom (by unfold VecFits isizeMax; omega) (by decide),?_⟩
  intro p mem
  obtain ⟨_,_,part⟩ := QuerySearch.forall₂_mem_left parts mem
  exact ⟨copy_key_part_ok _,keyPartSpace part⟩

end Lemma.Link.QueryWorld
