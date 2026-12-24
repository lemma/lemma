module
public import Proofs.InputMember
public import Proofs.ListCandidates

/-! The two scans of the site graph inspect the root and every outgoing
edge of a reachable definition. An application can bind a different set of
labels at each incoming edge. -/

@[expose] public section

open Aeneas.Std Lemma.Ir

namespace Lemma.Link.RoomUnit

def MissingOn (P : Program) (A : Annotations) (parent : Nat)
    (outgoing : List (eval.heap.Seg × Usize)) (d l : Nat) : Prop :=
  ∃ x ∈ outgoing, x.2.val = d ∧ MissingAt P d (fun label => UnboundEdge P A parent label x.1) l

/-- The pair is found at the first edge of the list, in its order, at whose definition a list is
missing, and it is the first missing list of that definition there. -/
def FirstOn (P : Program) (A : Annotations) (parent : Nat)
    (outgoing : List (eval.heap.Seg × Usize)) (d l : Nat) : Prop :=
  ∃ i x, outgoing[i]? = some x ∧ x.2.val = d ∧
    FirstAt P d (fun label => UnboundEdge P A parent label x.1) l ∧
    ∀ d' l', ¬MissingOn P A parent (outgoing.take i) d' l'

theorem listsNeverMissing_iff_sites {P : Program} {A : Annotations}
    {edges : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))}
    {sites : alloc.vec.Vec Bool} (typed : WellTyped P A)
    (atSite : ∀ d l, InputAt P A edges sites d l ↔ P.InputMember A d l) :
    ListsNeverMissing P A ↔
      (∀ l, ¬MissingAt P P.root (fun _ => True) l) ∧
      ∀ i v, edges.val[i]? = some v → sites.val[i]? = some true →
        ∀ d l, ¬MissingOn P A i v.val d l := by
  rw [listsNeverMissing_iff_candidates typed]
  constructor
  · intro checked
    constructor
    · rintro l ⟨D,hd,m,mem,missing,rfl,_⟩
      exact checked _ D hd m mem missing ((atSite _ _).mp (.inl rfl))
    · rintro i v hv hs d l ⟨x,hx,eq,D,hd,m,mem,missing,rfl,free⟩
      exact checked _ D hd m mem missing ((atSite _ _).mp
        (.inr ⟨i,v,hv,hs,x,hx,eq,free⟩))
  · rintro ⟨root,others⟩ d D hd m mem missing access
    rcases (atSite _ _).mpr access with rfl | ⟨i,v,hv,hs,x,hx,eq,free⟩
    · exact root _ ⟨D,hd,m,mem,missing,rfl,trivial⟩
    · exact others i v hv hs d _ ⟨x,hx,eq,D,hd,m,mem,missing,rfl,free⟩

end Lemma.Link.RoomUnit
