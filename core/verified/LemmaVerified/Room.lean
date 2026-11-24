import LemmaVerified.Counting
import LemmaVerified.Frames

/-! How many frames and places there can be, and the parts of the request that frames have. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables Rules

variable {plan : Plan} {request : Request} {owners : List intake.Owner} {pending : List Place}
  {t : tables.Table}

/-- The frames and the slots of all frames are within the bound. -/
theorem tree_room (hs : Setting plan request owners) {fs : List Frame}
    (h : FrameTree plan.program request fs) :
    fs.length + (fs.map fun frame => sizeOf plan.program frame.scope.val).sum ≤ plan.bound.val := by
  have hb := places_bound hs.premises hs.owners h hs.bound
  have : ∀ l : List Frame, (l.map fun frame => sizeOf plan.program frame.scope.val + 1).sum =
      l.length + (l.map fun frame => sizeOf plan.program frame.scope.val).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      omega
  rw [this] at hb
  exact hb

theorem TableOk.room (hs : Setting plan request owners) (h : TableIs plan request pending t) :
    t.frames.val.length + t.slots.val.length ≤ plan.bound.val := by
  rw [h.length]
  exact tree_room hs h.made.tree

/-- The part of the request that a frame has, and its owner. -/
theorem frame_owner (hs : Setting plan request owners) (h : TableIs plan request pending t)
    {i : Nat} {frame : Frame} {scope : Scope} (hf : t.frames.val[i]? = some frame)
    (hsc : scopeAt plan.program frame = some scope) {n : Usize} (hn : frame.part = some n) :
    ∃ part owner, request.parts.val[n.val]? = some part ∧ owners[n.val]? = some owner ∧
      owner.definition = definitionOf scope := by
  have key : ∃ owner, owners[n.val]? = some owner ∧ owner.definition = definitionOf scope := by
    by_cases hb : NotBody scope
    · exact part_owner hs.premises hs.owners h.made.tree hf hn hsc hb
    · unfold NotBody at hb
      push Not at hb
      obtain ⟨e, d, rfl⟩ := hb
      obtain ⟨scope', hfo⟩ := h.made.each i frame hf
      have hss : scope' = .Body e d := by
        have := hfo.atScope
        rw [hsc] at this
        exact (Option.some.inj this).symm
      subst hss
      obtain ⟨inst, definition, h1, -, h3, h4, h5⟩ := hfo.instance' d rfl
      have hsi : scopeAt plan.program inst = some (.Definition d) := by
        obtain ⟨⟨hs1, -⟩, -, -⟩ := premises_definition hs.premises h3
        rw [scopeAt, h4]
        exact hs1
      exact part_owner (scope := .Definition d) hs.premises hs.owners h.made.tree h1 (h5.1.trans hn)
        hsi fun e d h => by simp at h
  obtain ⟨owner, ho, hod⟩ := key
  have hl := (List.getElem?_eq_some_iff.mp ho).1
  rw [hs.owners.length] at hl
  exact ⟨_, owner, List.getElem?_eq_getElem hl, ho, hod⟩

/-- The instance frame of a definition has the part of an owner of its instance. -/
theorem instance_part (hs : Setting plan request owners) (h : TableIs plan request pending t)
    {i : Nat} {frame : Frame} {d : Usize} (hf : t.frames.val[i]? = some frame)
    (hsc : scopeAt plan.program frame = some (.Definition d)) {n : Usize}
    (hn : frame.part = some n) : ∃ part owner, request.parts.val[n.val]? = some part ∧
      owners[n.val]? = some owner ∧ OwnerOf owner d frame.origin := by
  obtain ⟨owner, ho, hod⟩ := definition_part_owner hs.premises hs.owners h.made.tree hf hn hsc
  have hl := (List.getElem?_eq_some_iff.mp ho).1
  rw [hs.owners.length] at hl
  exact ⟨_, owner, List.getElem?_eq_getElem hl, ho, hod⟩

end Lemma.Proofs
