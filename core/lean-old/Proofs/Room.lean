import Proofs.Bounds

/-! How many frames and places there can be, and the parts of the request that frames have. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout evaluation.table Specification

variable {plan : Plan} {request : Request} {owners : List evaluation.intake.Owner} {pending : List Place}
  {t : evaluation.table.Table}

/-- The frames of a table, with more of them, and their slots are within the bound. -/
theorem tree_room (hs : Setting plan request owners) {fs more : List Frame} {es : List Entry}
    (h : Filled plan.program request fs es) (hx : Extended plan.program request fs es more) :
    more.length + (more.map fun frame => sizeOf plan.program frame.scope.val).sum ≤
      plan.bound.val := by
  have hb := places_bound h hs.premises hs.owners hx hs.bound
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

theorem TableOk.isFilled (h : TableIs plan request pending t) :
    Filled plan.program request t.frames.val t.entries.val :=
  TableOk.filled h (TableOk.agree h) t.frames.property

/-- The frames of a table are for elements of lists that are values. -/
theorem TableOk.extended (h : TableIs plan request pending t) :
    Extended plan.program request t.frames.val t.entries.val t.frames.val where
  prefix' := List.prefix_refl _
  tree := h.made.tree
  listed k f ψ o j node each hk ho hn ht := by
    obtain ⟨u, rfl⟩ := exists_index t.frames (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨node', each', n, es, x, hn', ht', hfe, hx, -⟩ := (h.born u f hk).element _ _ ho
    obtain rfl := Option.some.inj (hn.symm.trans hn')
    obtain rfl := Term.Each.inj (ht.symm.trans ht')
    exact ⟨es, (TableOk.isFilled h).fed hfe, (List.getElem?_eq_some_iff.mp hx).1⟩

/-- More frames that are for no elements. -/
theorem Extended.add {p : Program} {fs more new : List Frame} {es : List Entry}
    (h : Extended p request fs es more) (tree : FrameTree p request (more ++ new))
    (hnew : ∀ f ∈ new, ∀ pl j, f.origin ≠ .Element pl j) :
    Extended p request fs es (more ++ new) where
  prefix' := h.prefix'.trans (List.prefix_append _ _)
  tree := tree
  listed k f ψ o j node each hk ho hn ht := by
    rcases get_append hk with hk | ⟨i, -, hi⟩
    · exact h.listed k f ψ o j node each hk ho hn ht
    · exact absurd ho (hnew f (List.mem_of_getElem? hi) _ _)

theorem TableOk.room (hs : Setting plan request owners) (h : TableIs plan request pending t) :
    t.frames.val.length + t.slots.val.length ≤ plan.bound.val := by
  rw [h.length]
  exact tree_room hs (TableOk.isFilled h) (TableOk.extended h)

/-- What can be waited for in a table is not more than a list can be. -/
theorem TableOk.card (hs : Setting plan request owners) (h : TableIs plan request pending t) :
    (needsOf plan.program t.frames.val).card ≤ Usize.max := by
  have h1 := needsOf_card (frames := t.frames.val) hs.conditions
  have h2 := TableOk.room hs h
  have h3 := hs.small
  rw [← h.length] at h1
  have h4 : 4294967295 ≤ Usize.max := by scalar_tac
  omega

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
