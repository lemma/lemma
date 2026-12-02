module
public import Proofs.Reasons.TypingMemberBase

/-! The member that the spot names, as the Rust and the Lean hold it. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

theorem vecIndexOk {T : Type} (v : alloc.vec.Vec T) (i : Usize) {x : T}
    (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x := by
  simp [alloc.vec.Vec.index_slice_index, vec_idx i h]

/-- The member at the index `mi` of the definition `d`, with the label `ll` of the spot. -/
structure MemEnv (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (d mi : Usize) (dl ll : Nat) (D : Definition) (m : MemberDecl)
    (rd : ir.program.Definition) (rm : ir.program.Member) : Prop where
  hin : PlanInputs rp ra P A
  hd : NatRep d dl
  hD : P.definitions[dl]? = some D
  hrd : rp.definitions.val[d.val]? = some rd
  hdr : DefRep rp.exprs.nodes.val rd D
  hm : D.members[mi.val]? = some m
  hrm : rd.members.val[mi.val]? = some rm
  hmr : MemberRep rp.exprs.nodes.val rm m
  hmem : D.member ll = some m
  hlab : m.label = ll

theorem MemEnv.idx_def {rp ra P A d mi dl ll D m rd rm} (E : MemEnv rp ra P A d mi dl ll D m rd rm) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Definition)
      rp.definitions d = ok rd := vecIndexOk _ _ E.hrd

theorem MemEnv.idx_mem {rp ra P A d mi dl ll D m rd rm} (E : MemEnv rp ra P A d mi dl ll D m rd rm) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Member) rd.members mi =
      ok rm := vecIndexOk _ _ E.hrm

theorem member_of_find {D : Definition} {l : Nat} {m : MemberDecl} (h : D.member l = some m) :
    m ∈ D.members ∧ m.label = l := by
  unfold Definition.member at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The reasons of the typing at the spot of a member are those of the member that the label names,
filtered. -/
theorem tyq_member {P : Program} {A : Annotations} {L : Limits} {dl ll : Nat} {D : Definition}
    {m : MemberDecl} (hD : P.definitions[dl]? = some D) (hm : D.member ll = some m) (c : Reason) :
    TyQ P A L (.member dl ll) c ↔ P.MemberFails A dl m c ∧
      (c.InExpression → ¬ P.TooManyOccurrences A) ∧
      (c.WalksExpression → Spot.RootFits P A (.member dl ll)) := by
  unfold TyQ Spot.Fails
  constructor
  · rintro ⟨⟨D', m', hD', hm', hf⟩, h2, h3⟩
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    exact ⟨hf, h2, h3⟩
  · rintro ⟨hf, h2, h3⟩
    exact ⟨⟨D, m, hD, hm, hf⟩, h2, h3⟩

end Lemma.Link
