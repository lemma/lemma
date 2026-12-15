module
public import Proofs.Query.RoomLedgerEntryParents
public import Proofs.Query.RoomCountCntMustSplitReceiver

/-! Pair the supplied rows, reached unknown rows and unreached unknown rows.
Every instance belongs to two of the three catalogues. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.FrameHold
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
  Lemma.Ir.BoundProof Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS Lemma.Link.RoomCount.MustSplit
  Lemma.Link.QueryWorld

variable {c : Ctx} {A : Annotations} {L : Limits} {w u : World}

/-- The last maker fixes which of the three row allowances pays for an instance. -/
noncomputable def entryRowClass (w u : World) (A : Annotations) (j : Instance) : Option Bool := do
  let i ← lastLM w u A j
  if ∃ q l, i.path = q ++ [.label l, .position 0] then
    some (decide (Ren.Reached w i.path i.definition))
  else none

theorem entryRowClass_maker {j : Instance} (made : ∃ Φ, AppMadeLM w u A j Φ) :
    entryRowClass w u A j = entryRowClass w u A made.choose.instance := by
  simp only [entryRowClass,lastLM_maker made]

theorem entryRowClass_row {j : Instance} (row : ¬ ∃ Φ, AppMadeLM w u A j Φ) :
    entryRowClass w u A j = if ∃ q l, j.path = q ++ [.label l,.position 0] then
      some (decide (Ren.Reached w j.path j.definition)) else none := by
  simp [entryRowClass,lastLM_row row]

theorem entryRowClass_card {s : Finset Place} {ch : Key → Key}
    (setup : Setup u.ctx A L) (rows : w.rowLimit = L.rows) (choice : ClassChoice w ch)
    (held : ∀ π ∈ s, HoldF (CWM w u A) π.frame) (d : Nat)
    (fixed : ∀ j ∈ rowsSM w u A s d, ∀ q l, j.path = q ++ [.label l,.position 0] → ch j.path = j.path)
    (b : Option Bool) :
    ((rowsSM w u A s d).filter fun j => entryRowClass w u A j = b).card ≤ L.rows := by
  cases b with
  | none =>
    apply (Finset.card_le_card ?_).trans (rowsSM_card1 setup held d)
    intro j h
    obtain ⟨mem,tag⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨mem,fun z => ?_⟩
    simp [entryRowClass_row (Finset.mem_filter.mp mem).2.1,z] at tag
  | some b =>
    let S := (rowsSM w u A s d).filter fun j => entryRowClass w u A j = some b
    have facts (j : Instance) (hj : j ∈ S) :
        j = .mk d j.path [] ∧ IsRoot w j.path d ∧ ch j.path = j.path ∧
        Key.rows j.path ≤ L.rows ∧ decide (Ren.Reached w j.path d) = b := by
      obtain ⟨mem,tag⟩ := Finset.mem_filter.mp hj
      rw [entryRowClass_row (Finset.mem_filter.mp mem).2.1] at tag
      split at tag
      next shape =>
        obtain ⟨q,l,k,rfl,-,hk⟩ := rowsSM_cases held mem
        obtain ⟨q',l',eq⟩ := shape
        have zero := (List.append_inj' eq (by rfl)).2
        simp only [List.cons.injEq,Segment.position.injEq] at zero
        obtain rfl := zero.2.1
        obtain ⟨-,root,depth⟩ | ⟨n,-,bad,-⟩ := hk
        · exact ⟨rfl,root,fixed _ mem _ _ rfl,rows ▸ depth,Option.some.inj tag⟩
        · omega
      next => contradiction
    have inj : Set.InjOn (fun j : Instance => Key.rows j.path) (↑S : Set Instance) := by
      intro i hi j hj eq
      obtain ⟨ei,ri,fi,-,bi⟩ := facts i hi
      obtain ⟨ej,rj,fj,-,bj⟩ := facts j hj
      have paths := rep_eq choice ri rj fi fj eq (decide_eq_decide.mp (bi.trans bj.symm))
      exact ei.trans ((congrArg (fun p => Instance.mk d p []) paths).trans ej.symm)
    change S.card ≤ _
    rw [← Finset.card_image_of_injOn inj]
    apply (Finset.card_le_card (t := Finset.Icc 1 L.rows) ?_).trans (by simp)
    rintro n hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨isRoot_rows_pos (facts j hj).2.1,(facts j hj).2.2.2.1⟩

theorem entryRowPair_card {s : Finset Place} {ch : Key → Key} {π₀ : Place} {rec : Place → ARec → Prop}
    (setup : Setup c A L) (choice : ClassChoice (c.accepting A L) ch)
    (held : ∀ π ∈ s, HoldF (CWM (c.accepting A L) (c.widening A L) A) π.frame)
    (inside : ∀ π ∈ s, π ∈ KCanon .must (c.accepting A L) ch π₀ rec)
    (omitClass : Option Bool) (d : Nat) :
    let w := c.accepting A L
    let u := c.widening A L
    ((rowsSM w u A s d).filter fun j => entryRowClass w u A j ≠ omitClass).card ≤
      if c.prog.RequestRows A d then 2 * L.rows else 0 := by
  intro w u
  by_cases req : c.prog.RequestRows A d
  · rw [ite_eq_left req]
    have pair (x y : Option Bool) (covers : ∀ b, b ≠ omitClass → b = x ∨ b = y) :
        ((rowsSM w u A s d).filter fun j => entryRowClass w u A j ≠ omitClass).card ≤ 2 * L.rows := by
      let S := rowsSM w u A s d
      have cost := entryRowClass_card (u := u) setup rfl choice held d (rowsSM_rep0 choice s inside d)
      apply (Finset.card_le_card (s := S.filter fun j => entryRowClass w u A j ≠ omitClass)
        (t := (S.filter fun j => entryRowClass w u A j = x) ∪
          (S.filter fun j => entryRowClass w u A j = y)) ?_).trans
        ((Finset.card_union_le ..).trans ((Nat.add_le_add (cost x) (cost y)).trans_eq (two_mul _).symm))
      intro j hj
      obtain ⟨mem,ne⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_union.mpr ((covers _ ne).imp (fun h => Finset.mem_filter.mpr ⟨mem,h⟩)
        (fun h => Finset.mem_filter.mpr ⟨mem,h⟩))
    cases omitClass with
    | none => exact pair (some false) (some true) (by rintro (_|(_|_)) <;> simp)
    | some b => exact pair none (some (!b)) (by rintro (_|(_|_)) <;> cases b <;> simp)
  · rw [ite_eq_right req]
    apply Nat.le_of_eq
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact req (rowsSM_cases held (Finset.mem_filter.mp hj).1).choose_spec.choose_spec.choose_spec.2.1

end Lemma.Link.QueryTop
