import Proofs.Laws
import Proofs.ValidPrograms
import Proofs.ValidRanking

/-! A valid program plans (`CORE.md` 12, guarantee 2): part 5 of `TreesValid`, its assembly. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program planning.rejections

variable {t : ir.tree.Program} {p : Program} {P : Meaning.Program} {S : Meaning.Signature}
  {R : Meaning.Ranking} {A : Spot → SpotInfo} {N : Places}

/-! ## The premises -/

theorem first_none {a b c : Prop} (ha : a) (hb : b) (hc : c) : firstOf a b c = none := by
  simp [firstOf, ha, hb, hc]

/-- Every premise holds of what numbering writes of a typed tree. -/
theorem Setting.premises (h : Setting t p P S R A N) : ∃ rk, PremisesHold p rk := by
  obtain ⟨rk, hterms, hdefs, himps, hfams⟩ := ranked h
  refine ⟨rk, fun site => ?_⟩
  cases site with
  | Term e =>
    unfold failing
    simp only
    cases hn : p.terms.val[e.val]? with
    | none => rfl
    | some node =>
      obtain ⟨h1, h2, h3⟩ := h.nodes hn
      exact first_none h1 (hterms e node hn) ⟨h2, h3⟩
  | Definition d =>
    unfold failing
    simp only
    cases hd : p.definitions.val[d.val]? with
    | none => rfl
    | some y =>
      obtain ⟨h1, h2⟩ := h.definition hd
      exact first_none h1 (hdefs y (List.mem_of_getElem? hd)) h2
  | Implicit g =>
    unfold failing
    simp only
    cases hg : p.implicits.val[g.val]? with
    | none => rfl
    | some i =>
      obtain ⟨h1, h2⟩ := h.implicit hg
      exact first_none h1 (himps g i hg) h2
  | Family F =>
    unfold failing
    simp only
    cases hF : p.families.val[F.val]? with
    | none => rfl
    | some y =>
      obtain ⟨h1, h2⟩ := h.family hF
      exact first_none h1 (hfams F y hF) h2
  | Program =>
    obtain ⟨h1, h2⟩ := h.root
    exact first_none h1 trivial h2

/-! ## Counts -/

theorem room_size : ir.numbering.ROOM.val = planning.sizes.SIZE.val + 1 := by
  simp [ir.numbering.ROOM, planning.sizes.SIZE]

theorem size_val : planning.sizes.SIZE.val = 1048576 := by
  simp [planning.sizes.SIZE]

/-- A tree of a program is written down. -/
theorem written_down (hP : TreeProgram t P) : ∃ p, ir.numbering.number t = ok (some p) := by
  rcases number_answers t with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd (meaning_whole t P hP) h

/-- What is written of a tree that has nothing left out has the counts of the tree. -/
theorem counts_of (hu : Used t) (h : ir.numbering.number t = ok (some p)) (hc : Counted p) :
    termCount t ≤ planning.sizes.SIZE.val ∧ scopeCount t ≤ planning.sizes.SIZE.val := by
  obtain ⟨h1, h2, -⟩ := numbered_counts hu h
  have h2 := h2 hc.terms
  have := hc.terms
  have := hc.scopes
  have := room_size
  omega

/-- The same trees are written down within the size, when one is. -/
theorem same_counted {t' : ir.tree.Program} {p' : Program} (hu : Used t) (hu' : Used t')
    (hs : SameTree t t') (h : ir.numbering.number t = ok (some p)) (hc : Counted p)
    (h' : ir.numbering.number t' = ok (some p')) : Counted p' := by
  obtain ⟨c1, c2⟩ := counts_of hu h hc
  obtain ⟨s1, s2, -⟩ := same_counts hs
  obtain ⟨-, -, d1, d2, d3⟩ := numbered_counts hu h
  obtain ⟨n1, n2, e1, e2, e3⟩ := numbered_counts hu' h'
  have hterms : p'.terms.val.length ≤ planning.sizes.SIZE.val := by omega
  have n2 := n2 hterms
  have := hs.definitions.length_eq
  have := hs.implicits.length_eq
  have hf : t'.families.val.length = t.families.val.length := by rw [hs.families]
  exact ⟨hterms, by omega, by have := hc.definitions; omega, by have := hc.implicits; omega,
    by have := hc.families; omega⟩

/-- What `Roomy` says of the types leaves room for the terms of the tree. -/
theorem types_roomy {t' : ir.tree.Program} (hs : SameTree t t') (hu : Used t')
    (h : ir.numbering.number t' = ok (some p)) (hr : Specification.Roomy t p) : TypesRoomy t := by
  obtain ⟨h1, -⟩ := numbered_counts hu h
  obtain ⟨hc, -, -⟩ := same_counts hs
  rw [hc] at h1
  have hl : (programTerms t).length ≤ planning.sizes.SIZE.val := by
    have := hr.terms
    have := room_size
    unfold termCount at h1
    omega
  refine ⟨fun T hT n hn => ?_, fun T hT m path hm ho => ?_⟩
  · exact (Nat.mul_le_mul_left _ hl).trans (hr.lists T hT n hn)
  · have := hr.paths T hT m path hm ho
    omega

theorem roomy_counted (hr : Specification.Roomy t p) : Counted p :=
  ⟨hr.terms, hr.scopes, hr.definitions, hr.implicits, hr.families⟩

theorem sized_counted (h : Sized p) : Counted p := by
  have := size_val
  exact ⟨by have := h.terms; omega, by have := h.scopes; omega, by have := h.definitions; omega,
    by have := h.implicits; omega, by have := h.families; omega⟩

/-! ## Annotations with which the premises hold -/

/-- A tree of an accepted program has annotations with which every premise holds, when it is within the
size and its types have room. -/
theorem annotations_hold (hP : TreeProgram t P) (hS : TreeSignature t S)
    (hA : Meaning.Accepted P S) (ha : Arranged t) (h : ir.numbering.number t = ok (some p))
    (hc : Counted p) (hr : TypesRoomy t) : ∃ t' p' rk, SameTree t t' ∧
      ir.numbering.number t' = ok (some p') ∧ PremisesHold p' rk := by
  obtain ⟨R, hT⟩ := hA
  obtain ⟨K, hf⟩ := fine_of hP hS hr (counts_of hP.used h hc).1
  obtain ⟨t', A, hs, htyped⟩ := annotated hP hS hT hf le_rfl
  have hP' := same_program hs hP
  have ha' := same_arranged hs ha
  obtain ⟨p', h'⟩ := written_down hP'
  have hc' := same_counted hP.used hP'.used hs h hc h'
  obtain ⟨N, hN⟩ := numbered hP'.used ha' h' hc'
  obtain ⟨rk, hp⟩ := Setting.premises
    ⟨hP', same_signature hs hS, hT, ha', htyped, h', hc', hN⟩
  exact ⟨t', p', rk, hs, h', hp⟩

/-! ## Planning -/

/-- A program whose premises hold is accepted, or rejected for its size or its steps only; so is one that
is too large. -/
theorem plans {rk : Specification.Ranking} (h : Sized p → PremisesHold p rk)
    (limits : planning.Limits) :
    (∃ plan, planning.plan p rk limits = ok (.Accepted plan)) ∨
      ∃ rs, planning.plan p rk limits = ok (.Rejected rs) ∧
        (rs.val = [⟨.Program, .Size⟩] ∨ rs.val = [⟨.Program, .Steps⟩]) := by
  rcases plan_law p rk limits with ⟨-, plan, hp, -⟩ | ⟨hn, rs, hp, hd, hr⟩
  · exact .inl ⟨plan, hp⟩
  · have one : ∀ x : Rejection, (∀ r, r ∈ rs.val ↔ r = x) → rs.val = [x] := by
      intro x hx
      exact List.perm_singleton.mp ((List.perm_ext_iff_of_nodup hd (List.nodup_singleton x)).mpr
        fun r => by rw [hx r, List.mem_singleton])
    refine .inr ⟨rs, hp, ?_⟩
    by_cases hs : Sized p
    · have hpre := h hs
      refine .inr (one _ fun r => ?_)
      rw [hr r]
      unfold Reported
      rw [ite_eq_right (not_not.mpr hs), ite_eq_right (by rintro ⟨site, hf⟩; exact hf (hpre site))]
      exact ⟨fun x => x.2, fun x => ⟨hn, x⟩⟩
    · refine .inl (one _ fun r => ?_)
      rw [hr r]
      unfold Reported
      rw [ite_eq_left hs]

/-! ## The theorem -/

/-- A valid program plans. When some annotations hold the premises within the size, those; or else when
some hold the premises, those, and all such are too large; or else the tree does not have room. Then
either it is too large by its counts, or it has terms, with which it can be annotated too large. -/
theorem trees_valid : TreesValid := by
  intro t P S hP hS hA ha
  by_cases h1 : ∃ t'' p'' rk'', SameTree t t'' ∧ ir.numbering.number t'' = ok (some p'') ∧
      Sized p'' ∧ PremisesHold p'' rk''
  · obtain ⟨t', p', rk, hs, hn, hsz, hp⟩ := h1
    exact ⟨t', p', rk, hs, same_program hs hP, hn, fun _ => hp, fun _ _ _ _ _ _ _ => hsz,
      plans fun _ => hp⟩
  have minimal : ∀ p' : Program, ∀ t'' p'' rk'', SameTree t t'' →
      ir.numbering.number t'' = ok (some p'') → Sized p'' → PremisesHold p'' rk'' → Sized p' :=
    fun p' t'' p'' rk'' a b c d => absurd ⟨t'', p'', rk'', a, b, c, d⟩ h1
  by_cases h2 : ∃ t'' p'' rk'', SameTree t t'' ∧ ir.numbering.number t'' = ok (some p'') ∧
      PremisesHold p'' rk''
  · obtain ⟨t', p', rk, hs, hn, hp⟩ := h2
    exact ⟨t', p', rk, hs, same_program hs hP, hn, fun _ => hp, minimal p', plans fun _ => hp⟩
  obtain ⟨p, hn⟩ := written_down hP
  -- No ranking is asked for.
  have rk : Specification.Ranking := rankingOf p
  have none' : Counted p → ¬ TypesRoomy t := fun hc hr => h2 (annotations_hold hP hS hA ha hn hc hr)
  by_cases hc : Counted p
  · have hr := none' hc
    have hne : programTerms t ≠ [] := by
      intro he
      refine hr ⟨fun T hT n hn => ?_, fun T hT m path hm ho => ?_⟩
      · simp [he]
      · have := path.labels.property
        simp [he]
    obtain ⟨t', p', hs, hn', hsz⟩ := spoiled hP ha hne
    have hP' := same_program hs hP
    exact ⟨t', p', rk, hs, hP', hn', fun hr' => absurd (types_roomy hs hP'.used hn' hr') hr,
      minimal p', plans fun h => absurd h hsz⟩
  · exact ⟨t, p, rk, SameTree.refl t, hP, hn, fun hr => absurd (roomy_counted hr) hc, minimal p,
      plans fun h => absurd (sized_counted h) hc⟩

end Lemma.Proofs.Valid

namespace Lemma.Proofs

theorem trees_valid : Specification.TreesValid := Valid.trees_valid

end Lemma.Proofs
