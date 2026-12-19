module

public import Proofs.QueryRecordElems

/-! **Where an element of a record comes from** (`Sourced`). The record of a place is exact when it
holds the elements that the place may have (`ARec.Rep`), and it may hold a ready scalar that another
place of a family covers. So there is no bound of the elements of an exact record. Those of the record
that `compute` builds are elements of a record that it reads, or pending, or ready instances, or in a
list of its own rep (`aCompute_sourced`), which bounds them. -/

@[expose] public section

namespace Lemma.Ir

namespace Record

open Classical
open QueryDepthW Family RecordJoin

variable {w : Late.World}

/-- An element of the record `a` is one of a record of `R`, or of a record of `E` that a late read gives,
or is no ready value but an instance, or is in a list of the rep of `a`. -/
def Sourced (w : Late.World) (R E : Place → ARec) (a : ARec) : Prop :=
  ∀ t ∈ a.elems, (∃ ρ, t ∈ (R ρ).elems) ∨ (w.cut ∧ ∃ ρ, t ∈ (E ρ).elems) ∨
    (∀ v, t = .ready v → ∃ i, v = .inst i) ∨ ∃ v ∈ listsOf a.rep, ∃ ts, v.asList? = some ts ∧ t ∈ ts

theorem rowsSup_inst {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l n : Nat} {Tm T : Ty}
    {rs : List Place} {v : Value} (h : ReadsSup c M Φ i l Tm T (.rows n) rs (.val v)) {ts : List Thunk}
    (hts : v.asList? = some ts) {t : Thunk} (ht : t ∈ ts) : ∃ i, t = .ready (.inst i) := by
  cases h with
  | rowsInst | rowsRow =>
    cases hts
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
    exact ⟨_, rfl⟩

/-- The rows that the request gives for a `given` are ready instances. -/
theorem given_rows_inst {Φ : Frame} {l n : Nat} {fb : Option Expr} {v : Value}
    (h : Late.MayOut w ⟨Φ, .given l fb⟩ (.val v)) (hb : Φ.instance.argument l = none)
    (hr : w.ctx.req (Φ.keyOf l) = some (.rows n)) (hv : ¬ v.Rigid) {ts : List Thunk}
    (hts : v.asList? = some ts) {t : Thunk} (ht : t ∈ ts) : ∃ i, t = .ready (.inst i) := by
  generalize hπ : (⟨Φ, .given l fb⟩ : Place) = π at h
  generalize ho : Outcome.val v = o at h
  cases h with
  | step hA _ =>
    cases hA with
    | step hs =>
      subst hπ ho
      cases hs with
      | givenBound hb' => rw [hb] at hb'; cases hb'
      | givenSupplied _ _ _ hr' hRS =>
        cases hr.symm.trans hr'
        exact rowsSup_inst hRS hts ht
      | givenFallback _ hr' => cases hr.symm.trans hr'
    | supplied _ _ _ _ hS =>
      cases hS with
      | shape => cases ho
      | rows =>
        cases ho
        cases hts
        exact ⟨_, List.mem_singleton.mp ht⟩
    | openReads => cases ho
    | keys hx => cases hπ; rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    | _ => cases hπ
  | free _ _ h => exact absurd (h v ho.symm) hv
  | split _ _ _ h => exact absurd (h v ho.symm) hv
  | opened _ _ _ _ h => exact absurd (h v ho.symm) hv
  | unknown _ h => exact absurd (h v ho.symm) hv
  | element => cases hπ
  | pick hx => cases hπ; cases hx
  | pickFree hx => cases hπ; cases hx
  | product => cases hπ
  | changing hb' => cases hπ; cases hb'
  | lateMember => cases hπ

theorem aCompute_sourced {A : Annotations} {S : Outcome → Prop} {st : ARep} {sr ur : List Place}
    {R E : Place → ARec} {π : Place} (H : Hyp w A S st sr ur R E π) :
    Sourced w R E (aCompute w st sr ur R E π) := by
  intro t ht
  simp only [aCompute, directEls, List.mem_append, List.mem_flatMap] at ht
  rcases ht with ((((h | h) | h) | h) | h) | ⟨ρ, -, h⟩
  · refine .inr (.inr (.inl ?_))
    unfold suppliedEls at h
    split at h
    · split at h
      · split at h
        · split at h
          · rintro v rfl
            cases List.mem_singleton.mp h
            exact ⟨_, rfl⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · refine .inr (.inr (.inl ?_))
    unfold givenRowsEls at h
    split at h
    · rename_i l fb heq
      split at h
      · split at h
        · rename_i hcond
          obtain ⟨hb, ⟨n, hreq⟩, -⟩ := hcond
          obtain ⟨v, hv, ts, hts, hm⟩ := mem_elemsOfVals.mp h
          obtain ⟨hs, hl, -⟩ := (listsOf_exact H.st).mp hv
          have hnr := fun hr => rigid_not_listLike hr hl
          have ho := H.S1 _ ((clo_val_iff hnr).mp hs)
          obtain ⟨Φ, x⟩ := π
          simp only at heq
          subst heq
          obtain ⟨i, rfl⟩ := given_rows_inst ho hb hreq hnr hts hm
          rintro v ⟨⟩
          exact ⟨_, rfl⟩
        · cases h
      · cases h
    · cases h
  · refine .inr (.inr (.inl ?_))
    unfold mapEls at h
    split at h
    · split at h
      · rintro v rfl
        cases List.mem_singleton.mp h
      · cases h
    · cases h
  · obtain ⟨v, hv, ts, hts, hm⟩ := mem_elemsOfVals.mp h
    exact .inr (.inr (.inr ⟨v, hv, ts, hts, hm⟩))
  · obtain ⟨hc, p, -, -, hm⟩ := mem_lateEls.mp h
    exact .inr (.inl ⟨hc, p, hm⟩)
  · exact .inl ⟨ρ, h⟩

end Record

end Lemma.Ir
