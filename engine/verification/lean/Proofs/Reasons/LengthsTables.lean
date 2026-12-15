module
public import Specification.Link.ReasonsLengths
public import Proofs.Reasons.LengthsSize

/-! `lengths_reasons::size_failures`: the loop over the tables of a definition. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

/-- The loop over the tables. -/
theorem size_tables_spec (hFlag : FlagLengths) (s : Slice plan.occurrences.Application)
    (rows : Usize) (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (N : Nat) (hinp : PlanInputs rp ra P A) (hw : WfAnnotations ra) (hP : ProgramRep rp P)
    (hAll : AnnRepAll ra A) (hWf : WfProgram rp) (hRep : P.Representable)
    (hl : LengthsRep ⟨rp, ra, s, rows⟩ rp ra P A N)
    (d : Usize) (dl : Nat) (hd : NatRep d dl) (frames : U128)
    (hF : frames.val = min (P.framesOf A N dl) planCap)
    (m : Usize) (ml : Nat) (hm : NatRep m ml)
    (u : Usize) (ul : Nat) (hu : NatRep u ul) (a1 : plan.AnnRef) (x : Ann)
    (D : Definition) (hD : P.definitions[dl]? = some D)
    (hx : ∀ t ∈ D.tables, t.measure = ml → (∃ r ∈ t.rows, r.name = ul) → AnnRefRep ra a1 x)
    (found : alloc.vec.Vec plan.lengths_reasons.Found) (Fs : List (List Nat × Bool))
    (hFs : List.Forall₂ LengthsFoundRep found.val Fs) (hnd : (Fs.map (·.1)).Nodup)
    (hAP : ∀ ns ∈ Fs.map (·.1), AnnPath x ns) :
    plan.lengths_reasons.size_failures_loop0 rp ra s rows frames found d m u rp a1 0#usize ⦃ r =>
      ∃ Fs' : List (List Nat × Bool), List.Forall₂ LengthsFoundRep r.val Fs' ∧ (Fs'.map (·.1)).Nodup ∧
        (∀ ns ∈ Fs'.map (·.1), AnnPath x ns) ∧
        (∀ ns, (∃ b, (ns, b) ∈ Fs') ↔ ((∃ b, (ns, b) ∈ Fs) ∨
          ∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
            Long.FailsAt P A N dl r.size x ns)) ∧
        (∀ ns, (ns, true) ∈ Fs' ↔ ((ns, true) ∈ Fs ∨
          ∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
            Long.SecondaryAt P A N dl r.size x ns)) ⦄ := by
  obtain ⟨rd, hrd, hdef⟩ := PremDef_of_rep hP hd hD
  have hl0 := hl
  unfold plan.lengths_reasons.size_failures_loop0 plan.lengths_reasons.size_failures_loop0.body
  have hrl := hdef.2.2.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.lengths_reasons.Found × Usize) =>
      D.tables.length - q.2.val)
    (inv := fun q => q.2.val ≤ D.tables.length ∧ ∃ Fs' : List (List Nat × Bool),
      List.Forall₂ LengthsFoundRep q.1.val Fs' ∧ (Fs'.map (·.1)).Nodup ∧
        (∀ ns ∈ Fs'.map (·.1), AnnPath x ns) ∧
        (∀ ns, (∃ b, (ns, b) ∈ Fs') ↔ ((∃ b, (ns, b) ∈ Fs) ∨
          ∃ t ∈ D.tables.take q.2.val, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
            Long.FailsAt P A N dl r.size x ns)) ∧
        (∀ ns, (ns, true) ∈ Fs' ↔ ((ns, true) ∈ Fs ∨
          ∃ t ∈ D.tables.take q.2.val, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
            Long.SecondaryAt P A N dl r.size x ns)))
  · rintro ⟨cur, ti⟩ ⟨hr, Fk, hFk, hndk, hlk, hpk, htk⟩
    simp only at hr hFk hndk hlk hpk htk ⊢
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    by_cases hlt : ti < alloc.vec.Vec.len rd.tables
    · simp only [hlt, ↓reduceIte]
      have hr' : ti.val < rd.tables.val.length := (vec_len_lt rd.tables ti).mp hlt
      obtain ⟨rt, hrt⟩ : ∃ rt, rd.tables.val[ti.val]? = some rt := ⟨rd.tables.val[ti.val], by simp [hr']⟩
      obtain ⟨tb, htb, htr⟩ := forall₂_getElem? hdef.2.2 hrt
      rw [vec_idx ti hrt]
      simp only [bind_ok]
      have htbmem : tb ∈ D.tables := List.mem_of_getElem? htb
      have htake : D.tables.take (ti.val + 1) = D.tables.take ti.val ++ [tb] := by
        rw [List.take_add_one, htb]; rfl
      have hrlt : ti.val < D.tables.length := by omega
      by_cases hmeas : rt.measure = m
      · have hnm : tb.measure = ml := by
          have := htr.1.1; have := hm.1; rw [← hmeas] at *; omega
        simp only [hmeas, ↓reduceIte]
        have hxa := hx tb htbmem hnm
        step with size_rows_spec hFlag s rows rp ra P A N hinp hw hP hAll hWf hRep hl0 d dl hd frames hF
          u ul hu a1 x D hD rd rp.definitions hrd ti tb htb rt hrt htr (hxa) cur Fk hFk hndk hlk
          as ⟨found1, Fk1, hFk1, hnd1, hl1, hp1, ht1⟩
        step as ⟨r1, hr1⟩
        refine ⟨by omega, ⟨Fk1, hFk1, hnd1, hl1, ?_, ?_⟩, by omega⟩
        · intro ns
          rw [hp1 ns, hpk ns, hr1, htake]
          constructor
          · rintro ((h | ⟨q, hq, hh⟩) | ⟨r, hr, hh⟩)
            · exact Or.inl h
            · exact Or.inr ⟨q, List.mem_append_left _ hq, hh⟩
            · exact Or.inr ⟨tb, List.mem_append_right _ (List.mem_singleton_self _), hnm, r, hr, hh⟩
          · rintro (h | ⟨q, hq, hh⟩)
            · exact Or.inl (Or.inl h)
            · rcases List.mem_append.mp hq with hq | hq
              · exact Or.inl (Or.inr ⟨q, hq, hh⟩)
              · have : q = tb := List.mem_singleton.mp hq
                subst this
                exact Or.inr hh.2
        · intro ns
          rw [ht1 ns, htk ns, hr1, htake]
          constructor
          · rintro ((h | ⟨q, hq, hh⟩) | ⟨r, hr, hh⟩)
            · exact Or.inl h
            · exact Or.inr ⟨q, List.mem_append_left _ hq, hh⟩
            · exact Or.inr ⟨tb, List.mem_append_right _ (List.mem_singleton_self _), hnm, r, hr, hh⟩
          · rintro (h | ⟨q, hq, hh⟩)
            · exact Or.inl (Or.inl h)
            · rcases List.mem_append.mp hq with hq | hq
              · exact Or.inl (Or.inr ⟨q, hq, hh⟩)
              · have : q = tb := List.mem_singleton.mp hq
                subst this
                exact Or.inr hh.2
      · simp only [hmeas, ↓reduceIte]
        step as ⟨r1, hr1⟩
        have hnm : tb.measure ≠ ml := by
          intro h
          apply hmeas
          apply UScalar.eq_of_val_eq
          rw [htr.1.1, h, hm.1]
        refine ⟨by omega, ⟨Fk, hFk, hndk, hlk, ?_, ?_⟩, by omega⟩
        · intro ns
          rw [hpk ns, hr1, htake]
          constructor
          · rintro (h | ⟨q, hq, hh⟩)
            · exact Or.inl h
            · exact Or.inr ⟨q, List.mem_append_left _ hq, hh⟩
          · rintro (h | ⟨q, hq, hh⟩)
            · exact Or.inl h
            · rcases List.mem_append.mp hq with hq | hq
              · exact Or.inr ⟨q, hq, hh⟩
              · have : q = tb := List.mem_singleton.mp hq
                subst this
                exact absurd hh.1 hnm
        · intro ns
          rw [htk ns, hr1, htake]
          constructor
          · rintro (h | ⟨q, hq, hh⟩)
            · exact Or.inl h
            · exact Or.inr ⟨q, List.mem_append_left _ hq, hh⟩
          · rintro (h | ⟨q, hq, hh⟩)
            · exact Or.inl h
            · rcases List.mem_append.mp hq with hq | hq
              · exact Or.inr ⟨q, hq, hh⟩
              · have : q = tb := List.mem_singleton.mp hq
                subst this
                exact absurd hh.1 hnm
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : D.tables.length ≤ ti.val := by
        have : ¬ ti.val < rd.tables.val.length := fun h => hlt ((vec_len_lt rd.tables ti).mpr h)
        omega
      have hrr : ti.val = D.tables.length := by omega
      rw [hrr, List.take_length] at hpk htk
      exact ⟨Fk, hFk, hndk, hlk, hpk, htk⟩
  · refine ⟨by simp, Fs, hFs, hnd, hAP, ?_, ?_⟩
    · intro ns; simp
    · intro ns; simp

end Lemma.Link
