module
public import Specification.Link.ReasonsLengths
public import Proofs.Reasons.LengthsRoot
public import Proofs.Reasons.LengthsCount

/-! `lengths_reasons::size_failures`: the paths where `Long.FailsAt` holds in the size of a unit. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

/-- The loop over the rows of one table. -/
theorem size_rows_spec (hFlag : FlagLengths) (s : Slice plan.occurrences.Application) (rows : Usize)
    (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program) (A : Annotations)
    (N : Nat) (hinp : PlanInputs rp ra P A) (hw : WfAnnotations ra) (hP : ProgramRep rp P) (hAll : AnnRepAll ra A)
    (hWf : WfProgram rp) (hRep : P.Representable)
    (hl : LengthsRep ⟨rp, ra, s, rows⟩ rp ra P A N)
    (d : Usize) (dl : Nat) (hd : NatRep d dl) (frames : U128)
    (hF : frames.val = min (P.framesOf A N dl) planCap)
    (u : Usize) (ul : Nat) (hu : NatRep u ul) (a1 : plan.AnnRef) (x : Ann)
    (D : Definition) (hD : P.definitions[dl]? = some D)
    (rd : ir.program.Definition) (v : alloc.vec.Vec ir.program.Definition)
    (hv : v.val[d.val]? = some rd) (ti : Usize) (t : Table) (hti : D.tables[ti.val]? = some t)
    (rt : ir.program.Table) (hrt : rd.tables.val[ti.val]? = some rt)
    (htr : TableRep rp.exprs.nodes.val rt t)
    (hx : (∃ r ∈ t.rows, r.name = ul) → AnnRefRep ra a1 x)
    (found : alloc.vec.Vec plan.lengths_reasons.Found) (Fs : List (List Nat × Bool))
    (hFs : List.Forall₂ LengthsFoundRep found.val Fs) (hnd : (Fs.map (·.1)).Nodup)
    (hAP : ∀ ns ∈ Fs.map (·.1), AnnPath x ns) :
    plan.lengths_reasons.size_failures_loop0_loop0 rp ra s rows frames found d u v a1 ti 0#usize ⦃ r =>
      ∃ Fs' : List (List Nat × Bool), List.Forall₂ LengthsFoundRep r.val Fs' ∧ (Fs'.map (·.1)).Nodup ∧
        (∀ ns ∈ Fs'.map (·.1), AnnPath x ns) ∧
        (∀ ns, (∃ b, (ns, b) ∈ Fs') ↔ ((∃ b, (ns, b) ∈ Fs) ∨
          ∃ r ∈ t.rows, r.name = ul ∧ Long.FailsAt P A N dl r.size x ns)) ∧
        (∀ ns, (ns, true) ∈ Fs' ↔ ((ns, true) ∈ Fs ∨
          ∃ r ∈ t.rows, r.name = ul ∧ Long.SecondaryAt P A N dl r.size x ns)) ⦄ := by
  have hl0 := hl
  unfold plan.lengths_reasons.size_failures_loop0_loop0
    plan.lengths_reasons.size_failures_loop0_loop0.body
  have hrl := htr.2.length_eq
  have hDmem : D ∈ P.definitions := List.mem_of_getElem? hD
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.lengths_reasons.Found × Usize) =>
      t.rows.length - q.2.val)
    (inv := fun q => q.2.val ≤ t.rows.length ∧ ∃ Fs' : List (List Nat × Bool),
      List.Forall₂ LengthsFoundRep q.1.val Fs' ∧ (Fs'.map (·.1)).Nodup ∧
        (∀ ns ∈ Fs'.map (·.1), AnnPath x ns) ∧
        (∀ ns, (∃ b, (ns, b) ∈ Fs') ↔ ((∃ b, (ns, b) ∈ Fs) ∨
          ∃ r ∈ t.rows.take q.2.val, r.name = ul ∧ Long.FailsAt P A N dl r.size x ns)) ∧
        (∀ ns, (ns, true) ∈ Fs' ↔ ((ns, true) ∈ Fs ∨
          ∃ r ∈ t.rows.take q.2.val, r.name = ul ∧ Long.SecondaryAt P A N dl r.size x ns)))
  · rintro ⟨cur, r⟩ ⟨hr, Fk, hFk, hndk, hlk, hpk, htk⟩
    simp only at hr hFk hndk hlk hpk htk ⊢
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hv]
    simp only [bind_ok]
    rw [vec_idx ti hrt]
    simp only [bind_ok]
    by_cases hlt : r < alloc.vec.Vec.len rt.rows
    · simp only [hlt, ↓reduceIte]
      have hr' : r.val < rt.rows.val.length := (vec_len_lt rt.rows r).mp hlt
      obtain ⟨ur, hur⟩ : ∃ ur, rt.rows.val[r.val]? = some ur := ⟨rt.rows.val[r.val], by simp [hr']⟩
      obtain ⟨row, hrow, hrep⟩ := forall₂_getElem? htr.2 hur
      rw [vec_idx r hur]
      simp only [bind_ok]
      have hrowmem : row ∈ t.rows := List.mem_of_getElem? hrow
      have htake : t.rows.take (r.val + 1) = t.rows.take r.val ++ [row] := by
        rw [List.take_add_one, hrow]; rfl
      have hrlt : r.val < t.rows.length := by omega
      by_cases hname : ur.name = u
      · have hnm : row.name = ul := by
          have := hrep.1.1; have := hu.1; rw [← hname] at *; omega
        simp only [hname, ↓reduceIte]
        have hxa : AnnRefRep ra a1 x := hx ⟨row, hrowmem, hnm⟩
        have hS := annSize_ref_le hw hxa
        have hHas : P.HasExpr row.size :=
          ⟨D, hDmem, Or.inr ⟨t, List.mem_of_getElem? hti, row, hrowmem, Or.inl Relation.ReflTransGen.refl⟩⟩
        have hexp := hrep.2
        have hbd : Fk.length + 4294967295 < Usize.max := by
          have hc := annPath_card (annSize x) x (Nat.le_refl _) (Fk.map (·.1)) hndk hlk
          rw [List.length_map] at hc
          have : Usize.max = 18446744073709551615 := pl2_usize_max_64 hRep.1
          omega
        step with root_failures_spec hFlag ⟨rp, ra, s, rows⟩ rp ra P A N hinp hw hP hAll hWf hRep hl0 d dl hd
          frames hF ur.size row.size hexp a1 x hxa hS hHas cur Fk hFk hndk hbd
          as ⟨found1, Fk1, hFk1, hnd1, hl1, hp1, ht1⟩
        step as ⟨r1, hr1⟩
        refine ⟨by omega, ⟨Fk1, hFk1, hnd1, ?_, ?_, ?_⟩, by omega⟩
        · intro ns hns
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hns
          rcases (hp1 q.1).mp ⟨q.2, hq⟩ with h | h
          · obtain ⟨b, hb⟩ := h
            exact hlk q.1 (List.mem_map.mpr ⟨(q.1, b), hb, rfl⟩)
          · exact failsAt_annPath P A N dl row.size x q.1 h
        · intro ns
          rw [hp1 ns, hpk ns, hr1, htake]
          constructor
          · rintro ((h | ⟨q, hq, hh⟩) | h)
            · exact Or.inl h
            · exact Or.inr ⟨q, List.mem_append_left _ hq, hh⟩
            · exact Or.inr ⟨row, List.mem_append_right _ (List.mem_singleton_self _), hnm, h⟩
          · rintro (h | ⟨q, hq, hh⟩)
            · exact Or.inl (Or.inl h)
            · rcases List.mem_append.mp hq with hq | hq
              · exact Or.inl (Or.inr ⟨q, hq, hh⟩)
              · have : q = row := List.mem_singleton.mp hq
                subst this
                exact Or.inr hh.2
        · intro ns
          rw [ht1 ns, htk ns, hr1, htake]
          constructor
          · rintro ((h | ⟨q, hq, hh⟩) | h)
            · exact Or.inl h
            · exact Or.inr ⟨q, List.mem_append_left _ hq, hh⟩
            · exact Or.inr ⟨row, List.mem_append_right _ (List.mem_singleton_self _), hnm, h⟩
          · rintro (h | ⟨q, hq, hh⟩)
            · exact Or.inl (Or.inl h)
            · rcases List.mem_append.mp hq with hq | hq
              · exact Or.inl (Or.inr ⟨q, hq, hh⟩)
              · have : q = row := List.mem_singleton.mp hq
                subst this
                exact Or.inr hh.2
      · simp only [hname, ↓reduceIte, bind_ok]
        step as ⟨r1, hr1⟩
        have hnm : row.name ≠ ul := by
          intro h
          apply hname
          apply UScalar.eq_of_val_eq
          rw [hrep.1.1, h, hu.1]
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
              · have : q = row := List.mem_singleton.mp hq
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
              · have : q = row := List.mem_singleton.mp hq
                subst this
                exact absurd hh.1 hnm
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : t.rows.length ≤ r.val := by
        have : ¬ r.val < rt.rows.val.length := fun h => hlt ((vec_len_lt rt.rows r).mpr h)
        omega
      have hrr : r.val = t.rows.length := by omega
      rw [hrr, List.take_length] at hpk htk
      exact ⟨Fk, hFk, hndk, hlk, hpk, htk⟩
  · refine ⟨by simp, Fs, hFs, hnd, hAP, ?_, ?_⟩
    · intro ns; simp
    · intro ns; simp

end Lemma.Link
