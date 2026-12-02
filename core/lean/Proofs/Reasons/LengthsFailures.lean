module
public import Specification.Link.Plan
public import Proofs.Reasons.LengthsWalkOuter

/-! `lengths_reasons::failures`: the positions where `Long` fails innermost. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

/-- The position `i` of the worklist is a failure: its local checks fail while `Long` holds at the
positions of its parts. -/
def LFl (P : Program) (A : Annotations) (N d : Nat) (T : List LPos) (i : Nat) : Prop :=
  ∃ p, T[i]? = some p ∧ ¬ LocOk P A N d p.item ∧ PartsHold P A N d T i

/-- `Long` holds at the positions of the parts of `k` that are at `j` or after. -/
def LCH (P : Program) (A : Annotations) (N d : Nat) (T : List LPos) (k j : Nat) : Prop :=
  ∀ c p, T[c]? = some p → 0 < c → p.parent = k → j ≤ c → LongItem P A N d p.item

theorem failures_loop0_spec (nodes : Slice plan.lengths_reasons.Walked)
    (hn : nodes.val.length ≤ 4294967295) :
    plan.lengths_reasons.failures_loop0 nodes (alloc.vec.Vec.new Bool) 0#usize ⦃ r =>
      r.val = List.replicate nodes.val.length true ⦄ := by
  unfold plan.lengths_reasons.failures_loop0 plan.lengths_reasons.failures_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Bool × Usize) => nodes.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ nodes.val.length ∧ q.1.val = List.replicate q.2.val true)
  · rintro ⟨cur, j⟩ ⟨hj, hcur⟩
    simp only at hj hcur ⊢
    by_cases hlt : j < Slice.len nodes
    · simp only [hlt, ↓reduceIte]
      have hj' : j.val < nodes.val.length := (slice_len_lt nodes j).mp hlt
      have hpush : cur.val.length < Usize.max := by
        rw [hcur]; simp only [List.length_replicate]
        have := usize_max_ge_32; omega
      step with alloc.vec.Vec.push_spec cur true hpush as ⟨cur1, hcur1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hcur1, hcur, hj1, List.replicate_succ']
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : j.val = nodes.val.length := by
        have : ¬ j.val < nodes.val.length := fun h => hlt ((slice_len_lt nodes j).mpr h)
        omega
      rw [hcur, this]
  · exact ⟨by simp, by simp [alloc.vec.Vec.new]⟩


theorem LCH_step (P : Program) (A : Annotations) (N d : Nat) (T : List LPos) (k j1 : Nat) :
    LCH P A N d T k j1 ↔ LCH P A N d T k (j1 + 1) ∧
      ∀ p, T[j1]? = some p → 0 < j1 → p.parent = k → LongItem P A N d p.item := by
  constructor
  · intro h
    exact ⟨fun c p hp hc hpar hle => h c p hp hc hpar (by omega),
      fun p hp hc hpar => h j1 p hp hc hpar le_rfl⟩
  · rintro ⟨h1, h2⟩ c p hp hc hpar hle
    by_cases hcj : c = j1
    · subst hcj; exact h2 p hp hc hpar
    · exact h1 c p hp hc hpar (by omega)

theorem LCH_parts {T : List LPos} {L0 : LItem} (hE : LEnum T L0) (P : Program) (A : Annotations)
    (N d j1 : Nat) : LCH P A N d T j1 (j1 + 1) ↔ PartsHold P A N d T j1 := by
  constructor
  · intro h c p hp hc hpar
    obtain ⟨q, hq, hlt, -, -⟩ := hE.sound c p hp hc
    exact h c p hp hc hpar (by omega)
  · intro h c p hp hc hpar _
    exact h c p hp hc hpar

theorem long_item_iff {T : List LPos} {L0 : LItem} (hE : LEnum T L0) (P : Program) (A : Annotations)
    (N d j : Nat) (p : LPos) (hp : T[j]? = some p) :
    LongItem P A N d p.item ↔ LocOk P A N d p.item ∧ PartsHold P A N d T j := by
  rw [partsHold_iff hE P A N d hp, long_iff]

theorem failures_loop1_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (N dl : Nat) (T : List LPos) {L0 : LItem} (hE : LEnum T L0)
    (nodes : Slice plan.lengths_reasons.Walked)
    (hT : List.Forall₂ (WalkedRep rp ra P A N dl) nodes.val T) (hn : T.length ≤ 4294967295)
    (ph0 : alloc.vec.Vec Bool) (hph0 : ph0.val = List.replicate T.length true) :
    plan.lengths_reasons.failures_loop1 nodes ph0 (alloc.vec.Vec.new Usize) (Slice.len nodes) ⦃ r =>
      ∃ js : List Nat, r.val.map (·.val) = js ∧ js.Nodup ∧ ∀ i, i ∈ js ↔ LFl P A N dl T i ⦄ := by
  have hlenT := hT.length_eq
  unfold plan.lengths_reasons.failures_loop1 plan.lengths_reasons.failures_loop1.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Bool × alloc.vec.Vec Usize × Usize) => q.2.2.val)
    (inv := fun q => q.2.2.val ≤ T.length ∧ q.1.val.length = T.length ∧
      (∀ k b, q.1.val[k]? = some b → (b = true ↔ LCH P A N dl T k q.2.2.val)) ∧
      (q.2.1.val.map (·.val)).Nodup ∧
      ∀ i, i ∈ q.2.1.val.map (·.val) ↔ (q.2.2.val ≤ i ∧ LFl P A N dl T i))
  · rintro ⟨ph, out, j⟩ ⟨hj, hlen, hph, hnd, hmem⟩
    simp only at hj hlen hph hnd hmem ⊢
    by_cases hjpos : j > 0#usize
    · simp only [hjpos, ↓reduceIte, alloc.vec.Vec.index_slice_index,
        alloc.vec.Vec.index_mut_slice_index]
      have hjv : 0 < j.val := by scalar_tac
      step as ⟨j1, hj1⟩
      have hj1T : j1.val < T.length := by omega
      obtain ⟨p1, hp1⟩ : ∃ p1, T[j1.val]? = some p1 := ⟨T[j1.val], by simp [hj1T]⟩
      obtain ⟨w, hw, hwrep⟩ := forall₂_getElem?' hT hp1
      rw [slice_at j1 hw]
      simp only [bind_ok]
      obtain ⟨b, hb⟩ : ∃ b, ph.val[j1.val]? = some b :=
        ⟨ph.val[j1.val]'(by omega), by simp [List.getElem?_eq_getElem (by omega : j1.val < ph.val.length)]⟩
      have hCH : b = true ↔ PartsHold P A N dl T j1.val := by
        rw [hph j1.val b hb, show j.val = j1.val + 1 by omega]
        exact LCH_parts hE P A N dl j1.val
      have hfl : w.failing = true ↔ ¬ LocOk P A N dl p1.item := hwrep.failing
      have hLong : LongItem P A N dl p1.item ↔ (¬ w.failing = true) ∧ b = true := by
        rw [long_item_iff hE P A N dl j1.val p1 hp1, hCH, hfl]
        tauto
      have hLFl : LFl P A N dl T j1.val ↔ (w.failing = true ∧ b = true) := by
        constructor
        · rintro ⟨p, hp, h1, h2⟩
          rw [hp1] at hp; cases hp
          exact ⟨hfl.mpr h1, hCH.mpr h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨p1, hp1, hfl.mp h1, hCH.mp h2⟩
      have hpar : w.parent.val = p1.parent := hwrep.parent
      have hparlt : 0 < j1.val → p1.parent < j1.val := by
        intro h0
        obtain ⟨q, -, hlt, -, -⟩ := hE.sound j1.val p1 hp1 h0
        exact hlt
      have hkey : ∀ (ph' : alloc.vec.Vec Bool) (out' : alloc.vec.Vec Usize),
          ((0 < j1.val ∧ ¬ LongItem P A N dl p1.item ∧ ph'.val = ph.val.set p1.parent false) ∨
            ((j1.val = 0 ∨ LongItem P A N dl p1.item) ∧ ph'.val = ph.val)) →
          (((w.failing = true ∧ b = true) ∧
              out'.val.map (·.val) = out.val.map (·.val) ++ [j1.val]) ∨
            (¬ (w.failing = true ∧ b = true) ∧ out'.val.map (·.val) = out.val.map (·.val))) →
          (j1.val ≤ T.length ∧ ph'.val.length = T.length ∧
            (∀ k b', ph'.val[k]? = some b' → (b' = true ↔ LCH P A N dl T k j1.val)) ∧
            (out'.val.map (·.val)).Nodup ∧
            (∀ i, i ∈ out'.val.map (·.val) ↔ (j1.val ≤ i ∧ LFl P A N dl T i)) ∧
            j1.val < j.val) := by
        intro ph' out' hph' hout'
        refine ⟨by omega, ?_, ?_, ?_, ?_, by omega⟩
        · rcases hph' with ⟨-, -, h⟩ | ⟨-, h⟩ <;> simp [h, hlen]
        · intro k b' hk
          have hstep := LCH_step P A N dl T k j1.val
          have hjj : j.val = j1.val + 1 := by omega
          rcases hph' with ⟨hj10, hnl, h⟩ | ⟨hl, h⟩
          · rw [h] at hk
            by_cases hkp : k = p1.parent
            · have hkl : p1.parent < ph.val.length := by have := hparlt hj10; omega
              rw [hkp, List.getElem?_set_self hkl] at hk
              cases hk
              simp only [Bool.false_eq_true, false_iff]
              intro hc
              rw [hkp] at hc
              exact hnl (((LCH_step P A N dl T p1.parent j1.val).mp hc).2 p1 hp1 hj10 rfl)
            · rw [List.getElem?_set_ne (Ne.symm hkp)] at hk
              rw [hstep, ← hjj, ← hph k b' hk]
              constructor
              · intro hb'; exact ⟨hb', fun p hp _ hpp => by
                  rw [hp1] at hp; cases hp; exact absurd hpp.symm hkp⟩
              · intro h2; exact h2.1
          · rw [h] at hk
            rw [hstep, ← hjj, ← hph k b' hk]
            constructor
            · intro hb'
              refine ⟨hb', fun p hp hc _ => ?_⟩
              rw [hp1] at hp; cases hp
              rcases hl with h0 | hl
              · omega
              · exact hl
            · intro h2; exact h2.1
        · rcases hout' with ⟨-, h⟩ | ⟨-, h⟩
          · rw [h, List.nodup_append]
            refine ⟨hnd, List.nodup_singleton _, ?_⟩
            intro x hx y hy
            simp only [List.mem_singleton] at hy
            subst hy
            have := ((hmem x).mp hx).1
            omega
          · rw [h]; exact hnd
        · intro i
          rcases hout' with ⟨hfb, h⟩ | ⟨hfb, h⟩
          · rw [h, List.mem_append, List.mem_singleton, hmem]
            constructor
            · rintro (⟨h1, h2⟩ | rfl)
              · exact ⟨by omega, h2⟩
              · exact ⟨le_rfl, hLFl.mpr hfb⟩
            · rintro ⟨h1, h2⟩
              by_cases hi : i = j1.val
              · exact Or.inr hi
              · exact Or.inl ⟨by omega, h2⟩
          · rw [h, hmem]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
            · rintro ⟨h1, h2⟩
              by_cases hi : i = j1.val
              · subst hi; exact absurd (hLFl.mp h2) hfb
              · exact ⟨by omega, h2⟩
      have hj10 : j1 > 0#usize ↔ 0 < j1.val := by scalar_tac
      have hbp : 0 < j1.val → ∃ x, ph.val[w.parent.val]? = some x := by
        intro h0
        have : w.parent.val < ph.val.length := by rw [hpar]; have := hparlt h0; omega
        exact ⟨ph.val[w.parent.val], by rw [List.getElem?_eq_getElem this]⟩
      have hsetval : ∀ x, (ph.set w.parent x).val = ph.val.set p1.parent x := by
        intro x; rw [alloc.vec.Vec.set_val_eq, hpar]
      have houtcap : out.val.length < Usize.max := by
        have h1 : (out.val.map (·.val)).length ≤ T.length - 1 := by
          have hsub : (out.val.map (·.val)) ⊆ List.range' 1 (T.length - 1) := by
            intro i hi
            have := (hmem i).mp hi
            obtain ⟨p, hp, -⟩ := this.2
            have := (List.getElem?_eq_some_iff.mp hp).1
            rw [List.mem_range'_1]
            omega
          exact (List.Nodup.subperm hnd hsub).length_le.trans (by simp)
        simp only [List.length_map] at h1
        have := usize_max_ge_32
        omega
      have hLongF : w.failing = true → ¬ LongItem P A N dl p1.item := by
        intro h; rw [hLong]; tauto
      by_cases hf : w.failing = true
      · simp only [hf, ↓reduceIte]
        rw [vec_idx j1 hb]
        simp only [bind_ok]
        by_cases hbt : b = true
        · simp only [hbt, ↓reduceIte]
          step with alloc.vec.Vec.push_spec out j1 houtcap as ⟨out1, hout1⟩
          have hout' : ((w.failing = true ∧ b = true) ∧
              out1.val.map (·.val) = out.val.map (·.val) ++ [j1.val]) := by
            refine ⟨⟨hf, hbt⟩, ?_⟩
            rw [hout1]; simp
          by_cases hj1p : j1 > 0#usize
          · simp only [hj1p, ↓reduceIte]
            obtain ⟨x, hx⟩ := hbp (hj10.mp hj1p)
            rw [vec_idx_mut w.parent hx]
            simp only [bind_ok]
            refine (spec_ok _).mpr ?_
            exact hkey _ _ (Or.inl ⟨hj10.mp hj1p, hLongF hf, hsetval false⟩) (Or.inl hout')
          · simp only [hj1p, ↓reduceIte]
            refine (spec_ok _).mpr ?_
            exact hkey _ _ (Or.inr ⟨Or.inl (by scalar_tac), rfl⟩) (Or.inl hout')
        · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
          have hout' : (¬ (w.failing = true ∧ b = true) ∧ out.val.map (·.val) = out.val.map (·.val)) :=
            ⟨fun h => hbt h.2, rfl⟩
          by_cases hj1p : j1 > 0#usize
          · simp only [hj1p, ↓reduceIte]
            obtain ⟨x, hx⟩ := hbp (hj10.mp hj1p)
            rw [vec_idx_mut w.parent hx]
            simp only [bind_ok]
            refine (spec_ok _).mpr ?_
            exact hkey _ _ (Or.inl ⟨hj10.mp hj1p, hLongF hf, hsetval false⟩) (Or.inr hout')
          · simp only [hj1p, ↓reduceIte, bind_ok]
            refine (spec_ok _).mpr ?_
            exact hkey _ _ (Or.inr ⟨Or.inl (by scalar_tac), rfl⟩) (Or.inr hout')
      · simp only [hf, Bool.false_eq_true, ↓reduceIte, bind_ok]
        rw [vec_idx j1 hb]
        simp only [bind_ok]
        have hout' : (¬ (w.failing = true ∧ b = true) ∧ out.val.map (·.val) = out.val.map (·.val)) :=
          ⟨fun h => hf h.1, rfl⟩
        by_cases hbt : b = true
        · simp only [hbt, ↓reduceIte]
          simp only [spec_ok]
          exact hkey _ _ (Or.inr ⟨Or.inr (hLong.mpr ⟨hf, hbt⟩), rfl⟩) (Or.inr hout')
        · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
          have hnl : ¬ LongItem P A N dl p1.item := fun h => hbt (hLong.mp h).2
          by_cases hj1p : j1 > 0#usize
          · simp only [hj1p, ↓reduceIte]
            obtain ⟨x, hx⟩ := hbp (hj10.mp hj1p)
            rw [vec_idx_mut w.parent hx]
            simp only [bind_ok]
            refine (spec_ok _).mpr ?_
            exact hkey _ _ (Or.inl ⟨hj10.mp hj1p, hnl, hsetval false⟩) (Or.inr hout')
          · simp only [hj1p, ↓reduceIte]
            refine (spec_ok _).mpr ?_
            exact hkey _ _ (Or.inr ⟨Or.inl (by scalar_tac), rfl⟩) (Or.inr hout')
    · simp only [hjpos, ↓reduceIte, spec_ok]
      have hj0 : j.val = 0 := by scalar_tac
      refine ⟨_, rfl, hnd, ?_⟩
      intro i
      rw [hmem i, hj0]
      constructor
      · rintro ⟨-, h⟩; exact h
      · intro h; exact ⟨by omega, h⟩
  · refine ⟨by simp [hlenT], by simp [hph0], ?_, by simp [alloc.vec.Vec.new], ?_⟩
    · intro k b hb
      rw [hph0] at hb
      have hb' : b = true := by
        have := List.getElem?_eq_some_iff.mp hb
        simpa using this.2.symm
      subst hb'
      simp only [true_iff]
      intro c p hp hc hpar hle
      exfalso
      have := (List.getElem?_eq_some_iff.mp hp).1
      simp [hlenT] at hle
      omega
    · intro i
      have hsl : (Slice.len nodes).val = T.length := by rw [← hlenT]; rfl
      constructor
      · intro h
        simp [alloc.vec.Vec.new] at h
      · rintro ⟨hle, p, hp, -⟩
        have := (List.getElem?_eq_some_iff.mp hp).1
        rw [hsl] at hle
        omega

theorem failures_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (N dl : Nat) (T : List LPos) {L0 : LItem} (hE : LEnum T L0)
    (nodes : Slice plan.lengths_reasons.Walked)
    (hT : List.Forall₂ (WalkedRep rp ra P A N dl) nodes.val T) (hn : T.length ≤ 4294967295) :
    plan.lengths_reasons.failures nodes ⦃ r =>
      ∃ js : List Nat, r.val.map (·.val) = js ∧ js.Nodup ∧ ∀ i, i ∈ js ↔ LFl P A N dl T i ⦄ := by
  have hlenT := hT.length_eq
  unfold plan.lengths_reasons.failures
  step with failures_loop0_spec nodes (by omega) as ⟨ph, hph⟩
  refine spec_mono (failures_loop1_spec rp ra P A N dl T hE nodes hT hn ph (by rw [hph, hlenT])) ?_
  rintro r ⟨js, rfl, h1, h2⟩
  exact ⟨h1, h2⟩

end Lemma.Link
