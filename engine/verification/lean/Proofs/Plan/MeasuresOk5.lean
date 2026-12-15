module
public import Proofs.Plan.MeasuresOk4

/-! Package PM-D: `linked` is `Program.Linked`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

theorem mo_shares_symm {P : Program} {m a b : Nat} (h : P.Shares m a b) : P.Shares m b a := by
  obtain ⟨D, E, u, q, hD, hE, h1, h2⟩ := h
  exact ⟨E, D, u, q, hE, hD, h2, h1⟩

theorem mo_rel_symm (P : Program) (m : Nat) (a b : Nat) (h : LinkRel P m a b) : LinkRel P m b a :=
  ⟨h.2.1, h.1, mo_shares_symm h.2.2⟩

theorem mo_rtg_symm {r : Nat → Nat → Prop} (hs : ∀ a b, r a b → r b a) {a b : Nat}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (hs _ _ hbc)).trans ih

theorem linked_proof {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (m : Usize) :
    plan.measures.linked rp m ⦃ b => b = true ↔ P.Linked m.val ⦄ := by
  unfold plan.measures.linked
  step with holders_spec h m as ⟨hs, hs1, hs2⟩
  have hhs : HoldsOk P m.val hs.val :=
    ⟨by
      have := hs1
      rw [List.nodup_iff_pairwise_ne]
      exact hs1.imp (fun h => Nat.ne_of_lt h),
     fun x hx => (hs2 x.val).mp (List.mem_map.mpr ⟨x, hx, rfl⟩)⟩
  step as ⟨be, hbe0⟩
  have hbe : be = true ↔ hs.val.length = 0 := by simpa using Iff.of_eq hbe0
  by_cases hbt : be = true
  · -- no holder
    have hnil : hs.val.length = 0 := hbe.mp hbt
    have hemp : ∀ d, d ∉ P.holders m.val := by
      intro d hd
      have := (hs2 d).mpr hd
      obtain ⟨x, hx, -⟩ := List.mem_map.mp this
      have : hs.val = [] := List.length_eq_zero_iff.mp hnil
      rw [this] at hx; simp at hx
    simp only [hbt, ↓reduceIte, spec_ok]
    refine iff_of_true trivial (show P.Linked m.val from ⟨?_, ?_⟩)
    · intro d hd; exact absurd hd (hemp d)
    · rintro ⟨d, hd⟩; exact absurd hd (hemp d)
  · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
    have hne : 0 < hs.val.length := by
      by_contra hc
      exact hbt (hbe.mpr (by omega))
    obtain ⟨h0, hh0⟩ : ∃ h0, hs.val[0]? = some h0 := ⟨_, List.getElem?_eq_getElem hne⟩
    have hiu : hs.index_usize 0#usize = ok h0 := by simp [alloc.vec.Vec.index_usize, hh0]
    rw [hiu]
    simp only [bind_ok]
    step with single_spec h0 as ⟨seen, hseen⟩
    have h0m : h0 ∈ hs.val := List.mem_of_getElem? hh0
    have hout := mo_linked_outer h m hs hhs h0 seen 0#usize
      (by rw [hseen]; simp) (by rw [hseen]; intro x hx; simp at hx; subst hx; exact h0m)
      (by rw [hseen]; intro x hx; simp at hx; subst hx; exact Relation.ReflTransGen.refl)
      (by simp) (by intro q' hq'; simp at hq')
    step with hout as ⟨seen1, hp1, hn1, hsb1, hrc1, hcl1⟩
    have hlen : seen1.val.length ≤ hs.val.length := mo_len_le hn1 hsb1
    -- the set of the definitions reached
    have hcover : seen1.val.length = hs.val.length ↔ ∀ y ∈ hs.val, y ∈ seen1.val := by
      constructor
      · intro hl y hy
        by_contra hyn
        have := mo_len_le (seen := y :: seen1.val) (hs := hs.val) (by
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hn1⟩
          intro hm
          obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hm
          exact hyn (by have : z = y := UScalar.eq_of_val_eq hzy; exact this ▸ hz)) (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hy
          · exact hsb1 x hx)
        simp at this
        omega
      · intro hall
        have := mo_len_le (seen := hs.val) (hs := seen1.val) hhs.1 hall
        omega
    have hreachall : (∀ y ∈ hs.val, y ∈ seen1.val) ↔
        ∀ d ∈ P.holders m.val, Relation.ReflTransGen (LinkRel P m.val) h0.val d := by
      constructor
      · intro hall d hd
        have := (hs2 d).mpr hd
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp this
        exact hrc1 y (hall y hy)
      · intro hall y hy
        have hrc := hall y.val (hhs.2 y hy)
        -- every definition reached from `h0` is in `seen1`
        have key : ∀ d, Relation.ReflTransGen (LinkRel P m.val) h0.val d →
            ∃ z ∈ seen1.val, z.val = d := by
          intro d hd
          induction hd with
          | refl =>
            obtain ⟨z, hz, hzv⟩ : ∃ z ∈ seen1.val, z = h0 := ⟨h0, by
              obtain ⟨t, ht⟩ := hp1
              rw [← ht, hseen]; simp, rfl⟩
            exact ⟨z, hz, by rw [hzv]⟩
          | @tail b c _ hbc ih =>
            obtain ⟨z, hz, hzv⟩ := ih
            obtain ⟨hb1, hc1, hsh⟩ := hbc
            have hcm : ∃ c' ∈ hs.val, c'.val = c := by
              have := (hs2 c).mpr hc1
              obtain ⟨c', hc, hcv⟩ := List.mem_map.mp this
              exact ⟨c', hc, hcv⟩
            obtain ⟨c', hc, hcv⟩ := hcm
            refine ⟨c', hcl1 z hz c' hc (by rw [hzv, hcv]; exact hsh), hcv⟩
        obtain ⟨z, hz, hzv⟩ := key y.val hrc
        have : z = y := UScalar.eq_of_val_eq hzv
        exact this ▸ hz
    have hlinked1 : (∀ d ∈ P.holders m.val, Relation.ReflTransGen (LinkRel P m.val) h0.val d) ↔
        ∀ d ∈ P.holders m.val, ∀ e ∈ P.holders m.val,
          Relation.ReflTransGen (LinkRel P m.val) d e := by
      constructor
      · intro hall d hd e he
        have h1 : Relation.ReflTransGen (LinkRel P m.val) d h0.val :=
          mo_rtg_symm (mo_rel_symm P m.val) (hall d hd)
        exact h1.trans (hall e he)
      · intro hall d hd
        exact hall h0.val (hhs.2 h0 h0m) d hd
    have hnonempty : (P.holders m.val).Nonempty := ⟨h0.val, hhs.2 h0 h0m⟩
    by_cases hcv : seen1.val.length = hs.val.length
    · have hl1 : alloc.vec.Vec.len seen1 = alloc.vec.Vec.len hs := by
        apply UScalar.eq_of_val_eq; simp [hcv]
      simp only [hl1, ↓reduceIte]
      step as ⟨be2, hbe2⟩
      have hbf : be2 = false := by
        cases be2 with
        | false => rfl
        | true =>
          have : hs.val.length = 0 := by simpa using Iff.of_eq hbe2 |>.mp rfl
          omega
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      refine spec_mono (mo_has_constant_spec h m) ?_
      intro b hb
      rw [hb]
      have h1 := hlinked1.mp (hreachall.mp (hcover.mp hcv))
      constructor
      · intro hc; exact ⟨h1, fun _ => hc⟩
      · rintro ⟨-, h2⟩; exact h2 hnonempty
    · have hl1 : ¬ alloc.vec.Vec.len seen1 = alloc.vec.Vec.len hs := by
        intro hh; apply hcv; have := congrArg UScalar.val hh; simpa using this
      simp only [hl1, ↓reduceIte, spec_ok]
      constructor
      · intro hh; simp at hh
      · rintro ⟨h1, -⟩
        exact absurd (hcover.mpr (hreachall.mpr (hlinked1.mpr h1))) hcv

end Lemma.Link.Meas
