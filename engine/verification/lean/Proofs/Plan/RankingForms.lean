module
public import Proofs.Plan.RankingGiven

/-! `check_other` of `engine/src/core/plan/ranking.rs` for the forms without parts to push: a name and a
binder. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs SC.DiscoveryWriter

/-- A step that pushes nothing and whose answer is the rule itself. -/
theorem rk_step_leaf {P : Program} {A : Annotations} {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {item : plan.ranking.Item} {L : RkI}
    {stack : alloc.vec.Vec plan.ranking.Item} {r : Bool × alloc.vec.Vec plan.ranking.Item}
    (hr : r.1 = true ↔ Ranked P A L.Γ L.ops L.e L.a) (hs : r.1 = true → r.2 = stack) :
    RkStep P A rp ra item L stack r := by
  refine ⟨fun hf hR => ?_, fun ht => ⟨[], [], by simp [hs ht], .nil, by simpa using Lemma.Ir.Typing.Ann.size_pos L.t,
    by simp, by simpa using wt_pos item.expr.val, by simpa using hr.mp ht⟩⟩
  have := hr.mpr hR
  rw [hf] at this
  exact absurd this (by simp)

theorem rk_check_name (members : eval.table.KeyTable) {P : Program} {A : Annotations} {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} (hAll : AnnRepAll ra A)
    {roots : eval.table.KeyTable} (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    {item : plan.ranking.Item} {L : RkI} (hit : RkItemRep P rp ra item L) (u : Usize) (ll : Nat)
    (hul : NatRep u ll) (hE : L.e = .name ll)
    (stack : alloc.vec.Vec plan.ranking.Item) :
    ∃ r, Checks (fun inst state => plan.ranking.check_other inst state (members,roots) rp ra item (ir.program.Node.Name u) stack) r ∧
      RkStep P A rp ra item L stack r := by
  simp only [plan.ranking.check_other,uncurry]
  obtain ⟨i, hi, hiv⟩ := hit.2.2.2.1.parts_len
  rw [hi]
  simp only [bind_ok]
  have hRk : Ranked P A L.Γ L.ops L.e L.a ↔ L.a.parts = [] ∧
      Ann.Below (A.member L.Γ.definition ll) L.a := by rw [hE]; exact rkP_name_iff
  have hdef := hit.2.1.1.1
  by_cases hc : i = 0#usize
  · simp only [hc, ↓reduceIte]
    have hl0 : L.a.parts = [] := by
      have : L.a.parts.length = 0 := by rw [← hiv]; subst hc; rfl
      exact List.length_eq_zero_iff.mp this
    have hm := rk_root_annotation hAll hRoots item.scope.definition u
    obtain ⟨ar,root,har⟩ := spec_imp_exists hm
    simp only [root,bind_ok]
    have hb := rk_below har hit.2.2.2.1
    obtain ⟨b,read,hbb⟩ := spec_imp_exists hb
    simp only [read,bind_ok]
    refine ⟨(b,stack),Checks.pure _,?_⟩
    refine rk_step_leaf (A := A) ?_ (fun _ => rfl)
    rw [hRk, hbb, hdef, hul.1]
    simp [hl0]
  · simp only [hc, ↓reduceIte]
    refine ⟨(false,stack),Checks.pure _,?_⟩
    refine rk_step_leaf (A := A) ?_ (fun h => absurd h (by simp))
    rw [hRk]
    constructor
    · intro h; exact absurd h (by simp)
    · rintro ⟨h, -⟩
      exfalso
      apply hc
      apply UScalar.eq_of_val_eq
      rw [hiv, h]; rfl

theorem rk_check_binder (members : eval.table.KeyTable) (roots : eval.table.KeyTable) {P : Program} {A : Annotations} {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {item : plan.ranking.Item} {L : RkI}
    (hit : RkItemRep P rp ra item L) (u : Usize) (kk : Nat) (huk : NatRep u kk)
    (hE : L.e = .binder kk) (stack : alloc.vec.Vec plan.ranking.Item) :
    ∃ r, Checks (fun inst state => plan.ranking.check_other inst state (members,roots) rp ra item (ir.program.Node.Binder u) stack) r ∧
      RkStep P A rp ra item L stack r := by
  simp only [plan.ranking.check_other,uncurry]
  obtain ⟨i, hi, hiv⟩ := hit.2.2.2.1.parts_len
  rw [hi]
  simp only [bind_ok]
  have hRk : Ranked P A L.Γ L.ops L.e L.a ↔ L.a.parts = [] ∧
      ∀ r, L.ops[kk]? = some r → ¬ (L.a.rank < r.1 ∨ (L.a.rank = r.1 ∧ L.a.layer < r.2)) := by
    rw [hE]; exact rkP_binder_iff
  have hops := hit.2.2.1
  by_cases hc : i = 0#usize
  · simp only [hc, ↓reduceIte]
    have hl0 : L.a.parts = [] := by
      have : L.a.parts.length = 0 := by rw [← hiv]; subst hc; rfl
      exact List.length_eq_zero_iff.mp this
    have hlenv := vec_len_lt item.ops u
    by_cases hk : u ≥ alloc.vec.Vec.len item.ops
    · simp only [hk, ↓reduceIte]
      refine ⟨(true,stack),Checks.pure _,?_⟩
      refine rk_step_leaf (A := A) ?_ (fun _ => rfl)
      rw [hRk]
      have hlen : item.ops.val.length ≤ u.val := by
        have : ¬ u < alloc.vec.Vec.len item.ops := not_lt.mpr hk
        rw [hlenv] at this; omega
      have hnone : L.ops[kk]? = none := by
        rw [← hops, List.getElem?_map, List.getElem?_eq_none (by rw [← huk.1]; exact hlen)]
        simp
      simp [hl0, hnone]
    · simp only [hk, ↓reduceIte]
      have hlt : u.val < item.ops.val.length := hlenv.mp (not_le.mp hk)
      obtain ⟨r1, hr1, hr1v⟩ := hit.2.2.2.1.rank
      rw [hr1]
      simp only [bind_ok]
      obtain ⟨p, hp⟩ : ∃ p, item.ops.val[u.val]? = some p := ⟨_, List.getElem?_eq_getElem hlt⟩
      rw [alloc.vec.Vec.index_slice_index, vec_idx u hp]
      simp only [bind_ok]
      obtain ⟨p1, p2⟩ := p
      have hLo : L.ops[kk]? = some (p1.val, p2.val) := by
        rw [← hops, List.getElem?_map, ← huk.1, hp]; rfl
      obtain ⟨r2, hr2, hr2v⟩ := hit.2.2.2.1.layer
      have hbval : ∃ b : Bool, (if r1 < p1 then (ok true : Result Bool)
          else if r1 = p1 then (do
            let i4 ← plan.ann_layer ra item.ann
            ok (decide (i4 < p2)))
          else ok false) = ok b ∧
          (b = true ↔ (L.a.rank < p1.val ∨ (L.a.rank = p1.val ∧ L.a.layer < p2.val))) := by
        by_cases h1 : r1 < p1
        · refine ⟨true, by simp [h1], ?_⟩
          have : r1.val < p1.val := by scalar_tac
          simp only [true_iff]
          left; omega
        · by_cases h2 : r1 = p1
          · subst h2
            refine ⟨decide (r2 < p2), by simp [hr2], ?_⟩
            have : (r2 < p2) ↔ r2.val < p2.val := by scalar_tac
            simp only [decide_eq_true_eq, this]
            constructor
            · intro h; right; exact ⟨by omega, by omega⟩
            · rintro (h | ⟨-, h⟩)
              · omega
              · omega
          · refine ⟨false, by simp [h1, h2], ?_⟩
            have : ¬ r1.val ≤ p1.val := by
              intro h
              have h3 : r1.val < p1.val ∨ r1.val = p1.val := by omega
              rcases h3 with h3 | h3
              · exact h1 (by scalar_tac)
              · exact h2 (UScalar.eq_of_val_eq h3)
            simp only [Bool.false_eq_true, false_iff, not_or, not_and]
            constructor <;> intro h <;> omega
      obtain ⟨b, hb, hbiff⟩ := hbval
      simp only [uncurry,bind_ok,hb]
      refine ⟨(decide (¬ b = true),stack),Checks.pure _,?_⟩
      refine rk_step_leaf (A := A) ?_ (fun _ => rfl)
      rw [hRk]
      simp only [decide_eq_true_eq, hl0, true_and]
      constructor
      · intro h r hr
        rw [hLo] at hr
        obtain rfl := Option.some.inj hr
        exact fun hc => h (hbiff.mpr hc)
      · intro h hb'
        exact h _ hLo (hbiff.mp hb')
  · simp only [hc, ↓reduceIte]
    refine ⟨(false,stack),Checks.pure _,?_⟩
    refine rk_step_leaf (A := A) ?_ (fun h => absurd h (by simp))
    rw [hRk]
    constructor
    · intro h; exact absurd h (by simp)
    · rintro ⟨h, -⟩
      exfalso
      apply hc
      apply UScalar.eq_of_val_eq
      rw [hiv, h]; rfl

end Lemma.Link
