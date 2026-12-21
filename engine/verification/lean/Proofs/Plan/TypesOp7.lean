module
public import Proofs.Plan.TypesOp6

/-! `Decide.opType`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem Tt_is_number (e : ir.syntax.Elem) (E : Elem) (he : ElemRep e E) :
    plan.types.is_number e ⦃ b => b = true ↔ E = .number ⦄ := by
  cases e <;> cases E <;> simp only [ElemRep] at he
  all_goals simp [plan.types.is_number]

theorem Tt_is_boolean (e : ir.syntax.Elem) (E : Elem) (he : ElemRep e E) :
    plan.types.is_boolean e ⦃ b => b = true ↔ E = .boolean ⦄ := by
  cases e <;> cases E <;> simp only [ElemRep] at he
  all_goals simp [plan.types.is_boolean]

theorem Tt_is_text (e : ir.syntax.Elem) (E : Elem) (he : ElemRep e E) :
    plan.types.is_text e ⦃ b => b = true ↔ E = .text ⦄ := by
  cases e <;> cases E <;> simp only [ElemRep] at he
  all_goals simp [plan.types.is_text]

theorem Tt_is_ratio (e : ir.syntax.Elem) (E : Elem) (he : ElemRep e E) :
    plan.types.is_ratio e ⦃ b => b = true ↔ E = .measure .ratio ⦄ := by
  rcases e with _ | _ | _ | m | _ | _ | _ | _ <;> cases E <;> simp only [ElemRep] at he <;>
    first
    | simp [plan.types.is_ratio]
  rename_i M
  cases m <;> cases M <;> simp only [MeasRep] at he <;>
    simp

theorem Tt_when (c : Bool) (t : ir.syntax.Elem) :
    plan.types.when c t = ok (if c then some t else none) := by
  cases c <;> simp [plan.types.when]

theorem Tt_is_ordered (e : ir.syntax.Elem) (E : Elem) (he : ElemRep e E) :
    plan.types.is_ordered e ⦃ b => b = true ↔ E.Ordered ⦄ := by
  exact PremSpec_of_decides (TypesIsOrdered_proof e E he)

theorem Tt_same (e e' : ir.syntax.Elem) (E E' : Elem) (he : ElemRep e E) (he' : ElemRep e' E') :
    ir.syntax.same_elem e e' ⦃ b => b = true ↔ E = E' ⦄ := by
  exact PremSpec_of_decides (TypesSameElem_proof e e' E E' he he')

theorem Tt_cmp_arm {a b : ir.syntax.Elem} {A B : Elem} (hA : ElemRep a A) (hB : ElemRep b B) :
    (do
      let x ← ir.syntax.same_elem a b
      let b' ← if x = true then plan.types.is_ordered a else ok false
      ok (.Ok (if b' = true then some ir.syntax.Elem.Boolean else none),()) :
        CopyTrace.Call (Option ir.syntax.Elem) Unit) ⦃ r =>
      match r with
      | (.Err _,_) => False
      | (.Ok (some e),()) => ElemRep e Elem.boolean ∧ A = B ∧ A.Ordered
      | (.Ok none,()) => A = B → ¬ A.Ordered ⦄ := by
  step with Tt_same a b A B hA hB as ⟨x, hx⟩
  by_cases hxb : x = true
  · simp only [hxb, ↓reduceIte]
    step with Tt_is_ordered a A hA as ⟨y, hy⟩
    by_cases hyb : y = true
    · simp only [hyb, ↓reduceIte]
      exact ⟨by simp [ElemRep], hx.mp hxb, hy.mp hyb⟩
    · simp only [hyb, Bool.false_eq_true, ↓reduceIte]
      intro _ h; exact hyb (hy.mpr h)
  · simp only [hxb, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, spec_ok]
    intro h; exact absurd (hx.mpr h) hxb

theorem Tt_is_arm {a b : ir.syntax.Elem} {A B : Elem} (hA : ElemRep a A) (hB : ElemRep b B) :
    (do
      let x ← ir.syntax.same_elem a b
      let b' ←
        if x = true then do
            let b2 ← plan.types.is_boolean a
            if b2 = true then ok true
              else do
                let b3 ← plan.types.is_text a
                if b3 = true then ok true else plan.types.is_ordered a
          else ok false
      ok (.Ok (if b' = true then some ir.syntax.Elem.Boolean else none),()) :
        CopyTrace.Call (Option ir.syntax.Elem) Unit) ⦃ r =>
      match r with
      | (.Err _,_) => False
      | (.Ok (some e),()) => ElemRep e Elem.boolean ∧ A = B ∧ (A = Elem.boolean ∨ A = Elem.text ∨ A.Ordered)
      | (.Ok none,()) => A = B → ¬A = Elem.boolean ∧ ¬A = Elem.text ∧ ¬A.Ordered ⦄ := by
  step with Tt_same a b A B hA hB as ⟨x, hx⟩
  by_cases hxb : x = true
  · simp only [hxb, ↓reduceIte]
    step with Tt_is_boolean a A hA as ⟨y, hy⟩
    by_cases hyb : y = true
    · simp only [hyb, ↓reduceIte, Std.bind_ok, spec_ok]
      exact ⟨by simp [ElemRep], hx.mp hxb, Or.inl (hy.mp hyb)⟩
    · simp only [hyb, Bool.false_eq_true, ↓reduceIte]
      step with Tt_is_text a A hA as ⟨z, hz⟩
      by_cases hzb : z = true
      · simp only [hzb, ↓reduceIte, Std.bind_ok, spec_ok]
        exact ⟨by simp [ElemRep], hx.mp hxb, Or.inr (Or.inl (hz.mp hzb))⟩
      · simp only [hzb, Bool.false_eq_true, ↓reduceIte]
        step with Tt_is_ordered a A hA as ⟨w, hw⟩
        by_cases hwb : w = true
        · simp only [hwb, ↓reduceIte]
          exact ⟨by simp [ElemRep], hx.mp hxb, Or.inr (Or.inr (hw.mp hwb))⟩
        · simp only [hwb, Bool.false_eq_true, ↓reduceIte]
          intro _
          exact ⟨fun h => hyb (hy.mpr h), fun h => hzb (hz.mpr h), fun h => hwb (hw.mpr h)⟩
  · simp only [hxb, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, spec_ok]
    intro h; exact absurd (hx.mpr h) hxb

theorem Tt_round_arm (op : ir.syntax.Op) (elems : Slice ir.syntax.Elem)
    (Es : List Elem) (ls : List (Option ℚ)) (hF : List.Forall₂ ElemRep elems.val Es)
    (hlen : Es.length = ls.length) (hop : op = .Round ∨ op = .Floor ∨ op = .Ceil) :
    plan.types.round_type dimBuffer elems () ⦃ r => checkedType (opType (opIr op) (Es.zip ls)) r ⦄ := by
  have : opType (opIr op) (Es.zip ls) = roundType Es := by
    rcases hop with rfl | rfl | rfl <;>
      simp [opType, opIr, List.map_fst_zip, hlen]
  rw [this]
  exact Tt_round_type elems Es hF

theorem Tt_op_type_shape (op : ir.syntax.Op) (elems : Slice ir.syntax.Elem)
    (lits : Slice plan.types.Literal) (Es : List Elem) (ls : List (Option ℚ))
    (hF : List.Forall₂ ElemRep elems.val Es) (hL : List.Forall₂ LitRep lits.val ls)
    (hlen : Es.length = ls.length)
    (hk : ∀ lit ∈ lits.val, ∀ k, lit = .Whole k → k.val.natAbs < 2 ^ 64) :
    plan.types.try_op_type dimBuffer op elems lits () ⦃ r => checkedType (opType (opIr op) (Es.zip ls)) r ⦄ := by
  have hl := Slice.len_val elems
  have hlen' := hF.length_eq
  unfold plan.types.try_op_type
  simp (disch := (rintro ⟨decision,state⟩; cases decision <;>
    simp [uncurry, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from])) only [forward_decision]
  by_cases hr : op = .Round ∨ op = .Floor ∨ op = .Ceil
  · rcases hr with rfl | rfl | rfl
    · exact Tt_round_arm .Round elems Es ls hF hlen (by simp)
    · exact Tt_round_arm .Floor elems Es ls hF hlen (by simp)
    · exact Tt_round_arm .Ceil elems Es ls hF hlen (by simp)
  rcases Es with _ | ⟨A, _ | ⟨B, _ | ⟨C, rest⟩⟩⟩ <;>
    rcases ls with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, lr⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  · -- no operand
    have hv : elems.val = [] := List.length_eq_zero_iff.mp (by rw [hlen']; rfl)
    have hn : Slice.len elems = 0#usize := UScalar.eq_of_val_eq (by rw [hl]; simp [hv])
    cases op <;> simp [hn, Tt_when, checkedType, Tt_OpRes, opType, opIr] at hr ⊢
  · -- one operand
    obtain ⟨a, hv, hA⟩ : ∃ a, elems.val = [a] ∧ ElemRep a A := by
      generalize hv : elems.val = ev at hF
      cases hF with
      | cons h t => cases t; exact ⟨_, rfl, h⟩
    have hn : Slice.len elems = 1#usize := UScalar.eq_of_val_eq (by rw [hl]; simp [hv])
    have eI0 : Slice.index_usize elems 0#usize = ok a := by
      rw [Tt_idx elems 0#usize (by simp [hv])]; simp [hv]
    cases op <;> simp [hn, eI0, Tt_when, checkedType, Tt_OpRes, opType, opIr] at hr ⊢
    all_goals first
      | exact Tt_round_type elems [A] hF
      | (step with Tt_is_number a A hA as ⟨x, hx⟩
         rcases A with _ | _ | _ | M | _ | _ | _ <;>
           simp [hx, ElemRep, MeasRep])
      | (step with Tt_is_boolean a A hA as ⟨x, hx⟩
         rcases A with _ | _ | _ | M | _ | _ | _ <;>
           simp [hx, ElemRep, MeasRep])
      | (step with Tt_is_text a A hA as ⟨x, hx⟩
         rcases A with _ | _ | _ | M | _ | _ | _ <;>
           simp [hx, ElemRep, MeasRep])
      | (step with Tt_is_ratio a A hA as ⟨x, hx⟩
         rcases A with _ | _ | _ | M | _ | _ | _ <;> (try cases M) <;>
           simp [hx, ElemRep, MeasRep])
  · -- two operands
    obtain ⟨a, b, hv, hA, hB⟩ : ∃ a b, elems.val = [a, b] ∧ ElemRep a A ∧ ElemRep b B := by
      generalize hv : elems.val = ev at hF
      cases hF with
      | cons h t => cases t with
        | cons h' t' => cases t'; exact ⟨_, _, rfl, h, h'⟩
    have hn : Slice.len elems = 2#usize := UScalar.eq_of_val_eq (by rw [hl]; simp [hv])
    have eI0 : Slice.index_usize elems 0#usize = ok a := by
      rw [Tt_idx elems 0#usize (by simp [hv])]; simp [hv]
    have eI1 : Slice.index_usize elems 1#usize = ok b := by
      rw [Tt_idx elems 1#usize (by simp [hv])]; simp [hv]
    cases op <;> simp [hn, eI0, eI1, Tt_when, checkedType, Tt_OpRes, opType, opIr] at hr ⊢
    all_goals try first
      | exact Tt_add_type hA hB
      | exact Tt_mul_type hA hB
      | exact Tt_div_type hA hB
      | (refine spec_mono (Tt_cmp_arm hA hB) ?_; rintro ⟨((_ | _) | _), ⟨⟩⟩ h <;> exact h)
      | (refine spec_mono (Tt_is_arm hA hB) ?_; rintro ⟨((_ | _) | _), ⟨⟩⟩ h <;> exact h)
    case neg.cons.cons.nil.cons.cons.nil.Mod =>
      step with Tt_is_number a A hA as ⟨x, hx⟩
      by_cases hxb : x = true
      · simp only [hxb, ↓reduceIte]
        step with Tt_is_number b B hB as ⟨y, hy⟩
        have hA' : A = .number := hx.mp hxb
        subst hA'
        rcases B with _ | _ | _ | N | _ | _ | _ <;> simp [hy, ElemRep, MeasRep]
      · simp only [hxb, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, spec_ok]
        have hAn : A ≠ .number := fun h => hxb (hx.mpr h)
        rcases A with _ | _ | _ | M | _ | _ | _ <;> rcases B with _ | _ | _ | N | _ | _ | _ <;>
          first
          | exact absurd rfl hAn
          | simp
    case neg.cons.cons.nil.cons.cons.nil.Pow =>
      obtain ⟨lit0, lit1, hlv, hl0, hl1⟩ : ∃ x y, lits.val = [x, y] ∧ LitRep x l0 ∧ LitRep y l1 := by
        generalize hv : lits.val = lv at hL
        cases hL with
        | cons h t => cases t with
          | cons h' t' => cases t'; exact ⟨_, _, rfl, h, h'⟩
      have hll := Slice.len_val lits
      have hln : Slice.len lits = 2#usize := UScalar.eq_of_val_eq (by rw [hll]; simp [hlv])
      have eL1 : Slice.index_usize lits 1#usize = ok lit1 := by
        rw [Tt_idx lits 1#usize (by simp [hlv])]; simp [hlv]
      simp only [hln, eL1, ↓reduceIte, Std.bind_ok]
      exact Tt_pow_type hA hB lit1 l1 hl1 (fun k hk' => hk lit1 (by simp [hlv]) k hk')
  · -- more operands
    have hge : 3 ≤ (↑elems : List ir.syntax.Elem).length := by rw [hlen']; simp
    have hge' : 3 ≤ elems.length := hge
    have h0 : ¬ Slice.len elems = 0#usize := fun h => by
      have hh := congrArg UScalar.val h; scalar_tac
    have h1 : ¬ Slice.len elems = 1#usize := fun h => by
      have hh := congrArg UScalar.val h; scalar_tac
    have h2 : ¬ Slice.len elems = 2#usize := fun h => by
      have hh := congrArg UScalar.val h; scalar_tac
    cases op <;> simp [h1, h2, Tt_when, checkedType, Tt_OpRes, opType, opIr] at hr ⊢

end Lemma.Link
