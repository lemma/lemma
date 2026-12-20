module
public import Proofs.Reasons.RankingChildren

/-! `unsupported` and `keyed_unsupported` of `engine/src/core/plan/ranking_reasons.rs` against
`Ranked.Unsupported`: the typer decides a typing that a rule of the ranking asks. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Ir.Typing Lemma.Proofs

/-- The disjunct of `Ranked.Unsupported` for a list operator. -/
def BodyUnsupp (P : Program) (Γ : Scope) (e : Expr) : Prop :=
  ∃ l b, e.bodyOp? = some (l, b) ∧ ¬ ∃ E T₀, Typed P Γ l (.list E) ∧
    Typed P (Γ.push (.elem E)) b T₀

/-- For a form with no rule of its own among the typed ones, `Ranked.Unsupported` is that of its body. -/
theorem unsupported_generic {P : Program} {A : Annotations} {Γ : Scope} {e : Expr} {a : Ann}
    (h1 : ∀ x l s T, e ≠ .project x l s T) (h2 : ∀ fs, e ≠ .unit fs)
    (h3 : ∀ x, e ≠ .unique x ∧ e ≠ .index x) :
    Ranked.Unsupported P A Γ e a ↔ BodyUnsupp P Γ e := by
  unfold Ranked.Unsupported BodyUnsupp
  constructor
  · rintro (⟨x, l, s, T, rfl, -⟩ | ⟨fs, rfl, -⟩ | h | ⟨x, h, -⟩)
    · exact absurd rfl (h1 _ _ _ _)
    · exact absurd rfl (h2 _)
    · exact h
    · rcases h with rfl | rfl
      · exact absurd rfl (h3 _).1
      · exact absurd rfl (h3 _).2
  · intro h
    exact Or.inr (Or.inr (Or.inl h))

/-- The least type of an operand with a list element and the body typed in its scope. -/
theorem rr_unsupported_arm (hL : Decide.leastType) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) {item : plan.ranking.Item} {Γ : Scope} {e : Expr} {a : Ann}
    (hS : ScopeRep item.scope Γ) (hΓ : Scope.WF P Γ) (hfit : Ann.Fits a e)
    (hbl : Γ.binders.length + a.size < nameLimit)
    (o : Option (Usize × Usize)) :
    (match o, e.bodyOp? with
      | none, none => True
      | some (x, y), some (l, b) => ExprRep rp.exprs.nodes.val x.val l ∧ ExprRep rp.exprs.nodes.val y.val b
      | _, _ => False) →
    (match o with
      | none => ok false
      | some p => do
        let (l, b) := p
        let o1 ← plan.typing.least_type rp item.scope l
        let o2 ← plan.ranking.list_element o1
        match o2 with
        | none => ok true
        | some elem => do
          let e ← plan.types.clone_elem elem
          let inner ← plan.scope.push_scope item.scope (ir.syntax.Ty.Elem e)
          let o3 ← plan.typing.least_type rp inner b
          ok (core.option.Option.is_none o3) : Result Bool) ⦃ r =>
      r = true ↔ BodyUnsupp P Γ e ⦄ := by
  intro hm
  have hbig := rk_nameLimit_lt hin
  cases o with
  | none =>
    have hb : e.bodyOp? = none := by
      cases h : e.bodyOp? with
      | none => rfl
      | some q => rw [h] at hm; exact hm.elim
    simp only [spec_ok]
    simp [BodyUnsupp, hb]
  | some q =>
    obtain ⟨x, y⟩ := q
    obtain ⟨l, b, hb, hxl, hyb⟩ : ∃ l b, e.bodyOp? = some (l, b) ∧
        ExprRep rp.exprs.nodes.val x.val l ∧ ExprRep rp.exprs.nodes.val y.val b := by
      cases h : e.bodyOp? with
      | none => rw [h] at hm; exact hm.elim
      | some q =>
        obtain ⟨l, b⟩ := q
        rw [h] at hm
        exact ⟨l, b, rfl, hm⟩
    have hel : e.parts = [l, b] := Lemma.Ir.Expr.parts_of_bodyOp hb
    obtain ⟨hlen, -⟩ := Lemma.Ir.fits_parts hfit
    obtain ⟨a0, a1, hxa⟩ := List.length_eq_two.mp (hlen.trans (by rw [hel]; rfl))
    have hpa0 : a.parts[0]? = some a0 := by rw [hxa]; rfl
    have hpa1 : a.parts[1]? = some a1 := by rw [hxa]; rfl
    have hpe0 : e.parts[0]? = some l := by rw [hel]; rfl
    have hpe1 : e.parts[1]? = some b := by rw [hel]; rfl
    have hs0 := rk_child_size_le (List.mem_of_getElem? hpa0)
    have hs1 := rk_child_size_le (List.mem_of_getElem? hpa1)
    have hf0 := rk_fits_part hfit hpe0 hpa0
    have hf1 := rk_fits_part hfit hpe1 hpa1
    simp only [uncurry_apply_pair]
    obtain ⟨o1, ho1, hmatch⟩ := hL rp ra P A item.scope x Γ l hin hΓ hS hxl ⟨a0, hf0, by omega⟩
      (by omega)
    rw [ho1]
    simp only [bind_ok]
    cases o1 with
    | none =>
      have hle := rk_list_element none none (Or.inl ⟨rfl, rfl⟩)
      step with hle as ⟨o2, ho2⟩
      cases o2 with
      | some e1 => simp at ho2
      | none =>
        simp only [spec_ok, true_iff]
        refine ⟨l, b, hb, ?_⟩
        rintro ⟨E, T₀, hT, -⟩
        exact hmatch _ hT
    | some t =>
      obtain ⟨T, hT, hleast⟩ := hmatch
      have hle := rk_list_element (some t) (some T) (Or.inr ⟨t, T, rfl, rfl, hT⟩)
      obtain ⟨hlE, hlE'⟩ := leastElemOf_of_least hΓ hleast
      step with hle as ⟨o2, ho2⟩
      cases o2 with
      | none =>
        simp only [spec_ok, true_iff]
        refine ⟨l, b, hb, ?_⟩
        rintro ⟨E, T₀, hT', -⟩
        have hex : ∃ E0, Typed.LeastElem P Γ l E0 :=
          (Typed.exists_leastElem_iff hΓ).mp ⟨E, hT'⟩
        obtain ⟨E0, hE0⟩ := hex
        have := leastElemOf_some hE0
        rw [hlE] at this
        simp at ho2
        rw [ho2] at this
        cases this
      | some e1 =>
        obtain ⟨E0, hEe, hE0⟩ := ho2
        simp only [Option.bind_some] at hE0
        have hLe : Typed.LeastElem P Γ l E0 := hlE' E0 hE0
        have hWFE : Elem.WF P Γ.definition E0 := Typed.wf hLe.1 hΓ
        simp only
        rw [TypesCloneElem_proof e1]
        simp only [bind_ok]
        have hblen : item.scope.binders.val.length = Γ.binders.length := hS.2.length_eq
        obtain ⟨s1, hps1, hs1d, hs1b⟩ := rkB_push_scope TypesCloneTy_proof item.scope
          (ir.syntax.Ty.Elem e1) (by omega)
        rw [hps1]
        simp only [bind_ok]
        have hS1 : ScopeRep s1 (Γ.push (.elem E0)) :=
          ⟨by rw [hs1d]; exact hS.1, by rw [hs1b]; exact .cons hEe hS.2⟩
        have hWF1 : Scope.WF P (Γ.push (.elem E0)) := scopeWF_push hΓ hWFE
        obtain ⟨o3, ho3, hmatch2⟩ := hL rp ra P A s1 y (Γ.push (.elem E0)) b hin hWF1 hS1 hyb
          ⟨a1, hf1, by omega⟩ (by simp [Scope.push]; omega)
        rw [ho3]
        simp only [bind_ok]
        have hcan := Typed.canonical_has_iff (b := b) hΓ hLe
        cases o3 with
        | none =>
          simp only [Option.isNone_none, spec_ok, true_iff]
          refine ⟨l, b, hb, fun h => ?_⟩
          obtain ⟨T₀, hT₀⟩ := hcan.mp (by
            obtain ⟨E, T₀, h1, h2⟩ := h
            exact ⟨E, T₀, h1, h2⟩)
          exact hmatch2 _ hT₀
        | some t' =>
          obtain ⟨T', hT', hleast'⟩ := hmatch2
          simp only [Option.isNone_some, Bool.false_eq_true, spec_ok, false_iff]
          rintro ⟨l', b', hb', hn⟩
          rw [hb] at hb'
          cases hb'
          apply hn
          exact hcan.mpr ⟨T', hleast'.1⟩


/-- The loop over the definitions of a projection: some member read has a rank that is not below. -/
theorem rr_unsup_loop0 {ra : ir.annotations.Annotations} {A : Annotations} (hAll : AnnRepAll ra A)
    (u : Usize) (ds : alloc.vec.Vec Usize) (rank : Usize) (a : Nat) (ll : Nat) (hu : NatRep u ll)
    (hr : rank.val = a) (nb : Bool) (i : Usize) (hi : i.val ≤ ds.val.length) :
    plan.ranking_reasons.unsupported_loop0 ra u ds rank nb i ⦃ r =>
      (r = true ↔ nb = true ∨ ∃ y ∈ ds.val.drop i.val, ¬ (A.member y.val ll).rank < a) ⦄ := by
  unfold plan.ranking_reasons.unsupported_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => ds.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ ds.val.length ∧
      ((nb = true ∨ ∃ y ∈ ds.val.drop i.val, ¬ (A.member y.val ll).rank < a) ↔
        (q.1 = true ∨ ∃ y ∈ ds.val.drop q.2.val, ¬ (A.member y.val ll).rank < a)))
  · rintro ⟨nb1, j⟩ ⟨hj, hiff⟩
    simp only at hj hiff ⊢
    unfold plan.ranking_reasons.unsupported_loop0.body
    by_cases hlt : j.val < ds.val.length
    · have hlt' : j < alloc.vec.Vec.len ds := (vec_len_lt ds j).mpr hlt
      simp only [hlt', ↓reduceIte]
      obtain ⟨y, hy⟩ : ∃ y, ds.val[j.val]? = some y := ⟨_, List.getElem?_eq_getElem hlt⟩
      rw [alloc.vec.Vec.index_slice_index, vec_idx j hy]
      simp only [bind_ok]
      have hma := rk_member_ann hAll y u
      step with hma as ⟨ar, har⟩
      obtain ⟨rk, hrk, hrkv⟩ := har.rank
      rw [hrk]
      simp only [bind_ok]
      have hj1 : j.val + 1 ≤ Usize.max := by have := ds.property; omega
      have hget : ds.val[j.val] = y := by
        have := List.getElem?_eq_getElem hlt
        rw [hy] at this
        exact (Option.some.inj this).symm
      have hdrop : ds.val.drop j.val = y :: ds.val.drop (j.val + 1) := by
        exact (List.drop_eq_getElem_cons hlt).trans (congrArg (· :: ds.val.drop (j.val + 1)) hget)
      have hnb : rk ≥ rank ↔ ¬ ((A.member y.val ll).rank < a) := by
        have : rk.val = (A.member y.val u.val).rank := hrkv
        rw [hu.1] at this
        simp only [ge_iff_le, UScalar.le_equiv, this, hr, not_lt]
      rw [hdrop] at hiff
      by_cases hc : rk ≥ rank
      · simp only [hc, ↓reduceIte, bind_ok]
        step as ⟨j1, hj1'⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hj1']
        have hp := hnb.mp hc
        constructor
        · intro _
          exact Or.inl trivial
        · intro _
          exact hiff.mpr (Or.inr ⟨y, by simp, hp⟩)
      · simp only [hc, ↓reduceIte, bind_ok]
        step as ⟨j1, hj1'⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hj1']
        have hp : ¬ ¬ ((A.member y.val ll).rank < a) := fun h => hc (hnb.mpr h)
        simp only [List.mem_cons, exists_eq_or_imp, hp, false_or] at hiff
        exact hiff
    · have hlt' : ¬ j < alloc.vec.Vec.len ds := fun h => hlt ((vec_len_lt ds j).mp h)
      simp only [hlt', ↓reduceIte, spec_ok]
      have hd : ds.val.drop j.val = [] := List.drop_of_length_le (by omega)
      rw [hd] at hiff
      simpa using hiff.symm
  · exact ⟨hi, Iff.rfl⟩


/-- A factor of a unit whose instance has no least type that is an instance or a row. -/
def NoInst (P : Program) (Γ : Scope) (f : Expr × Nat × Nat × Int) : Prop :=
  ¬ ∃ s, ∃ E, Typed.Least P Γ f.1 (.elem E) ∧ E.instDefs = some s

/-- The loop over the factors of a unit: some factor has no least type that is an instance or a row. -/
theorem rr_unsup_loop1 (hL : Decide.leastType) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) {s : plan.typing.Scope} {Γ : Scope} (hS : ScopeRep s Γ)
    (hΓ : Scope.WF P Γ) (fs : alloc.vec.Vec ir.program.Factor)
    (fl : List (Expr × Nat × Nat × Int)) (hF : FactorsRep rp.exprs.nodes.val fs.val fl)
    (hfe : ∀ f ∈ fl, ∃ a : Ann, Ann.Fits a f.1 ∧ a.size < nameLimit)
    (hbn : Γ.binders.length < nameLimit) (found : Bool) (i : Usize) (hi : i.val ≤ fs.val.length) :
    plan.ranking_reasons.unsupported_loop1 rp.exprs.nodes rp.exprs.slots rp.definitions rp.measures rp.root s fs
      found i ⦃ r =>
      (r = true ↔ found = true ∨ ∃ f ∈ fl.drop i.val, NoInst P Γ f) ⦄ := by
  have hl := scopeA_factors_length hF
  unfold plan.ranking_reasons.unsupported_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => fs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ fs.val.length ∧
      ((found = true ∨ ∃ f ∈ fl.drop i.val, NoInst P Γ f) ↔
        (q.1 = true ∨ ∃ f ∈ fl.drop q.2.val, NoInst P Γ f)))
  · rintro ⟨f1, j⟩ ⟨hj, hiff⟩
    simp only at hj hiff ⊢
    unfold plan.ranking_reasons.unsupported_loop1.body
    by_cases hf1 : f1 = true
    · subst hf1
      simp only [↓reduceIte, spec_ok]
      simpa using hiff.symm
    · have hf1' : f1 = false := by simpa using hf1
      subst hf1'
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : j.val < fs.val.length
      · have hlt' : j < alloc.vec.Vec.len fs := (vec_len_lt fs j).mpr hlt
        simp only [hlt', ↓reduceIte]
        obtain ⟨f, hf⟩ : ∃ f, fs.val[j.val]? = some f := ⟨_, List.getElem?_eq_getElem hlt⟩
        rw [alloc.vec.Vec.index_slice_index, vec_idx j hf]
        simp only [bind_ok]
        obtain ⟨xf, hxf, he, -, -⟩ := scopeA_factors_get hF (j := j.val) (f := f) hf
        obtain ⟨o, ho, hmatch⟩ := hL rp ra P A s f.instance Γ xf.1 hin hΓ hS he
          (hfe xf (List.mem_of_getElem? hxf)) hbn
        have ho' : plan.typing.least_type ⟨⟨rp.exprs.nodes, rp.exprs.slots⟩, rp.definitions, rp.measures, rp.root⟩
            s f.instance = ok o := ho
        rw [ho']
        simp only [bind_ok]
        have hdrop : fl.drop j.val = xf :: fl.drop (j.val + 1) :=
          (List.drop_eq_getElem_cons (by omega)).trans (congrArg (· :: fl.drop (j.val + 1))
            (by have := List.getElem?_eq_getElem (l := fl) (i := j.val) (by omega)
                rw [hxf] at this; exact (Option.some.inj this).symm))
        have hbad : ∀ b : Bool, (b = true ↔ ¬ ∃ s0, ∃ E, Typed.Least P Γ xf.1 (.elem E) ∧ E.instDefs = some s0) →
            ∀ j1 : Usize, j1.val = j.val + 1 →
            (j1.val ≤ fs.val.length ∧
              ((found = true ∨ ∃ f ∈ fl.drop i.val, NoInst P Γ f) ↔
                (b = true ∨ ∃ f ∈ fl.drop j1.val, NoInst P Γ f))) := by
          intro b hb j1 hj1
          refine ⟨by omega, ?_⟩
          rw [hj1]
          rw [hdrop] at hiff
          simp only [List.mem_cons, exists_eq_or_imp, Bool.false_eq_true, false_or] at hiff
          rw [hiff]
          have : NoInst P Γ xf ↔ b = true := by unfold NoInst; exact hb.symm
          rw [this]
        cases o with
        | none =>
          have hi0 := rk_instance_set none none (Or.inl ⟨rfl, rfl⟩)
          step with hi0 as ⟨o1, ho1⟩
          cases o1 with
          | some v => simp at ho1
          | none =>
            simp only [Option.isNone_none]
            step as ⟨j1, hj1⟩
            obtain ⟨h1, h2⟩ := hbad true (by
              simp only [true_iff]
              rintro ⟨s0, E, hE, -⟩
              exact hmatch _ hE.1) j1 hj1
            exact ⟨h1, by simpa using h2, by omega⟩
        | some t =>
          obtain ⟨T, hT, hleast⟩ := hmatch
          have hi0 := rk_instance_set (some t) (some T) (Or.inr ⟨t, T, rfl, rfl, hT⟩)
          have hw := rkP_unit_witness (K := fun _ => True) hleast
          step with hi0 as ⟨o1, ho1⟩
          cases o1 with
          | none =>
            simp only [Option.isNone_none]
            step as ⟨j1, hj1⟩
            obtain ⟨h1, h2⟩ := hbad true (by
              simp only [true_iff]
              rintro ⟨s0, hs0⟩
              obtain ⟨s1, hs1⟩ := hw.mp ⟨s0, hs0, trivial⟩
              simp [hs1] at ho1) j1 hj1
            exact ⟨h1, by simpa using h2, by omega⟩
          | some v =>
            obtain ⟨S0, hS0, -⟩ := ho1
            simp only [Option.isNone_some]
            step as ⟨j1, hj1⟩
            obtain ⟨h1, h2⟩ := hbad false (by
              simp only [Bool.false_eq_true, false_iff, not_not]
              obtain ⟨s0, hs0, -⟩ := hw.mpr ⟨S0, by simpa using hS0, trivial⟩
              exact ⟨s0, hs0⟩) j1 hj1
            exact ⟨h1, h2, by omega⟩
      · have hlt' : ¬ j < alloc.vec.Vec.len fs := fun h => hlt ((vec_len_lt fs j).mp h)
        simp only [hlt', ↓reduceIte, spec_ok]
        have hd : fl.drop j.val = [] := List.drop_of_length_le (by omega)
        rw [hd] at hiff
        simpa using hiff.symm
  · exact ⟨hi, Iff.rfl⟩


/-- A keyed operation whose operand has no least element type that is an instance or a row. -/
theorem rr_keyed_unsupported (hL : Decide.leastType) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) {item : plan.ranking.Item} {Γ : Scope} (hS : ScopeRep item.scope Γ)
    (hΓ : Scope.WF P Γ) (x : Usize) (e' : Expr) (hx : ExprRep rp.exprs.nodes.val x.val e')
    (hfe : ∃ a : Ann, Ann.Fits a e' ∧ a.size < nameLimit) (hbn : Γ.binders.length < nameLimit) :
    plan.ranking_reasons.keyed_unsupported rp item x ⦃ r =>
      r = true ↔ ¬ ∃ (E : Elem) (s : Finset Nat), Typed.LeastElem P Γ e' E ∧ E.instDefs = some s ⦄ := by
  unfold plan.ranking_reasons.keyed_unsupported
  obtain ⟨o, ho, hmatch⟩ := hL rp ra P A item.scope x Γ e' hin hΓ hS hx hfe hbn
  rw [ho]
  simp only [bind_ok]
  cases o with
  | none =>
    have hle := rk_list_element none none (Or.inl ⟨rfl, rfl⟩)
    step with hle as ⟨o1, ho1⟩
    cases o1 with
    | some e1 => simp at ho1
    | none =>
      simp only [spec_ok, true_iff]
      rintro ⟨E, s, hT, -⟩
      exact hmatch _ hT.1
  | some t =>
    obtain ⟨T, hT, hleast⟩ := hmatch
    have hle := rk_list_element (some t) (some T) (Or.inr ⟨t, T, rfl, rfl, hT⟩)
    have hw := rkP_keyed_witness (K := fun _ => True) hΓ hleast
    step with hle as ⟨o1, ho1⟩
    cases o1 with
    | none =>
      simp only [spec_ok, true_iff]
      rintro ⟨E, s, hT', hs⟩
      obtain ⟨E0, s0, h0, -⟩ := hw.mp ⟨E, s, hT', hs, trivial⟩
      simp [h0] at ho1
    | some e1 =>
      obtain ⟨E0, hEe, hE0⟩ := ho1
      simp only [Option.bind_some] at hE0
      obtain ⟨o2, ho2, hm2⟩ := TypesInstDefs_proof e1 E0 hEe
      simp only
      rw [ho2]
      simp only [bind_ok]
      cases o2 with
      | none =>
        simp only [Option.isNone_none, spec_ok, true_iff]
        rintro ⟨E, s, hT', hs⟩
        obtain ⟨E1, s0, h1, h2, -⟩ := hw.mp ⟨E, s, hT', hs, trivial⟩
        rw [hE0] at h1
        obtain rfl := Option.some.inj h1
        rw [hm2] at h2
        cases h2
      | some v =>
        obtain ⟨S0, hS0, -⟩ := hm2
        simp only [Option.isNone_some, Bool.false_eq_true, spec_ok, false_iff, not_not]
        obtain ⟨E, s, hT', hs, -⟩ := hw.mpr ⟨E0, S0, hE0, hS0, trivial⟩
        exact ⟨E, s, hT', hs⟩


theorem unsupported_project {P : Program} {A : Annotations} {Γ : Scope} {x : Expr} {l : Nat}
    {s : Finset Nat} {T : Ty} {a : Ann} :
    Ranked.Unsupported P A Γ (.project x l s T) a ↔
      (∃ d ∈ s, ¬ (A.member d l).rank < a.rank) ∧ ¬ Typed.Has P Γ x := by
  unfold Ranked.Unsupported
  simp [Expr.bodyOp?, Typed.Has]
  tauto

theorem unsupported_unit {P : Program} {A : Annotations} {Γ : Scope}
    {fs : List (Expr × Nat × Nat × Int)} {a : Ann} :
    Ranked.Unsupported P A Γ (.unit fs) a ↔
      ¬ ∃ ss : List (Finset Nat), ss.length = fs.length ∧
        ∀ p ∈ fs.zip ss, ∃ E, Typed.Least P Γ p.1.1 (.elem E) ∧ E.instDefs = some p.2 := by
  unfold Ranked.Unsupported
  simp [Expr.bodyOp?]

theorem unsupported_unique {P : Program} {A : Annotations} {Γ : Scope} {x : Expr} {a : Ann} :
    Ranked.Unsupported P A Γ (.unique x) a ↔
      ¬ ∃ (E : Elem) (s : Finset Nat), Typed.LeastElem P Γ x E ∧ E.instDefs = some s := by
  unfold Ranked.Unsupported
  simp [Expr.bodyOp?]

theorem unsupported_index {P : Program} {A : Annotations} {Γ : Scope} {x : Expr} {a : Ann} :
    Ranked.Unsupported P A Γ (.index x) a ↔
      ¬ ∃ (E : Elem) (s : Finset Nat), Typed.LeastElem P Γ x E ∧ E.instDefs = some s := by
  unfold Ranked.Unsupported
  simp [Expr.bodyOp?]

/-- The choice of the sets of a unit, factor by factor: only the typing. -/
theorem unit_choice_typed (P : Program) (Γ : Scope) :
    ∀ fs : List (Expr × Nat × Nat × Int),
      (∃ ss : List (Finset Nat), ss.length = fs.length ∧
        ∀ p ∈ fs.zip ss, ∃ E, Typed.Least P Γ p.1.1 (.elem E) ∧ E.instDefs = some p.2) ↔
      ∀ f ∈ fs, ¬ NoInst P Γ f
  | [] => by simp
  | f :: fs => by
    have ih := unit_choice_typed P Γ fs
    constructor
    · rintro ⟨ss, hl, ht⟩
      cases ss with
      | nil => simp at hl
      | cons s ss =>
        simp only [List.zip_cons_cons, List.forall_mem_cons] at ht
        have hrest := ih.mp ⟨ss, by simpa using hl, ht.2⟩
        exact List.forall_mem_cons.mpr ⟨fun h => h ⟨s, ht.1⟩, hrest⟩
    · intro h
      rw [List.forall_mem_cons] at h
      have h1 : ∃ s, ∃ E, Typed.Least P Γ f.1 (.elem E) ∧ E.instDefs = some s := by
        by_contra hc
        exact h.1 hc
      obtain ⟨s, hs⟩ := h1
      obtain ⟨ss, hl, ht⟩ := ih.mpr h.2
      refine ⟨s :: ss, by simp [hl], ?_⟩
      simp only [List.zip_cons_cons, List.forall_mem_cons]
      exact ⟨hs, ht⟩


theorem rr_hm_conv {nodes : List ir.program.Node} {n : ir.program.Node} {e : Expr}
    {o : Option (Usize × Usize)} :
    (match o, e.bodyOp? with
      | none, none => True
      | some (a, b), some (x, y) => nodeParts n = [a.val, b.val] ∧ ExprRep nodes a.val x ∧
          ExprRep nodes b.val y
      | _, _ => False) →
    (match o, e.bodyOp? with
    | none, none => True
    | some (x, y), some (l, b) => ExprRep nodes x.val l ∧ ExprRep nodes y.val b
    | _, _ => False) := by
  generalize e.bodyOp? = bo
  rcases o with _ | ⟨a, b⟩ <;> rcases bo with _ | ⟨x, y⟩
  · exact id
  · exact id
  · exact id
  · exact fun hm => hm.2

/-- A part of an expression has a tree of its shape that the one of the expression bounds. -/
theorem rr_part_fit {t : Ann} {e e' : Expr} (hf : Ann.Fits t e) (hs : t.size < nameLimit)
    (hm : e' ∈ e.parts) : ∃ t' : Ann, Ann.Fits t' e' ∧ t'.size < nameLimit := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨t', ht', hft⟩ := fits_idx hf hi
  have := rk_child_size_le (List.mem_of_getElem? ht')
  exact ⟨t', hft, by omega⟩

/-- `unsupported` is `Ranked.Unsupported` at the position. -/
theorem rr_unsupported (hL : Decide.leastType) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A) {w : plan.ranking_reasons.Walked}
    {p : RPos} (hw : WRep P rp ra w p) (S : Nat) (hS : p.Within S) (hSN : S < nameLimit) :
    plan.ranking_reasons.unsupported rp ra w ⦃ r =>
      r = true ↔ Ranked.Unsupported P A p.Γ p.e p.a ⦄ := by
  have hbig := rk_nameLimit_lt hin
  have hbl : p.Γ.binders.length + p.t.size < nameLimit := by have := hS.1; omega
  have hszp : p.t.size < nameLimit := by have := hS.1; omega
  have hbn : p.Γ.binders.length < nameLimit := by omega
  unfold plan.ranking_reasons.unsupported
  obtain ⟨node, hn⟩ := Lemma.Link.ExprRep.node hw.1.1
  rw [alloc.vec.Vec.index_slice_index, vec_idx w.item.expr hn]
  simp only [bind_ok]
  obtain ⟨o, ho, hm⟩ := ExprRep.body_op_rep hw.1.1 hn
  have hE := hw.1.1
  have hfit := hw.fits
  have hSc := hw.1.2.1
  have h2 : ∀ n' : ir.program.Node, (rp.exprs.nodes.val)[w.item.expr.val]? = some n' → n' = node :=
    fun n' h => Option.some.inj (h.symm.trans hn)
  clear hn
  generalize p.e = e0 at hE hm hfit ⊢
  cases hE
  case project =>
    rename_i j u ds t e l s ty he hl hs ht h'
    have h3 := h2 _ h'
    subst h3
    obtain ⟨rk, hrk, hrkv⟩ := hw.1.2.2.2.1.rank
    rw [hrk]
    simp only [bind_ok]
    have hloop := rr_unsup_loop0 hAll u ds rk p.a.rank l hl hrkv false 0#usize (by simp)
    step with hloop as ⟨nb, hnb⟩
    rw [unsupported_project]
    have hfl : ∃ a : Ann, Ann.Fits a e ∧ a.size < nameLimit :=
      rr_part_fit hfit hszp (by simp [Expr.parts])
    obtain ⟨o1, ho1, hmatch⟩ := hL rp ra P A w.item.scope j p.Γ e hin hw.scopeWF hSc he hfl hbn
    have hnb' : nb = true ↔ ∃ d ∈ s, ¬ (A.member d l).rank < p.a.rank := by
      rw [hnb]
      obtain ⟨-, -, hs3⟩ := hs
      subst hs3
      simp [ids]
    by_cases hb : nb = true
    · simp only [hb, ↓reduceIte]
      have ho1' : plan.typing.least_type ⟨⟨rp.exprs.nodes, rp.exprs.slots⟩, rp.definitions, rp.measures, rp.root⟩
          w.item.scope j = ok o1 := ho1
      rw [ho1']
      simp only [bind_ok, spec_ok]
      cases o1 with
      | none =>
        have : ¬ Typed.Has P p.Γ e := by
          rintro ⟨T, hT⟩
          exact hmatch T hT
        simp only [Option.isNone_none, true_iff]
        exact ⟨hnb'.mp hb, this⟩
      | some t1 =>
        obtain ⟨T, -, hleast⟩ := hmatch
        simp only [Option.isNone_some, Bool.false_eq_true, false_iff, not_and]
        intro _ hno
        exact hno ⟨T, hleast.1⟩
    · have hb' : nb = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, ↓reduceIte, spec_ok, false_iff, not_and]
      intro h1
      exact absurd (hnb'.mpr h1) hb
  case unit fs fl hf h' =>
    have h3 := h2 _ h'
    subst h3
    rw [unsupported_unit, unit_choice_typed]
    have hfe : ∀ f ∈ fl, ∃ a : Ann, Ann.Fits a f.1 ∧ a.size < nameLimit := by
      intro f hf'
      exact rr_part_fit hfit hszp (by simp [Expr.parts]; exact ⟨_, _, _, hf'⟩)
    have hloop := rr_unsup_loop1 hL hin hSc hw.scopeWF fs fl hf hfe hbn false 0#usize (by simp)
    step with hloop as ⟨nb, hnb⟩
    simpa using hnb
  case unique a x hx h' =>
    have h3 := h2 _ h'
    subst h3
    have hfe : ∃ a : Ann, Ann.Fits a x ∧ a.size < nameLimit :=
      rr_part_fit hfit hszp (by simp [Expr.parts])
    have hk := rr_keyed_unsupported hL hin hSc hw.scopeWF a x hx hfe hbn
    unfold plan.ranking_reasons.keyed_unsupported at hk
    refine WP.spec_mono hk ?_
    intro r hr
    rw [hr, unsupported_unique]
  case index a x hx h' =>
    have h3 := h2 _ h'
    subst h3
    have hfe : ∃ a : Ann, Ann.Fits a x ∧ a.size < nameLimit :=
      rr_part_fit hfit hszp (by simp [Expr.parts])
    have hk := rr_keyed_unsupported hL hin hSc hw.scopeWF a x hx hfe hbn
    unfold plan.ranking_reasons.keyed_unsupported at hk
    refine WP.spec_mono hk ?_
    intro r hr
    rw [hr, unsupported_index]
  all_goals
    have h3 := h2 _ ‹(rp.exprs.nodes.val)[w.item.expr.val]? = some _›
    subst h3
    rw [ho]
    simp only [bind_ok]
    refine WP.spec_mono (rr_unsupported_arm hL hin (item := w.item) hSc hw.scopeWF hfit hbl o (rr_hm_conv hm)) ?_
    intro r hr
    rw [hr, unsupported_generic (by intros; simp) (by intros; simp) (by intros; simp)]

end Lemma.Link
