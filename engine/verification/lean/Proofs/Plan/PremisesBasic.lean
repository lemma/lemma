module
public import Specification.Link.Plan

/-! The helpers that the premises (`engine/src/core/plan/premises.rs`) call: `contains`, `find_member`,
`member_ann` and `size_ann`, and how a program and its annotations are read through `ProgramRep`
and `AnnRep`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

/-! ## Lists related item by item -/

theorem PremForall₂_getElem? {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) (i : Nat) (b : β) (hb : m[i]? = some b) :
    ∃ a, l[i]? = some a ∧ R a b := by
  induction h generalizing i with
  | nil => simp at hb
  | cons hr _ ih =>
    cases i with
    | zero => simp at hb; subst hb; exact ⟨_, rfl, hr⟩
    | succ i => exact ih i (by simpa using hb)

theorem PremForall₂_getElem?' {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) (i : Nat) (a : α) (ha : l[i]? = some a) :
    ∃ b, m[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at ha
  | cons hr _ ih =>
    cases i with
    | zero => simp at ha; subst ha; exact ⟨_, rfl, hr⟩
    | succ i => exact ih i (by simpa using ha)

/-! ## Specifications and decisions -/

theorem PremSpec_ok {α : Type} {r : Result α} {p : α → Prop} (h : r ⦃ p ⦄) :
    ∃ x, r = .ok x ∧ p x := by
  cases r with
  | ret x => exact ⟨x, rfl, (spec_ok x).mp h⟩
  | vis i k =>
    obtain ⟨e⟩ := i
    have hk : k = PEmpty.elim := funext fun x => nomatch x
    subst hk
    rw [← Result.fail_eq_vis] at h
    simp at h
  | div => simp at h

theorem PremDecides_of_spec {r : Result Bool} {p : Prop} (h : r ⦃ b => b = true ↔ p ⦄) :
    Decides r p := PremSpec_ok h

theorem PremSpec_of_decides {r : Result Bool} {p : Prop} (h : Decides r p) :
    r ⦃ b => b = true ↔ p ⦄ := by
  obtain ⟨b, hr, hb⟩ := h
  rw [hr]
  exact (spec_ok b).mpr hb

/-! ## `contains` -/

theorem PremContains_spec (s : Slice Usize) (x : Usize) :
    plan.types.contains s x ⦃ r => r = true ↔ ∃ i, i < s.val.length ∧ s.val[i]? = some x ⦄ := by
  unfold plan.types.contains plan.types.contains_loop plan.types.contains_loop.body
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => s.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ s.val.length ∧
      (q.1 = true ↔ ∃ i, i < q.2.val ∧ s.val[i]? = some x))
  · rintro ⟨found, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    split_ifs with hf hl
    · simp only [spec_ok]
      obtain ⟨j, hj, hjx⟩ := h.mp hf
      exact ⟨fun _ => ⟨j, by omega, hjx⟩, fun _ => hf⟩
    · have hs : i.val < s.val.length := hl
      step as ⟨y, hy⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi']
      have hnf : ¬ ∃ j, j < i.val ∧ s.val[j]? = some x := fun hh => hf (h.mpr hh)
      constructor
      · intro hd
        have hyx : y = x := by simpa using hd
        exact ⟨i.val, by omega, by rw [List.getElem?_eq_getElem hs, ← hy, hyx]⟩
      · rintro ⟨j, hj, hjx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact absurd ⟨j, hlt, hjx⟩ hnf
        · subst heq
          rw [List.getElem?_eq_getElem hs] at hjx
          have : y = x := by rw [hy]; exact Option.some.inj hjx
          simpa using this
    · simp only [spec_ok]
      have : i.val = s.val.length := by scalar_tac
      rw [this] at h
      exact ⟨fun hx => absurd hx hf, fun hx => absurd (h.mpr hx) hf⟩
  · simp

/-! ## Nodes -/

theorem PremNode_of_rep {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (h : ExprRep nodes i e) : ∃ n, nodes[i]? = some n := by
  cases h <;> rename_i hn <;> exact ⟨_, by assumption⟩

theorem PremGiven_of_rep {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (h : ExprRep nodes i e) : (∃ u f, nodes[i]? = some (.Given u f)) ↔ e.IsGiven := by
  cases h <;> simp_all [Expr.IsGiven]

theorem PremGiven_inv {nodes : List ir.program.Node} {i : Nat} {e : Expr} {u : Usize}
    {f : Option Usize} (h : ExprRep nodes i e) (hn : nodes[i]? = some (.Given u f)) :
    ∃ l fb, e = .given l fb ∧ l = u.val := by
  cases h <;> simp_all [NatRep]

theorem PremGiven_none_inv {nodes : List ir.program.Node} {i : Nat} {e : Expr} {u : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (.Given u none)) : e = .given u.val none := by
  cases h <;> simp_all [NatRep]

theorem PremGiven_some_inv {nodes : List ir.program.Node} {i : Nat} {e : Expr} {u j : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (.Given u (some j))) :
    ∃ x, e = .given u.val (some x) := by
  cases h <;> simp_all [NatRep]

theorem PremGiven_some_inv2 {nodes : List ir.program.Node} {i : Nat} {e : Expr} {u j : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (.Given u (some j))) :
    ∃ x, ExprRep nodes j.val x ∧ e = .given u.val (some x) := by
  cases h <;> simp_all [NatRep]

theorem PremIsGiven_spec (program : ir.program.Program) (e : Usize) (n : ir.program.Node)
    (hn : program.exprs.nodes.val[e.val]? = some n) :
    plan.premises.is_given_node program e ⦃ r => r = true ↔ ∃ u f, n = .Given u f ⦄ := by
  have hb : e.val < program.exprs.nodes.val.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hn
    simp at hn
  unfold plan.premises.is_given_node
  step as ⟨n', hn'⟩
  have : n' = n := by rw [hn', List.getElem?_eq_getElem hb] at *; simpa using hn
  subst this
  cases n' <;> simp

/-! ## The program through `ProgramRep` -/

theorem PremForall₂_length {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) : l.length = m.length := h.length_eq

theorem PremDef_of_rep {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P)
    {d : Usize} {dl : Nat} (hd : NatRep d dl) {D : Definition} (hD : P.definitions[dl]? = some D) :
    ∃ rd, rp.definitions.val[d.val]? = some rd ∧ DefRep rp.exprs.nodes.val rd D := by
  obtain ⟨rd, h1, h2⟩ := PremForall₂_getElem? hP.1 dl D hD
  exact ⟨rd, by rw [hd.1]; exact h1, h2⟩

theorem PremMember_of_rep {nodes : List ir.program.Node} {rd : ir.program.Definition}
    {D : Definition} (h : DefRep nodes rd D) {mi : Nat} {m : MemberDecl}
    (hm : D.members[mi]? = some m) :
    ∃ rm, rd.members.val[mi]? = some rm ∧ MemberRep nodes rm m := by
  obtain ⟨rm, h1, h2⟩ := PremForall₂_getElem? h.1 mi m hm
  exact ⟨rm, h1, h2⟩

theorem PremTable_of_rep {nodes : List ir.program.Node} {rd : ir.program.Definition}
    {D : Definition} (h : DefRep nodes rd D) {ti : Nat} {t : Table}
    (ht : D.tables[ti]? = some t) :
    ∃ rt, rd.tables.val[ti]? = some rt ∧ TableRep nodes rt t := by
  obtain ⟨rt, h1, h2⟩ := PremForall₂_getElem? h.2.2 ti t ht
  exact ⟨rt, h1, h2⟩

theorem PremRow_of_rep {nodes : List ir.program.Node} {rt : ir.program.Table}
    {t : Table} (h : TableRep nodes rt t) {ri : Nat} {r : UnitRow}
    (hr : t.rows[ri]? = some r) :
    ∃ rr, rt.rows.val[ri]? = some rr ∧ UnitRowRep nodes rr r := by
  obtain ⟨rr, h1, h2⟩ := PremForall₂_getElem? h.2 ri r hr
  exact ⟨rr, h1, h2⟩

/-! ## `find_member` -/

theorem PremFindMember_spec (def_ : ir.program.Definition) (label : Usize) :
    plan.measures.find_member def_ label ⦃ r =>
      r.isSome = true ↔ ∃ m ∈ def_.members.val, m.label = label ⦄ := by
  unfold plan.measures.find_member plan.measures.find_member_loop
    plan.measures.find_member_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : Option Usize × Usize) => def_.members.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ def_.members.val.length ∧
      (q.1.isSome = true ↔ ∃ j, j < q.2.val ∧ ∃ m, def_.members.val[j]? = some m ∧ m.label = label))
  · rintro ⟨found, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    by_cases hf : found.isSome = true
    · have hb : core.option.Option.is_none found = false := by
        cases found <;> simp_all [core.option.Option.is_none]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, spec_ok]
      obtain ⟨j, hj, m, hm, hl⟩ := h.mp hf
      exact ⟨fun _ => ⟨m, List.mem_of_getElem? hm, hl⟩, fun _ => hf⟩
    · have hnone : found = none := by simpa using hf
      subst hnone
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      split_ifs with hl
      · have hs : i.val < def_.members.val.length := hl
        step as ⟨m, hm⟩
        by_cases hlab : m.label = label
        · simp only [hlab, ↓reduceIte]
          step as ⟨i', hi'⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          refine ⟨fun _ => ⟨i.val, by omega, m, by rw [hm, List.getElem?_eq_getElem hs], hlab⟩,
            fun _ => rfl⟩
        · simp only [hlab, ↓reduceIte]
          step as ⟨i', hi'⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [hi']
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
          intro j hj m' hm' hl'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact hf (h.mpr ⟨j, hlt, m', hm', hl'⟩)
          · subst heq
            rw [List.getElem?_eq_getElem hs] at hm'
            have : m = m' := by rw [hm]; exact Option.some.inj hm'
            subst this
            exact hlab hl'
      · simp only [spec_ok]
        have : i.val = def_.members.val.length := by scalar_tac
        rw [this] at h
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
        intro m hm hl
        obtain ⟨j, hj⟩ := List.getElem_of_mem hm
        exact hf (h.mpr ⟨j, hj.1, m, by rw [List.getElem?_eq_getElem hj.1, hj.2], hl⟩)
  · simp

/-! ## `member_ann` and `size_ann` -/

theorem PremFind_none {α : Type} (p : α → Bool) (l : List α) (n : Nat) (hn : n = l.length)
    (h : ∀ j, j < n → ∀ x, l[j]? = some x → p x = false) : l.find? p = none := by
  rw [List.find?_eq_none]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have := h j (by omega) l[j] (by simp)
  simp [this]

theorem PremFind_some {α : Type} (p : α → Bool) (l : List α) (i : Nat) (x : α)
    (hx : l[i]? = some x) (hp : p x = true) (h : ∀ j, j < i → ∀ y, l[j]? = some y → p y = false) :
    l.find? p = some x := by
  rw [List.find?_eq_some_iff_getElem]
  have hi : i < l.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hx
    simp at hx
  rw [List.getElem?_eq_getElem hi] at hx
  have hx' : l[i] = x := Option.some.inj hx
  refine ⟨hp, i, hi, hx', fun j hj => ?_⟩
  have := h j hj l[j] (by rw [List.getElem?_eq_getElem (by omega)])
  simp [this]

theorem PremMemberAnn_spec (ra : ir.annotations.Annotations) (d label : Usize) :
    plan.member_ann ra d label ⦃ r =>
      match memberRoot ra d.val label.val with
      | some u => r = .Node u
      | none => r = .Default ⦄ := by
  unfold plan.member_ann plan.member_ann_loop plan.member_ann_loop.body
  apply loop.spec_decr_nat (measure := fun (i : Usize) => ra.members.val.length - i.val)
    (inv := fun i => i.val ≤ ra.members.val.length ∧
      ∀ j, j < i.val → ∀ x, ra.members.val[j]? = some x →
        (x.definition.val == d.val && x.label.val == label.val) = false)
  · intro i ⟨hi, h⟩
    simp only
    split_ifs with hl
    · have hs : i.val < ra.members.val.length := hl
      step as ⟨ma, hma⟩
      by_cases h1 : ma.definition = d
      · by_cases h2 : ma.label = label
        · simp only [h1, h2, ↓reduceIte, spec_ok]
          have hfind : ra.members.val.find? (fun m => m.definition.val == d.val &&
              m.label.val == label.val) = some ma :=
            PremFind_some _ _ i.val ma (by rw [hma, List.getElem?_eq_getElem hs])
              (by simp [h1, h2]) h
          simp [memberRoot, hfind]
        · simp only [h1, h2, ↓reduceIte]
          step as ⟨i', hi'⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          intro j hj x hx
          rcases Nat.lt_succ_iff_lt_or_eq.mp (hi' ▸ hj) with hlt | heq
          · exact h j hlt x hx
          · subst heq
            rw [List.getElem?_eq_getElem hs] at hx
            have : ma = x := by rw [hma]; exact Option.some.inj hx
            subst this
            have : ¬ ma.label.val = label.val := fun hh => h2 (UScalar.eq_of_val_eq hh)
            simp [this]
      · simp only [h1, ↓reduceIte]
        step as ⟨i', hi'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro j hj x hx
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hi' ▸ hj) with hlt | heq
        · exact h j hlt x hx
        · subst heq
          rw [List.getElem?_eq_getElem hs] at hx
          have : ma = x := by rw [hma]; exact Option.some.inj hx
          subst this
          have : ¬ ma.definition.val = d.val := fun hh => h1 (UScalar.eq_of_val_eq hh)
          simp [this]
    · simp only [spec_ok]
      have : i.val = ra.members.val.length := by scalar_tac
      have hnone : ra.members.val.find? (fun m => m.definition.val == d.val &&
          m.label.val == label.val) = none := PremFind_none _ _ i.val (by omega) h
      simp [memberRoot, hnone]
  · exact ⟨by simp, fun j hj => by simp at hj⟩

theorem PremSizeAnn_spec (ra : ir.annotations.Annotations) (d m u : Usize) :
    plan.size_ann ra d m u ⦃ r =>
      match sizeRoot ra d.val m.val u.val with
      | some v => r = .Node v
      | none => r = .Default ⦄ := by
  unfold plan.size_ann plan.size_ann_loop plan.size_ann_loop.body
  apply loop.spec_decr_nat (measure := fun (i : Usize) => ra.sizes.val.length - i.val)
    (inv := fun i => i.val ≤ ra.sizes.val.length ∧
      ∀ j, j < i.val → ∀ x, ra.sizes.val[j]? = some x →
        (x.definition.val == d.val && x.measure.val == m.val && x.unit.val == u.val) = false)
  · intro i ⟨hi, h⟩
    simp only
    split_ifs with hl
    · have hs : i.val < ra.sizes.val.length := hl
      step as ⟨s, hs'⟩
      by_cases h1 : s.definition = d
      · by_cases h2 : s.measure = m
        · by_cases h3 : s.unit = u
          · simp only [h1, h2, h3, ↓reduceIte, spec_ok]
            have hfind : ra.sizes.val.find? (fun x => x.definition.val == d.val &&
                x.measure.val == m.val && x.unit.val == u.val) = some s :=
              PremFind_some _ _ i.val s (by rw [hs', List.getElem?_eq_getElem hs])
                (by simp [h1, h2, h3]) h
            simp [sizeRoot, hfind]
          · simp only [h1, h2, h3, ↓reduceIte]
            step as ⟨i', hi'⟩
            refine ⟨by scalar_tac, ?_, by scalar_tac⟩
            intro j hj x hx
            rcases Nat.lt_succ_iff_lt_or_eq.mp (hi' ▸ hj) with hlt | heq
            · exact h j hlt x hx
            · subst heq
              rw [List.getElem?_eq_getElem hs] at hx
              have : s = x := by rw [hs']; exact Option.some.inj hx
              subst this
              have : ¬ s.unit.val = u.val := fun hh => h3 (UScalar.eq_of_val_eq hh)
              simp [this]
        · simp only [h1, h2, ↓reduceIte]
          step as ⟨i', hi'⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          intro j hj x hx
          rcases Nat.lt_succ_iff_lt_or_eq.mp (hi' ▸ hj) with hlt | heq
          · exact h j hlt x hx
          · subst heq
            rw [List.getElem?_eq_getElem hs] at hx
            have : s = x := by rw [hs']; exact Option.some.inj hx
            subst this
            have : ¬ s.measure.val = m.val := fun hh => h2 (UScalar.eq_of_val_eq hh)
            simp [this]
      · simp only [h1, ↓reduceIte]
        step as ⟨i', hi'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro j hj x hx
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hi' ▸ hj) with hlt | heq
        · exact h j hlt x hx
        · subst heq
          rw [List.getElem?_eq_getElem hs] at hx
          have : s = x := by rw [hs']; exact Option.some.inj hx
          subst this
          have : ¬ s.definition.val = d.val := fun hh => h1 (UScalar.eq_of_val_eq hh)
          simp [this]
    · simp only [spec_ok]
      have : i.val = ra.sizes.val.length := by scalar_tac
      have hnone : ra.sizes.val.find? (fun x => x.definition.val == d.val &&
          x.measure.val == m.val && x.unit.val == u.val) = none :=
        PremFind_none _ _ i.val (by omega) h
      simp [sizeRoot, hnone]
  · exact ⟨by simp, fun j hj => by simp at hj⟩

/-- The annotation of a member that the Rust finds stands for that of the Lean. -/
theorem PremMemberAnn_rep {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hA : AnnRep ra P A) (d label : Usize) (dl : Nat) (D : Definition)
    (m : MemberDecl) (hd : NatRep d dl) (hD : P.definitions[dl]? = some D) (hm : m ∈ D.members)
    (hl : NatRep label m.label) :
    plan.member_ann ra d label ⦃ r => AnnRefRep ra r (A.member dl m.label) ⦄ := by
  have h1 := (hA dl D hD).1 m hm
  refine spec_mono (PremMemberAnn_spec ra d label) ?_
  intro r hr
  rw [hd.1, hl.1] at hr
  unfold TreeRep at h1
  revert hr
  rcases hroot : memberRoot ra dl m.label with _ | u
  · rw [hroot] at h1
    intro hr; subst hr; exact h1
  · rw [hroot] at h1
    intro hr; subst hr; exact h1

theorem PremSizeAnn_rep {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hA : AnnRep ra P A) (d m u : Usize) (dl : Nat) (D : Definition)
    (t : Table) (r : UnitRow) (hd : NatRep d dl) (hD : P.definitions[dl]? = some D)
    (ht : t ∈ D.tables) (hr : r ∈ t.rows) (hm : NatRep m t.measure) (hu : NatRep u r.name) :
    plan.size_ann ra d m u ⦃ x => AnnRefRep ra x (A.size dl t.measure r.name) ⦄ := by
  have h1 := ((hA dl D hD).2 t ht r hr).1
  refine spec_mono (PremSizeAnn_spec ra d m u) ?_
  intro x hx
  rw [hd.1, hm.1, hu.1] at hx
  unfold TreeRep at h1
  revert hx
  rcases hroot : sizeRoot ra dl t.measure r.name with _ | v
  · rw [hroot] at h1
    intro hx; subst hx; exact h1
  · rw [hroot] at h1
    intro hx; subst hx; exact h1

end Lemma.Link
