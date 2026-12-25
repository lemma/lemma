module

public import Proofs.QueryRequired

/-! **The rounds of `required`** (`machine.rs`, `required_loop`). A round computes the set of every place it
meets from the sets of the places it needs (`Round`). A place below a row that a request may yet give
may need itself; its set is then read while it is under way, and it is every key or none. When that
set turns out to be none, the round has changed something and another one follows. `Round.finish`: the
set of a place is computed. `Round.solved`: at the end of a round that changed nothing the sets satisfy
the rules (`Solved`). `Lay`: the places under way on the stack of a round. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace RequiredRule

open Possible

variable {c : Ctx} {R : Place → Instance → Prop}

/-! ## Finite sets -/

theorem chooseSet_finite {S S' : Place → Set Key} (hS : ∀ σ, S σ ≠ Set.univ → (S' σ).Finite)
    {Φ : Frame} {d : Expr} : ∀ {bs : List (Expr × Expr)}, chooseSet S Φ bs d ≠ Set.univ →
      (chooseSet S' Φ bs d).Finite
  | [], h => hS _ h
  | (cond, body) :: rest, h => by
    have hc := hS _ (ne_univ_mono Set.subset_union_left h)
    have hr := ne_univ_mono Set.subset_union_right h
    refine hc.union ?_
    by_cases hb : S ⟨Φ, body⟩ = Set.univ
    · rw [hb, Set.univ_inter] at hr
      exact (chooseSet_finite hS hr).subset Set.inter_subset_right
    · exact (hS _ hb).subset Set.inter_subset_left

/-- **A rule that gives not every key gives finitely many**, also over smaller finite sets. -/
theorem rule_finite {S S' : Place → Set Key} (hS : ∀ σ, S σ ≠ Set.univ → (S' σ).Finite) {π : Place}
    (h : rule c R S π ≠ Set.univ) : (rule c R S' π).Finite := by
  obtain ⟨Φ, x⟩ := π
  have hf := ne_univ_mono Set.subset_union_left h
  have hs := ne_univ_mono Set.subset_union_right h
  simp only at hf hs
  have meet : ∀ es : List Expr, {k | ∀ p ∈ es, k ∈ S ⟨Φ, p⟩} ≠ Set.univ →
      ({k | ∀ p ∈ es, k ∈ S' ⟨Φ, p⟩}).Finite := fun es h => by
    obtain ⟨k, hk⟩ := (Set.ne_univ_iff_exists_notMem _).mp h
    simp only [Set.mem_ofPred_eq, not_forall] at hk
    obtain ⟨p, hp, hk⟩ := hk
    exact meet_finite hp (hS _ fun hu => hk (hu ▸ Set.mem_univ k))
  refine Set.Finite.union ?_ ?_
  · simp only
    cases x with
    | given l fb =>
      cases ha : Φ.instance.argument l with
      | none =>
        simp only [formSet, ha]
        split_ifs
        · exact Set.finite_singleton _
        · exact Set.finite_empty
      | some t =>
        cases t with
        | ready v => simp [formSet, ha]
        | pending e Φ' =>
          simp only [formSet, ha] at hf ⊢
          exact hS _ hf
    | «name» l =>
      cases hD : c.prog.definitions[Φ.instance.definition]? with
      | none => simp [formSet, hD]
      | some D =>
        cases hm : D.member l with
        | none => simp [formSet, hD, hm]
        | some m =>
          simp only [formSet, hD, hm] at hf ⊢
          exact hS _ hf
    | binder i =>
      cases ht : Φ.binders[i]? with
      | none => simp [formSet, ht]
      | some t =>
        cases t with
        | ready v => simp [formSet, ht]
        | pending e Φ' =>
          by_cases hj : Φ.positions[i]? = some 0
          · simp [formSet, ht, hj]
          · simp only [formSet, ht, ne_eq, hj, not_false_eq_true, ite_true] at hf ⊢
            exact hS _ hf
    | and es =>
      by_cases he : es = []
      · simp [formSet, he]
      · simp only [formSet, he, ite_false] at hf ⊢
        exact meet es hf
    | or es =>
      by_cases he : es = []
      · simp [formSet, he]
      · simp only [formSet, he, ite_false] at hf ⊢
        exact meet es hf
    | choose d bs ty => exact chooseSet_finite hS hf
    | project e l ds ty =>
      simp only [formSet] at hf ⊢
      refine (hS _ (ne_univ_mono Set.subset_union_left hf)).union ?_
      obtain ⟨k, hk⟩ := (Set.ne_univ_iff_exists_notMem _).mp (ne_univ_mono Set.subset_union_right hf)
      simp only [Set.mem_ofPred_eq, not_forall] at hk
      obtain ⟨j, hj, D, m, hD, hm, hk⟩ := hk
      exact (hS ⟨j.frame l, m.expr⟩ fun hu => hk (hu ▸ Set.mem_univ k)).subset
        fun _ h => h j hj D m hD hm
    | violate g es ty => exact absurd rfl hf
    | _ => exact Set.finite_empty
  · have : {k | ∃ p ∈ x.strictParts, k ∈ S' ⟨Φ, p⟩} = ⋃ p ∈ {p | p ∈ x.strictParts}, S' ⟨Φ, p⟩ := by
      ext k; simp
    simp only
    rw [this]
    exact (List.finite_toSet _).biUnion fun p hp =>
      hS _ (ne_univ_mono (t := {k | ∃ p ∈ x.strictParts, k ∈ S ⟨Φ, p⟩}) (fun _ hk => ⟨p, hp, hk⟩) hs)

/-! ## Every key or none -/

/-- The set has every key or none. -/
def Two (s : Set Key) : Prop := s = ∅ ∨ s = Set.univ

theorem Two.union {s t : Set Key} (hs : Two s) (ht : Two t) : Two (s ∪ t) := by
  rcases hs with rfl | rfl
  · rwa [Set.empty_union]
  · exact Or.inr (Set.univ_union _)

theorem Two.inter {s t : Set Key} (hs : Two s) (ht : Two t) : Two (s ∩ t) := by
  rcases hs with rfl | rfl
  · exact Or.inl (Set.empty_inter _)
  · rwa [Set.univ_inter]

theorem Two.all {ι : Type} {P : ι → Prop} {s : ι → Set Key} (h : ∀ i, P i → Two (s i)) :
    Two {k | ∀ i, P i → k ∈ s i} := by
  by_cases hu : ∀ i, P i → s i = Set.univ
  · exact Or.inr (Set.eq_univ_of_forall fun k i hi => by rw [hu i hi]; trivial)
  · simp only [not_forall] at hu
    obtain ⟨i, hi, hu⟩ := hu
    refine Or.inl (Set.eq_empty_of_forall_notMem fun k hk => ?_)
    have := hk i hi
    rw [(h i hi).resolve_right hu] at this
    exact this

theorem Two.any {ι : Type} {P : ι → Prop} {s : ι → Set Key} (h : ∀ i, P i → Two (s i)) :
    Two {k | ∃ i, P i ∧ k ∈ s i} := by
  by_cases hu : ∃ i, P i ∧ s i = Set.univ
  · obtain ⟨i, hi, hu⟩ := hu
    exact Or.inr (Set.eq_univ_of_forall fun k => ⟨i, hi, by rw [hu]; trivial⟩)
  · refine Or.inl (Set.eq_empty_of_forall_notMem fun k ⟨i, hi, hk⟩ => ?_)
    rw [(h i hi).resolve_right fun he => hu ⟨i, hi, he⟩] at hk
    exact hk

theorem chooseSet_two {S : Place → Set Key} {Φ : Frame} {d : Expr} (hd : Two (S ⟨Φ, d⟩)) :
    ∀ {bs : List (Expr × Expr)}, (∀ b ∈ bs, Two (S ⟨Φ, b.1⟩) ∧ Two (S ⟨Φ, b.2⟩)) →
      Two (chooseSet S Φ bs d)
  | [], _ => hd
  | (cond, body) :: rest, h => by
    have h0 := h (cond, body) (by simp)
    exact h0.1.union (h0.2.inter (chooseSet_two hd fun b hb => h b (by simp [hb])))

/-- **The rule of a place below a row that a request may yet give** gives every key or none when the
sets of the places it needs do. -/
theorem rule_two {S : Place → Set Key} {π : Place} (h : ∀ σ, Needs c R π σ → Two (S σ))
    (ha : AtRow π) : Two (rule c R S π) := by
  obtain ⟨Φ, x⟩ := π
  have none : Two (∅ : Set Key) := Or.inl rfl
  refine Two.union ?_ (Two.any fun p hp => h _ (.strict hp))
  simp only
  cases x with
  | given l fb =>
    cases hb : Φ.instance.argument l with
    | none =>
      have : Segment.position 0 ∈ Φ.instance.path := by
        obtain ⟨rest, hr⟩ := ha
        rw [show Φ.instance.path = _ from hr]
        simp
      simpa [formSet, hb, this] using none
    | some t =>
      cases t with
      | ready v => simpa [formSet, hb] using none
      | pending e Φ' => simpa [formSet, hb] using h _ (.bound hb)
  | «name» l =>
    cases hD : c.prog.definitions[Φ.instance.definition]? with
    | none => simpa [formSet, hD] using none
    | some D =>
      cases hm : D.member l with
      | none => simpa [formSet, hD, hm] using none
      | some m => simpa [formSet, hD, hm] using h _ (.name hD hm)
  | binder i =>
    cases ht : Φ.binders[i]? with
    | none => simpa [formSet, ht] using none
    | some t =>
      cases t with
      | ready v => simpa [formSet, ht] using none
      | pending e Φ' =>
        by_cases hj : Φ.positions[i]? = some 0
        · simpa [formSet, ht, hj] using none
        · simpa [formSet, ht, hj] using h _ (.binder ht hj)
  | and es =>
    simp only [formSet]
    split_ifs
    · exact none
    · exact Two.all fun p hp => h _ (.and hp)
  | or es =>
    simp only [formSet]
    split_ifs
    · exact none
    · exact Two.all fun p hp => h _ (.or hp)
  | choose d bs ty =>
    refine chooseSet_two (h _ (.choose (Or.inl rfl))) fun b hb => ?_
    have hb' : b ∈ bs := List.mem_reverse.1 hb
    exact ⟨h _ (.choose (Or.inr ⟨b, hb', Or.inl rfl⟩)), h _ (.choose (Or.inr ⟨b, hb', Or.inr rfl⟩))⟩
  | project e l ds ty =>
    refine (h _ .operand).union ?_
    have := Two.all (ι := Instance × Definition × MemberDecl)
      (P := fun q => R ⟨Φ, e⟩ q.1 ∧ c.prog.definitions[q.1.definition]? = some q.2.1 ∧
        q.2.1.member l = some q.2.2) (s := fun q => S ⟨q.1.frame l, q.2.2.expr⟩)
      fun q ⟨h1, h2, h3⟩ => h _ (.member h1 h2 h3)
    convert this using 1
    ext k
    exact ⟨fun hk q ⟨h1, h2, h3⟩ => hk q.1 h1 q.2.1 q.2.2 h2 h3,
      fun hk j h1 D m h2 h3 => hk (j, D, m) ⟨h1, h2, h3⟩⟩
  | violate g es ty => exact Or.inr rfl
  | _ => exact none

/-! ## A round -/

section Round

variable {α : Type} [Preorder α] {m : Place → α}

/-- A place needed, `σ`, is below the place `π` that needs it, or below a row that a request may yet
give, as it is when `π` is. -/
def Under (m : Place → α) (π σ : Place) : Prop := (AtRow σ ∨ m σ < m π) ∧ (AtRow π → AtRow σ)

theorem Under.trans {π σ τ : Place} (h1 : Under m π σ) (h2 : Under m σ τ) : Under m π τ := by
  refine ⟨?_, fun h => h2.2 (h1.2 h)⟩
  rcases h2.1 with h | h
  · exact Or.inl h
  · rcases h1.1 with h' | h'
    · exact Or.inl (h2.2 h')
    · exact Or.inr (h.trans h')

/-- **A round of `required`** under way: `Fin` has its set, `Wait` is under way, the set of `Rel` was read
while it was under way, such a set changed (`chg`), and `S` are the sets. -/
structure Round (c : Ctx) (R : Place → Instance → Prop) (m : Place → α) (Fin Wait Rel : Place → Prop)
    (chg : Prop) (S : Place → Set Key) : Prop where
  sorted : ∀ {π}, Fin π → Sorted π.frame
  finite : ∀ π, S π ≠ Set.univ → (S π).Finite
  can : ∀ π, S π ≠ Set.univ → CanValueFor c R π
  keep : ∀ π, S π ≠ Set.univ → rule c R S π ≠ Set.univ
  row : ∀ {π}, AtRow π → Two (S π)
  known : ∀ {π σ}, Fin π → Needs c R π σ → Under m π σ ∧ (Fin σ ∨ (Wait σ ∧ AtRow σ ∧ Rel σ))
  eq : ∀ {π}, Fin π → S π = rule c R S π ∨ chg

variable {Fin Wait Rel Fin' Wait' Rel' : Place → Prop} {chg chg' : Prop} {S S' : Place → Set Key}

/-- The sets before the first round: every key. -/
theorem Round.start (c : Ctx) (R : Place → Instance → Prop) (m : Place → α) (Wait Rel : Place → Prop)
    (chg : Prop) : Round c R m (fun _ => False) Wait Rel chg fun _ => Set.univ :=
  ⟨fun h => h.elim, fun _ h => absurd rfl h, fun _ h => absurd rfl h, fun _ h => absurd rfl h,
    fun _ => Or.inr rfl, fun h => h.elim, fun h => h.elim⟩

/-- A round starts with the sets of the one before. -/
theorem Round.open (I : Round c R m Fin Wait Rel chg S) :
    Round c R m (fun _ => False) Wait' Rel' chg' S :=
  ⟨fun h => h.elim, I.finite, I.can, I.keep, I.row, fun h => h.elim, fun h => h.elim⟩

theorem Round.mono (I : Round c R m Fin Wait Rel chg S) (hF : ∀ π, Fin' π ↔ Fin π)
    (hW : ∀ π, Wait π → Wait' π) (hR : ∀ π, Rel π → Rel' π) : Round c R m Fin' Wait' Rel' chg S :=
  ⟨fun h => I.sorted ((hF _).mp h), I.finite, I.can, I.keep, I.row, fun h hn =>
    (I.known ((hF _).mp h) hn).imp_right fun h =>
      h.imp (hF _).mpr fun ⟨h1, h2, h3⟩ => ⟨hW _ h1, h2, hR _ h3⟩, fun h => I.eq ((hF _).mp h)⟩

/-- **The rule of a place, for which the places it needs have their sets**, is every key or none when
the place is below a row that a request may yet give. -/
theorem Round.two (I : Round c R m Fin Wait Rel chg S) {π : Place}
    (hn : ∀ σ, Needs c R π σ → Under m π σ) (ha : AtRow π) : Two (rule c R S π) :=
  rule_two (fun σ h => I.row ((hn σ h).2 ha)) ha

/-- **The set of a place is computed**: the sets and the flags after it. -/
theorem Round.finish (I : Round c R m Fin Wait Rel chg S) {π : Place} (hs : Sorted π.frame)
    (hf : ¬ Fin π)
    (hn : ∀ σ, Needs c R π σ → Under m π σ ∧ (Fin σ ∨ (Wait σ ∧ AtRow σ ∧ Rel σ)))
    (hF : ∀ σ, Fin' σ ↔ Fin σ ∨ σ = π) (hW : ∀ σ, Wait σ → σ ≠ π → Wait' σ)
    (hS : S' = Function.update S π (rule c R S π))
    (hc : chg ∨ (Rel π ∧ S π = Set.univ ∧ rule c R S π ≠ Set.univ) → chg') :
    Round c R m Fin' Wait' Rel chg' S' := by
  have hπ : S' π = rule c R S π := by rw [hS, Function.update_self]
  have hne : ∀ σ, σ ≠ π → S' σ = S σ := fun σ h => by rw [hS, Function.update_of_ne h]
  have hself : ∀ σ, rule c R S σ ≠ Set.univ → (rule c R S σ).Finite := fun σ h => rule_finite I.finite h
  have hfin : ∀ σ, S σ ≠ Set.univ → (S' σ).Finite := fun σ h => by
    by_cases he : σ = π
    · subst he
      rw [hπ]
      exact hself _ (I.keep _ h)
    · rw [hne σ he]
      exact I.finite σ h
  have hkeep : ∀ σ, S' σ ≠ Set.univ → rule c R S σ ≠ Set.univ := fun σ h => by
    by_cases he : σ = π
    · subst he
      rwa [hπ] at h
    · rw [hne σ he] at h
      exact I.keep σ h
  have known : ∀ {τ σ}, Fin' τ → Needs c R τ σ →
      Under m τ σ ∧ (Fin σ ∨ (Wait σ ∧ AtRow σ ∧ Rel σ)) := fun {τ σ} h h' => by
    rcases (hF τ).mp h with h | rfl
    · exact I.known h h'
    · exact hn σ h'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ h
    rcases (hF σ).mp h with h | rfl
    · exact I.sorted h
    · exact hs
  · intro σ h
    by_cases he : σ = π
    · subst he
      rw [hπ] at h ⊢
      exact hself _ h
    · rw [hne σ he] at h ⊢
      exact I.finite σ h
  · intro σ h
    by_cases he : σ = π
    · subst he
      rw [hπ] at h
      exact can_of_rule I.can h
    · rw [hne σ he] at h
      exact I.can σ h
  · exact fun σ h => finite_ne (rule_finite hfin (hkeep σ h))
  · intro σ ha
    by_cases he : σ = π
    · subst he
      rw [hπ]
      exact I.two (fun σ h => (hn σ h).1) ha
    · rw [hne σ he]
      exact I.row ha
  · intro τ σ h h'
    obtain ⟨h1, h2⟩ := known h h'
    refine ⟨h1, ?_⟩
    by_cases he : σ = π
    · exact Or.inl ((hF σ).mpr (Or.inr he))
    · exact h2.imp (fun h => (hF σ).mpr (Or.inl h)) fun ⟨h1, h2⟩ => ⟨hW σ h1 he, h2⟩
  · intro τ h
    have same : S' τ = rule c R S τ ∨ chg := by
      by_cases he : τ = π
      · subst he
        exact Or.inl hπ
      · rw [hne τ he]
        exact I.eq (((hF τ).mp h).resolve_right he)
    refine same.elim (fun same => ?_) fun h => Or.inr (hc (Or.inl h))
    by_cases hpn : Needs c R τ π
    · obtain ⟨-, hp⟩ := known h hpn
      obtain ⟨-, ha, hr⟩ := hp.resolve_left hf
      by_cases hu : S π = Set.univ
      · by_cases hru : rule c R S π = Set.univ
        · refine Or.inl ?_
          have : S' = S := by rw [hS, hru, ← hu, Function.update_eq_self]
          rw [this] at same ⊢
          exact same
        · exact Or.inr (hc (Or.inr ⟨hr, hu, hru⟩))
      · refine Or.inl ?_
        have h1 : S π = ∅ := (I.row ha).resolve_right hu
        have h2 : rule c R S π = ∅ :=
          (I.two (fun σ h => (hn σ h).1) ha).resolve_right (I.keep π hu)
        have : S' = S := by rw [hS, h2, ← h1, Function.update_eq_self]
        rw [this] at same ⊢
        exact same
    · exact Or.inl (same.trans (rule_congr fun σ hσ => (hne σ fun he => hpn (he ▸ hσ)).symm))

/-- **The end of the rounds**: a round that changed nothing, with nothing under way. -/
theorem Round.solved [WellFoundedLT α] (I : Round c R m Fin Wait Rel chg S) (hw : ∀ π, ¬ Wait π)
    (hc : ¬ chg) : Solved c R m Fin S where
  closed h hn := (I.known h hn).2.resolve_right fun h => hw _ h.1
  eq h := (I.eq h).resolve_right hc
  can := I.can
  row _ ha h := (I.row ha).resolve_right h
  sorted := I.sorted
  less h _ hn := (I.known h hn).1.1

/-! ## The stack of a round -/

/-- **The places under way on the stack** `st` of a round, the top first: `act` in the same order. Each
place is below the one under way before it (`Under`), and one that is not under way is put there by it. -/
inductive Lay (m : Place → α) : List Place → List Place → Prop where
  | nil : Lay m [] []
  | act {π : Place} {st act : List Place} (h : Lay m st act) (hb : ∀ σ ∈ act.head?, Under m σ π)
      (hn : π ∉ act) : Lay m (π :: st) (π :: act)
  | skip {π : Place} {st act : List Place} (h : Lay m st act) (hb : ∀ σ ∈ act.head?, Under m σ π)
      (hn : π ∉ act) : Lay m (π :: st) act

/-- A place under way is above every one under way after it. -/
theorem Lay.under {st act : List Place} (h : Lay m st act) {τ : Place}
    (hb : ∀ σ ∈ act.head?, Under m σ τ) : ∀ σ ∈ act, Under m σ τ := by
  induction h generalizing τ with
  | nil => simp
  | act h hb' hn ih =>
    have h0 := hb _ rfl
    intro σ hσ
    rcases List.mem_cons.mp hσ with rfl | hσ
    · exact h0
    · exact (ih hb' σ hσ).trans h0
  | skip h hb' hn ih => exact ih hb

/-- The place on top of the stack, when it is under way. -/
theorem Lay.top {π : Place} {st act : List Place} (h : Lay m (π :: st) act) (ha : π ∈ act) :
    ∃ act', act = π :: act' ∧ Lay m st act' ∧ (∀ σ ∈ act'.head?, Under m σ π) ∧ π ∉ act' := by
  cases h with
  | act h hb hn => exact ⟨_, rfl, h, hb, hn⟩
  | skip h hb hn => exact absurd ha hn

/-- The place on top of the stack, when it is not under way. -/
theorem Lay.fresh {π : Place} {st act : List Place} (h : Lay m (π :: st) act) (ha : π ∉ act) :
    Lay m st act ∧ ∀ σ ∈ act.head?, Under m σ π := by
  cases h with
  | act h hb hn => exact absurd List.mem_cons_self ha
  | skip h hb hn => exact ⟨h, hb⟩

theorem Lay.empty {act : List Place} (h : Lay m [] act) : act = [] := by
  cases h; rfl

/-- Places that the one on top of those under way needs are put on the stack. -/
theorem Lay.push {st act : List Place} (h : Lay m st act) : ∀ {xs : List Place},
    (∀ π ∈ xs, (∀ σ ∈ act.head?, Under m σ π) ∧ π ∉ act) → Lay m (xs ++ st) act
  | [], _ => h
  | π :: _, hx => .skip (Lay.push h fun σ hσ => hx σ (List.mem_cons_of_mem _ hσ))
    (hx π List.mem_cons_self).1 (hx π List.mem_cons_self).2

end Round

end RequiredRule

end Lemma.Ir
