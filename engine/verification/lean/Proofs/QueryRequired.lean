module

public import Proofs.QueryPossible
public import Proofs.QueryCutFull

/-! **The sets that `required` computes** (`machine.rs`, `Requireds`). The set of a place is the rule of its
form over the sets of the places it needs (`Needs`, `rule`), and the sets of `RequiredByForm` satisfy that
equation (`required_rule`).

Below a row that a request may yet give a place may need itself. There `RequiredByForm` gives every key or none
(`required_none`), so the sets are found in rounds: each starts from every key where nothing is known yet.
A place has a set other than every key only when it may have a value (`can_of_rule`). When the rounds
end, the sets satisfy the rule at every place needed (`Solved`), and then they are those of `RequiredByForm`
(`Solved.required`): the places that are not below such a row are ordered by what they need. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace RequiredRule

variable {c : Ctx} {R : Place → Instance → Prop}

/-! ## The rule -/

/-- The places whose sets the rule of a place needs. -/
inductive Needs (c : Ctx) (R : Place → Instance → Prop) : Place → Place → Prop where
  | bound {Φ Φ' : Frame} {l : Nat} {fb : Option Expr} {e : Expr}
      (hb : Φ.instance.argument l = some (.pending e Φ')) : Needs c R ⟨Φ, .given l fb⟩ ⟨Φ', e⟩
  | name {Φ : Frame} {l : Nat} {D : Definition} {m : MemberDecl}
      (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m) :
      Needs c R ⟨Φ, .name l⟩ ⟨Φ.instance.frame l, m.expr⟩
  | binder {Φ Φ' : Frame} {i : Nat} {e : Expr} (ht : Φ.binders[i]? = some (.pending e Φ'))
      (hj : Φ.positions[i]? ≠ some 0) : Needs c R ⟨Φ, .binder i⟩ ⟨Φ', e⟩
  | and {Φ : Frame} {es : List Expr} {p : Expr} (hp : p ∈ es) : Needs c R ⟨Φ, .and es⟩ ⟨Φ, p⟩
  | or {Φ : Frame} {es : List Expr} {p : Expr} (hp : p ∈ es) : Needs c R ⟨Φ, .or es⟩ ⟨Φ, p⟩
  | choose {Φ : Frame} {d : Expr} {bs : List (Expr × Expr)} {ty : Ty} {p : Expr}
      (hp : p = d ∨ ∃ b ∈ bs, p = b.1 ∨ p = b.2) : Needs c R ⟨Φ, .choose d bs ty⟩ ⟨Φ, p⟩
  | strict {Φ : Frame} {e p : Expr} (hp : p ∈ e.strictParts) : Needs c R ⟨Φ, e⟩ ⟨Φ, p⟩
  | operand {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} :
      Needs c R ⟨Φ, .project e l ds ty⟩ ⟨Φ, e⟩
  | member {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance}
      {D : Definition} {m : MemberDecl} (hj : R ⟨Φ, e⟩ j)
      (hD : c.prog.definitions[j.definition]? = some D) (hm : D.member l = some m) :
      Needs c R ⟨Φ, .project e l ds ty⟩ ⟨j.frame l, m.expr⟩

/-- `RequiredChoose` over sets, the branches in the order they are read (`Requireds::choose_set` and
`branch_set` over the branches reversed). -/
noncomputable def chooseSet (S : Place → Set Key) (Φ : Frame) : List (Expr × Expr) → Expr → Set Key
  | [], d => S ⟨Φ, d⟩
  | (cond, body) :: rest, d => S ⟨Φ, cond⟩ ∪ (S ⟨Φ, body⟩ ∩ chooseSet S Φ rest d)

/-- The set by the rule of the form of a place (`Requireds::form_set`), from the sets `S` of the places
it needs. -/
noncomputable def formSet (c : Ctx) (R : Place → Instance → Prop) (S : Place → Set Key) (Φ : Frame) :
    Expr → Set Key
  | .given l fb =>
    match Φ.instance.argument l with
    | some (.pending e Φ') => S ⟨Φ', e⟩
    | some (.ready _) => ∅
    | none => if fb = none ∧ Segment.position 0 ∉ Φ.instance.path then {Φ.keyOf l} else ∅
  | .name l =>
    match c.prog.definitions[Φ.instance.definition]? with
    | some D =>
      match D.member l with
      | some m => S ⟨Φ.instance.frame l, m.expr⟩
      | none => ∅
    | none => ∅
  | .binder i =>
    match Φ.binders[i]? with
    | some (.pending e Φ') => if Φ.positions[i]? ≠ some 0 then S ⟨Φ', e⟩ else ∅
    | _ => ∅
  | .and es => if es = [] then ∅ else {k | ∀ p ∈ es, k ∈ S ⟨Φ, p⟩}
  | .or es => if es = [] then ∅ else {k | ∀ p ∈ es, k ∈ S ⟨Φ, p⟩}
  | .choose d bs _ => chooseSet S Φ bs.reverse d
  | .project e l _ _ =>
    S ⟨Φ, e⟩ ∪ {k | ∀ j, R ⟨Φ, e⟩ j → ∀ D m,
      c.prog.definitions[j.definition]? = some D → D.member l = some m → k ∈ S ⟨j.frame l, m.expr⟩}
  | .violate _ _ _ => Set.univ
  | _ => ∅

/-- The set of a place from the sets `S` of the places it needs (`Requireds::compute`). -/
noncomputable def rule (c : Ctx) (R : Place → Instance → Prop) (S : Place → Set Key) (π : Place) :
    Set Key :=
  formSet c R S π.frame π.expr ∪ {k | ∃ p ∈ π.expr.strictParts, k ∈ S ⟨π.frame, p⟩}

theorem chooseSet_congr {S S' : Place → Set Key} {Φ : Frame} {d : Expr} (hd : S ⟨Φ, d⟩ = S' ⟨Φ, d⟩) :
    ∀ {bs : List (Expr × Expr)}, (∀ b ∈ bs, S ⟨Φ, b.1⟩ = S' ⟨Φ, b.1⟩ ∧ S ⟨Φ, b.2⟩ = S' ⟨Φ, b.2⟩) →
      chooseSet S Φ bs d = chooseSet S' Φ bs d
  | [], _ => by simp [chooseSet, hd]
  | (cond, body) :: rest, h => by
    have h0 := h (cond, body) (by simp)
    simp only [chooseSet]
    rw [h0.1, h0.2, chooseSet_congr hd fun b hb => h b (by simp [hb])]

/-- The rule of a place depends only on the sets of the places it needs. -/
theorem rule_congr {S S' : Place → Set Key} {π : Place} (h : ∀ σ, Needs c R π σ → S σ = S' σ) :
    rule c R S π = rule c R S' π := by
  obtain ⟨Φ, x⟩ := π
  unfold rule
  have hs : {k | ∃ p ∈ x.strictParts, k ∈ S ⟨Φ, p⟩} = {k | ∃ p ∈ x.strictParts, k ∈ S' ⟨Φ, p⟩} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    exact exists_congr fun p => and_congr_right fun hp => by rw [h _ (.strict hp)]
  simp only at hs ⊢
  rw [hs]
  congr 1
  cases x with
  | given l fb =>
    cases ha : Φ.instance.argument l with
    | none => simp [formSet, ha]
    | some t =>
      cases t with
      | ready v => simp [formSet, ha]
      | pending e Φ' => simp [formSet, ha, h _ (.bound ha)]
  | «name» l =>
    cases hD : c.prog.definitions[Φ.instance.definition]? with
    | none => simp [formSet, hD]
    | some D =>
      cases hm : D.member l with
      | none => simp [formSet, hD, hm]
      | some m => simp [formSet, hD, hm, h _ (.name hD hm)]
  | binder i =>
    cases ht : Φ.binders[i]? with
    | none => simp [formSet, ht]
    | some t =>
      cases t with
      | ready v => simp [formSet, ht]
      | pending e Φ' =>
        by_cases hj : Φ.positions[i]? = some 0
        · simp [formSet, ht, hj]
        · simp [formSet, ht, hj, h _ (.binder ht hj)]
  | and es =>
    simp only [formSet]
    split_ifs
    · rfl
    · ext k
      simp only [Set.mem_ofPred_eq]
      exact forall_congr' fun p => imp_congr_right fun hp => by rw [h _ (.and hp)]
  | or es =>
    simp only [formSet]
    split_ifs
    · rfl
    · ext k
      simp only [Set.mem_ofPred_eq]
      exact forall_congr' fun p => imp_congr_right fun hp => by rw [h _ (.or hp)]
  | choose d bs ty =>
    simp only [formSet]
    refine chooseSet_congr (h _ (.choose (Or.inl rfl))) fun b hb => ?_
    have hb' : b ∈ bs := List.mem_reverse.1 hb
    exact ⟨h _ (.choose (Or.inr ⟨b, hb', Or.inl rfl⟩)), h _ (.choose (Or.inr ⟨b, hb', Or.inr rfl⟩))⟩
  | project e l ds ty =>
    simp only [formSet]
    rw [h _ .operand]
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq]
    refine forall_congr' fun j => forall_congr' fun hj => forall_congr' fun D => forall_congr' fun m =>
      forall_congr' fun hD => forall_congr' fun hm => ?_
    rw [h _ (.member hj hD hm)]
  | _ => rfl

/-- `chooseSet` over the branches reversed is the fold of `Requireds::choose_set`. -/
theorem chooseSet_reverse (S : Place → Set Key) (Φ : Frame) (d : Expr) (bs : List (Expr × Expr)) :
    chooseSet S Φ bs.reverse d =
      bs.foldl (fun v b => S ⟨Φ, b.1⟩ ∪ (S ⟨Φ, b.2⟩ ∩ v)) (S ⟨Φ, d⟩) := by
  rw [← List.reverse_reverse bs, List.foldl_reverse, List.reverse_reverse]
  induction bs.reverse with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨cond, body⟩ := b
    simp only [chooseSet, List.foldr_cons, ih]

/-! ## Every key -/

theorem ne_univ_mono {s t : Set Key} (h : s ⊆ t) (ht : t ≠ Set.univ) : s ≠ Set.univ :=
  fun hs => ht (Set.univ_subset_iff.mp (hs ▸ h))

instance : Nonempty Segment := ⟨.position 0⟩

instance : Infinite Key := inferInstanceAs (Infinite (List Segment))

theorem finite_ne {s : Set Key} (h : s.Finite) : s ≠ Set.univ := fun he =>
  Set.infinite_univ (he ▸ h)

theorem canChoose_of {S : Place → Set Key} (hS : ∀ σ, S σ ≠ Set.univ → CanValueFor c R σ)
    {Φ : Frame} {d : Expr} : ∀ {bs : List (Expr × Expr)}, chooseSet S Φ bs d ≠ Set.univ →
      CanChooseFor c R Φ bs d
  | [], h => .default (hS _ h)
  | (cond, body) :: rest, h => by
    have hc := hS _ (ne_univ_mono Set.subset_union_left h)
    have hr := ne_univ_mono Set.subset_union_right h
    by_cases hb : S ⟨Φ, body⟩ = Set.univ
    · rw [hb, Set.univ_inter] at hr
      exact .rest hc (canChoose_of hS hr)
    · exact .body hc (hS _ hb)

/-- **A place whose rule gives not every key may have a value**, when the places with a set that is
not every key may. -/
theorem can_of_rule {S : Place → Set Key} (hS : ∀ σ, S σ ≠ Set.univ → CanValueFor c R σ) {π : Place}
    (h : rule c R S π ≠ Set.univ) : CanValueFor c R π := by
  obtain ⟨Φ, x⟩ := π
  have hf := ne_univ_mono Set.subset_union_left h
  have hs := ne_univ_mono Set.subset_union_right h
  simp only at hf hs
  have strict : x.IsStrictForm → CanValueFor c R ⟨Φ, x⟩ := fun hx => .strict hx fun p hp =>
    hS _ (ne_univ_mono (t := {k | ∃ p ∈ x.strictParts, k ∈ S ⟨Φ, p⟩}) (fun _ hk => ⟨p, hp, hk⟩) hs)
  cases x with
  | given l fb =>
    refine .given fun e Φ' ha => hS _ ?_
    simpa only [formSet, ha] using hf
  | «name» l =>
    refine .name fun D m hD hm => hS _ ?_
    simpa only [formSet, hD, hm] using hf
  | binder i =>
    refine .binder fun e Φ' ht hj => hS _ ?_
    simpa only [formSet, ht, ne_eq, hj, not_false_eq_true, ite_true] using hf
  | and es =>
    by_cases he : es = []
    · subst he; exact .andNone
    · simp only [formSet, he, ite_false] at hf
      obtain ⟨k, hk⟩ := (Set.ne_univ_iff_exists_notMem _).mp hf
      simp only [Set.mem_ofPred_eq, not_forall] at hk
      obtain ⟨p, hp, hk⟩ := hk
      exact .and hp (hS _ fun hu => hk (hu ▸ Set.mem_univ k))
  | or es =>
    by_cases he : es = []
    · subst he; exact .orNone
    · simp only [formSet, he, ite_false] at hf
      obtain ⟨k, hk⟩ := (Set.ne_univ_iff_exists_notMem _).mp hf
      simp only [Set.mem_ofPred_eq, not_forall] at hk
      obtain ⟨p, hp, hk⟩ := hk
      exact .or hp (hS _ fun hu => hk (hu ▸ Set.mem_univ k))
  | choose d bs ty => exact .choose (canChoose_of hS hf)
  | project e l ds ty =>
    simp only [formSet] at hf
    have ho := hS _ (ne_univ_mono Set.subset_union_left hf)
    obtain ⟨k, hk⟩ := (Set.ne_univ_iff_exists_notMem _).mp (ne_univ_mono Set.subset_union_right hf)
    simp only [Set.mem_ofPred_eq, not_forall] at hk
    obtain ⟨j, hj, D, m, hD, hm, hk⟩ := hk
    exact .project ho hj hD hm (hS _ fun hu => hk (hu ▸ Set.mem_univ k))
  | violate g es ty => exact absurd rfl hf
  | _ => exact strict trivial

/-! ## Below a row that a request may yet give -/

open Possible

/-- What a place needs is in a sorted frame when its own frame is, and below such a row when it is. -/
theorem Needs.sorted {w : World} (hw : ∀ π j, R π j → MayOut w π (.val (.inst j))) {π σ : Place}
    (h : Needs c R π σ) (hs : Sorted π.frame) :
    Sorted σ.frame ∧ (Starts π.frame.instance.path → Starts σ.frame.instance.path) := by
  have key : ∀ {C : FrameOwn.Check}, Keeps w C → FrameOwn.HoldF C π.frame → FrameOwn.HoldF C σ.frame := by
    intro C K hF
    cases h with
    | bound hb => exact pending_frame (hF.instance'.argument hb)
    | «name» _ _ => exact hF.instance'.frame (K.own _ _)
    | binder ht _ => exact pending_frame (hF.binder ht)
    | member hj _ _ => exact K.member (keep_mayOut K (hw _ _ hj) hF) _
    | _ => exact hF
  exact ⟨key (keeps_sorted w) hs, fun hp => Below.path (key (keeps_below w) (Sorted.below hs hp))⟩

/-- A place whose path starts at the row that stands for the rows that a request may yet give. -/
abbrev AtRow (π : Place) : Prop := Starts π.frame.instance.path

/-- What a place whose rule takes nothing from strict parts gives. -/
theorem rule_form {S : Place → Set Key} {Φ : Frame} {x : Expr} (h : x.strictParts = []) :
    rule c R S ⟨Φ, x⟩ = formSet c R S Φ x := by
  simp [rule, h]

theorem strict_form {S : Place → Set Key} {Φ : Frame} {x : Expr} (h : x.IsStrictForm) :
    formSet c R S Φ x = ∅ := by
  cases x <;> first | rfl | exact h.elim

mutual

/-- **A place below such a row must have every key or none**: a place there that may have a value
must have no key. -/
theorem required_none {w : World} (hw : ∀ π j, R π j → MayOut w π (.val (.inst j))) {π : Place} {k : Key}
    (h : RequiredByFormFor c R π k) : CanValueFor c R π → Sorted π.frame → AtRow π → False :=
  match h with
  | .given _ hp => fun _ _ ha => by
    obtain ⟨rest, hr⟩ := ha
    exact hp (by rw [show _ = _ from hr]; simp)
  | .bound hb h => fun hc hs ha => by
    cases hc with
    | given hc =>
      obtain ⟨h1, h2⟩ := Needs.sorted (c := c) hw (.bound hb) hs
      exact required_none hw h (hc _ _ hb) h1 (h2 ha)
    | strict hf => exact hf.elim
  | .name hD hm h => fun hc hs ha => by
    cases hc with
    | «name» hc =>
      obtain ⟨h1, h2⟩ := Needs.sorted (c := c) hw (.name hD hm) hs
      exact required_none hw h (hc _ _ hD hm) h1 (h2 ha)
    | strict hf => exact hf.elim
  | .binder ht hj h => fun hc hs ha => by
    cases hc with
    | binder hc =>
      obtain ⟨h1, h2⟩ := Needs.sorted (c := c) hw (.binder ht hj) hs
      exact required_none hw h (hc _ _ ht hj) h1 (h2 ha)
    | strict hf => exact hf.elim
  | .strict hp h => fun hc hs ha => by
    have hc' : CanValueFor c R _ := hc
    cases hc with
    | strict _ hc => exact required_none hw h (hc _ hp) hs ha
    | _ => simp [Expr.strictParts, Expr.bodyOp?] at hp
  | .and hne h => fun hc hs ha => by
    cases hc with
    | andNone => exact hne rfl
    | and hp hc => exact required_none hw (h _ hp) hc hs ha
    | strict hf => exact hf.elim
  | .or hne h => fun hc hs ha => by
    cases hc with
    | orNone => exact hne rfl
    | or hp hc => exact required_none hw (h _ hp) hc hs ha
    | strict hf => exact hf.elim
  | .choose h => fun hc hs ha => by
    cases hc with
    | choose hc => exact requiredChoose_none hw h hc hs ha
    | strict hf => exact hf.elim
  | .operand h => fun hc hs ha => by
    cases hc with
    | project hc _ _ _ _ => exact required_none hw h hc hs ha
    | strict hf => exact hf.elim
  | @RequiredByFormFor.member _ _ _ _ _ ds ty _ h => fun hc hs ha => by
    cases hc with
    | @project _ _ _ _ _ j D m _ hj hD hm hc =>
      obtain ⟨h1, h2⟩ := Needs.sorted (c := c) (R := R) (π := ⟨_, .project _ _ ds ty⟩) hw
        (.member hj hD hm) hs
      exact required_none hw (h j hj D m hD hm) hc h1 (h2 ha)
    | strict hf => exact hf.elim
  | .violate => fun hc _ _ => by
    cases hc with
    | strict hf => exact hf.elim
  | .never hn => fun hc _ _ => hn hc
termination_by structural h

theorem requiredChoose_none {w : World} (hw : ∀ π j, R π j → MayOut w π (.val (.inst j))) {Φ : Frame}
    {bs : List (Expr × Expr)} {d : Expr} {k : Key} (h : RequiredChooseFor c R Φ bs d k) :
    CanChooseFor c R Φ bs d → Sorted Φ → Starts Φ.instance.path → False :=
  match h with
  | .default h => fun hc hs ha => by
    cases hc with
    | default hc => exact required_none hw h hc hs ha
  | .cond h => fun hc hs ha => by
    cases hc with
    | body hc _ => exact required_none hw h hc hs ha
    | rest hc _ => exact required_none hw h hc hs ha
  | .ways hb hr => fun hc hs ha => by
    cases hc with
    | body _ hc => exact required_none hw hb hc hs ha
    | rest _ hc => exact requiredChoose_none hw hr hc hs ha
termination_by structural h

end

/-! ## `RequiredByForm` satisfies the rule -/

theorem chooseSet_required {Φ : Frame} {d : Expr} {k : Key} : ∀ {bs : List (Expr × Expr)},
    k ∈ chooseSet (fun σ => {k | RequiredByFormFor c R σ k}) Φ bs d ↔ RequiredChooseFor c R Φ bs d k
  | [] => ⟨fun h => .default h, fun h => by cases h with | default h => exact h⟩
  | (cond, body) :: rest => by
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact .cond h
      · exact .ways h1 (chooseSet_required.mp h2)
    · intro h
      cases h with
      | cond h => exact Or.inl h
      | ways h1 h2 => exact Or.inr ⟨h1, chooseSet_required.mpr h2⟩

/-- **The keys of `RequiredByForm`** of a place that may have a value are those of its rule over the keys of
`RequiredByForm` of the places it needs. -/
theorem required_rule {π : Place} (hc : CanValueFor c R π) :
    {k | RequiredByFormFor c R π k} = rule c R (fun σ => {k | RequiredByFormFor c R σ k}) π := by
  obtain ⟨Φ, x⟩ := π
  ext k
  constructor
  · intro h
    cases h with
    | given hb hp => exact Or.inl (by simp [formSet, hb, hp])
    | bound hb h => exact Or.inl (by simpa [formSet, hb] using h)
    | «name» hD hm h => exact Or.inl (by simpa [formSet, hD, hm] using h)
    | binder ht hj h => exact Or.inl (by simpa [formSet, ht, hj] using h)
    | strict hp h => exact Or.inr ⟨_, hp, h⟩
    | and hne h => exact Or.inl (by simpa [formSet, hne] using h)
    | or hne h => exact Or.inl (by simpa [formSet, hne] using h)
    | choose h => exact Or.inl (chooseSet_required.mpr h)
    | operand h => exact Or.inl (Or.inl h)
    | member h => exact Or.inl (Or.inr h)
    | violate => exact Or.inl trivial
    | never hn => exact absurd hc hn
  · rintro (h | ⟨p, hp, h⟩)
    swap
    · exact .strict hp h
    simp only at h
    cases x with
    | given l fb =>
      cases ha : Φ.instance.argument l with
      | none =>
        simp only [formSet, ha] at h
        split_ifs at h with hc
        · obtain ⟨rfl, hp⟩ := hc
          rw [Set.mem_singleton_iff.1 h]
          exact .given ha hp
        · exact h.elim
      | some t =>
        cases t with
        | ready v => simp [formSet, ha] at h
        | pending e Φ' =>
          simp only [formSet, ha] at h
          exact .bound ha h
    | «name» l =>
      cases hD : c.prog.definitions[Φ.instance.definition]? with
      | none => simp [formSet, hD] at h
      | some D =>
        cases hm : D.member l with
        | none => simp [formSet, hD, hm] at h
        | some m =>
          simp only [formSet, hD, hm] at h
          exact .name hD hm h
    | binder i =>
      cases ht : Φ.binders[i]? with
      | none => simp [formSet, ht] at h
      | some t =>
        cases t with
        | ready v => simp [formSet, ht] at h
        | pending e Φ' =>
          by_cases hj : Φ.positions[i]? = some 0
          · simp [formSet, ht, hj] at h
          · simp only [formSet, ht, ne_eq, hj, not_false_eq_true, ite_true] at h
            exact .binder ht hj h
    | and es =>
      simp only [formSet] at h
      split_ifs at h with hne
      · exact h.elim
      · exact .and hne h
    | or es =>
      simp only [formSet] at h
      split_ifs at h with hne
      · exact h.elim
      · exact .or hne h
    | choose d bs ty => exact .choose (chooseSet_required.mp h)
    | project e l ds ty =>
      rcases h with h | h
      · exact .operand h
      · exact .member h
    | violate g es ty => exact .violate
    | _ => simp [formSet] at h

/-! ## The end of the rounds -/

/-- **The sets `S` at the end of the rounds**, over the places `F` they were computed for, which `m`
orders where they are not below a row that a request may yet give. -/
structure Solved {α : Type} [Preorder α] [WellFoundedLT α] (c : Ctx) (R : Place → Instance → Prop)
    (m : Place → α) (F : Place → Prop) (S : Place → Set Key) : Prop where
  closed : ∀ {π σ}, F π → Needs c R π σ → F σ
  eq : ∀ {π}, F π → S π = rule c R S π
  can : ∀ π, S π ≠ Set.univ → CanValueFor c R π
  row : ∀ {π}, F π → AtRow π → S π ≠ Set.univ → S π = ∅
  sorted : ∀ {π}, F π → Sorted π.frame
  less : ∀ {π σ}, F π → ¬ AtRow π → Needs c R π σ → AtRow σ ∨ m σ < m π

section Solved

variable {α : Type} [Preorder α] [WellFoundedLT α] {m : Place → α} {F : Place → Prop}
  {S : Place → Set Key}

theorem meet_finite {es : List Expr} {Φ : Frame} {p : Expr} (hp : p ∈ es) (h : (S ⟨Φ, p⟩).Finite) :
    ({k | ∀ p ∈ es, k ∈ S ⟨Φ, p⟩}).Finite := h.subset fun _ hk => hk p hp

/-- The viability pass needs only the distinction between a finite
set of keys and all keys. Closure under the finite cases of the rule
does not require identifying the keys of any place. -/
structure FiniteClosed (c : Ctx) (R : Place → Instance → Prop) (F : Place → Prop)
    (S : Place → Set Key) : Prop where
  closed : ∀ {π σ}, F π → Needs c R π σ → F σ
  step : ∀ {π}, F π → (rule c R S π).Finite → (S π).Finite

mutual

/-- Closing the finite cases of the rule suffices to cover every viable place. -/
theorem FiniteClosed.finite (T : FiniteClosed c R F S) {π : Place} (h : CanValueFor c R π) : F π →
    (S π).Finite :=
  match h with
  | @CanValueFor.given _ _ Φ l fb h => fun hF => by
    apply T.step hF
    rw [rule_form rfl]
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
        simp only [formSet, ha]
        exact T.finite (h _ _ ha) (T.closed hF (.bound ha))
  | @CanValueFor.name _ _ Φ l h => fun hF => by
    apply T.step hF
    rw [rule_form rfl]
    cases hD : c.prog.definitions[Φ.instance.definition]? with
    | none => simp [formSet, hD]
    | some D =>
      cases hm : D.member l with
      | none => simp [formSet, hD, hm]
      | some m =>
        simp only [formSet, hD, hm]
        exact T.finite (h _ _ hD hm) (T.closed hF (.name hD hm))
  | @CanValueFor.binder _ _ Φ i h => fun hF => by
    apply T.step hF
    rw [rule_form rfl]
    cases ht : Φ.binders[i]? with
    | none => simp [formSet, ht]
    | some t =>
      cases t with
      | ready v => simp [formSet, ht]
      | pending e Φ' =>
        by_cases hj : Φ.positions[i]? = some 0
        · simp [formSet, ht, hj]
        · simp only [formSet, ht, ne_eq, hj, not_false_eq_true, ite_true]
          exact T.finite (h _ _ ht hj) (T.closed hF (.binder ht hj))
  | @CanValueFor.strict _ _ Φ e hf h => fun hF => by
    apply T.step hF
    rw [rule]
    simp only
    rw [strict_form hf, Set.empty_union]
    have : {k | ∃ p ∈ e.strictParts, k ∈ S ⟨Φ, p⟩} = ⋃ p ∈ {p | p ∈ e.strictParts}, S ⟨Φ, p⟩ := by
      ext k; simp
    rw [this]
    exact (List.finite_toSet _).biUnion fun p hp => T.finite (h p hp) (T.closed hF (.strict hp))
  | .andNone => fun hF => by
    apply T.step hF
    rw [rule_form rfl]
    simp [formSet]
  | .orNone => fun hF => by
    apply T.step hF
    rw [rule_form rfl]
    simp [formSet]
  | .and hp h => fun hF => by
    have ih := T.finite h (T.closed hF (.and hp))
    apply T.step hF
    rw [rule_form rfl]
    simp only [formSet]
    split_ifs
    · exact Set.finite_empty
    · exact meet_finite hp ih
  | .or hp h => fun hF => by
    have ih := T.finite h (T.closed hF (.or hp))
    apply T.step hF
    rw [rule_form rfl]
    simp only [formSet]
    split_ifs
    · exact Set.finite_empty
    · exact meet_finite hp ih
  | .choose h => fun hF => by
    have ih := T.choose_finite h fun p hp => T.closed hF (.choose (hp.imp_right fun ⟨b, hb, h⟩ =>
      ⟨b, List.mem_reverse.mp hb, h⟩))
    apply T.step hF
    rw [rule_form rfl]
    exact ih
  | .project ho hj hD hm h => fun hF => by
    have i1 := T.finite ho (T.closed hF .operand)
    have i2 := T.finite h (T.closed hF (.member hj hD hm))
    apply T.step hF
    rw [rule_form rfl]
    exact i1.union (i2.subset fun k hk => hk _ hj _ _ hD hm)
termination_by structural h

theorem FiniteClosed.choose_finite (T : FiniteClosed c R F S) {Φ : Frame} {d : Expr} {bs : List (Expr × Expr)}
    (h : CanChooseFor c R Φ bs d) : (∀ p, p = d ∨ (∃ b ∈ bs, p = b.1 ∨ p = b.2) → F ⟨Φ, p⟩) →
      (chooseSet S Φ bs d).Finite :=
  match h with
  | .default h => fun hF => T.finite h (hF _ (Or.inl rfl))
  | .body h1 h2 => fun hF =>
    (T.finite h1 (hF _ (Or.inr ⟨_, List.mem_cons_self, Or.inl rfl⟩))).union
      ((T.finite h2 (hF _ (Or.inr ⟨_, List.mem_cons_self, Or.inr rfl⟩))).subset Set.inter_subset_left)
  | .rest h1 h2 => fun hF =>
    (T.finite h1 (hF _ (Or.inr ⟨_, List.mem_cons_self, Or.inl rfl⟩))).union
      ((T.choose_finite h2 fun p hp => hF p (hp.imp_right fun ⟨b, hb, h⟩ =>
        ⟨b, List.mem_cons_of_mem _ hb, h⟩)).subset Set.inter_subset_right)
termination_by structural h

end

theorem Solved.finiteClosed (T : Solved c R m F S) : FiniteClosed c R F S :=
  ⟨T.closed,fun hF h => by rw [T.eq hF]; exact h⟩

/-- **A place that may have a value has finitely many keys** at the end of the rounds. -/
theorem Solved.finite (T : Solved c R m F S) {π : Place} (h : CanValueFor c R π) : F π →
    (S π).Finite :=
  T.finiteClosed.finite h

theorem Solved.choose_finite (T : Solved c R m F S) {Φ : Frame} {d : Expr} {bs : List (Expr × Expr)}
    (h : CanChooseFor c R Φ bs d) : (∀ p, p = d ∨ (∃ b ∈ bs, p = b.1 ∨ p = b.2) → F ⟨Φ, p⟩) →
      (chooseSet S Φ bs d).Finite :=
  T.finiteClosed.choose_finite h

/-- **The sets at the end of the rounds are those of `RequiredByForm`.** -/
theorem Solved.required {w : World} (hw : ∀ π j, R π j → MayOut w π (.val (.inst j)))
    (T : Solved c R m F S) (π : Place) (hF : F π) : S π = {k | RequiredByFormFor c R π k} := by
  have never : ∀ π, F π → ¬ CanValueFor c R π → S π = {k | RequiredByFormFor c R π k} := fun π hF hn => by
    have h1 : S π = Set.univ := by
      by_contra h
      exact hn (T.can π h)
    rw [h1]
    exact (Set.eq_univ_of_forall fun k => RequiredByFormFor.never hn).symm
  have row : ∀ π, F π → AtRow π → S π = {k | RequiredByFormFor c R π k} := fun π hF ha => by
    by_cases hc : CanValueFor c R π
    · rw [T.row hF ha (finite_ne (T.finite hc hF))]
      exact (Set.eq_empty_of_forall_notMem fun k hk =>
        required_none hw hk hc (T.sorted hF) ha).symm
    · exact never π hF hc
  induction π using (InvImage.wf m wellFounded_lt).induction with
  | _ π ih =>
    by_cases ha : AtRow π
    · exact row π hF ha
    by_cases hc : CanValueFor c R π
    · rw [T.eq hF, required_rule hc]
      refine rule_congr fun σ hn => ?_
      rcases T.less hF ha hn with h | h
      · exact row σ (T.closed hF hn) h
      · exact ih σ h (T.closed hF hn)
    · exact never π hF hc

end Solved

end RequiredRule

end Lemma.Ir
