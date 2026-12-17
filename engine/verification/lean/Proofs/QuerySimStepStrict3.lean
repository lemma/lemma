module
public import Proofs.QuerySimGiven3
public import Proofs.SizeOut
public import Proofs.QuerySimStepStrict2

/-! The rule `unit` followed from a source world into a target world.

`unit` reads the instances of its factors in its own frame, then the size of each unit in the
instance that is one. Two sizes of two source instances may be one place of the target, when the
two instances become one instance at the position `0`. The target memo gives every target place one
outcome, chosen for all the source outcomes that relate to it (`USpec`):

- an outcome related to all of them, when there is one;
- otherwise a `present` violation, when the place may have one;
- otherwise the related violation of a source violation, which then makes the source outcome a
  violation;
- otherwise a related value of one of them, the others being values one of which is not rigid.

Two different rigid values that a place may have are apart, so the place is `split` and may have a
`present` source (`apart_present`). The sizes of a source whose operands are all values are rigid
numbers, so then every read is related or has a `present` source. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QuerySimStepStrict

open QuerySimStepBasic

/-! ## Rigid values and apart outcomes -/

theorem rigid_eq {w : World} {v v' : Value} (hr : v.Rigid) (h : VRel w v v') : v' = v := by
  induction hr generalizing v' with
  | scalar hv => exact VRel.eq_of_view h hv
  | range _ _ iha ihb =>
    cases h with
    | same => rfl
    | range h1 h2 => rw [iha h1, ihb h2]

theorem vrel_inst_right {w : World} {v : Value} {j' : Instance} (h : VRel w v (.inst j')) :
    ∃ j, v = .inst j := by
  cases h with
  | same => exact ⟨_, rfl⟩
  | inst _ => exact ⟨_, rfl⟩

/-- A violation with a `present` source. -/
def presentViolation : Outcome := .violation [⟨⟨[], none, []⟩, .present⟩] (by simp)

theorem presentViolation_hasPresent : presentViolation.HasPresent :=
  ⟨_, List.mem_singleton_self _, rfl⟩

/-- A place that may have two outcomes that are apart may have a `present` source. -/
theorem apart_present {w : World} {ρ : Place} {o₁ o₂ : Outcome} (h₁ : MayOut w ρ o₁)
    (h₂ : MayOut w ρ o₂) (hne : o₁.Apart o₂) : MayBePresent w ρ :=
  ⟨presentViolation, MayOut.split h₁ h₂ hne (fun v hv => by simp [presentViolation] at hv),
    presentViolation_hasPresent⟩

/-! ## One target outcome for several source outcomes -/

/-- A target outcome `o'` of the place `ρ` for the source outcomes `S`: the place may have it, and
each source outcome is related to it, or is a value that is no instance while `o'` is no instance
and has a `present` source, or `S` holds a violation or a value that is neither rigid nor an
instance. -/
def USpec (w : World) (S : Outcome → Prop) (ρ : Place) (o' : Outcome) : Prop :=
  MayOut w ρ o' ∧ ∀ o, S o → ORel w o o' ∨
    ((∃ v, o = .val v ∧ ∀ j, v ≠ .inst j) ∧ (∀ j, o' ≠ .val (.inst j)) ∧
      (o'.HasPresent ∨ (∃ S' h, S (.violation S' h)) ∨
        ∃ v₀, S (.val v₀) ∧ ¬ v₀.Rigid ∧ ∀ j, v₀ ≠ .inst j))

/-- The chosen target outcome. -/
noncomputable def uch (w : World) (S : Outcome → Prop) (ρ : Place) : Outcome :=
  if h : ∃ o', USpec w S ρ o' then h.choose else .val (.bool true)

theorem uspec_exists {w : World} {S : Outcome → Prop} {ρ : Place}
    (hS : ∀ o, S o → Covered w ρ o) (hne : ∃ o, S o)
    (hinst : ∀ j o, S (.val (.inst j)) → S o → o = .val (.inst j)) : ∃ o', USpec w S ρ o' := by
  by_cases hex : ∃ o', MayOut w ρ o' ∧ ∀ o, S o → ORel w o o'
  · obtain ⟨o', hm, ho⟩ := hex
    exact ⟨o', hm, fun o hs => Or.inl (ho o hs)⟩
  have hni : ∀ j, ¬ S (.val (.inst j)) := by
    intro j hj
    obtain ⟨j', hj', hI⟩ := Covered.inst (hS _ hj)
    exact hex ⟨_, hj', fun o hs => by rw [hinst j o hj hs]; exact .val (.inst hI)⟩
  have hval : ∀ o, S o → (∀ S' h, o ≠ .violation S' h) → ∃ v, o = .val v ∧ ∀ j, v ≠ .inst j := by
    intro o hs hn
    cases o with
    | val v => exact ⟨v, rfl, fun j hj => by subst hj; exact hni j hs⟩
    | violation S' h => exact absurd rfl (hn S' h)
  by_cases hmbp : MayBePresent w ρ
  · obtain ⟨S₀, hS₀, hm, hp⟩ := MayBePresent.violation hmbp
    refine ⟨_, hm, fun o hs => ?_⟩
    cases o with
    | violation S' h => exact Or.inl (.violation fun _ => hp)
    | val v =>
      exact Or.inr ⟨⟨v, rfl, fun j hj => by subst hj; exact hni j hs⟩,
        (fun j hj => by cases hj), Or.inl hp⟩
  by_cases hv : ∃ S' h, S (.violation S' h)
  · obtain ⟨S', h', hs'⟩ := hv
    obtain ⟨o', hm, hor⟩ := (hS _ hs').exact (fun v hv => by cases hv)
    obtain ⟨S'', h'', rfl⟩ : ∃ S'' h'', o' = .violation S'' h'' := by
      cases hor with
      | violation _ => exact ⟨_, _, rfl⟩
    refine ⟨_, hm, fun o hs => ?_⟩
    cases o with
    | violation S₁ h₁ =>
      exact Or.inl (.violation fun hp => absurd ((hS _ hs).mayBePresent hp) hmbp)
    | val v =>
      exact Or.inr ⟨⟨v, rfl, fun j hj => by subst hj; exact hni j hs⟩,
        (fun j hj => by cases hj), Or.inr (Or.inl ⟨S', h', hs'⟩)⟩
  have hnv : ∀ o, S o → ∀ S' h, o ≠ .violation S' h := by
    intro o hs S' h he
    subst he
    exact hv ⟨S', h, hs⟩
  have hexact : ∀ o, S o → ∃ o', MayOut w ρ o' ∧ ORel w o o' := by
    intro o hs
    rcases hS o hs with h | ⟨hp, -⟩ | ⟨hp, -⟩
    · exact h
    · exact absurd hp hmbp
    · exact absurd hp hmbp
  obtain ⟨oa, hsa⟩ := hne
  obtain ⟨o', hm, hor⟩ := hexact oa hsa
  obtain ⟨va, rfl, hva⟩ := hval oa hsa (hnv oa hsa)
  have hni' : ∀ j, o' ≠ .val (.inst j) := by
    intro j hj
    subst hj
    cases hor with
    | val hvv =>
      obtain ⟨j₀, rfl⟩ := vrel_inst_right hvv
      exact hva j₀ rfl
  refine ⟨o', hm, fun o hs => ?_⟩
  obtain ⟨v, rfl, hvn⟩ := hval o hs (hnv o hs)
  by_cases hrig : ∃ v₀, S (.val v₀) ∧ ¬ v₀.Rigid ∧ ∀ j, v₀ ≠ .inst j
  · exact Or.inr ⟨⟨v, rfl, hvn⟩, hni', Or.inr (Or.inr hrig)⟩
  · exfalso
    have hrg : ∀ u, S (.val u) → u.Rigid := fun u hu => by
      by_contra hn
      exact hrig ⟨u, hu, hn, fun j hj => by subst hj; exact hni j hu⟩
    have hmo : ∀ u, S (.val u) → MayOut w ρ (.val u) := by
      intro u hu
      obtain ⟨o₁, hm₁, hr₁⟩ := hexact _ hu
      cases hr₁ with
      | val hvv => rwa [rigid_eq (hrg u hu) hvv] at hm₁
    apply hex
    refine ⟨.val va, hmo va hsa, fun o₂ hs₂ => ?_⟩
    obtain ⟨u, rfl, -⟩ := hval o₂ hs₂ (hnv o₂ hs₂)
    by_cases heq : u = va
    · subst heq
      exact ORel.refl _ _
    · exact absurd (apart_present (hmo u hs₂) (hmo va hsa)
        ⟨fun h => heq (by cases h; rfl), Or.inl ⟨u, rfl, hrg u hs₂⟩⟩) hmbp

theorem uch_spec {w : World} {S : Outcome → Prop} {ρ : Place} (h : ∃ o', USpec w S ρ o') :
    USpec w S ρ (uch w S ρ) := by
  unfold uch
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-! ## The places that `unit` reads -/

/-- The source outcomes of the source reads `rs` at places related to a target place. -/
def SrcAt (w : World) (M : Memo) (rs : List Place) (ρ : Place) (o : Outcome) : Prop :=
  ∃ r ∈ rs, PRel w r ρ ∧ M r = some o

theorem sizePlaces_cons (n : Nat × Nat) (ns : List (Nat × Nat)) (a : Outcome) (os : List Outcome) :
    sizePlaces (n :: ns) (a :: os) =
      ((a.inst?).map fun (j : Instance) => (⟨j.sizeFrame, .sizeOf n.1 n.2⟩ : Place)).toList ++
        sizePlaces ns os := by
  cases a with
  | val v => cases v <;> rfl
  | violation _ _ => rfl

theorem sizePlaces_nil_left (os : List Outcome) : sizePlaces [] os = [] := rfl

theorem sizePlaces_nil_right (ns : List (Nat × Nat)) : sizePlaces ns [] = [] := by
  cases ns <;> rfl

theorem sizePlaces_mem {ns : List (Nat × Nat)} {os : List Outcome} {x : Place}
    (h : x ∈ sizePlaces ns os) : ∃ (j : Instance) (m u : Nat), x = ⟨j.sizeFrame, .sizeOf m u⟩ := by
  induction ns generalizing os with
  | nil => simp [sizePlaces_nil_left] at h
  | cons n ns ih =>
    cases os with
    | nil => simp [sizePlaces_nil_right] at h
    | cons a os =>
      rw [sizePlaces_cons] at h
      rcases List.mem_append.mp h with h | h
      · cases ha : a.inst? with
        | none => simp [ha] at h
        | some j =>
          simp only [ha, Option.map_some, Option.toList_some, List.mem_singleton] at h
          exact ⟨j, _, _, h⟩
      · exact ih h

theorem sizePlaces_len_le : ∀ (ns : List (Nat × Nat)) (os : List Outcome),
    (sizePlaces ns os).length ≤ ns.length
  | [], _ => by simp [sizePlaces_nil_left]
  | _ :: _, [] => by simp [sizePlaces_nil_right]
  | n :: ns, a :: os => by
    rw [sizePlaces_cons]
    have := sizePlaces_len_le ns os
    cases a.inst? <;> simp <;> omega

theorem sizePlaces_all : ∀ {ns : List (Nat × Nat)} {os : List Outcome},
    ns.length = os.length → (sizePlaces ns os).length = ns.length →
      ∀ a ∈ os, ∃ j, a.inst? = some j
  | [], [], _, _ => by simp
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | n :: ns, a :: os, hl, hs => by
    rw [sizePlaces_cons] at hs
    have hle := sizePlaces_len_le ns os
    intro x hx
    cases ha : a.inst? with
    | none =>
      simp only [ha, Option.map_none, Option.toList_none, List.nil_append,
        List.length_cons] at hs
      omega
    | some j =>
      simp only [ha, Option.map_some, Option.toList_some, List.singleton_append,
        List.length_cons, Nat.add_right_cancel_iff] at hs
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨j, ha⟩
      · exact sizePlaces_all (by simpa using hl) hs x hx

/-- Two outcomes are instances together, of related instances, or neither is one. -/
def InstRel (w : World) (a a' : Outcome) : Prop :=
  (a.inst? = none ∧ a'.inst? = none) ∨
    ∃ j j', a.inst? = some j ∧ a'.inst? = some j' ∧ IRel w j j'

theorem sizePlaces_rel {w : World} : ∀ {ns : List (Nat × Nat)} {os os' : List Outcome},
    List.Forall₂ (InstRel w) os os' →
      List.Forall₂ (PRel w) (sizePlaces ns os) (sizePlaces ns os')
  | [], _, _, _ => by simp only [sizePlaces_nil_left]; exact .nil
  | _ :: _, [], [], .nil => by simp only [sizePlaces_nil_right]; exact .nil
  | n :: ns, a :: os, a' :: os', .cons h hr => by
    rw [sizePlaces_cons, sizePlaces_cons]
    have hrest := sizePlaces_rel (ns := ns) hr
    rcases h with ⟨h1, h2⟩ | ⟨j, j', h1, h2, hI⟩
    · simpa [h1, h2] using hrest
    · simp only [h1, h2, Option.map_some, Option.toList_some, List.singleton_append]
      exact .cons ⟨rfl, FRel.base hI⟩ hrest

theorem gets_some {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    ∀ p ∈ ps, ∃ o, M p = some o := by
  induction h with
  | nil => simp
  | cons hπ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_, hπ⟩
    · exact ih p hp

theorem gets_pairs {w : World} {M : Memo} {rs : List Place} {g : Place → Outcome} :
    ∀ {ps : List Place} {os : List Outcome} {ps' : List Place}, Gets M ps os →
      List.Forall₂ (PRel w) ps ps' → (∀ p ∈ ps, p ∈ rs) →
      List.Forall₂ (fun o o' => ∃ ρ, SrcAt w M rs ρ o ∧ o' = g ρ) os (ps'.map g)
  | [], [], [], .nil, .nil, _ => .nil
  | _ :: _, _ :: _, _ :: _, .cons hM hr, .cons hP hR, hsub =>
    .cons ⟨_, ⟨_, hsub _ List.mem_cons_self, hP, hM⟩, rfl⟩
      (gets_pairs hr hR (fun p hp => hsub p (List.mem_cons_of_mem _ hp)))

theorem forall₂_append {α β : Type} {R : α → β → Prop} :
    ∀ {a b : List α} {a' b' : List β}, List.Forall₂ R a a' → List.Forall₂ R b b' →
      List.Forall₂ R (a ++ b) (a' ++ b')
  | [], _, [], _, .nil, h => h
  | _ :: _, _, _ :: _, _, .cons h hr, h' => .cons h (forall₂_append hr h')

theorem forall₂_drop {α β : Type} {R : α → β → Prop} :
    ∀ (n : Nat) {l : List α} {l' : List β}, List.Forall₂ R l l' →
      List.Forall₂ R (l.drop n) (l'.drop n)
  | 0, _, _, h => h
  | _ + 1, [], [], .nil => .nil
  | n + 1, _ :: _, _ :: _, .cons _ hr => forall₂_drop n hr

theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → r.length = l.length
  | [], r, h => by simp at h; subst h; rfl
  | x :: l, r, h => by
    cases hx : f x with
    | none => simp [List.mapM_cons, hx] at h
    | some b =>
      cases hm : l.mapM f with
      | none => simp [List.mapM_cons, hx, hm] at h
      | some c =>
        simp [List.mapM_cons, hx, hm] at h
        subst h
        simp [mapM_length hm]

/-! ## What `unit` gives -/

theorem unitOut_inv {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {exps : List Int}
    {dim : Dimension} {vs : List Value} {o : Outcome}
    (h : unitOut c Φ names exps dim vs = some o) :
    (∀ v ∈ vs, v.Rigid ∧ view v ≠ none) ∧ vs.length = names.length := by
  unfold unitOut at h
  split at h
  · split at h
    · rename_i len
      unfold symbolicAmount at h
      split at h
      · rename_i size
        obtain ⟨xs,read,_⟩ := Option.map_eq_some_iff.mp h
        refine ⟨?_,size.trans len.symm⟩
        intro v hv
        have ok := mapM_isSome (f := scaleFactor) (by rw [read]; rfl) v hv
        have viewable : view v ≠ none := by
          cases v <;> simp [view, scaleFactor] at ok ⊢
          rename_i m
          cases m <;> simp
        exact ⟨.scalar viewable,viewable⟩
      · contradiction
    · contradiction
  · rename_i qs read
    split at h
    · rename_i hc
      refine ⟨?_,(mapM_length read).symm.trans hc.1⟩
      intro v hv
      have ok := mapM_isSome (f := numOf) (by rw [read]; rfl) v hv
      exact ⟨numOf_rigid ok,numOf_view ok⟩
    · contradiction

theorem unitOut_ctx {w : World} {c c' : Ctx} {Φ Ψ : Frame} {names : List (Nat × Nat)}
    {exps : List Int} {dim : Dimension} {vs : List Value} {o : Outcome}
    (h : unitOut c Φ names exps dim vs = some o) :
    ∃ o', unitOut c' Ψ names exps dim vs = some o' ∧ ORel w o o' := by
  unfold unitOut at h ⊢
  cases hm : vs.mapM numOf with
  | none =>
    rw [hm] at h
    simp only at h ⊢
    split at h
    · rename_i len
      rw [ite_eq_left len]
      exact QuerySimGiven.symbolicAmount_rel c c' Φ Ψ none exps dim
        (by clear * - vs w; induction vs with | nil => exact .nil | cons _ _ ih => exact .cons .same ih) h
    · contradiction
  | some qs =>
    rw [hm] at h
    simp only at h ⊢
    split at h
    · rename_i hc
      have hc' : (qs.length = names.length ∧ ∀ q ∈ qs, 0 < q) = True := eq_true hc
      simp only [hc', ↓reduceIte]
      cases hu : unitProduct 1 (qs.zip exps) with
      | ok p =>
        rw [hu] at h
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨_, rfl, ORel.refl _ _⟩
      | error e =>
        rw [hu] at h
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨_, rfl, .violation fun hp =>
          absurd hp (raise_not_present (cause_ne_present _ _ _))⟩
    · cases h

theorem unitOut_sim {w : World} {c c' : Ctx} {Φ Ψ : Frame} {names : List (Nat × Nat)}
    {exps : List Int} {dim : Dimension} {n : Nat} {vs vs' : List Value} {o : Outcome}
    (hr : List.Forall₂ (VRel w) vs vs') (h : unitOut c Φ names exps dim (vs.drop n) = some o) :
    ∃ o', unitOut c' Ψ names exps dim (vs'.drop n) = some o' ∧ ORel w o o' := by
  have hv : ∀ v ∈ vs.drop n, view v ≠ none := fun v mem => ((unitOut_inv h).1 v mem).2
  rw [forall₂_eq_of_view (forall₂_drop n hr) hv]
  exact unitOut_ctx h

theorem sizeOf_not_inst {w : World} {Φ : Frame} {m u : Nat} {j : Instance}
    (h : MayOut w ⟨Φ, .sizeOf m u⟩ (.val (.inst j))) : False := by
  cases h with
  | step hA _ =>
    cases hA with
    | step hs _ =>
      cases hs with
      | @sizeOf _ _ _ _ _ oe _ _ _ _ _ ho =>
        obtain ⟨q,hq,-⟩ := sizeOut_val ho
        cases hq
    | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
  | free _ _ hv => exact (hv _ rfl).ne_inst j rfl
  | split _ _ _ hv => exact (hv _ rfl).ne_inst j rfl
  | unknown _ hv => exact (hv _ rfl).ne_inst j rfl
  | pick hx _ _ _ _ => simp [Expr.picksFrom?] at hx
  | pickFree hx _ _ _ => simp [Expr.picksFrom?] at hx
  | changing _ _ hv => exact (hv _ rfl).ne_inst j rfl

end QuerySimStepStrict

end Lemma.Ir
