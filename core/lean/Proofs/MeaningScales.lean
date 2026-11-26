import Specification.Types
import Proofs.Derivations

/-! Scales (`CORE.md` 3.3, 7.11): every scale that makes a value is exact, sizing reads nothing but
owners and scale terms, the declarations of a family agree, and a number that is written in a unit
reads back. None of this rests on soundness. -/

namespace Lemma.Meaning

namespace MeaningScales

variable {P : Program} {S : Signature} {σ : Request}

/-! ## What is read for the scales of units -/

/-- Every value of a list of options that are all there is that of one of them. -/
theorem of_mapM {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β},
    l.mapM f = some l' → List.Forall₂ (fun a b => f a = some b) l l'
  | [], l', h => by
    rw [List.mapM_nil] at h
    cases h
    exact .nil
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact .cons hb (of_mapM hbs)

theorem left_of {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : ∀ b ∈ l', ∃ a ∈ l, R a b := by
  induction h with
  | nil => intro b hb; cases hb
  | cons hr _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, h⟩ := ih b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

/-- A sizing family of some units is one of one of them. -/
theorem mem_sizing {F G : Nat} {us : List Nat} (h : G ∈ P.sizing F us) :
    ∃ u ∈ us, G ∈ P.sizes F u := by
  unfold Program.sizing at h
  rw [Finset.mem_sort, Finset.mem_biUnion] at h
  obtain ⟨u, hu, hG⟩ := h
  exact ⟨u, List.mem_toFinset.mp hu, hG⟩

theorem mem_gathered {α : Type} [DecidableEq α] {y : α} : ∀ (l all : List α),
    y ∈ l.foldl (fun all x => if x ∈ all then all else all ++ [x]) all → y ∈ all ∨ y ∈ l
  | [], _, h => .inl h
  | x :: l, all, h => by
    rw [List.foldl_cons] at h
    rcases mem_gathered l _ h with h | h
    · split at h
      · exact .inl h
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · rw [List.mem_singleton] at h
          exact .inr (h ▸ List.mem_cons_self)
    · exact .inr (List.mem_cons_of_mem _ h)

/-- A dynamic unit of some units is in the expansion of one of them. -/
theorem mem_dynamics {F : Nat} {us : List Nat} {y : Nat × Nat} (h : y ∈ P.dynamics F us) :
    ∃ u ∈ us, ∃ x ∈ (P.expansion F u).factors, x.1 = y := by
  rcases mem_gathered _ _ h with h | h
  · cases h
  · obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp h
    obtain ⟨x, hx, e⟩ := List.mem_map.mp h
    exact ⟨u, hu, x, hx, e⟩

/-- The owners that are forced to instances are those instances. -/
theorem forced_owners {W : List (Nat × Thunk)} : ∀ {Gs : List Nat} {ℓs : List Thunk}
    {ws : List Instance}, Gs.mapM (ownerOf W) = some ℓs →
    Forcings P σ ℓs (ws.map fun w => .value (.instance w)) →
    List.Forall₂ (fun G w => OwnerIs P σ W G w) Gs ws
  | [], ℓs, ws, hm, hf => by
    rw [List.mapM_nil] at hm
    cases hm
    cases ws with
    | nil => exact .nil
    | cons w ws => cases hf
  | G :: Gs, ℓs, ws, hm, hf => by
    rw [List.mapM_cons] at hm
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hm
    obtain ⟨ℓ, hℓ, ℓs', hℓs, rfl⟩ := hm
    cases ws with
    | nil => cases hf
    | cons w ws =>
      rw [List.map_cons] at hf
      cases hf with
      | goes h hf => exact .cons ⟨ℓ, hℓ, h⟩ (forced_owners hℓs hf)

/-- The instance for a family, among instances that are owners, is the owner for it. -/
theorem owner_for {W : List (Nat × Thunk)} {Gs : List Nat} {ws : List Instance} {G : Nat}
    {i : Instance} (h : List.Forall₂ (fun G w => OwnerIs P σ W G w) Gs ws)
    (hi : instanceFor Gs ws G = some i) : OwnerIs P σ W G i := by
  unfold instanceFor at hi
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hi
  have e : x.1 = G := of_decide_eq_true
    (List.find?_some (p := fun y : Nat × Instance => decide (y.1 = G)) hx)
  exact e ▸ List.forall₂_zip h (List.mem_of_find?_eq_some hx)

/-- Walks that find values only evaluate every term. -/
theorem walked_values : ∀ {es : List (Frame × Term)} {vs : List Value},
    Walks P σ es (vs.map .value) →
    List.Forall₂ (fun e v => Evaluates P σ e.1 e.2 (.value v)) es vs
  | es, [], h => by
    cases h
    exact .nil
  | es, v :: vs, h => by
    rw [List.map_cons] at h
    cases h with
    | goes he hw => exact .cons he (walked_values hw)

/-- Every dynamic unit with a value has the value of the term that its owner gives it. -/
theorem term_values {owner : Nat → Option Instance} : ∀ {ys : List (Nat × Nat)}
    {ts : List (Frame × Term)} {vs : List Value},
    List.Forall₂ (fun y t => (owner y.1).bind (P.scaleTerm y) = some t) ys ts →
    List.Forall₂ (fun e v => Evaluates P σ e.1 e.2 (.value v)) ts vs →
    List.Forall₂ (fun y v => ∃ i Φ e, owner y.1 = some i ∧ P.scaleTerm y i = some (Φ, e) ∧
      Evaluates P σ Φ e (.value v)) ys vs := by
  intro ys ts vs h
  induction h generalizing vs with
  | nil => intro h'; cases h'; exact .nil
  | cons hy _ ih =>
    intro h'
    cases h' with
    | cons he h' =>
      obtain ⟨i, hi, ht⟩ := Option.bind_eq_some_iff.mp hy
      exact .cons ⟨i, _, _, hi, ht, he⟩ (ih h')

/-! ## The scale that is computed -/

theorem powered_product : ∀ {l : List (ℚ × Int)} {c s : ℚ}, powered c l = .ok s →
    s = c * (l.map fun x => x.1 ^ x.2).prod
  | [], c, s, h => by
    simp only [powered, Except.ok.injEq] at h
    simp [h]
  | (x, n) :: l, c, s, h => by
    simp only [powered] at h
    split at h
    · rw [powered_product h, List.map_cons, List.prod_cons, mul_assoc]
    · cases h

/-- The values that the factors of an expansion take, where each is a positive number that its owner
gives. -/
theorem factor_values {W : List (Nat × Thunk)} {ys : List (Nat × Nat)} {vs : List Value}
    (hv : List.Forall₂ (fun y v => ∃ i Φ e, OwnerIs P σ W y.1 i ∧ P.scaleTerm y i = some (Φ, e) ∧
      Evaluates P σ Φ e (.value v)) ys vs) :
    ∀ {factors : List ((Nat × Nat) × Int)} {scales : List (ℚ × Int)},
    List.Forall₂ (fun f s => (((ys.zip vs).find? (·.1 = f.1)).bind fun v =>
      match v.2 with
      | .number q => some (q, f.2)
      | _ => none) = some s) factors scales →
    (∀ s ∈ scales, 0 < s.1) →
    List.Forall₂ (fun x t => 0 < t ∧ ∃ i Φ e, OwnerIs P σ W x.1.1 i ∧
      P.scaleTerm x.1 i = some (Φ, e) ∧ Evaluates P σ Φ e (.value (.number t)))
      factors (scales.map (·.1)) ∧
    List.zipWith (fun x t => t ^ x.2) factors (scales.map (·.1)) =
      scales.map fun s => s.1 ^ s.2 := by
  intro factors scales h
  induction h with
  | nil => intro _; exact ⟨.nil, rfl⟩
  | @cons f s factors scales hf _ ih =>
    intro hp
    obtain ⟨ih, e⟩ := ih fun s hs => hp s (List.mem_cons_of_mem _ hs)
    obtain ⟨⟨y, v⟩, hfind, hs⟩ := Option.bind_eq_some_iff.mp hf
    have hy : y = f.1 := of_decide_eq_true
      (List.find?_some (p := fun z : (Nat × Nat) × Value => decide (z.1 = f.1)) hfind)
    have hm := List.forall₂_zip hv (List.mem_of_find?_eq_some hfind)
    cases v with
    | number q =>
      cases hs
      subst hy
      obtain ⟨i, Φ, t, hi, ht, he⟩ := hm
      refine ⟨.cons ⟨hp _ List.mem_cons_self, i, Φ, t, hi, ht, he⟩ ih, ?_⟩
      rw [List.map_cons, List.zipWith_cons_cons, e, List.map_cons]
    | _ => cases hs

/-- A value that depends on scales is given by scales, and each of these that is a number greater
than zero is the scale of its unit. -/
theorem scales_of {F : Nat} {W : List (Nat × Thunk)} {us : List Nat}
    {f : (Nat → Except Cause ℚ) → Option Outcome} {v : Value}
    (h : Scaled P σ F W us f (.value v)) :
    ∃ scale : Nat → Except Cause ℚ, f scale = some (.value v) ∧
      ∀ u ∈ us, ∀ s, scale u = .ok s → 0 < s → IsScale P σ F u W s := by
  cases h with
  | unowned _ _ hs =>
    cases hs with
    | value h => cases h
  | @scales _ _ _ _ _ ws ts _ _ hℓ hf ht hw hs =>
    generalize hv : Outcome.value v = o at hs
    cases hs with
    | stop => cases hv
    | waits => cases hv
    | @value vs _ hfv =>
      subst hv
      refine ⟨P.scale F (P.dynamics F us) vs, hfv, fun u _ s hs hpos => ?_⟩
      have owners := forced_owners hℓ hf
      have values := (term_values (of_mapM ht) (walked_values hw)).imp
        (S := fun y v => ∃ i Φ e, OwnerIs P σ W y.1 i ∧ P.scaleTerm y i = some (Φ, e) ∧
          Evaluates P σ Φ e (.value v))
        fun _ _ ⟨i, Φ, e, hi, h⟩ => ⟨i, Φ, e, owner_for owners hi, h⟩
      unfold Program.scale at hs
      split at hs
      · cases hs
        exact absurd hpos (lt_irrefl _)
      · rename_i scales hm
        split at hs
        · rename_i hp
          obtain ⟨hall, e⟩ := factor_values values (of_mapM hm) hp
          have product := powered_product hs
          refine ⟨fun hu => ?_, scales.map (·.1), hall, by rw [e]; exact product⟩
          have zero : (P.expansion F u).coefficient = 0 := by
            rw [Program.expansion, hu]
          rw [zero, zero_mul] at product
          rw [product] at hpos
          exact lt_irrefl _ hpos
        · cases hs

/-! ## A scale is one -/

theorem forces_unique {ℓ : Thunk} {o o' : Outcome} (h : Forces P σ ℓ o) (h' : Forces P σ ℓ o') :
    o = o' := by
  cases h with
  | ready => cases h'; rfl
  | term he =>
    cases h' with
    | term he' => exact he.unique he'

theorem owner_unique {W : List (Nat × Thunk)} {G : Nat} {i j : Instance}
    (h : OwnerIs P σ W G i) (h' : OwnerIs P σ W G j) : i = j := by
  obtain ⟨ℓ, hℓ, h⟩ := h
  obtain ⟨ℓ', hℓ', h'⟩ := h'
  cases hℓ.symm.trans hℓ'
  exact Value.instance.inj (Outcome.value.inj (forces_unique h h'))

/-- A unit has one scale for owners. -/
theorem scale_unique {F u : Nat} {W : List (Nat × Thunk)} {s s' : ℚ} (h : IsScale P σ F u W s)
    (h' : IsScale P σ F u W s') : s = s' := by
  obtain ⟨_, values, hv, rfl⟩ := h
  obtain ⟨_, values', hv', rfl⟩ := h'
  suffices e : ∀ {factors : List ((Nat × Nat) × Int)} {values values' : List ℚ},
      List.Forall₂ (fun x t => 0 < t ∧ ∃ i Φ e, OwnerIs P σ W x.1.1 i ∧
        P.scaleTerm x.1 i = some (Φ, e) ∧ Evaluates P σ Φ e (.value (.number t)))
        factors values →
      List.Forall₂ (fun x t => 0 < t ∧ ∃ i Φ e, OwnerIs P σ W x.1.1 i ∧
        P.scaleTerm x.1 i = some (Φ, e) ∧ Evaluates P σ Φ e (.value (.number t)))
        factors values' → values = values' by
    rw [e hv hv']
  intro factors values values' h
  induction h generalizing values' with
  | nil => intro h'; cases h'; rfl
  | cons hx _ ih =>
    intro h'
    cases h' with
    | cons hx' h' =>
      obtain ⟨-, i, Φ, e, hi, ht, he⟩ := hx
      obtain ⟨-, j, Φ', e', hj, ht', he'⟩ := hx'
      cases owner_unique hi hj
      cases ht.symm.trans ht'
      cases he.unique he'
      rw [ih h']

/-! ## The scales that make values -/

/-- What depends on a scale has a value only where that is a number. -/
theorem on_scale {x : Except Cause ℚ} {g : ℚ → Outcome} {v : Value}
    (h : onScale x g = .value v) : ∃ s, x = .ok s ∧ g s = .value v := by
  cases x with
  | ok s => exact ⟨s, rfl, h⟩
  | error m => cases h

theorem in_unit {X : MeasureOf} {W : List (Nat × Thunk)} {n s : ℚ} {v : Value}
    (h : inUnit X W n s = .value v) : 0 < s ∧ v = .measure (n * s) X W := by
  unfold inUnit at h
  split at h
  · rename_i hs
    split at h
    · cases h
      exact ⟨hs, rfl⟩
    · cases h
  · cases h

theorem magnitude_in {q s : ℚ} {v : Value} (h : magnitudeIn q s = .value v) :
    0 < s ∧ v = .number (q / s) := by
  unfold magnitudeIn at h
  split at h
  · rename_i hs
    split at h
    · cases h
      exact ⟨hs, rfl⟩
    · cases h
  · cases h

/-- A measure literal with a value: its scale, and the measure. -/
theorem quantity_value {Φ : Frame} {n : ℚ} {F u : Nat} {ω : List (Nat × Term)} {v : Value}
    (h : Evaluates P σ Φ (.quantity n F u ω) (.value v)) :
    ∃ s, 0 < s ∧ IsScale P σ F u (Φ.named ω) s ∧
      v = .measure (n * s) (.family F) (Φ.named ω) := by
  cases h with
  | quantity sized =>
    obtain ⟨scale, hf, scales⟩ := scales_of sized
    obtain ⟨s, e, h⟩ := on_scale (Option.some.inj hf)
    obtain ⟨hpos, rfl⟩ := in_unit h
    exact ⟨s, hpos, scales u List.mem_cons_self s e hpos, rfl⟩

/-- A magnitude with a value: the measure that it is of, and the scale. -/
theorem magnitude_value {Φ : Frame} {e : Term} {F u : Nat} {v : Value}
    (h : Evaluates P σ Φ (.magnitude e F u) (.value v)) :
    ∃ q X W s, Evaluates P σ Φ e (.value (.measure q X W)) ∧ IsScale P σ F u W s ∧
      v = .number (q / s) := by
  cases h with
  | @magnitude _ _ _ _ q X W _ he sized =>
    obtain ⟨scale, hf, scales⟩ := scales_of sized
    obtain ⟨s, es, h⟩ := on_scale (Option.some.inj hf)
    obtain ⟨hpos, rfl⟩ := magnitude_in h
    exact ⟨q, X, W, s, he, scales u List.mem_cons_self s es hpos, rfl⟩
  | noMagnitude _ hn => exact absurd rfl (hn _)

/-- A range with a value has two ends with values. -/
theorem range_values {a b : Outcome} {v : Value} (h : rangeOut a b = .value v) :
    (∃ x, a = .value x) ∧ ∃ y, b = .value y := by
  cases a with
  | value x =>
    cases b with
    | value y => exact ⟨⟨x, rfl⟩, y, rfl⟩
    | veto m => cases h
    | waits N => cases h
  | veto m => cases h
  | waits N => cases h

/-- A request value that is no list has a value only where every unit of it has a scale greater
than zero. -/
theorem item_scales {offset : Int} {F : Nat} {W : List (Nat × Thunk)}
    {scale : Nat → Except Cause ℚ} : ∀ (g : GivenItem) {v : Value},
    itemOut offset F W scale g = .value v → ∀ u ∈ g.units, ∃ s, scale u = .ok s ∧ 0 < s
  | .value _, _, _, u, hu => by cases hu
  | .magnitude n u', v, h, u, hu => by
    cases List.mem_singleton.mp hu
    rw [itemOut] at h
    obtain ⟨s, e, h⟩ := on_scale h
    exact ⟨s, e, (in_unit h).1⟩
  | .date _ _, _, _, u, hu => by cases hu
  | .time _ _, _, _, u, hu => by cases hu
  | .range a b, v, h, u, hu => by
    rw [itemOut] at h
    obtain ⟨⟨x, ha⟩, y, hb⟩ := range_values h
    rcases List.mem_append.mp hu with hu | hu
    · exact item_scales a ha u hu
    · exact item_scales b hb u hu

/-- A request value that is no list depends on the scales of its units only. -/
theorem item_agree {offset : Int} {F : Nat} {W : List (Nat × Thunk)}
    {scale scale' : Nat → Except Cause ℚ} : ∀ (g : GivenItem),
    (∀ u ∈ g.units, scale u = scale' u) →
    itemOut offset F W scale g = itemOut offset F W scale' g
  | .value _, _ => by simp only [itemOut]
  | .magnitude _ u, h => by
    simp only [itemOut]
    rw [h u List.mem_cons_self]
  | .date _ _, _ => by simp only [itemOut]
  | .time _ _, _ => by simp only [itemOut]
  | .range a b, h => by
    simp only [itemOut]
    rw [item_agree a fun u hu => h u (List.mem_append_left _ hu),
      item_agree b fun u hu => h u (List.mem_append_right _ hu)]

/-- A list has a value only where all its elements have one. -/
theorem list_values : ∀ {os : List Outcome} {v : Value}, listOf os = .value v →
    ∀ o ∈ os, ∃ w, o = .value w
  | [], _, _, o, ho => by cases ho
  | .veto _ :: _, _, h, _, _ => by cases h
  | .waits _ :: _, _, h, _, _ => by cases h
  | .value w :: os, v, h, o, ho => by
    rcases List.mem_cons.mp ho with rfl | ho
    · exact ⟨w, rfl⟩
    rw [listOf] at h
    cases e : listOf os with
    | value x => exact list_values e o ho
    | veto m => rw [e] at h; cases h
    | waits N => rw [e] at h; cases h

theorem given_scales {offset : Int} {F : Nat} {W : List (Nat × Thunk)}
    {scale : Nat → Except Cause ℚ} {g : Given} {v : Value}
    (h : givenOut offset F W scale g = some (.value v)) :
    ∀ u ∈ g.units, ∃ s, scale u = .ok s ∧ 0 < s := by
  intro u hu
  cases g with
  | item i => exact item_scales i (Option.some.inj h) u hu
  | list items =>
    obtain ⟨i, hi, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨w, hw⟩ := list_values (Option.some.inj h) _ (List.mem_map_of_mem hi)
    exact item_scales i hw u hu
  | rows n => cases hu
  | invalid => cases hu

theorem given_agree {offset : Int} {F : Nat} {W : List (Nat × Thunk)}
    {scale scale' : Nat → Except Cause ℚ} {g : Given} (h : ∀ u ∈ g.units, scale u = scale' u) :
    givenOut offset F W scale g = givenOut offset F W scale' g := by
  cases g with
  | item i => exact congrArg some (item_agree i h)
  | list items =>
    refine congrArg (fun os => some (listOf os)) (List.map_congr_left fun i hi => ?_)
    exact item_agree i fun u hu => h u (List.mem_flatMap.mpr ⟨i, hi, hu⟩)
  | rows n => rfl
  | invalid => rfl

/-- A request value of a parameter of a measure that has a value is that of scales, each of which
is the scale of its unit for the owners of the parameter. -/
theorem given_value {i : Instance} {D : Definition} {x : Nat} {p : Parameter} {g : Given} {F : Nat}
    {ω : List (Nat × Term)} {v : Value} (hD : P.definitionOf i = some D)
    (hp : D.parameters[x]? = some p) (hg : σ (keyOf i p) = some g) (hm : p.measure = some (F, ω))
    (h : Derives P σ (.given i x) (.value v)) :
    ∃ scale, givenOut σ.instant.offset F (i.frame.named ω) scale g = some (.value v) ∧
      ∀ u ∈ g.units, ∃ s, scale u = .ok s ∧ 0 < s ∧ IsScale P σ F u (i.frame.named ω) s := by
  cases h with
  | mk hr hd =>
    cases hr with
    | «given» hD' hp' hr =>
      cases hD.symm.trans hD'
      cases hp.symm.trans hp'
      cases hr with
      | plain _ hm' => cases hm.symm.trans hm'
      | measures hg' _ hm' hs =>
        cases hg.symm.trans hg'
        cases hm.symm.trans hm'
        obtain ⟨scale, hf, hs⟩ := scales_of (hs.scaled fun r hr => (hd r hr).meets)
        refine ⟨scale, hf, fun u hu => ?_⟩
        obtain ⟨s, e, hpos⟩ := given_scales hf u hu
        exact ⟨s, e, hpos, hs u hu s e hpos⟩
      | rows _ _ hm' => cases hm.symm.trans hm'
      | noElements hg' => cases hg.symm.trans hg'

/-! ## What sizing reads -/

theorem forced_reads {ℓs : List Thunk} {os : List Outcome} {rs : List Read}
    (h : ForcedAll ℓs os rs) : ∀ r ∈ rs, ∃ Φ t, Thunk.term Φ t ∈ ℓs ∧ r.site = .term Φ t := by
  induction h with
  | done => intro r hr; cases hr
  | stop hf =>
    intro r hr
    cases hf with
    | term =>
      cases List.mem_singleton.mp hr
      exact ⟨_, _, List.mem_cons_self, rfl⟩
  | go _ hf _ ih =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · cases hf with
      | ready => cases hr
      | term =>
        cases List.mem_singleton.mp hr
        exact ⟨_, _, List.mem_cons_self, rfl⟩
    · obtain ⟨Φ, t, hm, e⟩ := ih r hr
      exact ⟨Φ, t, List.mem_cons_of_mem _ hm, e⟩

theorem walk_reads {stops : Outcome → Prop} {ss : List Site} {rs : List Read}
    (h : Walk stops ss rs) : ∀ r ∈ rs, r.site ∈ ss := by
  induction h with
  | done => intro r hr; cases hr
  | stop _ =>
    intro r hr
    cases List.mem_singleton.mp hr
    exact List.mem_cons_self
  | go _ _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih r hr)

theorem sized_reads {F : Nat} {W : List (Nat × Thunk)} {us : List Nat}
    {f : (Nat → Except Cause ℚ) → Option Outcome} {o : Outcome} {rs : List Read}
    (h : Sized P F W us f o rs) (hd : ∀ r ∈ rs, Derives P σ r.site r.outcome) :
    ∀ r ∈ rs, SizingRead P σ F us W r.site := by
  have owners : ∀ {ℓs : List Thunk} {os : List Outcome} {rs : List Read},
      (P.sizing F us).mapM (ownerOf W) = some ℓs → ForcedAll ℓs os rs →
      ∀ r ∈ rs, SizingRead P σ F us W r.site := by
    intro ℓs os rs hℓ hf r hr
    obtain ⟨Φ, t, hm, e⟩ := forced_reads hf r hr
    obtain ⟨G, hG, ho⟩ := left_of (of_mapM hℓ) _ hm
    obtain ⟨u, hu, hG⟩ := mem_sizing hG
    exact .inl ⟨u, hu, G, hG, Φ, t, ho, e⟩
  cases h with
  | unowned hℓ hf _ => exact owners hℓ hf
  | scales hℓ hf ht hs =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact owners hℓ hf r hr
    · have forced := hf.forcings fun r hr => (hd r (List.mem_append_left _ hr)).meets
      cases hs with
      | mk hw _ =>
        obtain ⟨⟨Φ, t⟩, hx, e⟩ := List.mem_map.mp (walk_reads hw r hr)
        obtain ⟨y, hy, hb⟩ := left_of (of_mapM ht) _ hx
        obtain ⟨i, hi, hterm⟩ := Option.bind_eq_some_iff.mp hb
        obtain ⟨u, hu, x, hxm, rfl⟩ := mem_dynamics hy
        exact .inr ⟨u, hu, x, hxm, i, Φ, t, owner_for (forced_owners hℓ forced) hi, hterm, e.symm⟩

end MeaningScales

open MeaningScales in
/-- 8, d: every scale that makes a value is one. -/
theorem scales_exact {P : Program} {S : Signature} {σ : Request} : ScalesExact P S σ := by
  intro _ _
  refine ⟨?_, ?_, ?_⟩
  · intro Φ _ n F u ω _ v _ h
    obtain ⟨s, _, hs, e⟩ := quantity_value h
    exact ⟨s, hs, e⟩
  · intro Φ _ e F u _ q X W v _ he h
    obtain ⟨q', X', W', s, he', hs, ev⟩ := magnitude_value h
    cases he.unique he'
    exact ⟨s, hs, ev⟩
  · intro i D x p g F ω v _ hD hp _ hg hm h
    obtain ⟨scale, hf, hs⟩ := given_value hD hp hg hm h
    let s : Nat → ℚ := fun u => match scale u with
      | .ok s => s
      | .error _ => 0
    have agree : ∀ u ∈ g.units, scale u = .ok (s u) ∧ IsScale P σ F u (i.frame.named ω) (s u) :=
      fun u hu => by
        obtain ⟨t, e, _, ht⟩ := hs u hu
        have es : s u = t := by simp only [s, e]
        exact es ▸ ⟨e, ht⟩
    refine ⟨s, fun u hu => (agree u hu).2, ?_⟩
    rw [← hf]
    exact given_agree fun u hu => (agree u hu).1.symm

open MeaningScales in
/-- Sizing reads nothing but the terms of owners and the scale terms. -/
theorem scales_read {P : Program} {σ : Request} : ScalesRead P σ := by
  refine ⟨?_, ?_, ?_⟩
  · rintro Φ n F u ω o rs ⟨h, hd⟩
    cases h with
    | quantity hs => exact sized_reads hs hd
  · rintro Φ e F u o rs ⟨h, hd⟩ r hr
    cases h with
    | magnitude hh =>
      cases hh with
      | value hrest =>
        obtain ⟨q, X, W, rfl, hs⟩ := hrest
        rcases List.mem_cons.mp hr with rfl | hr
        · exact .inl rfl
        · exact .inr ⟨q, X, W, (hd _ List.mem_cons_self).evaluates,
            sized_reads hs (fun r hr => hd r (List.mem_cons_of_mem _ hr)) r hr⟩
      | without _ =>
        cases List.mem_singleton.mp hr
        exact .inl rfl
  · rintro i D x p g F ω o rs hD hp hg hm ⟨h, hd⟩
    cases h with
    | «given» hD' hp' hr =>
      cases hD.symm.trans hD'
      cases hp.symm.trans hp'
      cases hr with
      | plain _ hm' => cases hm.symm.trans hm'
      | measures hg' _ hm' hs =>
        cases hg.symm.trans hg'
        cases hm.symm.trans hm'
        exact sized_reads hs hd
      | rows => intro r hr; cases hr
      | invalid => intro r hr; cases hr
      | noElements => intro r hr; cases hr
      | nothing => intro r hr; cases hr

open MeaningScales in
/-- 8, e: the declarations of a family say one thing of a unit, and are connected. -/
theorem declarations_agree {P : Program} {S : Signature} : DeclarationsAgree P S := by
  intro hP F scales hF
  have family := hP.families F scales hF
  refine ⟨fun δ hδ u said hu => ?_, family.connected⟩
  obtain ⟨s, hs, e⟩ := family.said δ hδ u said hu
  refine ⟨⟨s, hs, e⟩, fun δ' hδ' said' hu' => ?_⟩
  obtain ⟨s', hs', e'⟩ := family.said δ' hδ' u said' hu'
  cases hs.symm.trans hs'
  exact e'.symm.trans e

open MeaningScales in
/-- 8, f: a number written in a unit and read back in that unit is the same number. -/
theorem read_back {P : Program} {σ : Request} : ReadBack P σ := by
  intro Φ Φ' e n F u ω v w h he hm
  obtain ⟨s, hpos, hs, rfl⟩ := quantity_value h
  obtain ⟨q, X, W, s', he', hs', rfl⟩ := magnitude_value hm
  cases he.unique he'
  rw [scale_unique hs' hs, mul_div_cancel_right₀ n (ne_of_gt hpos)]

end Lemma.Meaning
