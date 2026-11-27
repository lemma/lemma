import Proofs.MeaningOwners
import Proofs.MeaningSources
import Proofs.MeaningExplanations

/-! Every use of a scale (`CORE.md` 7.11; 12, theorem 6): whatever a calculation with a scale comes
to, a veto too, it comes from what it reads or from the scale that the declarers' values give, and
the veto that a scale is not positive comes only from such a value of at most zero. -/

namespace Lemma.Meaning

namespace MeaningUses

open MeaningTypes MeaningOwners MeaningScales

variable {P : Program} {S : Signature} {σ : Request}

/-! ## Outcomes that come from what is read -/

theorem passed_mono {o : Outcome} {rs rs' : List Read} (h : FromReads o rs)
    (sub : ∀ r ∈ rs, r ∈ rs') : FromReads o rs' := by
  rcases h with ⟨m, e, r, hr, ho⟩ | ⟨N, e, r, hr, ho⟩
  · exact .inl ⟨m, e, r, sub r hr, ho⟩
  · exact .inr ⟨N, e, r, sub r hr, ho⟩

/-- A read without a value passes its outcome on. -/
theorem passed_read {o : Outcome} {rs : List Read} {r : Read} (m : r ∈ rs) (e : r.outcome = o)
    (none : o.NoValue) : FromReads o rs := by
  cases o with
  | value v => exact absurd rfl (none v)
  | veto c => exact .inl ⟨c, rfl, r, m, e⟩
  | waits N => exact .inr ⟨N, rfl, r, m, N, e⟩

/-- A strict operator whose operands without a value are read passes an outcome on, or applies to
values. -/
theorem strict_passed {f : List Value → Option Outcome} {os : List Outcome} {o : Outcome}
    {rs : List Read} (h : Strict f os o) (read : ∀ x ∈ os, x.NoValue → ∃ r ∈ rs, r.outcome = x) :
    FromReads o rs ∨ ∃ vs : List Value, os = vs.map .value ∧ f vs = some o := by
  cases h with
  | stop last =>
    obtain ⟨r, m, e⟩ := read _ (List.mem_of_getLast? last) (fun _ e => by cases e)
    exact .inl (passed_read m e fun _ e => by cases e)
  | waits _ some =>
    obtain ⟨N, mem⟩ := some
    obtain ⟨r, m, e⟩ := read _ mem (fun _ e => by cases e)
    exact .inl (.inr ⟨_, rfl, r, m, N, e⟩)
  | value h => exact .inr ⟨_, rfl, h⟩

theorem forced_read {ℓs : List Thunk} {os : List Outcome} {rs : List Read}
    (h : ForcedAll ℓs os rs) : ∀ x ∈ os, x.NoValue → ∃ r ∈ rs, r.outcome = x := by
  have one : ∀ {ℓ : Thunk} {o : Outcome} {rs : List Read}, Forced ℓ o rs → o.NoValue →
      ∃ r ∈ rs, r.outcome = o := by
    intro ℓ o rs h none
    cases h with
    | ready => exact absurd rfl (none _)
    | term => exact ⟨_, List.mem_cons_self, rfl⟩
  induction h with
  | done => intro x hx; cases hx
  | stop hf =>
    intro x hx none
    cases List.mem_singleton.mp hx
    exact one hf none
  | go _ hf _ ih =>
    intro x hx none
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨r, m, e⟩ := one hf none
      exact ⟨r, List.mem_append_left _ m, e⟩
    · obtain ⟨r, m, e⟩ := ih x hx none
      exact ⟨r, List.mem_append_right _ m, e⟩

/-! ## Scales -/

/-- The coefficient of a unit of the program is greater than zero. -/
theorem coefficient_pos (hP : ProgramTyped P S) :
    ∀ F u, P.unit F u ≠ none → 0 < (P.expansion F u).coefficient := by
  intro F u
  induction F, u using Program.expansion.induct (P := P) with
  | case1 F u h => exact fun unit => absurd h unit
  | case2 F u q h =>
    intro _
    rw [Program.expansion, h]
    exact (hP.units _ _ _ h).1
  | case3 F u ds h =>
    intro _
    rw [Program.expansion, h]
    exact one_pos
  | case4 F u q factors h ih =>
    intro _
    obtain ⟨positive, -, -, all⟩ := hP.units _ _ _ h
    rw [Program.expansion, h]
    simp only
    have fold : ∀ (fs : List Factor), (∀ f ∈ fs, f ∈ factors) → ∀ e : Expansion,
        0 < e.coefficient → 0 < (fs.foldl (fun e f =>
          if _ : f.Before F u then e.times (P.expansion f.family f.unit) f.exponent else e)
            e).coefficient := by
      intro fs
      induction fs with
      | nil => exact fun _ _ h => h
      | cons f fs ihf =>
        intro sub e he
        rw [List.foldl_cons]
        refine ihf (fun g hg => sub g (List.mem_cons_of_mem _ hg)) _ ?_
        have member := sub f List.mem_cons_self
        obtain ⟨-, -, before, unit⟩ := all f member
        rw [dite_eq_left before]
        exact mul_pos he (zpow_pos (ih f before unit) _)
    exact fold factors (fun _ h => h) ⟨q, 0⟩ positive

/-- Powers within the limit make the product, and others the veto beyond it. -/
theorem powered_cases : ∀ (l : List (ℚ × Int)) (c : ℚ),
    (WithinExact c (l.map fun x => x.1 ^ x.2) ∧
        powered c l = .ok (c * (l.map fun x => x.1 ^ x.2).prod)) ∨
      (¬ WithinExact c (l.map fun x => x.1 ^ x.2) ∧ powered c l = .error .beyondExact)
  | [], c => by
    refine .inl ⟨⟨fun q h => by simp at h, fun k h => by simp at h⟩, ?_⟩
    simp [powered]
  | (x, n) :: l, c => by
    have split : WithinExact c (((x, n) :: l).map fun x => x.1 ^ x.2) ↔
        (Fits (x ^ n) ∧ Fits (c * x ^ n)) ∧
          WithinExact (c * x ^ n) (l.map fun x => x.1 ^ x.2) := by
      simp only [List.map_cons]
      constructor
      · rintro ⟨each, products⟩
        refine ⟨⟨each _ List.mem_cons_self, ?_⟩,
          fun q h => each q (List.mem_cons_of_mem _ h), fun k hk => ?_⟩
        · simpa using products 0 (by simp)
        · have := products (k + 1) (by simpa using hk)
          simpa [List.take_succ_cons, mul_assoc] using this
      · rintro ⟨⟨first, product⟩, each, products⟩
        refine ⟨fun q h => ?_, fun k hk => ?_⟩
        · rcases List.mem_cons.mp h with rfl | h
          · exact first
          · exact each q h
        · cases k with
          | zero => simpa using product
          | succ k =>
            have := products k (by simpa using hk)
            simpa [List.take_succ_cons, mul_assoc] using this
    by_cases here : Fits (x ^ n) ∧ Fits (c * x ^ n)
    · have next : powered c ((x, n) :: l) = powered (c * x ^ n) l := by
        rw [powered, ite_eq_left here]
      rcases powered_cases l (c * x ^ n) with ⟨within, e⟩ | ⟨beyond, e⟩
      · refine .inl ⟨split.mpr ⟨here, within⟩, ?_⟩
        rw [next, e, List.map_cons, List.prod_cons, mul_assoc]
      · exact .inr ⟨fun h => beyond (split.mp h).2, next.trans e⟩
    · refine .inr ⟨fun h => here (split.mp h).1, ?_⟩
      rw [powered, ite_eq_right here]

/-- A dynamic unit of the expansion of one of some units is among their dynamic units. -/
theorem dynamics_mem {F u : Nat} {us : List Nat} (hu : u ∈ us) {x : (Nat × Nat) × Int}
    (hx : x ∈ (P.expansion F u).factors) : x.1 ∈ P.dynamics F us := by
  have gathered : ∀ (l all : List (Nat × Nat)) (y : Nat × Nat), y ∈ all ∨ y ∈ l →
      y ∈ l.foldl (fun all x => if x ∈ all then all else all ++ [x]) all := by
    intro l
    induction l with
    | nil =>
      intro all y h
      rcases h with h | h
      · exact h
      · cases h
    | cons z l ih =>
      intro all y h
      rw [List.foldl_cons]
      refine ih _ y ?_
      rcases h with h | h
      · refine .inl ?_
        split
        · exact h
        · exact List.mem_append_left _ h
      · rcases List.mem_cons.mp h with rfl | h
        · refine .inl ?_
          split
          · assumption
          · exact List.mem_append_right _ List.mem_cons_self
        · exact .inr h
  exact gathered _ _ _ (.inr (List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨x, hx, rfl⟩⟩))

/-- Where every dynamic unit of an expansion has a number that its owner gives, the scale that is
computed is the one that these numbers give. -/
theorem scale_of (hP : ProgramTyped P S) {F u : Nat} {W : List (Nat × Thunk)} {us : List Nat}
    {vs : List Value} (unit : P.unit F u ≠ none) (hu : u ∈ us)
    (hv : List.Forall₂ (fun y v => ∃ q, v = .number q ∧ ∃ i Φ e, OwnerIs P σ W y.1 i ∧
      P.scaleTerm y i = some (Φ, e) ∧ Evaluates P σ Φ e (.value v)) (P.dynamics F us) vs) :
    ScaleOf P σ F u W (P.scale F (P.dynamics F us) vs u) := by
  have each : ∀ x ∈ (P.expansion F u).factors, ∃ q,
      (((P.dynamics F us).zip vs).find? (·.1 = x.1)) = some (x.1, .number q) ∧
        ∃ i Φ e, OwnerIs P σ W x.1.1 i ∧ P.scaleTerm x.1 i = some (Φ, e) ∧
          Evaluates P σ Φ e (.value (.number q)) := by
    intro x hx
    have listed := dynamics_mem hu hx
    obtain ⟨v, -, pair⟩ : ∃ v, v ∈ vs ∧ (x.1, v) ∈ (P.dynamics F us).zip vs := by
      obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp listed
      have hk' : k < vs.length := hv.length_eq ▸ hk
      refine ⟨vs[k], List.getElem_mem hk', ?_⟩
      refine List.mem_iff_getElem.mpr ⟨k, by simp [List.length_zip]; omega, ?_⟩
      rw [List.getElem_zip, e]
    obtain ⟨found, hfound⟩ : ∃ found,
        ((P.dynamics F us).zip vs).find? (·.1 = x.1) = some found :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨_, pair, decide_eq_true rfl⟩)
    have key : found.1 = x.1 := of_decide_eq_true
      (List.find?_some (p := fun z : (Nat × Nat) × Value => decide (z.1 = x.1)) hfound)
    obtain ⟨q, e, i, Φ, t, owner, term, value⟩ :=
      List.forall₂_zip hv (List.mem_of_find?_eq_some hfound)
    refine ⟨q, ?_, i, Φ, t, key ▸ owner, key ▸ term, e ▸ value⟩
    rw [hfound, ← key, ← e]
  have numbers : ∀ factors : List ((Nat × Nat) × Int),
      (∀ x ∈ factors, x ∈ (P.expansion F u).factors) → ∃ values : List ℚ,
        List.Forall₂ (fun x t => ∃ i Φ e, OwnerIs P σ W x.1.1 i ∧
          P.scaleTerm x.1 i = some (Φ, e) ∧ Evaluates P σ Φ e (.value (.number t)))
          factors values ∧
        factors.mapM (fun f => (((P.dynamics F us).zip vs).find? (·.1 = f.1)).bind fun v =>
          match v.2 with
          | .number q => some (q, f.2)
          | _ => none) = some (List.zipWith (fun x t => (t, x.2)) factors values) := by
    intro factors
    induction factors with
    | nil => exact fun _ => ⟨[], .nil, rfl⟩
    | cons x factors ih =>
      intro sub
      obtain ⟨q, found, owned⟩ := each x (sub x List.mem_cons_self)
      obtain ⟨values, all, mapped⟩ := ih fun y hy => sub y (List.mem_cons_of_mem _ hy)
      refine ⟨q :: values, .cons owned all, ?_⟩
      rw [List.mapM_cons, mapped, found]
      rfl
  obtain ⟨values, all, mapped⟩ := numbers _ fun _ h => h
  have pairs : ∀ {factors : List ((Nat × Nat) × Int)} {values : List ℚ},
      factors.length = values.length →
      (List.zipWith (fun x t => (t, x.2)) factors values).map (fun s => s.1 ^ s.2) =
          List.zipWith (fun x t => t ^ x.2) factors values ∧
        ((∀ s ∈ List.zipWith (fun x t => (t, x.2)) factors values, 0 < s.1) ↔
          ∀ t ∈ values, 0 < t) := by
    intro factors
    induction factors with
    | nil =>
      intro values h
      cases values with
      | nil => simp
      | cons => cases h
    | cons x factors ih =>
      intro values h
      cases values with
      | nil => cases h
      | cons t values =>
        obtain ⟨e, positive⟩ := ih (Nat.succ.inj h)
        refine ⟨by simp [e], ?_⟩
        simp only [List.zipWith_cons_cons, List.forall_mem_cons, positive]
  obtain ⟨powers, positive⟩ := pairs all.length_eq
  unfold Program.scale
  split
  · rename_i h
    exact nomatch mapped.symm.trans h
  rename_i scales h
  obtain rfl := Option.some.inj (h.symm.trans mapped)
  split
  · rename_i hp
    have hp' := positive.mp hp
    rcases powered_cases (List.zipWith (fun x t => (t, x.2)) (P.expansion F u).factors values)
      (P.expansion F u).coefficient with ⟨within, e⟩ | ⟨beyond, e⟩
    · rw [powers] at within e
      rw [e]
      refine .scale all hp' within rfl (mul_pos (coefficient_pos hP F u unit) ?_)
      refine List.prod_pos fun q hq => ?_
      rw [← powers] at hq
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
      exact zpow_pos (hp s hs) _
    · rw [powers] at beyond
      rw [e]
      exact .beyond all hp' beyond
  · rename_i hn
    refine .notPositive all ?_
    by_contra none
    refine hn (positive.mpr fun t ht => ?_)
    exact lt_of_not_ge fun h => none ⟨t, ht, h⟩

/-- What depends on the scales of units passes on an outcome that it reads, or it is given by
scales, each of which the declarers' values give. -/
theorem sized_uses (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {F : Nat} {us : List Nat}
    {W : List (Nat × Thunk)} {f : (Nat → Except Cause ℚ) → Option Outcome} {o : Outcome}
    {rs : List Read} (h : Sized P F W us f o rs) (hd : AllDerived P σ rs)
    (hW : OwnersTyped P S σ .strict W) (units : ∀ u ∈ us, P.unit F u ≠ none) :
    FromReads o rs ∨ ∃ scale, f scale = some o ∧ ∀ u ∈ us, ScaleOf P σ F u W (scale u) := by
  cases h with
  | unowned _ hf hs =>
    rcases strict_passed hs (forced_read hf) with passed | ⟨_, -, e⟩
    · exact .inl passed
    · cases e
  | @scales _ ws ts _ _ _ hℓ hf ht hs =>
    have met : AllMeet P σ _ := fun r h => (hd r (List.mem_append_left _ h)).meets
    have met' : AllMeet P σ _ := fun r h => (hd r (List.mem_append_right _ h)).meets
    cases hs with
    | mk walk strict =>
      rcases strict_passed strict (rs := _) (fun x hx _ => List.mem_map.mp hx) with
        passed | ⟨vs, e, value⟩
      · exact .inl (passed_mono passed fun _ h => List.mem_append_right _ h)
      refine .inr ⟨_, value, fun u hu => scale_of hP (units u hu) hu ?_⟩
      have owners := forced_owners hℓ (hf.forcings met)
      have walks := walk.walks (es := ts) met'
      rw [e] at walks
      have values := (term_values (of_mapM ht) (walked_values walks)).imp
        (S := fun y v => ∃ q, v = .number q ∧ ∃ i Φ e, OwnerIs P σ W y.1 i ∧
          P.scaleTerm y i = some (Φ, e) ∧ Evaluates P σ Φ e (.value v))
        fun y v ⟨i, Φ, t, hi, term, evaluates⟩ => by
          have owner := owner_for owners hi
          obtain ⟨ℓ, found, forced⟩ := owner
          obtain ⟨τ, Φ', ds, typed⟩ := hW _ (ownerOf_mem found)
          obtain ⟨j, same, instanced, -⟩ := forced_instance hP hσ typed forced
          cases same
          have number := item_of (sound hP hσ evaluates _ _ _ _
            (scale_typed (μ := .strict) hP (.spec rfl instanced) term) _ rfl)
          cases number
          exact ⟨_, rfl, i, Φ, t, ⟨ℓ, found, forced⟩, term, evaluates⟩
      exact values

/-! ## What a veto of a request value is of -/

/-- Two numbers in units have an ordering: their range is not vetoed for the want of one. -/
theorem units_ordered {offset : Int} {F : Nat} {W : List (Nat × Thunk)}
    {scale : Nat → Except Cause ℚ} {n k : ℚ} {u t : Nat} {x y : Value}
    (hx : itemOut offset F W scale (.magnitude n u) = .value x)
    (hy : itemOut offset F W scale (.magnitude k t) = .value y) :
    ranged x y ≠ .veto .noOrdering := by
  have measure : ∀ {n : ℚ} {u : Nat} {x : Value},
      itemOut offset F W scale (.magnitude n u) = .value x → ∃ q, x = .measure q (.family F) W := by
    intro n u x h
    rw [itemOut] at h
    cases e : scale u with
    | error m =>
      rw [e] at h
      cases h
    | ok s =>
      rw [e] at h
      change inUnit _ _ _ _ = _ at h
      unfold inUnit at h
      split at h
      · split at h <;> cases h
        exact ⟨_, rfl⟩
      · cases h
  obtain ⟨p, rfl⟩ := measure hx
  obtain ⟨q, rfl⟩ := measure hy
  unfold ranged
  simp only [order]
  split
  · rename_i h
    cases h
  · exact fun h => by cases h
  · exact fun h => by cases h

/-- A request value that is no list is vetoed only for the ordering of the ends of a range that are
not both numbers in units, or by one of its numbers in a unit: by the scale of the unit, or by what
the number makes with it. -/
theorem item_vetoed {offset : Int} {F : Nat} {W : List (Nat × Thunk)}
    {scale : Nat → Except Cause ℚ} : ∀ (g : GivenItem) {m : Cause},
    itemOut offset F W scale g = .veto m → (m = .noOrdering ∧ g.Mixed) ∨
      ∃ n u, (n, u) ∈ g.magnitudes ∧ onScale (scale u) (inUnit (.family F) W n) = .veto m
  | .value _, _, h => by rw [itemOut] at h; cases h
  | .magnitude n u, _, h => by
    rw [itemOut] at h
    exact .inr ⟨n, u, List.mem_cons_self, h⟩
  | .date _ _, _, h => by rw [itemOut] at h; cases h
  | .time _ _, _, h => by rw [itemOut] at h; cases h
  | .range a b, m, h => by
    -- An end that is vetoed for the ordering is a range, or its veto is that of its scale.
    have inner : ∀ (c : GivenItem), (c = a ∨ c = b) → itemOut offset F W scale c = .veto m →
        (m = .noOrdering ∧ c.Mixed) → (m = .noOrdering ∧ (GivenItem.range a b).Mixed) := by
      rintro c side - ⟨e, mixed⟩
      refine ⟨e, ?_⟩
      cases c <;> try exact mixed.elim
      rcases side with rfl | rfl
      · simp [GivenItem.Mixed]
      · cases a <;> simp [GivenItem.Mixed]
    rw [itemOut] at h
    cases ha : itemOut offset F W scale a with
    | value x =>
      cases hb : itemOut offset F W scale b with
      | value y =>
        rw [ha, hb] at h
        change ranged x y = _ at h
        have none : m = .noOrdering := by
          unfold ranged at h
          split at h <;> cases h
          rfl
        subst none
        refine .inl ⟨rfl, ?_⟩
        cases a <;> try (simp [GivenItem.Mixed]; done)
        cases b <;> try (simp [GivenItem.Mixed]; done)
        exact absurd h (units_ordered ha hb)
      | veto c =>
        rw [ha, hb] at h
        cases h
        rcases item_vetoed b hb with e | ⟨n, u, hu, rest⟩
        · exact .inl (inner b (.inr rfl) hb e)
        · exact .inr ⟨n, u, List.mem_append_right _ hu, rest⟩
      | waits N =>
        rw [ha, hb] at h
        cases h
    | veto c =>
      rw [ha] at h
      cases h
      rcases item_vetoed a ha with e | ⟨n, u, hu, rest⟩
      · exact .inl (inner a (.inl rfl) ha e)
      · exact .inr ⟨n, u, List.mem_append_left _ hu, rest⟩
    | waits N =>
      rw [ha] at h
      cases h

theorem list_vetoed : ∀ {os : List Outcome} {m : Cause}, listOf os = .veto m → .veto m ∈ os
  | [], _, h => by cases h
  | .veto _ :: _, _, h => by cases h; exact List.mem_cons_self
  | .waits _ :: _, _, h => by cases h
  | .value _ :: os, m, h => by
    rw [listOf] at h
    cases e : listOf os with
    | value x =>
      rw [e] at h
      cases x <;> cases h
    | veto c =>
      rw [e] at h
      cases h
      exact List.mem_cons_of_mem _ (list_vetoed e)
    | waits N => rw [e] at h; cases h

theorem given_vetoed {offset : Int} {F : Nat} {W : List (Nat × Thunk)}
    {scale : Nat → Except Cause ℚ} {g : Given} {m : Cause}
    (h : givenOut offset F W scale g = some (.veto m)) :
    (m = .noOrdering ∧ g.Mixed) ∨ ∃ n u, (n, u) ∈ g.magnitudes ∧
      onScale (scale u) (inUnit (.family F) W n) = .veto m := by
  cases g with
  | item i => exact item_vetoed i (Option.some.inj h)
  | list items =>
    obtain ⟨i, hi, e⟩ := List.mem_map.mp (list_vetoed (Option.some.inj h))
    rcases item_vetoed i e with ⟨e, mixed⟩ | ⟨n, u, hu, rest⟩
    · exact .inl ⟨e, i, hi, mixed⟩
    · exact .inr ⟨n, u, List.mem_flatMap.mpr ⟨i, hi, hu⟩, rest⟩
  | rows => cases h
  | invalid => cases h

/-! ## A request value does not wait -/

theorem item_settled {offset : Int} {F : Nat} {W : List (Nat × Thunk)}
    {scale : Nat → Except Cause ℚ} : ∀ (g : GivenItem) N,
    itemOut offset F W scale g ≠ .waits N
  | .value _, _ => by rw [itemOut]; exact fun h => by cases h
  | .magnitude n u, _ => by
    rw [itemOut]
    cases scale u with
    | error m => exact fun h => by cases h
    | ok s =>
      change inUnit _ _ _ _ ≠ _
      unfold inUnit
      split
      · split <;> exact fun h => by cases h
      · exact fun h => by cases h
  | .date _ _, _ => by rw [itemOut]; exact fun h => by cases h
  | .time _ _, _ => by rw [itemOut]; exact fun h => by cases h
  | .range a b, N => by
    rw [itemOut]
    cases ha : itemOut offset F W scale a with
    | value x =>
      cases hb : itemOut offset F W scale b with
      | value y =>
        change ranged x y ≠ _
        unfold ranged
        split <;> exact fun h => by cases h
      | veto c => exact fun h => by cases h
      | waits M => exact absurd hb (item_settled b M)
    | veto c => exact fun h => by cases h
    | waits M => exact absurd ha (item_settled a M)

theorem list_settled : ∀ (os : List Outcome), (∀ o ∈ os, ∀ N, o ≠ .waits N) →
    ∀ N, listOf os ≠ .waits N
  | [], _, _ => fun h => by cases h
  | .veto _ :: _, _, _ => fun h => by cases h
  | .waits M :: _, settled, _ => absurd rfl (settled _ List.mem_cons_self M)
  | .value _ :: os, settled, N => by
    have rest := list_settled os fun o h => settled o (List.mem_cons_of_mem _ h)
    rw [listOf]
    cases e : listOf os with
    | value x => cases x <;> exact fun h => by cases h
    | veto c => exact fun h => by cases h
    | waits M => exact absurd e (rest M)

theorem given_settled {offset : Int} {F : Nat} {W : List (Nat × Thunk)}
    {scale : Nat → Except Cause ℚ} {g : Given} {o : Outcome}
    (h : givenOut offset F W scale g = some o) : ∀ N, o ≠ .waits N := by
  cases g with
  | item i =>
    cases Option.some.inj h
    exact item_settled i
  | list items =>
    cases Option.some.inj h
    refine list_settled _ fun o ho => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ho
    exact item_settled i
  | rows => cases h
  | invalid => cases h

/-- A number in a unit is one of the units of a request value. -/
theorem item_units {n : ℚ} {u : Nat} : ∀ (g : GivenItem), (n, u) ∈ g.magnitudes → u ∈ g.units
  | .value _, h => by cases h
  | .magnitude _ _, h => by
    cases List.mem_singleton.mp h
    exact List.mem_cons_self
  | .date _ _, h => by cases h
  | .time _ _, h => by cases h
  | .range a b, h => by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (item_units a h)
    · exact List.mem_append_right _ (item_units b h)

theorem given_units {n : ℚ} {u : Nat} {g : Given} (h : (n, u) ∈ g.magnitudes) : u ∈ g.units := by
  cases g with
  | item i => exact item_units i h
  | list items =>
    obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
    exact List.mem_flatMap.mpr ⟨i, hi, item_units i h⟩
  | rows => cases h
  | invalid => cases h

/-- What a number in a unit comes to, with a scale that the declarers' values give. -/
theorem in_unit_uses {F u : Nat} {W : List (Nat × Thunk)} {x : Except Cause ℚ} {n : ℚ}
    (scaled : ScaleOf P σ F u W x) :
    UsesScale x (n * ·) (fun q => .measure q (.family F) W)
      (onScale x (inUnit (.family F) W n)) := by
  cases scaled with
  | notPositive => exact .veto rfl
  | beyond => exact .veto rfl
  | scale _ _ _ _ positive =>
    change UsesScale _ _ _ (inUnit _ _ _ _)
    unfold inUnit
    rw [ite_eq_left positive]
    split
    · exact .value rfl (by assumption)
    · exact .beyond rfl (by assumption)

/-! ## What a request value that is a value is made of -/

/-- A request value that is no list and has a value makes every number in a unit its measure, with
the scales of its units. -/
theorem item_scaled {offset : Int} {F : Nat} {W : List (Nat × Thunk)}
    {scale : Nat → Except Cause ℚ} {s : Nat → ℚ} : ∀ (g : GivenItem) {v : Value},
    (∀ u ∈ g.units, scale u = .ok (s u)) → itemOut offset F W scale g = .value v →
    ItemScaled F W s g v
  | .value _, _, _, _ => by simp only [ItemScaled]
  | .magnitude n u, v, scales, h => by
    rw [itemOut, scales u List.mem_cons_self] at h
    change inUnit _ _ _ _ = _ at h
    unfold inUnit at h
    split at h
    · split at h
      · rename_i fits
        cases h
        rw [ItemScaled]
        exact ⟨fits, rfl⟩
      · cases h
    · cases h
  | .date _ _, _, _, _ => by simp only [ItemScaled]
  | .time _ _, _, _, _ => by simp only [ItemScaled]
  | .range a b, v, scales, h => by
    rw [itemOut] at h
    obtain ⟨⟨x, ha⟩, y, hb⟩ := range_values h
    rw [ha, hb] at h
    change ranged x y = _ at h
    rw [ItemScaled]
    refine ⟨x, y,
      item_scaled a (fun u hu => scales u (List.mem_append_left _ hu)) ha,
      item_scaled b (fun u hu => scales u (List.mem_append_right _ hu)) hb, ?_⟩
    unfold ranged at h
    cases e : order x y with
    | none =>
      rw [e] at h
      cases h
    | some o =>
      rw [e] at h
      cases o <;> cases h
      · exact .inl ⟨.inl rfl, rfl⟩
      · exact .inl ⟨.inr rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩

theorem items_scaled {offset : Int} {F : Nat} {W : List (Nat × Thunk)}
    {scale : Nat → Except Cause ℚ} {s : Nat → ℚ} : ∀ (items : List GivenItem)
    (values : List Value), (∀ g ∈ items, ∀ u ∈ g.units, scale u = .ok (s u)) →
    items.map (itemOut offset F W scale) = values.map .value →
    List.Forall₂ (ItemScaled F W s) items values
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | g :: items, v :: values, scales, h => by
    rw [List.map_cons, List.map_cons] at h
    obtain ⟨first, rest⟩ := List.cons.inj h
    exact .cons (item_scaled g (scales g List.mem_cons_self) first)
      (items_scaled items values (fun g hg => scales g (List.mem_cons_of_mem _ hg)) rest)

end MeaningUses

open MeaningTypes MeaningOwners MeaningScales MeaningUses

variable {P : Program} {S : Signature} {σ : Request}

/-- Every calculation with a scale, whatever its outcome, passes on an outcome that it reads, or it
is that of the scale that the declarers' values give. -/
theorem scales_used : ScalesUsed P S σ := by
  intro hP hσ
  have found := scales_found hP hσ
  refine ⟨?_, ?_, ?_⟩
  · intro Φ Γ n F u ω T o rs ht hr
    have unit := (found.1 Φ Γ n F u ω T ht).1
    obtain ⟨rule, derived⟩ := hr
    cases ht.typed with
    | fits htype formed _ _ =>
      have value := quantity_sizes (frame_strict ht.frame) htype formed 0
      cases htype with
      | quantity =>
        cases rule with
        | quantity sized =>
          rcases sized_uses hP hσ sized derived (item_owners (item_of value))
              (fun v hv => List.mem_singleton.mp hv ▸ unit) with passed | ⟨scale, hf, scales⟩
          · exact .inl passed
          have scaled := scales u List.mem_cons_self
          refine .inr ⟨scale u, scaled, ?_⟩
          cases Option.some.inj hf
          exact in_unit_uses scaled
  · intro Φ Γ e F u T o rs ht hr
    obtain ⟨rule, derived⟩ := hr
    have hne : Native P Γ.definition e := native_part ht.native (by simp [Term.parts])
    obtain ⟨E, he⟩ : ∃ E, HasType P S Γ e (.item E) := by
      cases ht.typed with
      | fits htype _ _ _ =>
        cases htype with
        | magnitude he => exact ⟨_, he⟩
        | magnitudeIntermediate he => exact ⟨_, he⟩
    cases rule with
    | magnitude headed =>
      cases headed with
      | without none => exact .inl (passed_read List.mem_cons_self rfl none)
      | value rest =>
        obtain ⟨q, X, W, rfl, sized⟩ := rest
        have evaluated := (derived _ List.mem_cons_self).evaluates
        have unit := (found.2.1 Φ Γ e F u q X W T ht evaluated).2.1
        have owners := item_owners
          (operand_value hP hσ (frame_strict ht.frame) he hne evaluated)
        rcases sized_uses hP hσ sized (fun r hr => derived r (List.mem_cons_of_mem _ hr)) owners
            (fun v hv => List.mem_singleton.mp hv ▸ unit) with passed | ⟨scale, hf, scales⟩
        · exact .inl (passed_mono passed fun _ h => List.mem_cons_of_mem _ h)
        have scaled := scales u List.mem_cons_self
        refine .inr ⟨q, X, W, scale u, evaluated, scaled, ?_⟩
        cases Option.some.inj hf
        cases es : scale u with
        | error m => exact .veto rfl
        | ok s =>
          have positive : 0 < s := by
            rw [es] at scaled
            cases scaled with | scale _ _ _ _ positive => exact positive
          change UsesScale _ _ _ (magnitudeIn _ _)
          unfold magnitudeIn
          rw [ite_eq_left positive]
          split
          · exact .value rfl (by assumption)
          · exact .beyond rfl (by assumption)
  · intro i D x p g F ω o rs hi hD hp ha hg items hm hr
    have units := found.2.2 i D x p g F ω hi hD hp ha hg hm
    obtain ⟨rule, derived⟩ := hr
    cases rule with
    | «given» hD' hp' provides =>
      cases hD.symm.trans hD'
      cases hp.symm.trans hp'
      cases provides with
      | plain _ hm' => cases hm.symm.trans hm'
      | measures hg' _ hm' sized =>
        cases hg.symm.trans hg'
        cases hm.symm.trans hm'
        obtain ⟨_, -, -, sizes⟩ := parameter_sizes (σ := σ) (μ := .strict) hP
          (.spec rfl hi) hD hp hm
        rcases sized_uses hP hσ sized derived (item_owners (sizes 0))
            (fun u hu => (units u hu).1) with passed | ⟨scale, hf, scales⟩
        · exact .inl passed
        refine .inr ⟨scale, scales, hf, given_settled hf, fun m e => ?_⟩
        subst e
        rcases given_vetoed hf with e | ⟨n, u, written, vetoed⟩
        · exact .inl e
        refine .inr ⟨n, u, written, vetoed ▸ in_unit_uses (scales u (given_units written))⟩
      | rows _ _ hm' => cases hm.symm.trans hm'
      | invalid hg' =>
        cases hg.symm.trans hg'
        exact items.elim
      | noElements hg' => cases hg.symm.trans hg'
      | nothing hg' => cases hg.symm.trans hg'

/-- The veto that a scale is not positive comes only from a declarer's value of at most zero. -/
theorem not_positive_source : NotPositiveSource P S σ := by
  intro hP hσ s reached derived
  obtain ⟨t, rs, demanded, reads, source, none⟩ := veto_source P σ s _ derived
  have there : Reached P σ t := by
    obtain ⟨root, swept, from_root⟩ := reached
    exact ⟨root, swept, Demanded.trans from_root demanded⟩
  have typed := reached_typed hP hσ t there
  have used := scales_used (P := P) (S := S) (σ := σ) hP hσ
  -- No read of this site is vetoed, so it passes no veto on.
  have own : ¬ FromReads (.veto .scaleNotPositive) rs := by
    rintro (⟨m, -, r, mem, e⟩ | ⟨N, e, -⟩)
    · exact none r mem ⟨m, e⟩
    · cases e
  have declarer : ∀ {F u : Nat} {W : List (Nat × Thunk)},
      ScaleOf P σ F u W (.error .scaleNotPositive) →
      ∃ x ∈ (P.expansion F u).factors, ∃ i Φ e v, OwnerIs P σ W x.1.1 i ∧
        P.scaleTerm x.1 i = some (Φ, e) ∧ Evaluates P σ Φ e (.value (.number v)) ∧ v ≤ 0 := by
    intro F u W h
    cases h with
    | notPositive values some =>
      obtain ⟨v, hv, le⟩ := some
      obtain ⟨x, hx, i, Φ, e, owner, term, evaluates⟩ := MeaningScales.left_of values v hv
      exact ⟨x, hx, i, Φ, e, v, owner, term, evaluates, le⟩
  have finish : ∀ F u W, ScaleUse P σ t F u W → ScaleOf P σ F u W (.error .scaleNotPositive) →
      ∃ t rs F u W, Demanded P σ s t ∧ Reads P σ t (.veto .scaleNotPositive) rs ∧
        (∀ r ∈ rs, ¬ r.outcome.IsVeto) ∧ ScaleUse P σ t F u W ∧
        ∃ x ∈ (P.expansion F u).factors, ∃ i Φ e v, OwnerIs P σ W x.1.1 i ∧
          P.scaleTerm x.1 i = some (Φ, e) ∧ Evaluates P σ Φ e (.value (.number v)) ∧ v ≤ 0 :=
    fun F u W use scale => ⟨t, rs, F, u, W, demanded, reads, none, use, declarer scale⟩
  -- A calculation with a scale that vetoes so has that veto from its scale.
  have vetoed : ∀ {x : Except Cause ℚ} {number : ℚ → ℚ} {value : ℚ → Value},
      UsesScale x number value (.veto .scaleNotPositive) → x = .error .scaleNotPositive := by
    intro x number value h
    cases h with
    | veto e => exact e
  cases source with
  | primitive m => rename_i op _; cases op <;> simp [causes] at m
  | measured m => rename_i op _ _ _; cases op <;> simp [causes] at m
  | product m => simp at m
  | quantity _ =>
    cases typed with
    | term ht =>
      rcases used.1 _ _ _ _ _ _ _ _ _ ht reads with passed | ⟨x, scale, uses⟩
      · exact absurd passed own
      cases vetoed uses
      exact finish _ _ _ .quantity scale
  | magnitude _ =>
    cases typed with
    | term ht =>
      rcases used.2.1 _ _ _ _ _ _ _ _ ht reads with passed | ⟨q, X, W, x, evaluated, scale, uses⟩
      · exact absurd passed own
      cases vetoed uses
      exact finish _ _ _ (.magnitude evaluated) scale
  | @«given» i x D p _ hD hp hg _ =>
    cases typed with
    | «given» hi _ _ ha =>
      have rule := reads.1
      cases rule with
      | «given» hD' hp' provides =>
        cases hD.symm.trans hD'
        cases hp.symm.trans hp'
        cases provides with
        | plain _ _ units value =>
          rcases given_vetoed value with ⟨e, -⟩ | ⟨n, u, written, -⟩
          · cases e
          have unit := given_units written
          rw [units] at unit
          cases unit
        | @measures g F ω _ _ hg' items hm sized =>
          rcases used.2.2 i D x p g F ω _ _ hi hD hp ha hg' items hm reads with
            passed | ⟨scale, scales, -, -, causes⟩
          · exact absurd passed own
          rcases causes _ rfl with ⟨e, -⟩ | ⟨n, u, written, uses⟩
          · cases e
          have unit := given_units written
          have scaled := scales u unit
          rw [vetoed uses] at scaled
          exact finish _ _ _ (.given hD hp ha hg' hm unit) scaled

/-- A request value of a parameter of a measure that is a value is made with scales that the
declarers' values give, and with these every number in a unit becomes its measure. -/
theorem given_scaled : GivenScaled P S σ := by
  intro hP hσ i D x p g F ω v hi hD hp ha hg hm h
  obtain ⟨_, made, -⟩ := given_value hD hp hg hm h
  have items : g.Items := by
    cases g with
    | item => trivial
    | list => trivial
    | rows => cases made
    | invalid => cases made
  cases h with
  | mk rule derived =>
    rcases (scales_used (P := P) (S := S) (σ := σ) hP hσ).2.2 i D x p g F ω _ _ hi hD hp ha hg
        items hm ⟨rule, derived⟩ with passed | ⟨scale, scales, value, -, -⟩
    · rcases passed with ⟨_, e, -⟩ | ⟨_, e, -⟩ <;> cases e
    let s : Nat → ℚ := fun u => match scale u with
      | .ok s => s
      | .error _ => 0
    have agree : ∀ u ∈ g.units, scale u = .ok (s u) := fun u hu => by
      obtain ⟨t, e, -⟩ := given_scales value u hu
      have es : s u = t := by simp only [s, e]
      exact es ▸ e
    refine ⟨s, fun u hu => agree u hu ▸ scales u hu, ?_, ?_⟩
    · rintro item rfl
      exact item_scaled item agree (Option.some.inj value)
    · rintro list rfl
      obtain ⟨values, e, rfl⟩ := listOf_value (Option.some.inj value)
      exact ⟨values, rfl, items_scaled list values
        (fun item hi u hu => agree u (List.mem_flatMap.mpr ⟨item, hi, hu⟩)) e⟩

end Lemma.Meaning
