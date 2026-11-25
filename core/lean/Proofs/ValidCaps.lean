import Proofs.ValidRules

/-! Types that can be written (`CORE.md` 4.1), for part 2 of `TreesValid`.

The types of a derivation can be too large to be written: a list can have any length by `Fits`, and a
veto has any type. So the types of a derivation are capped: a list has no more elements than its terms
can give it, a key that is too long for `lookup` is cut, and a path that no term spells is cut to its
root. The rules hold of the capped types. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.Valid

open Meaning

/-! ## Caps -/

/-- The labels can be written. -/
def LabelsFine (labels : List Nat) : Prop :=
  labels.length ≤ Usize.max ∧ ∀ l ∈ labels, l ≤ Usize.max

open Classical in
/-- A path, or its root when it cannot be written. -/
noncomputable def capPath (π : Path) : Path := if LabelsFine π.labels then π else ⟨π.root, []⟩

noncomputable def capOrigin : Origin → Origin
  | .one π ds => .one (capPath π) ds
  | o => o

noncomputable def capBase : Base → Base
  | .index ds parts n => .index ds (parts.take Usize.max) (min n Usize.max)
  | E => E.mapOrigin capOrigin

/-- The type of a term with a weight `w`, when each of its terms has `K` elements at most. -/
noncomputable def capTy (K w : Nat) : Ty → Ty
  | .item E => .item (capBase E)
  | .list E n => .list (capBase E) (min n (K * w))

/-- The type of a variable. -/
noncomputable def capVariable : Ty → Ty
  | .item E => .item (capBase E)
  | .list E n => .list (capBase E) n

noncomputable def capScope (Γ : Scope) : Scope := { Γ with binders := Γ.binders.map capVariable }

/-! ## What can be written -/

/-- What can be written of a type that is not of lists, when it is well formed. -/
structure BaseFine (E : Base) : Prop where
  labels : ∀ m π ds, E.measured = some m → m.origin = .one π ds → LabelsFine π.labels
  index : ∀ ds parts n, E = .index ds parts n → parts.length ≤ Usize.max ∧ n ≤ Usize.max

/-- A type that can be written, when it is well formed. -/
structure TyFine (T : Ty) : Prop where
  base : BaseFine T.base
  length : ∀ E n, T = .list E n → n ≤ Usize.max

/-- A declared type, for terms of a weight `W` at most. -/
structure DeclaredFine (K W : Nat) (T : Ty) : Prop where
  fine : TyFine T
  length : ∀ E n, T = .list E n → n ≤ K
  paths : ∀ m π ds, T.base.measured = some m → m.origin = .one π ds →
    π.labels.length + W ≤ Usize.max

/-- The types that the terms of a program need can be written: those with a weight `W` at most. -/
structure Fine (P : Program) (S : Signature) (K W : Nat) : Prop where
  one : 1 ≤ K
  room : K * W ≤ Usize.max
  weight : W ≤ Usize.max
  parameter : ∀ f D x, P.definitions[f]? = some D → x < D.parameters.length →
    DeclaredFine K W (S.parameter f x)
  result : ∀ f D r, P.definitions[f]? = some D → r < D.results.length →
    DeclaredFine K W (S.result f r)
  implicit : ∀ g, g < P.implicits.length → DeclaredFine K W (S.implicit g)
  parameterLabels : ∀ D ∈ P.definitions, ∀ q ∈ D.parameters, q.label ≤ Usize.max
  resultLabels : ∀ D ∈ P.definitions, ∀ q ∈ D.results, q.label ≤ Usize.max
  /-- The numbers of fields, of definitions, of families and of units can be written. -/
  fields : ∀ D ∈ P.definitions, D.parameters.length + D.results.length ≤ Usize.max
  definitions : P.definitions.length ≤ Usize.max
  families : P.families.length ≤ Usize.max
  units : ∀ units ∈ P.families, units.length ≤ Usize.max
  /-- The definitions that give a scale are of the program. -/
  declarers : ∀ F u xs, P.unit F u = some (.dynamic xs) → ∀ d ∈ xs, d.1 < P.definitions.length

/-- A scope of terms of a weight `W` at most. Only a variable of predicates can be a list. -/
structure ScopeFine (P : Program) (K W : Nat) (Γ : Scope) : Prop where
  definition : ∀ d, Γ.definition = some d → d < P.definitions.length
  count : Γ.binders.length ≤ Usize.max
  binders : ∀ T ∈ Γ.binders, (∃ E, T = .item E) ∨ DeclaredFine K W T

/-- A term of a weight `w` spells a path that can be written, with fewer labels than that. -/
def PathFine (w : Nat) (t : Term) : Prop :=
  ∀ π, t.path = some π → π.labels.length < w ∧ ∀ l ∈ π.labels, l ≤ Usize.max

/-! ## Facts of caps -/

variable {P : Program} {S : Signature} {K W : Nat}

namespace ValidCaps

theorem base_refl (E : Base) : E.Fits E := .same

theorem ty_refl (T : Ty) : T.Fits T := by
  cases T with
  | item E => exact .item .same
  | list E n => exact .list .same le_rfl

theorem path_fine (π : Path) : LabelsFine (capPath π).labels := by
  unfold capPath
  by_cases h : LabelsFine π.labels
  · rw [ite_eq_left h]
    exact h
  · rw [ite_eq_right h]
    exact ⟨Nat.zero_le _, by simp⟩

theorem path_root (π : Path) : (capPath π).root = π.root := by
  unfold capPath
  split <;> rfl

theorem path_same {π : Path} (h : LabelsFine π.labels) : capPath π = π := by
  unfold capPath
  rw [ite_eq_left h]

theorem origin_several {o : Origin} (h : o ≠ .several) : capOrigin o ≠ .several := by
  cases o with
  | none => simp [capOrigin]
  | one π ds => simp [capOrigin]
  | several => exact absurd rfl h

theorem origin_fits {o o' : Origin} (h : o.Fits o') : (capOrigin o).Fits (capOrigin o') := by
  cases h with
  | none => exact .none
  | one h => exact .one h
  | several => exact .several

theorem measure_fits {a b : MeasureType} (h : a.Fits b) :
    MeasureType.Fits { a with origin := capOrigin a.origin }
      { b with origin := capOrigin b.origin } :=
  ⟨h.family, h.units, origin_fits h.origin⟩

theorem base_fits {E E' : Base} (h : E.Fits E') : (capBase E).Fits (capBase E') := by
  cases h with
  | same => exact .same
  | measure h => exact .measure (measure_fits h)
  | range h => exact .range (measure_fits h)
  | inst h => exact .inst h
  | row h => exact .row h
  | index h h' => exact .index h (by omega)

/-- The ends of a range, capped. -/
noncomputable def capEnd : EndType → EndType
  | .scalar k => .scalar k
  | .measure m => .measure { m with origin := capOrigin m.origin }

theorem base_end (R : EndType) : capBase R.base = (capEnd R).base := by
  cases R <;> rfl

theorem base_range (R : EndType) : capBase (.range R) = .range (capEnd R) := by
  cases R <;> rfl

theorem base_fine (E : Base) : BaseFine (capBase E) := by
  have origin : ∀ (m : MeasureType) π ds, capOrigin m.origin = .one π ds → LabelsFine π.labels := by
    intro m π ds h
    cases ho : m.origin with
    | none => simp [ho, capOrigin] at h
    | several => simp [ho, capOrigin] at h
    | one ρ es =>
      simp only [ho, capOrigin, Origin.one.injEq] at h
      rw [← h.1]
      exact path_fine ρ
  constructor
  · intro m π ds hm ho
    cases E with
    | measure n =>
      simp only [capBase, Base.mapOrigin, Base.measured, Option.some.injEq] at hm
      subst hm
      exact origin n π ds ho
    | range R =>
      cases R with
      | scalar k => simp [capBase, Base.mapOrigin, Base.measured] at hm
      | measure n =>
        simp only [capBase, Base.mapOrigin, Base.measured, Option.some.injEq] at hm
        subst hm
        exact origin n π ds ho
    | _ => simp [capBase, Base.mapOrigin, Base.measured] at hm
  · intro ds parts n h
    cases E with
    | index es ps k =>
      simp only [capBase, Base.index.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact ⟨by rw [List.length_take]; omega, by omega⟩
    | range R => cases R <;> simp [capBase, Base.mapOrigin] at h
    | _ => simp [capBase, Base.mapOrigin] at h

theorem base_same {E : Base} (h : BaseFine E) : capBase E = E := by
  have origin : ∀ (m : MeasureType), E.measured = some m → capOrigin m.origin = m.origin := by
    intro m hm
    cases ho : m.origin with
    | none => rfl
    | several => rfl
    | one π ds =>
      simp only [capOrigin]
      rw [path_same (h.labels m π ds hm ho)]
  cases E with
  | measure m =>
    simp only [capBase, Base.mapOrigin]
    rw [origin m rfl]
  | range R =>
    cases R with
    | scalar k => rfl
    | measure m =>
      simp only [capBase, Base.mapOrigin]
      rw [origin m rfl]
  | index ds parts n =>
    obtain ⟨h1, h2⟩ := h.index ds parts n rfl
    simp only [capBase]
    rw [List.take_of_length_le h1, Nat.min_eq_left h2]
  | _ => rfl

theorem root_in {Γ : Scope} {r : Root} (h : RootIn P Γ r) : RootIn P (capScope Γ) r := by
  cases r with
  | self => exact h
  | parameter x => exact h
  | result x => exact h
  | binder k =>
    simp only [RootIn, capScope, List.length_map] at h ⊢
    exact h

theorem origin_in {Γ : Scope} {F : Nat} {U : Finset Nat} {o : Origin} (h : OriginIn P Γ F U o) :
    OriginIn P (capScope Γ) F U (capOrigin o) := by
  cases o with
  | none => exact h
  | several => exact h
  | one π ds =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨by rw [path_root]; exact root_in h1, h2, h3⟩

theorem measure_in {Γ : Scope} {m : MeasureType} (h : MeasureIn P Γ m) :
    MeasureIn P (capScope Γ) { m with origin := capOrigin m.origin } :=
  ⟨h.some, h.units, origin_in h.origin⟩

theorem key_in {parts : List KeyPart} (h : KeyIn P parts) (n : Nat) : KeyIn P (parts.take n) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun part hp => h1 part (List.mem_of_mem_take hp), fun i part hi hr => ?_⟩
  rw [List.getElem?_take] at hi
  split at hi
  · have := h2 i part hi hr
    rw [List.length_take]
    omega
  · simp at hi

theorem base_in {Γ : Scope} {E : Base} (h : BaseIn P Γ E) :
    BaseIn P (capScope Γ) (capBase E) := by
  cases E with
  | measure m => exact measure_in h
  | range R =>
    cases R with
    | scalar k => exact h
    | measure m => exact measure_in h
  | index ds parts n => exact ⟨h.1, key_in h.2 _⟩
  | _ => exact h

theorem cap_base (K w : Nat) (T : Ty) : (capTy K w T).base = capBase T.base := by
  cases T <;> rfl

end ValidCaps

open ValidCaps

/-- A capped type can be written: `min`, `take` and the cut of a path are within a `Usize`. -/
theorem cap_fine {T : Ty} {w : Nat} (hw : K * w ≤ Usize.max) : TyFine (capTy K w T) := by
  constructor
  · rw [cap_base]
    exact base_fine T.base
  · intro E n h
    cases T with
    | item E' => simp [capTy] at h
    | list E' n' =>
      simp only [capTy, Ty.list.injEq] at h
      omega

/-- A type that is written as it is, is not changed, when its lists are not too long. -/
theorem cap_same {T : Ty} {w : Nat} (hT : TyFine T) (hl : ∀ E n, T = .list E n → n ≤ K * w) :
    capTy K w T = T := by
  cases T with
  | item E =>
    simp only [capTy]
    rw [base_same (E := E) hT.base]
  | list E n =>
    simp only [capTy]
    rw [base_same (E := E) hT.base, Nat.min_eq_left (hl E n rfl)]

/-- Caps keep `≼`, also for another weight: `min` is monotone, and an origin is changed by its path
only. -/
theorem cap_fits {T T' : Ty} {v w : Nat} (h : T.Fits T') (hv : v ≤ w) :
    (capTy K v T).Fits (capTy K w T') := by
  cases h with
  | item h => exact .item (base_fits h)
  | list h hn =>
    have := Nat.mul_le_mul_left K hv
    exact .list (base_fits h) (by omega)

/-- A well-formed type is so when it is capped, in the capped scope: units, definitions, families and
the roots of paths are the same, the number of variables is, and a key that is cut has no range. -/
theorem cap_formed {Γ : Scope} {T : Ty} {w : Nat} (h : WellFormed P Γ T) :
    WellFormed P (capScope Γ) (capTy K w T) := by
  unfold WellFormed at h ⊢
  rw [cap_base]
  exact base_in h

/-- The scope of an element, capped: by definition. -/
theorem cap_bind (Γ : Scope) (E : Base) : capScope (Γ.bind E) = (capScope Γ).bind (capBase E) := by
  simp [capScope, Scope.bind, capVariable]

/-! ## The rules, capped -/

/-- What a rule asks of a part of a weight, capped: more than that of the part is not asked. -/
structure Capped (P : Program) (K : Nat) (v : Nat) (h h' : Hyp) : Prop where
  scope : h'.scope = capScope h.scope
  term : h'.term = h.term
  fits : (capTy K v h.ty).Fits h'.ty
  formed : WellFormed P h'.scope h'.ty
  fine : TyFine h'.ty

namespace ValidCaps

/-- What a rule asks of a part, capped by its weight. -/
noncomputable def capHyp (K v : Nat) (h : Hyp) : Hyp := ⟨capScope h.scope, h.term, capTy K v h.ty⟩

noncomputable def capParts (K : Nat) (weights : List Nat) (parts : List Hyp) : List Hyp :=
  List.zipWith (capHyp K) weights parts

theorem capped {v : Nat} {h : Hyp} (hv : K * v ≤ Usize.max) (hf : WellFormed P h.scope h.ty) :
    Capped P K v h (capHyp K v h) :=
  ⟨rfl, rfl, ty_refl _, cap_formed hf, cap_fine hv⟩

theorem capped_parts {weights : List Nat} {parts : List Hyp} (hl : weights.length = parts.length)
    (hv : ∀ v ∈ weights, K * v ≤ Usize.max) (hf : ∀ h ∈ parts, WellFormed P h.scope h.ty) :
    List.Forall₂ (fun x h' => Capped P K x.1 x.2 h') (weights.zip parts)
      (capParts K weights parts) := by
  induction weights generalizing parts with
  | nil => exact .nil
  | cons v vs ih =>
    cases parts with
    | nil => exact .nil
    | cons h hs =>
      exact .cons (capped (hv v List.mem_cons_self) (hf h List.mem_cons_self))
        (ih (by simpa using hl) (fun x hx => hv x (List.mem_cons_of_mem _ hx))
          fun x hx => hf x (List.mem_cons_of_mem _ hx))

/-- Parts that are capped by a weight that is not less than theirs. -/
theorem capped_by {w : Nat} {weights : List Nat} {parts : List Hyp} (hl : weights.length = parts.length)
    (hw : K * w ≤ Usize.max) (hv : ∀ v ∈ weights, v ≤ w)
    (hf : ∀ h ∈ parts, WellFormed P h.scope h.ty) :
    List.Forall₂ (fun x h' => Capped P K x.1 x.2 h') (weights.zip parts)
      (parts.map (capHyp K w)) := by
  induction weights generalizing parts with
  | nil =>
    cases parts with
    | nil => exact .nil
    | cons h hs => simp at hl
  | cons v vs ih =>
    cases parts with
    | nil => exact .nil
    | cons h hs =>
      exact .cons ⟨rfl, rfl, cap_fits (ty_refl _) (hv v List.mem_cons_self),
          cap_formed (hf h List.mem_cons_self), cap_fine hw⟩
        (ih (by simpa using hl) (fun x hx => hv x (List.mem_cons_of_mem _ hx))
          fun x hx => hf x (List.mem_cons_of_mem _ hx))

/-- Parts whose caps do not depend on their weights. -/
theorem parts_map {weights : List Nat} {parts : List Hyp} {c : Hyp → Hyp}
    (hl : weights.length = parts.length)
    (h : ∀ v ∈ weights, ∀ x ∈ parts, capHyp K v x = c x) :
    capParts K weights parts = parts.map c := by
  induction weights generalizing parts with
  | nil =>
    cases parts with
    | nil => rfl
    | cons x xs => simp at hl
  | cons v vs ih =>
    cases parts with
    | nil => rfl
    | cons x xs =>
      have hx := h v List.mem_cons_self x List.mem_cons_self
      have := ih (parts := xs) (by simpa using hl)
        (fun u hu y hy => h u (List.mem_cons_of_mem _ hu) y (List.mem_cons_of_mem _ hy))
      unfold capParts at this ⊢
      rw [List.zipWith_cons_cons, List.map_cons, this, hx]

theorem parts_items {Γ : Scope} {es : List Term} {Es : List Base} {weights : List Nat}
    (hl : weights.length = (items Γ es Es).length) :
    capParts K weights (items Γ es Es) = items (capScope Γ) es (Es.map capBase) := by
  induction es generalizing Es weights with
  | nil => simp [items, capParts]
  | cons e es ih =>
    cases Es with
    | nil => simp [items, capParts]
    | cons E Es =>
      cases weights with
      | nil => simp [items] at hl
      | cons v vs =>
        have := ih (Es := Es) (weights := vs) (by simpa [items] using hl)
        simp only [items, capParts, List.zipWith_cons_cons, List.map_cons] at this ⊢
        rw [this]
        rfl

theorem parts_cons {Γ : Scope} {h : Hyp} {es : List Term} {Es : List Base} {v : Nat} {vs : List Nat}
    (hl : vs.length = (items Γ es Es).length) :
    capParts K (v :: vs) ([h] ++ items Γ es Es) =
      capParts K [v] [h] ++ items (capScope Γ) es (Es.map capBase) :=
  congrArg (List.cons _) (parts_items hl)

theorem table_same {op : Operator} {Es : List Base} {E : Base} (h : Table op Es E) :
    Es.map capBase = Es ∧ capBase E = E := by
  cases h <;> exact ⟨rfl, rfl⟩

theorem base_plain (E : Base) : (capBase E).plain = capBase E.plain := by
  cases E with
  | range R => cases R <;> rfl
  | _ => rfl

theorem table_plain {op : Operator} {Es : List Base} {E : Base} (h : Table op (Es.map Base.plain) E) :
    Table op ((Es.map capBase).map Base.plain) E := by
  have h' := (table_same h).1
  have : (Es.map capBase).map Base.plain = (Es.map Base.plain).map capBase := by
    simp [base_plain]
  rw [this, h']
  exact h

theorem owner_capped {Γ : Scope} {ω : Option Term} {o : Origin} {hs : List Hyp}
    (h : Owner Γ ω o hs) {vs : List Nat} (hv : ∀ v ∈ vs, v ≤ Usize.max)
    (hp : List.Forall₂ (fun v h => PathFine v h.term) vs hs) :
    Owner (capScope Γ) ω o (capParts K vs hs) ∧ capOrigin o = o := by
  cases h with
  | nobody =>
    cases hp
    exact ⟨.nobody, rfl⟩
  | path h =>
    obtain ⟨v, vs, hq, hps, rfl⟩ := List.forall₂_cons_right_iff.mp hp
    cases hps
    obtain ⟨h1, h2⟩ := hq _ h
    have := hv v List.mem_cons_self
    refine ⟨.path h, ?_⟩
    simp only [capOrigin]
    rw [path_same ⟨by omega, h2⟩]

theorem body_capped {Γ : Scope} {E E' : Base} {b : Term}
    (hf : WellFormed P (Γ.bind E) (.item E')) :
    Option.Rel (Capped P K 0) (some ⟨Γ.bind E, b, .item E'⟩)
      (some ⟨(capScope Γ).bind (capBase E), b, .item (capBase E')⟩) := by
  refine .some ⟨(cap_bind Γ E).symm, rfl, ty_refl _, ?_,
    cap_fine (T := .item E') (K := K) (w := 0) (by simp)⟩
  have := cap_formed (K := K) (w := 0) hf
  rw [cap_bind] at this
  exact this

theorem base_escape (k : Nat) (E : Base) :
    capBase (E.mapOrigin (Origin.escape k)) = (capBase E).mapOrigin (Origin.escape k) := by
  have origin : ∀ o : Origin, capOrigin (o.escape k) = (capOrigin o).escape k := by
    intro o
    cases o with
    | none => rfl
    | several => rfl
    | one π ds =>
      by_cases h : π.root = .binder k
      · simp only [capOrigin, Origin.escape, path_root, ite_eq_left h]
      · simp only [capOrigin, Origin.escape, path_root, ite_eq_right h]
  cases E with
  | measure m => simp only [capBase, Base.mapOrigin, origin]
  | range R =>
    cases R with
    | scalar k => rfl
    | measure m => simp only [capBase, Base.mapOrigin, origin]
  | _ => rfl

theorem base_key (E : Base) : (capBase E).key = E.key := by
  cases E with
  | range R => cases R <;> rfl
  | _ => rfl

theorem is_part {E : Base} {part : KeyPart} (h : E.IsPart part) : (capBase E).IsPart part := by
  cases E with
  | range R => cases R <;> exact h
  | _ => exact h

theorem matches_part {E : Base} {part : KeyPart} (h : E.MatchesPart part) :
    (capBase E).MatchesPart part := by
  unfold Base.MatchesPart at h ⊢
  rw [base_key]
  exact h

theorem le_sum {l : List Nat} {v : Nat} (h : v ∈ l) : v ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

theorem length_sum {l : List Nat} (h : ∀ v ∈ l, 1 ≤ v) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.length_cons]
    have := h a List.mem_cons_self
    have := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    omega

theorem declared_same {T : Ty} (h : DeclaredFine K W T) {v : Nat} (hv : 1 ≤ v) :
    capTy K v T = T := by
  refine cap_same h.fine fun E n hT => ?_
  have h1 := h.length E n hT
  have h2 := Nat.mul_le_mul_left K hv
  omega

theorem field_index {D : Definition} {label : Nat} :
    (∀ x, D.field label = some (.parameter x) → x < D.parameters.length) ∧
    ∀ r, D.field label = some (.result r) → r < D.results.length := by
  unfold Definition.field
  cases hx : D.parameters.findIdx? (·.label = label) with
  | some y =>
    obtain ⟨hy, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hx
    exact ⟨by rintro x ⟨rfl⟩; exact hy, by rintro r ⟨⟩⟩
  | none =>
    cases hr : D.results.findIdx? (·.label = label) with
    | none => exact ⟨by rintro x ⟨⟩, by rintro r ⟨⟩⟩
    | some y =>
      obtain ⟨hy, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hr
      exact ⟨by rintro x ⟨⟩, by rintro r ⟨rfl⟩; exact hy⟩

theorem field_fine (hf : Fine P S K W) {d label : Nat} {T : Ty} (h : FieldType P S d label T) :
    DeclaredFine K W T := by
  cases h with
  | parameter hD h => exact hf.parameter _ _ _ hD (field_index.1 _ h)
  | result hD h => exact hf.result _ _ _ hD (field_index.2 _ h)

theorem labels_to (hf : Fine P S K W) {D : Definition} (hD : D ∈ P.definitions) {r : Root}
    {labels : List Nat} (h : D.labelsTo r = some labels) :
    labels.length ≤ 1 ∧ ∀ l ∈ labels, l ≤ Usize.max := by
  cases r with
  | self =>
    cases h
    exact ⟨by simp, by simp⟩
  | parameter x =>
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨by simp, fun l hl => ?_⟩
    rw [List.mem_singleton.mp hl]
    exact hf.parameterLabels D hD q (List.mem_of_getElem? hq)
  | result x =>
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨by simp, fun l hl => ?_⟩
    rw [List.mem_singleton.mp hl]
    exact hf.resultLabels D hD q (List.mem_of_getElem? hq)
  | binder k => cases h

theorem origin_lift (hf : Fine P S K W) {D : Definition} (hD : D ∈ P.definitions) {e : Term} {v : Nat}
    (hp : PathFine v e) (hv : v ≤ W) {o : Origin}
    (ho : ∀ π ds, o = .one π ds → LabelsFine π.labels ∧ π.labels.length + W ≤ Usize.max)
    {π : Path} {ds : Finset Nat} (h : Origin.lift D e.path o = .one π ds) : LabelsFine π.labels := by
  cases o with
  | none => cases h
  | several => cases h
  | one ρ es =>
    obtain ⟨⟨-, h1⟩, h2⟩ := ho ρ es rfl
    simp only [Origin.lift] at h
    cases he : e.path with
    | none => simp [he] at h
    | some σ =>
      cases hl : D.labelsTo ρ.root with
      | none => simp [he, hl] at h
      | some labels =>
        simp only [he, hl, Origin.one.injEq] at h
        obtain ⟨rfl, -⟩ := h
        obtain ⟨h3, h4⟩ := hp σ he
        obtain ⟨h5, h6⟩ := labels_to hf hD hl
        refine ⟨by simp only [List.length_append]; omega, fun l hm => ?_⟩
        rcases List.mem_append.mp hm with hm | hm
        · rcases List.mem_append.mp hm with hm | hm
          · exact h4 l hm
          · exact h6 l hm
        · exact h1 l hm

theorem lift_fine (hf : Fine P S K W) {D : Definition} (hD : D ∈ P.definitions) {e : Term} {v : Nat}
    (hp : PathFine v e) (hv : v ≤ W) {T : Ty} (hT : DeclaredFine K W T) :
    TyFine (T.lift D e.path) := by
  have hb : (T.lift D e.path).base = T.base.lift D e.path := by cases T <;> rfl
  have ho : ∀ m, T.base.measured = some m → ∀ π ds, m.origin = .one π ds →
      LabelsFine π.labels ∧ π.labels.length + W ≤ Usize.max :=
    fun m hm π ds h => ⟨hT.fine.base.labels m π ds hm h, hT.paths m π ds hm h⟩
  have hi := hT.fine.base.index
  constructor
  · rw [hb]
    generalize T.base = E at ho hi
    constructor
    · intro m π ds hm h
      cases E with
      | measure n =>
        simp only [Base.lift, Base.mapOrigin, Base.measured, Option.some.injEq] at hm
        subst hm
        exact origin_lift hf hD hp hv (ho n rfl) h
      | range R =>
        cases R with
        | scalar k => simp [Base.lift, Base.mapOrigin, Base.measured] at hm
        | measure n =>
          simp only [Base.lift, Base.mapOrigin, Base.measured, Option.some.injEq] at hm
          subst hm
          exact origin_lift hf hD hp hv (ho n rfl) h
      | _ => simp [Base.lift, Base.mapOrigin, Base.measured] at hm
    · intro ds parts n h
      cases E with
      | index es ps k => exact hi ds parts n h
      | range R => cases R <;> simp [Base.lift, Base.mapOrigin] at h
      | _ => simp [Base.lift, Base.mapOrigin] at h
  · intro E n h
    cases T with
    | item E' => simp [Ty.lift] at h
    | list E' n' =>
      simp only [Ty.lift, Ty.list.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact hT.fine.length E' _ rfl

theorem field_fits (hf : Fine P S K W) {d label : Nat} {e : Term} {T : Ty} {v w : Nat}
    (hp : PathFine v e) (hv : v ≤ W) (hw : 1 ≤ w) (h : FieldFits P S d label e T) :
    FieldFits P S d label e (capTy K w T) := by
  obtain ⟨D, T', hD, hT, h⟩ := h
  have hT' := field_fine hf hT
  refine ⟨D, T', hD, hT, ?_⟩
  have h' := cap_fits (K := K) h (le_refl w)
  rw [cap_same (lift_fine hf (List.mem_of_getElem? hD) hp hv hT')] at h'
  · exact h'
  · intro E n hE
    cases T' with
    | item E' => simp [Ty.lift] at hE
    | list E' n' =>
      simp only [Ty.lift, Ty.list.injEq] at hE
      obtain ⟨-, rfl⟩ := hE
      have h1 := hT'.length E' _ rfl
      have h2 := Nat.mul_le_mul_left K hw
      omega

end ValidCaps

/-- The rules hold of the capped types. By cases on the rule:
- Scalars, booleans and units are not changed, and equal origins stay equal, and `≠ several`.
- `parameter`, `result`, `implicit` and `project` have declared types, lifted or not, which are fine: a
  list of at most `K`, and a path of at most `Usize.max` labels, with those of the operand, since
  `PathFine` and `DeclaredFine.paths` leave room. The types of `apply` are so too.
- `list` gives `es.length ≤ w` elements, and `1 ≤ K`. `append` gives at most the sum of what its parts
  can have, `K * v₁ + K * v₂ ≤ K * w`: its parts are capped by their own weights. `choose` caps its
  parts by `w`. `index` gives at most `K * v ≤ Usize.max` entries.
- `OriginOf` has a path that a term spells, which is fine and not changed.
- `escape` looks at the root of a path, which caps keep.
- `entry` and `lookup` have a key as long as their operands, which is at most `w`, so it is not cut.
- A veto has any type, also the capped one. -/
theorem rule_capped (hf : Fine P S K W) {Γ : Scope} {t : Term} {parts : List Hyp} {body : Option Hyp}
    {literals : List LiteralUse} {τ : Ty} (hr : Rule P S Γ t parts body literals τ)
    (hΓ : ScopeFine P K W Γ) (hτ : WellFormed P Γ τ) {weights : List Nat} {w : Nat}
    (hl : weights.length = parts.length) (h1 : ∀ v ∈ weights, 1 ≤ v) (hw : weights.sum + 1 ≤ w)
    (hW : w ≤ W) (hparts : List.Forall₂ (fun v h => PathFine v h.term) weights parts)
    (hformed : ∀ h ∈ parts, WellFormed P h.scope h.ty)
    (hbody : ∀ h, body = some h → WellFormed P h.scope h.ty) :
    ∃ τ' parts' body', Rule P S (capScope Γ) t parts' body' literals τ' ∧
      List.Forall₂ (fun x h' => Capped P K x.1 x.2 h') (weights.zip parts) parts' ∧
      Option.Rel (Capped P K 0) body body' ∧ τ'.Fits (capTy K w τ) ∧ TyFine τ' ∧
      WellFormed P (capScope Γ) τ' := by
  have hvs : ∀ v ∈ weights, v ≤ w := fun v hv => by
    have := le_sum hv
    omega
  have hvW : ∀ v ∈ weights, v ≤ W := fun v hv => Nat.le_trans (hvs v hv) hW
  have hvm : ∀ v ∈ weights, v ≤ Usize.max := fun v hv => Nat.le_trans (hvW v hv) hf.weight
  have hmax : K * w ≤ Usize.max := Nat.le_trans (Nat.mul_le_mul_left K hW) hf.room
  have hvK : ∀ v ∈ weights, K * v ≤ Usize.max := fun v hv =>
    Nat.le_trans (Nat.mul_le_mul_left K (hvs v hv)) hmax
  have hwK : w ≤ K * w := Nat.le_mul_of_pos_left w hf.one
  have hKw : K ≤ K * w := Nat.le_mul_of_pos_right K (by omega)
  have hcount : weights.length ≤ w := by
    have := length_sum h1
    omega
  have hall := capped_parts (K := K) hl hvK hformed
  have least : ∀ {body' : Option Hyp} {τ' : Ty},
      Rule P S (capScope Γ) t (capParts K weights parts) body' literals τ' →
      Option.Rel (Capped P K 0) body body' → τ'.Fits (capTy K w τ) → TyFine τ' →
      (BaseIn P (capScope Γ) (capBase τ.base) → BaseIn P (capScope Γ) τ'.base) →
      ∃ τ' parts' body', Rule P S (capScope Γ) t parts' body' literals τ' ∧
        List.Forall₂ (fun x h' => Capped P K x.1 x.2 h') (weights.zip parts) parts' ∧
        Option.Rel (Capped P K 0) body body' ∧ τ'.Fits (capTy K w τ) ∧ TyFine τ' ∧
        WellFormed P (capScope Γ) τ' := by
    intro body' τ' a b c d e
    exact ⟨τ', _, body', a, hall, b, c, d, e (base_in hτ)⟩
  have keep : ∀ {body' : Option Hyp},
      Rule P S (capScope Γ) t (capParts K weights parts) body' literals (capTy K w τ) →
      Option.Rel (Capped P K 0) body body' →
      ∃ τ' parts' body', Rule P S (capScope Γ) t parts' body' literals τ' ∧
        List.Forall₂ (fun x h' => Capped P K x.1 x.2 h') (weights.zip parts) parts' ∧
        Option.Rel (Capped P K 0) body body' ∧ τ'.Fits (capTy K w τ) ∧ TyFine τ' ∧
        WellFormed P (capScope Γ) τ' := fun a b =>
    least a b (ty_refl _) (cap_fine hmax) fun h => by
      rw [cap_base]
      exact h
  /- A list of the same elements as a part, capped by the weight of the part. -/
  have shorter : ∀ {E : Base} {n v : Nat}, v ∈ weights →
      (Ty.list (capBase E) (min n (K * v))).Fits (capTy K w (.list E n)) ∧
      TyFine (.list (capBase E) (min n (K * v))) := by
    intro E n v hv
    exact ⟨cap_fits (ty_refl (.list E n)) (hvs v hv), cap_fine (T := .list E n) (hvK v hv)⟩
  cases hr with
  | boolean => cases List.length_eq_zero_iff.mp hl; exact keep .boolean .none
  | number a => cases List.length_eq_zero_iff.mp hl; exact keep (.number a) .none
  | ratio a => cases List.length_eq_zero_iff.mp hl; exact keep (.ratio a) .none
  | text a => cases List.length_eq_zero_iff.mp hl; exact keep (.text a) .none
  | date a => cases List.length_eq_zero_iff.mp hl; exact keep (.date a) .none
  | time a => cases List.length_eq_zero_iff.mp hl; exact keep (.time a) .none
  | instant a => cases List.length_eq_zero_iff.mp hl; exact keep (.instant a) .none
  | quantity a b c d e =>
    obtain ⟨ho, hs⟩ := owner_capped (K := K) c hvm hparts
    refine keep ?_ .none
    simp only [capTy, capBase, Base.mapOrigin, hs]
    exact .quantity a b ho d e
  | self a => cases List.length_eq_zero_iff.mp hl; exact keep (.self a) .none
  | parameter a b c d =>
    cases List.length_eq_zero_iff.mp hl
    refine keep ?_ .none
    rw [declared_same (hf.parameter _ _ _ b c) (by omega)]
    exact .parameter a b c d
  | result a b c d =>
    cases List.length_eq_zero_iff.mp hl
    refine keep ?_ .none
    rw [declared_same (hf.result _ _ _ b c) (by omega)]
    exact .result a b c d
  | @binder k _ a b =>
    cases List.length_eq_zero_iff.mp hl
    have hk : (capScope Γ).binders[k]? = some (capVariable τ) := by
      simp only [capScope, List.getElem?_map, a, Option.map_some]
    have hc : capVariable τ = capTy K w τ := by
      rcases hΓ.binders τ (List.mem_of_getElem? a) with ⟨E, rfl⟩ | hd
      · rfl
      · cases τ with
        | item E => rfl
        | list E n =>
          rw [declared_same hd (by omega)]
          simp only [capVariable]
          rw [base_same (E := E) hd.fine.base]
    rw [hc] at hk
    exact keep (.binder hk b) .none
  | implicit a b =>
    cases List.length_eq_zero_iff.mp hl
    refine keep ?_ .none
    rw [declared_same (hf.implicit _ a) (by omega)]
    exact .implicit a b
  | project a b =>
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨v', vs, hp, hps, hh⟩ := List.forall₂_cons_right_iff.mp hparts
    cases hh
    exact keep (.project (fun d hd => field_fits hf hp (hvW v List.mem_cons_self) (by omega)
      (a d hd)) b) .none
  | projectRow a b =>
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨v', vs, hp, hps, hh⟩ := List.forall₂_cons_right_iff.mp hparts
    cases hh
    exact keep (.projectRow (field_fits hf hp (hvW v List.mem_cons_self) (by omega) a) b) .none
  | @apply f n arguments providers D ls ms a b c d e g i j k l m =>
    refine keep (body' := none) ?_ .none
    rw [parts_map hl (c := fun x => ⟨capScope x.scope, x.term, x.ty⟩)]
    · have := Rule.apply (P := P) (S := S) (Γ := capScope Γ) (n := n) ls ms a b c d e g i j k l m
      rw [applyParts] at this
      rw [applyParts, List.map_append, List.map_map, List.map_map]
      exact this
    · intro v hv x hx
      have hv := h1 v hv
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have hm := (g y.1 y.2.1 y.2.2 (List.mem_of_mem_filter hy)).1
        unfold capHyp argumentTy
        split
        · rfl
        · simp only [declared_same (hf.parameter _ _ _ a hm) hv]
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        simp only [capHyp, declared_same (hf.implicit _ (l y.1 y.2 hy).1) hv]
  | plain a b c =>
    refine keep (body' := none) ?_ .none
    rw [parts_items hl]
    simp only [capTy, (table_same c).1, (table_same c).2]
    exact .plain a b c
  | keepSum a b c d e =>
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hl
    refine keep ?_ .none
    exact .keepSum a (b.imp (fun h => ⟨h.1, congrArg capOrigin h.2⟩)
      fun h => ⟨h.1, congrArg capOrigin h.2⟩) (origin_several c)
      (d.imp (congrArg capOrigin) (congrArg capOrigin))
      (e.imp (congrArg capOrigin) (congrArg capOrigin))
  | looseSum a =>
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hl
    exact keep (.looseSum a) .none
  | comparison a =>
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hl
    exact keep (.comparison a) .none
  | keepLeft a b c =>
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hl
    exact keep (.keepLeft a b (origin_several c)) .none
  | keepRight b c =>
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hl
    exact keep (.keepRight b (origin_several c)) .none
  | looseLeft a b =>
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hl
    exact keep (.looseLeft a b) .none
  | looseRight b =>
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hl
    exact keep (.looseRight b) .none
  | keepAbsolute a =>
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    exact keep (.keepAbsolute (origin_several a)) .none
  | looseAbsolute =>
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    exact keep .looseAbsolute .none
  | keepRound a b =>
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    exact keep (.keepRound a (origin_several b)) .none
  | keepStep a b c =>
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hl
    exact keep (.keepStep a (origin_several b)
      (c.imp (congrArg capOrigin) (congrArg capOrigin))) .none
  | looseRound a =>
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    exact keep (.looseRound a) .none
  | looseStep a =>
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hl
    exact keep (.looseStep a) .none
  | scaling a b c d =>
    refine keep (body' := none) ?_ .none
    rw [parts_items hl]
    obtain ⟨m, hm⟩ := c
    exact .scaling a (by rw [List.length_map]; exact b) ⟨_, List.mem_map_of_mem hm⟩ (table_plain d)
  | fresh a b c d =>
    cases d with
    | nobody =>
      refine keep (body' := none) ?_ .none
      rw [List.nil_append, parts_items hl]
      exact .fresh a (by rw [List.length_map]; exact b) (table_plain c) .nobody
    | path d =>
      obtain ⟨v, vs, hp, hps, rfl⟩ := List.forall₂_cons_right_iff.mp hparts
      obtain ⟨ho, hs⟩ := owner_capped (K := K) (.path d) (vs := [v])
        (by intro x hx; rw [List.mem_singleton.mp hx]; exact hvm v List.mem_cons_self)
        (.cons hp .nil)
      refine keep (body' := none) ?_ .none
      simp only [capTy, capBase, Base.mapOrigin, hs]
      rw [parts_cons (by simpa using hl)]
      exact .fresh a (by rw [List.length_map]; exact b) (table_plain c) ho
  | shiftDuration a =>
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hl
    exact keep (.shiftDuration a) .none
  | shiftCalendar a =>
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hl
    exact keep (.shiftCalendar a) .none
  | spanDuration a d =>
    cases d with
    | nobody =>
      obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
      exact keep (.spanDuration a .nobody) .none
    | path d =>
      obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hl
      obtain ⟨ho, hs⟩ := owner_capped (K := K) (.path d) (vs := [u])
        (by intro x hx; rw [List.mem_singleton.mp hx]; exact hvm u List.mem_cons_self)
        (.cons (List.forall₂_cons.mp hparts).1 .nil)
      refine keep (body' := none) ?_ .none
      simp only [capTy, capBase, Base.mapOrigin, hs]
      exact .spanDuration a ho
  | spanCalendar a d =>
    cases d with
    | nobody =>
      obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
      exact keep (.spanCalendar a .nobody) .none
    | path d =>
      obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hl
      obtain ⟨ho, hs⟩ := owner_capped (K := K) (.path d) (vs := [u])
        (by intro x hx; rw [List.mem_singleton.mp hx]; exact hvm u List.mem_cons_self)
        (.cons (List.forall₂_cons.mp hparts).1 .nil)
      refine keep (body' := none) ?_ .none
      simp only [capTy, capBase, Base.mapOrigin, hs]
      exact .spanCalendar a ho
  | magnitude a b c =>
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    refine keep (.magnitude a (b.imp id ?_) c) .none
    rintro ⟨π, ds, rfl⟩
    exact ⟨_, _, rfl⟩
  | @range a b R =>
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hl
    refine keep (body' := none) ?_ .none
    simp only [capParts, List.zipWith_cons_cons, List.zipWith_nil_left, capHyp, capTy, base_end,
      base_range]
    exact .range
  | @lower e R =>
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    refine keep (body' := none) ?_ .none
    simp only [capParts, List.zipWith_cons_cons, List.zipWith_nil_left, capHyp, capTy, base_end,
      base_range]
    exact .lower
  | @upper e R =>
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    refine keep (body' := none) ?_ .none
    simp only [capParts, List.zipWith_cons_cons, List.zipWith_nil_left, capHyp, capTy, base_end,
      base_range]
    exact .upper
  | member =>
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hl
    exact keep .member .none
  | memberMeasure =>
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hl
    exact keep .memberMeasure .none
  | junction =>
    refine keep (body' := none) ?_ .none
    rw [parts_map hl (c := fun x => ⟨capScope Γ, x.term, .item .boolean⟩), List.map_map]
    · exact .junction
    · intro v _ x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      rfl
  | choose =>
    refine ⟨_, _, none, ?_, capped_by hl hmax hvs hformed, .none, ty_refl _, cap_fine hmax,
      cap_formed hτ⟩
    rw [List.map_cons, List.map_flatMap]
    exact .choose
  | veto => cases List.length_eq_zero_iff.mp hl; exact keep .veto .none
  | isVeto =>
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    exact keep .isVeto .none
  | @list es E =>
    rw [List.length_map] at hl
    refine keep (body' := none) ?_ .none
    rw [parts_map (by rw [List.length_map]; exact hl)
      (c := fun x => ⟨capScope Γ, x.term, .item (capBase E)⟩), List.map_map]
    · simp only [capTy]
      rw [Nat.min_eq_left (by omega)]
      exact .list
    · intro v _ x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      rfl
  | @append a b E n₁ n₂ =>
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hl
    have hs : u + v + 1 ≤ w := by simpa using hw
    have hs := Nat.mul_le_mul_left K hs
    rw [Nat.mul_add, Nat.mul_add] at hs
    refine least (body' := none) (τ' := .list (capBase E) (min n₁ (K * u) + min n₂ (K * v))) ?_ .none
      (.list .same (by omega)) ⟨base_fine E, ?_⟩ id
    · exact .append
    · rintro E' n ⟨⟩
      omega
  | top =>
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hl
    obtain ⟨hs, hs'⟩ := shorter (v := u) List.mem_cons_self
    exact least .top .none hs hs' id
  | «end» =>
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    exact keep .end .none
  | @map e b E E' n a =>
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨hs, hs'⟩ := shorter (E := E'.mapOrigin (Origin.escape Γ.binders.length)) (n := n) (v := u)
      List.mem_cons_self
    refine least ?_ (body_capped (hbody _ rfl)) hs hs' id
    have hc : (capScope Γ).binders.length = Γ.binders.length := by simp [capScope]
    rw [base_escape, ← hc]
    exact .map a
  | filter a =>
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨hs, hs'⟩ := shorter (v := u) List.mem_cons_self
    exact least (.filter a) (body_capped (hbody _ rfl)) hs hs' id
  | quantifier a =>
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    exact keep (.quantifier a) (body_capped (hbody _ rfl))
  | find a =>
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    exact keep (.find a) (body_capped (hbody _ rfl))
  | sort a b =>
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨hs, hs'⟩ := shorter (v := u) List.mem_cons_self
    exact least (.sort a b) (body_capped (hbody _ rfl)) hs hs' id
  | sortMeasure a =>
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨hs, hs'⟩ := shorter (v := u) List.mem_cons_self
    exact least (.sortMeasure a) (body_capped (hbody _ rfl)) hs hs' id
  | sum a =>
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    exact keep (.sum a) (body_capped (hbody _ rfl))
  | @total F ω e b E n U o hs a d =>
    obtain ⟨v, vs, hp, hps, rfl⟩ := List.forall₂_cons_right_iff.mp hparts
    obtain ⟨ho, hs⟩ := owner_capped (K := K) d
      (fun x hx => hvm x (List.mem_cons_of_mem _ hx)) hps
    have hb := body_capped (K := K) (b := b) (hbody _ rfl)
    simp only [capBase, Base.mapOrigin, hs] at hb
    refine keep ?_ hb
    simp only [capTy, capBase, Base.mapOrigin, hs]
    exact .total a ho
  | looseTotal a =>
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    exact keep (.looseTotal a) (body_capped (hbody _ rfl))
  | product a =>
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    exact keep (.product a) (body_capped (hbody _ rfl))
  | @unique e b E n ds parts a =>
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    have hb := body_capped (K := K) (b := b) (hbody _ rfl)
    have hu : min 1 Usize.max = 1 := Nat.min_eq_left (by scalar_tac)
    simp only [capBase, hu] at hb
    exact keep (.unique a) hb
  | @index e b E n ds parts a =>
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    have hb := body_capped (K := K) (b := b) (hbody _ rfl)
    have hu : min 1 Usize.max = 1 := Nat.min_eq_left (by scalar_tac)
    simp only [capBase, hu] at hb
    have hK := hvK u List.mem_cons_self
    refine least (τ' := .item (.index ds (parts.take Usize.max) (min n (K * u)))) (.index a) hb
      (.item (.index (fun _ h => h) (by omega))) ⟨⟨by rintro m π es ⟨⟩, ?_⟩, by rintro E n ⟨⟩⟩ id
    · rintro es ps k ⟨⟩
      exact ⟨by rw [List.length_take]; omega, by omega⟩
  | @entry e es ds Es parts a b =>
    obtain ⟨v, vs, rfl⟩ : ∃ v vs, weights = v :: vs := by
      cases weights with
      | nil => simp at hl
      | cons v vs => exact ⟨v, vs, rfl⟩
    have hl' : vs.length = (items Γ es Es).length := by simpa using hl
    have hp : parts.length ≤ Usize.max := by
      have h1 := b.length_eq
      simp only [items, List.length_zipWith] at hl'
      simp only [List.length_cons] at hcount
      have := hf.weight
      omega
    have hu : min 1 Usize.max = 1 := Nat.min_eq_left (by scalar_tac)
    refine keep (body' := none) ?_ .none
    simp only [capTy, capBase, hu, List.take_of_length_le hp]
    have := Rule.entry (P := P) (S := S) (Γ := capScope Γ) (e := e) (ds := ds) (es := es)
      (Es := Es.map capBase) (by rw [List.length_map]; exact a)
      (List.forall₂_map_left_iff.mpr (b.imp fun _ _ => is_part))
    rw [← parts_items (K := K) hl'] at this
    exact this
  | @lookup e es ds Es parts n a b =>
    obtain ⟨v, vs, rfl⟩ : ∃ v vs, weights = v :: vs := by
      cases weights with
      | nil => simp at hl
      | cons v vs => exact ⟨v, vs, rfl⟩
    have hl' : vs.length = (items Γ es Es).length := by simpa using hl
    have hp : parts.length ≤ Usize.max := by
      have h1 := b.length_eq
      simp only [items, List.length_zipWith] at hl'
      simp only [List.length_cons] at hcount
      have := hf.weight
      omega
    refine keep (body' := none) ?_ .none
    have := Rule.lookup (P := P) (S := S) (Γ := capScope Γ) (e := e) (ds := ds) (es := es)
      (Es := Es.map capBase) (n := min n Usize.max) (by rw [List.length_map]; exact a)
      (List.forall₂_map_left_iff.mpr (b.imp fun _ _ => matches_part))
    rw [← parts_items (K := K) hl'] at this
    simp only [capParts, List.zipWith_cons_cons, capHyp, capTy, capBase, List.take_of_length_le hp]
      at this ⊢
    exact this

/-! ## Writing a type down -/

namespace ValidCaps

open Specification

theorem written_number {n : Nat} (h : n ≤ Usize.max) : ∃ u : Usize, u.val = n :=
  ⟨UScalar.ofNatCore n (by scalar_tac), by simp⟩

theorem written_list {l : List Nat} (h : ∀ n ∈ l, n ≤ Usize.max) :
    ∃ us : List Usize, us.map (·.val) = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons n l ih =>
    obtain ⟨us, hus⟩ := ih fun m hm => h m (List.mem_cons_of_mem _ hm)
    obtain ⟨u, hu⟩ := written_number (h n List.mem_cons_self)
    exact ⟨u :: us, by simp [hu, hus]⟩

theorem written_vec {l : List Nat} (hl : l.length ≤ Usize.max) (h : ∀ n ∈ l, n ≤ Usize.max) :
    ∃ us : alloc.vec.Vec Usize, us.val.map (·.val) = l := by
  obtain ⟨us, rfl⟩ := written_list h
  exact ⟨alloc.vec.Vec.from us (by simpa using hl), by rw [alloc.vec.Vec.from_val]⟩

/-- A set of small numbers is written as the sorted list of them. -/
theorem written_set {s : Finset Nat} {N : Nat} (hN : N ≤ Usize.max) (h : ∀ d ∈ s, d < N) :
    ∃ us : alloc.vec.Vec Usize, numbersOf us.val = s ∧ Arranging.Ascending us.val := by
  obtain ⟨us, hus⟩ := written_vec (l := (List.range N).filter (· ∈ s))
    (by
      have := List.length_filter_le (fun x => decide (x ∈ s)) (List.range N)
      rw [List.length_range] at this
      omega)
    (by
      intro n hn
      have := List.mem_range.mp (List.mem_of_mem_filter hn)
      omega)
  refine ⟨us, ?_, ?_⟩
  · unfold numbersOf
    rw [hus]
    ext d
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun hd => hd.2, fun hd => ⟨h d hd, hd⟩⟩
  · have hp : (us.val.map (·.val)).Pairwise (· < ·) := by
      rw [hus]
      exact List.pairwise_lt_range.filter _
    exact List.pairwise_map.mp hp

theorem unit_of {F u : Nat} (h : P.unit F u ≠ none) :
    ∃ scales, P.families[F]? = some scales ∧ u < scales.length := by
  unfold Program.unit at h
  cases hF : P.families[F]? with
  | none => simp [hF] at h
  | some scales =>
    refine ⟨scales, rfl, ?_⟩
    by_contra hu
    simp [hF, List.getElem?_eq_none (Nat.le_of_not_lt hu)] at h

theorem written_root (hf : Fine P S K W) {Γ : Scope} (hΓ : ScopeFine P K W Γ) {count : Nat}
    (hc : ∀ d D, Γ.definition = some d → P.definitions[d]? = some D → D.parameters.length = count)
    {r : Root} (h : RootIn P Γ r) : ∃ r', writtenRoot count r' = r := by
  cases r with
  | self => exact ⟨.Own, rfl⟩
  | parameter x =>
    obtain ⟨f, D, h1, h2, h3⟩ := h
    have h4 := hc f D h1 h2
    have h5 := hf.fields D (List.mem_of_getElem? h2)
    obtain ⟨u, hu⟩ := written_number (n := x) (by omega)
    refine ⟨.Field u, ?_⟩
    unfold writtenRoot
    simp only
    rw [ite_eq_left (by omega), hu]
  | result x =>
    obtain ⟨f, D, h1, h2, h3⟩ := h
    have h4 := hc f D h1 h2
    have h5 := hf.fields D (List.mem_of_getElem? h2)
    obtain ⟨u, hu⟩ := written_number (n := count + x) (by omega)
    refine ⟨.Field u, ?_⟩
    unfold writtenRoot
    simp only
    rw [ite_eq_right (by omega), hu, Nat.add_sub_cancel_left]
  | binder k =>
    have h1 := hΓ.count
    replace h : k < Γ.binders.length := h
    obtain ⟨u, hu⟩ := written_number (n := k) (by omega)
    exact ⟨.Variable u, by simp [writtenRoot, hu]⟩

theorem written_measure (hf : Fine P S K W) {Γ : Scope} (hΓ : ScopeFine P K W Γ) {count : Nat}
    (hc : ∀ d D, Γ.definition = some d → P.definitions[d]? = some D → D.parameters.length = count)
    {m : MeasureType} (hm : MeasureIn P Γ m)
    (hl : ∀ π ds, m.origin = .one π ds → LabelsFine π.labels) :
    ∃ m', writtenMeasure count m' = m := by
  obtain ⟨F, U, o⟩ := m
  obtain ⟨⟨u, hu⟩, hU, ho⟩ := hm
  obtain ⟨scales, hF, -⟩ := unit_of (hU u hu)
  have h1 := hf.families
  have h2 : F < P.families.length := (List.getElem?_eq_some_iff.mp hF).1
  obtain ⟨F', hF'⟩ := written_number (n := F) (by omega)
  obtain ⟨U', hU', -⟩ := written_set (s := U) (N := scales.length)
    (hf.units _ (List.mem_of_getElem? hF)) (by
      intro d hd
      obtain ⟨scales', h3, h4⟩ := unit_of (hU d hd)
      simp only at h3
      rw [hF] at h3
      cases h3
      exact h4)
  have horigin : ∃ o', writtenOrigin count o' = o := by
    cases o with
    | none => exact ⟨.None, rfl⟩
    | several => exact ⟨.Several, rfl⟩
    | one π ds =>
      obtain ⟨h3, -, h4⟩ := ho
      obtain ⟨r, hr⟩ := written_root hf hΓ hc h3
      obtain ⟨h5, h6⟩ := hl π ds rfl
      obtain ⟨ls, hls⟩ := written_vec h5 h6
      obtain ⟨ds', hds, -⟩ := written_set (s := ds) hf.definitions (by
        intro d hd
        obtain ⟨⟨v, xs, hx, y, hy, rfl⟩, -⟩ := h4 d hd
        exact hf.declarers _ _ _ hx y hy)
      refine ⟨.By ⟨r, ls, ds'⟩, ?_⟩
      simp only [writtenOrigin, writtenPath, hr, hls, hds]
  obtain ⟨o', rfl⟩ := horigin
  exact ⟨⟨F', U', o'⟩, by simp only [writtenMeasure, hF', hU']⟩

theorem written_key (hf : Fine P S K W) {parts : List KeyPart} (h : KeyIn P parts) :
    ∃ ps : List ir.program.KeyPart, ps.map writtenPart = parts := by
  obtain ⟨h, -⟩ := h
  induction parts with
  | nil => exact ⟨[], rfl⟩
  | cons part parts ih =>
    obtain ⟨ps, rfl⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hk : ∃ k, writtenKey k = part.kind := by
      cases hp : part.kind with
      | boolean => exact ⟨.Boolean, rfl⟩
      | scalar k =>
        cases k with
        | number => exact ⟨.Number, rfl⟩
        | ratio => exact ⟨.Ratio, rfl⟩
        | text => exact ⟨.Text, rfl⟩
        | date => exact ⟨.Date, rfl⟩
        | time => exact ⟨.Time, rfl⟩
      | family F =>
        have h1 := h part List.mem_cons_self F hp
        have h2 := hf.families
        obtain ⟨u, hu⟩ := written_number (n := F) (by omega)
        exact ⟨.Measure u, by simp [writtenKey, hu]⟩
    obtain ⟨k, hk⟩ := hk
    exact ⟨⟨k, part.range⟩ :: ps, by simp [writtenPart, hk]⟩

theorem written_base (hf : Fine P S K W) {Γ : Scope} (hΓ : ScopeFine P K W Γ) {count : Nat}
    (hc : ∀ d D, Γ.definition = some d → P.definitions[d]? = some D → D.parameters.length = count)
    {E : Base} (hE : BaseFine E) (hw : BaseIn P Γ E) :
    ∃ b, writtenBase count b = E ∧ Arranging.TypeArranged ⟨none, b⟩ := by
  cases E with
  | boolean => exact ⟨.Boolean, rfl, trivial⟩
  | scalar k =>
    cases k with
    | number => exact ⟨.Number, rfl, trivial⟩
    | ratio => exact ⟨.Ratio, rfl, trivial⟩
    | text => exact ⟨.Text, rfl, trivial⟩
    | date => exact ⟨.Date, rfl, trivial⟩
    | time => exact ⟨.Time, rfl, trivial⟩
  | measure m =>
    obtain ⟨m', rfl⟩ := written_measure hf hΓ hc hw fun π ds => hE.labels m π ds rfl
    exact ⟨.Measure m', rfl, trivial⟩
  | range R =>
    cases R with
    | scalar k =>
      cases k with
      | number => exact ⟨.Range .Number, rfl, trivial⟩
      | ratio => exact ⟨.Range .Ratio, rfl, trivial⟩
      | text => exact absurd rfl hw
      | date => exact ⟨.Range .Date, rfl, trivial⟩
      | time => exact ⟨.Range .Time, rfl, trivial⟩
    | measure m =>
      obtain ⟨m', rfl⟩ := written_measure hf hΓ hc hw fun π ds => hE.labels m π ds rfl
      exact ⟨.Range (.Measure m'), rfl, trivial⟩
  | inst ds =>
    obtain ⟨us, rfl, ha⟩ := written_set hf.definitions hw.2
    exact ⟨.Instance us, rfl, ha⟩
  | row d =>
    have h1 := hΓ.definition d hw
    have h2 := hf.definitions
    obtain ⟨u, rfl⟩ := written_number (n := d) (by omega)
    exact ⟨.Row u, rfl, trivial⟩
  | index ds parts n =>
    obtain ⟨h1, h2⟩ := hE.index ds parts n rfl
    obtain ⟨us, rfl, ha⟩ := written_set hf.definitions hw.1.2
    obtain ⟨ps, rfl⟩ := written_key hf hw.2
    obtain ⟨u, rfl⟩ := written_number h2
    refine ⟨.Index ⟨u, us, alloc.vec.Vec.from ps (by simpa using h1)⟩, ?_, ha⟩
    simp only [writtenBase, alloc.vec.Vec.from_val]

end ValidCaps

open Specification in
/-- A well-formed type that is fine is written as a type, which is arranged. A base at a time: sets of
definitions and of units as the sorted lists of them, whose numbers are positions in the lists of the
program; a root as its number, a result after the parameters; labels, keys and lengths as they are. The
ends of a range have an order, so they are not texts. The definition of a row is that of the scope, and
a family of a measure has units. -/
theorem written_of (hf : Fine P S K W) {Γ : Scope} (hΓ : ScopeFine P K W Γ) {count : Nat}
    (hc : ∀ d D, Γ.definition = some d → P.definitions[d]? = some D → D.parameters.length = count)
    {T : Ty} (hT : TyFine T) (hw : WellFormed P Γ T) :
    ∃ ty, writtenType count ty = T ∧ Arranging.TypeArranged ty := by
  obtain ⟨b, hb, ha⟩ := written_base hf hΓ hc hT.base hw
  cases T with
  | item E =>
    simp only [Ty.base] at hb
    exact ⟨⟨none, b⟩, by simp only [writtenType, hb], ha⟩
  | list E n =>
    simp only [Ty.base] at hb
    obtain ⟨u, rfl⟩ := written_number (hT.length E n rfl)
    exact ⟨⟨some u, b⟩, by simp only [writtenType, hb], ha⟩

end Lemma.Proofs.Valid
