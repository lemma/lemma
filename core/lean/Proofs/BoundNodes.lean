module
public import Proofs.BoundFrames

/-! The length bound of the answer (`Program.bound`), the counting: the places that a program can have
in an answer are, for each occurrence of an expression, the places of the frames of its scope; the
frames of a scope are a set, with the frames of a list operator's body made from the elements of
its operand. The number of those places is at most the bound when every set has at most as many
frames as the occurrence says. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

/-- The number of elements of the list that a value holds, or a table read as a list; none for any
other value and for a violation. -/
def lenOf : Option Outcome → Nat
  | some (.val v) => ((v.asList?).map List.length).getD 0
  | _ => 0

/-- The frames of the body of the list operator `op` over the operand `l`, in the frames `S` of the
operator: one for each element of the list that the operand has in a frame of `S`. -/
noncomputable def bodyFrames (M : Memo) (op l : Expr) (S : Finset Frame) : Finset Frame :=
  S.biUnion fun Φ =>
    match M ⟨Φ, l⟩ with
    | some (.val v) =>
      match v.asList? with
      | some ts => (ts.mapIdx fun j t => Φ.extend op t (j + 1)).toFinset
      | none => ∅
    | _ => ∅

theorem card_bodyFrames_le (M : Memo) (op l : Expr) (S : Finset Frame) :
    (bodyFrames M op l S).card ≤ ∑ Φ ∈ S, lenOf (M ⟨Φ, l⟩) := by
  unfold bodyFrames
  refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun Φ _ => ?_)
  unfold lenOf
  cases hM : M ⟨Φ, l⟩ with
  | none => simp
  | some o =>
    cases o with
    | violation S' h => simp
    | val v =>
      cases hv : v.asList? with
      | none => simp [hv]
      | some ts =>
        simp only [hv, Option.map_some, Option.getD_some]
        refine (List.toFinset_card_le _).trans ?_
        simp

/-- The parts of an expression with their evidence, the number of frames, whether it is in the body
of a list operator, and the set of frames of its scope: the occurrences of `Expr.children` with
their frames. -/
noncomputable def Expr.kids (M : Memo) (S : Finset Frame) (F : Nat) (b : Bool) (a : Ann) (e : Expr) :
    List (Expr × Ann × Nat × Bool × Finset Frame) :=
  match e.bodyOp? with
  | some _ =>
    match e.parts, a.parts with
    | [l, body], [al, ab] => [(l, al, F, b, S), (body, ab, al.total + F, true, bodyFrames M e l S)]
    | ps, as => (ps.zip as).map fun p => (p.1, p.2, F, b, S)
  | none => (e.parts.zip a.parts).map fun p => (p.1, p.2, F, b, S)

/-- Every occurrence of an expression and of its parts as `Expr.occFuel` has them, each with the set
of frames of its scope. -/
noncomputable def Expr.occS (M : Memo) :
    Nat → Finset Frame → Nat → Bool → Ann → Expr → List (Expr × Nat × Bool × Ann × Finset Frame)
  | 0, _, _, _, _, _ => []
  | k + 1, S, F, b, a, e =>
    (e, F, b, a, S) :: (Expr.kids M S F b a e).flatMap fun c =>
      Expr.occS M k c.2.2.2.2 c.2.2.1 c.2.2.2.1 c.2.1 c.1

theorem kids_map (M : Memo) (S : Finset Frame) (F : Nat) (b : Bool) (a : Ann) (e : Expr) :
    (Expr.kids M S F b a e).map (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1)) =
      Expr.children F b a e := by
  rcases hb : e.bodyOp? with _ | bo
  · simp [Expr.kids, Expr.children, hb]
  · simp only [Expr.kids, Expr.children, hb]
    split <;> simp_all

theorem occS_map (M : Memo) : ∀ (k : Nat) (S : Finset Frame) (F : Nat) (b : Bool) (a : Ann)
    (e : Expr), (Expr.occS M k S F b a e).map (fun n => (n.1, n.2.1, n.2.2.1, n.2.2.2.1)) =
      Expr.occFuel k F b a e
  | 0, S, F, b, a, e => by simp [Expr.occS, Expr.occFuel]
  | k + 1, S, F, b, a, e => by
    rw [Expr.occFuel_succ, ← kids_map M S F b a e, List.flatMap_map]
    simp only [Expr.occS, List.map_cons, List.map_flatMap]
    congr 1
    apply List.flatMap_congr
    intro c _
    exact occS_map M k _ _ _ _ _

theorem occS_F_map (M : Memo) (k : Nat) (S : Finset Frame) (F : Nat) (b : Bool) (a : Ann)
    (e : Expr) : (Expr.occS M k S F b a e).map (·.2.1) = (Expr.occFuel k F b a e).map (·.2.1) := by
  rw [← occS_map M k S F b a e, List.map_map]
  rfl


/-- The frames of the expression of a member or of a size: the instances `I` of the definition,
with no binders, and the owner. -/
noncomputable def rootFrames (I : Finset Instance) (ow : Option Nat) : Finset Frame :=
  I.image fun i => Frame.mk i [] ow

theorem card_rootFrames (I : Finset Instance) (ow : Option Nat) :
    (rootFrames I ow).card ≤ I.card := Finset.card_image_le

/-- The occurrences of a root expression with the sets of their frames: the frames are those of the
instances `I`, and `F0` is the number of frames that the plan gives them. -/
noncomputable def rootNodes (M : Memo) (I : Finset Instance) (F0 : Nat)
    (ro : Option Nat × Expr × Ann) : List (Expr × Nat × Bool × Ann × Finset Frame) :=
  Expr.occS M (SizeOf.sizeOf ro.2.1 + 1) (rootFrames I ro.1) F0 false ro.2.2 ro.2.1

theorem rootNodes_F (M : Memo) (I : Finset Instance) (F0 : Nat) (ro : Option Nat × Expr × Ann) :
    (rootNodes M I F0 ro).map (·.2.1) = (Expr.occ F0 ro.2.2 ro.2.1).map (·.2.1) :=
  occS_F_map M _ _ _ _ _ _

theorem list_sum_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))


/-- The places of the occurrences of the roots of a program, in the frames of the sets. -/
noncomputable def rootPlaces (P : Program) (A : Annotations) (N : Nat) (M : Memo)
    (I : Nat → Finset Instance) : List Place :=
  (P.definitions.zipIdx).flatMap fun p => (p.1.rootsOf A p.2).flatMap fun ro =>
    (rootNodes M (I p.2) (P.framesOf A N p.2) ro).flatMap fun n =>
      n.2.2.2.2.toList.map fun Φ => (⟨Φ, n.1⟩ : Place)

/-- The places of the sizes of the units of the instances. -/
noncomputable def sizeOfPlaces (P : Program) (I : Nat → Finset Instance) : List Place :=
  (P.definitions.zipIdx).flatMap fun p => (I p.2).toList.flatMap fun j =>
    p.1.tables.flatMap fun t => t.rows.map fun r =>
      (⟨j.sizeFrame, .sizeOf t.measure r.name⟩ : Place)

theorem length_rootPlaces_le (P : Program) (A : Annotations) (N : Nat) (M : Memo)
    (I : Nat → Finset Instance)
    (hn : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
      ∀ n ∈ rootNodes M (I d) (P.framesOf A N d) ro, n.2.2.2.2.card ≤ n.2.1) :
    (rootPlaces P A N M I).length ≤
      ((P.definitions.zipIdx).map fun p =>
        ((p.1.roots A p.2).map fun r =>
          ((Expr.occ (P.framesOf A N p.2) r.2 r.1).map (·.2.1)).sum).sum).sum := by
  unfold rootPlaces
  simp only [List.length_flatMap, List.length_map, Finset.length_toList, Definition.roots,
    List.map_map]
  apply list_sum_le
  rintro ⟨D, i⟩ hi
  have hD : P.definitions[i]? = some D := List.mem_zipIdx_iff_getElem?.mp hi
  apply list_sum_le
  intro ro hro
  simp only [Function.comp_apply]
  rw [← rootNodes_F]
  apply list_sum_le
  intro n hn'
  exact hn i D hD ro hro n hn'

theorem length_sizeOfPlaces_le (P : Program) (A : Annotations) (N : Nat)
    (I : Nat → Finset Instance) (hI : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D →
      (I d).card ≤ P.framesOf A N d) :
    (sizeOfPlaces P I).length ≤
      ((P.definitions.zipIdx).map fun p =>
        P.framesOf A N p.2 * (p.1.tables.map fun t => t.rows.length).sum).sum := by
  unfold sizeOfPlaces
  simp only [List.length_flatMap, List.length_map]
  apply list_sum_le
  rintro ⟨D, i⟩ hi
  have hD : P.definitions[i]? = some D := List.mem_zipIdx_iff_getElem?.mp hi
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, Finset.length_toList]
  exact Nat.mul_le_mul_right _ (hI i D hD)


theorem mem_rootPlaces {P : Program} {A : Annotations} {N : Nat} {M : Memo}
    {I : Nat → Finset Instance} {π : Place} :
    π ∈ rootPlaces P A N M I ↔ ∃ (d : Nat) (D : Definition) (ro : Option Nat × Expr × Ann)
      (n : Expr × Nat × Bool × Ann × Finset Frame), P.definitions[d]? = some D ∧
      ro ∈ D.rootsOf A d ∧ n ∈ rootNodes M (I d) (P.framesOf A N d) ro ∧
      ∃ Φ ∈ n.2.2.2.2, π = ⟨Φ, n.1⟩ := by
  unfold rootPlaces
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨D, d⟩, hD, ro, hro, n, hn, Φ, hΦ, rfl⟩
    exact ⟨d, D, ro, n, hD, hro, hn, Φ, hΦ, rfl⟩
  · rintro ⟨d, D, ro, n, hD, hro, hn, Φ, hΦ, rfl⟩
    exact ⟨⟨D, d⟩, hD, ro, hro, n, hn, Φ, hΦ, rfl⟩

theorem mem_sizeOfPlaces {P : Program} {I : Nat → Finset Instance} {π : Place} :
    π ∈ sizeOfPlaces P I ↔ ∃ (d : Nat) (D : Definition) (j : Instance) (t : Table) (r : UnitRow),
      P.definitions[d]? = some D ∧ j ∈ I d ∧ t ∈ D.tables ∧ r ∈ t.rows ∧
      π = ⟨j.sizeFrame, .sizeOf t.measure r.name⟩ := by
  unfold sizeOfPlaces
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨D, d⟩, hD, j, hj, t, ht, r, hr, rfl⟩
    exact ⟨d, D, j, t, r, hD, hj, ht, hr, rfl⟩
  · rintro ⟨d, D, j, t, r, hD, hj, ht, hr, rfl⟩
    exact ⟨⟨D, d⟩, hD, j, hj, t, ht, r, hr, rfl⟩

/-- The counting: when every place of a set is, for some occurrence, in a frame of its scope's set,
or is the place of a size in an instance, and every scope has at most as many frames as its
occurrence says, the set has at most as many places as the bound. -/
theorem card_le_bound (P : Program) (A : Annotations) (N : Nat) (M : Memo)
    (I : Nat → Finset Instance) (X : Finset Place)
    (hI : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D →
      (I d).card ≤ P.framesOf A N d)
    (hn : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
      ∀ n ∈ rootNodes M (I d) (P.framesOf A N d) ro, n.2.2.2.2.card ≤ n.2.1)
    (hX : ∀ π ∈ X, π ∈ rootPlaces P A N M I ∨ π ∈ sizeOfPlaces P I) :
    X.card ≤ P.bound A N := by
  have hsub : X ⊆ (rootPlaces P A N M I ++ sizeOfPlaces P I).toFinset := by
    intro π hπ
    rw [List.mem_toFinset, List.mem_append]
    exact hX π hπ
  refine (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans ?_)
  rw [List.length_append]
  exact Nat.add_le_add (length_rootPlaces_le P A N M I hn) (length_sizeOfPlaces_le P A N I hI)

/-- The entries of an answer, as places, are as many as the bound when each is covered. -/
theorem entries_le_bound (P : Program) (A : Annotations) (N : Nat) (M : Memo)
    (I : Nat → Finset Instance) (es : List Entry) (hnd : (es.map (·.place)).Nodup)
    (hI : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D →
      (I d).card ≤ P.framesOf A N d)
    (hn : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
      ∀ n ∈ rootNodes M (I d) (P.framesOf A N d) ro, n.2.2.2.2.card ≤ n.2.1)
    (hX : ∀ e ∈ es, e.place ∈ rootPlaces P A N M I ∨ e.place ∈ sizeOfPlaces P I) :
    es.length ≤ P.bound A N := by
  have h := card_le_bound P A N M I (es.map (·.place)).toFinset hI hn (by
    intro π hπ
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hπ)
    exact hX e he)
  rwa [List.toFinset_card_of_nodup hnd, List.length_map] at h

end BoundProof

end Lemma.Ir
