module
public import Proofs.Cover.Frames

/-! The places that a program can have in an answer are, for each occurrence of an expression, the
places of the frames of its scope; the frames of a scope are a set, with the frames of a list
operator's body made from the elements of its operand. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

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

/-- The parts of an expression with their evidence, whether it is in the body of a list operator,
and the set of frames of its scope: the occurrences of `Expr.children` with their frames. -/
noncomputable def Expr.kids (M : Memo) (S : Finset Frame) (b : Bool) (a : Ann) (e : Expr) :
    List (Expr × Ann × Bool × Finset Frame) :=
  match e.bodyOp? with
  | some _ =>
    match e.parts, a.parts with
    | [l, body], [al, ab] => [(l, al, b, S), (body, ab, true, bodyFrames M e l S)]
    | ps, as => (ps.zip as).map fun p => (p.1, p.2, b, S)
  | none => (e.parts.zip a.parts).map fun p => (p.1, p.2, b, S)

/-- Every occurrence of an expression and of its parts as `Expr.occFuel` has them, each with the set
of frames of its scope. -/
noncomputable def Expr.occS (M : Memo) :
    Nat → Finset Frame → Bool → Ann → Expr → List (Expr × Bool × Ann × Finset Frame)
  | 0, _, _, _, _ => []
  | k + 1, S, b, a, e =>
    (e, b, a, S) :: (Expr.kids M S b a e).flatMap fun c =>
      Expr.occS M k c.2.2.2 c.2.2.1 c.2.1 c.1

theorem kids_map (M : Memo) (S : Finset Frame) (b : Bool) (a : Ann) (e : Expr) :
    (Expr.kids M S b a e).map (fun c => (c.1, c.2.1, c.2.2.1)) =
      Expr.children b a e := by
  rcases hb : e.bodyOp? with _ | bo
  · simp [Expr.kids, Expr.children, hb]
  · simp only [Expr.kids, Expr.children, hb]
    split <;> simp_all

theorem occS_map (M : Memo) : ∀ (k : Nat) (S : Finset Frame) (b : Bool) (a : Ann)
    (e : Expr), (Expr.occS M k S b a e).map (fun n => (n.1, n.2.1, n.2.2.1)) =
      Expr.occFuel k b a e
  | 0, S, b, a, e => by simp [Expr.occS, Expr.occFuel]
  | k + 1, S, b, a, e => by
    rw [Expr.occFuel_succ, ← kids_map M S b a e, List.flatMap_map]
    simp only [Expr.occS, List.map_cons, List.map_flatMap]
    congr 1
    apply List.flatMap_congr
    intro c _
    exact occS_map M k _ _ _ _

/-- The frames of the expression of a member or of a size: the instances `I` of the definition,
with no binders, and the owner. -/
noncomputable def rootFrames (I : Finset Instance) (ow : Option Nat) : Finset Frame :=
  I.image fun i => Frame.mk i [] ow

/-- The occurrences of a root expression with the sets of their frames: the frames are those of the
instances `I`. -/
noncomputable def rootNodes (M : Memo) (I : Finset Instance)
    (ro : Option Nat × Expr × Ann) : List (Expr × Bool × Ann × Finset Frame) :=
  Expr.occS M (SizeOf.sizeOf ro.2.1 + 1) (rootFrames I ro.1) false ro.2.2 ro.2.1

/-- The places of the occurrences of the roots of a program, in the frames of the sets. -/
noncomputable def rootPlaces (P : Program) (A : Annotations) (M : Memo)
    (I : Nat → Finset Instance) : List Place :=
  (P.definitions.zipIdx).flatMap fun p => (p.1.rootsOf A p.2).flatMap fun ro =>
    (rootNodes M (I p.2) ro).flatMap fun n =>
      n.2.2.2.toList.map fun Φ => (⟨Φ, n.1⟩ : Place)

/-- The places of the sizes of the units of the instances. -/
noncomputable def sizeOfPlaces (P : Program) (I : Nat → Finset Instance) : List Place :=
  (P.definitions.zipIdx).flatMap fun p => (I p.2).toList.flatMap fun j =>
    p.1.tables.flatMap fun t => t.rows.map fun r =>
      (⟨j.sizeFrame, .sizeOf t.measure r.name⟩ : Place)

theorem mem_rootPlaces {P : Program} {A : Annotations} {M : Memo}
    {I : Nat → Finset Instance} {π : Place} :
    π ∈ rootPlaces P A M I ↔ ∃ (d : Nat) (D : Definition) (ro : Option Nat × Expr × Ann)
      (n : Expr × Bool × Ann × Finset Frame), P.definitions[d]? = some D ∧
      ro ∈ D.rootsOf A d ∧ n ∈ rootNodes M (I d) ro ∧
      ∃ Φ ∈ n.2.2.2, π = ⟨Φ, n.1⟩ := by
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

end BoundProof

end Lemma.Ir
