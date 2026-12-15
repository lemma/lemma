module
public import Proofs.Room.SuppliedSites
public import Proofs.Room.O1Frames
public import Proofs.QueryOutcomeChainFrames

/-! The concrete prefixes used by the supplied-read catalogue. Intake bounds the total number
of positive row positions. A positive row already contains its entire parent key, so only
applications need to be added to these starting points and the program root. -/

@[expose] public section

namespace Lemma.Ir.Room.SuppliedSites

open Classical BoundProof OutcomeChain

/-- All positive endpoints of the row lists in the request. -/
def positiveRows (rows : List (Key × Nat)) : List Key :=
  rows.flatMap fun p => (List.range p.2).map fun i => p.1 ++ [.position (i+1)]

theorem positiveRows_length (rows : List (Key × Nat)) :
    (positiveRows rows).length = (rows.map Prod.snd).sum := by
  simp [positiveRows, List.length_flatMap]

theorem mem_positiveRows {rows : List (Key × Nat)} {k : Key} {n i : Nat}
    (hk : (k,n) ∈ rows) (hi : i < n) : k ++ [.position (i+1)] ∈ positiveRows rows :=
  List.mem_flatMap.mpr ⟨(k,n), hk, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩

/-- Each row endpoint may be used for a definition whose rows can be requested. -/
noncomputable def concreteSeeds (P : Program) (A : Annotations) (rows : List (Key × Nat))
    (d : Nat) : List Key :=
  (if d = P.root then [[]] else []) ++ (if P.RequestRows A d then positiveRows rows else [])

noncomputable def concreteKeys (P : Program) (A : Annotations) (rows : List (Key × Nat)) :=
  applications P A (concreteSeeds P A rows) P.definitions.length

theorem appsTo_filter_length (q : Nat) (os : List (Expr × Nat × Bool × Ann)) :
    (appsTo q os).length = (os.filter (isApplyOf q)).length := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rcases o with ⟨e, rest⟩
    simp only [appsTo] at ih ⊢
    cases e <;> simp only [List.filterMap_cons, isApplyOf, List.filter_cons, ih] <;> try rfl
    split <;> simp_all

theorem siteApps_eq_keysApply {P : Program} {A : Annotations} {d : Nat} {D : Definition}
    (hd : P.definitions[d]? = some D) (q : Nat) :
    siteApps P A d q = (keysApply A d D q).length := by
  unfold siteApps
  rw [hd]
  change ((D.occs A d 0).filterMap _).count q = _
  refine (appsTo_length q (D.occs A d 0)).symm.trans ?_
  rw [appsTo_filter_length, keysApply_length A d D q 0]
  simp [Definition.occs, List.filter_flatMap, List.length_flatMap]

theorem concreteKeys_length {P : Program} {A : Annotations} {N : Nat} (hsc : Scoped P A)
    {rows : List (Key × Nat)} (hn : (rows.map Prod.snd).sum ≤ N) (d : Nat) :
    (concreteKeys P A rows d).length ≤ P.framesOf A N d := by
  let F := P.framesOf A N
  have bound (g : Nat) : siteChildren P.definitions.length (siteApps P A) F g ≤
      (P.definitions.zipIdx.map fun p => ((p.1.roots A p.2).map fun r =>
        ((Expr.occ (F p.2) r.2 r.1).filter (isApplyOf g)).map (·.2.1)).flatten.sum).sum := by
    unfold siteChildren
    rw [sum_range_zipIdx P.definitions _ (fun D p => (keysApply A p D g).length * F p)
      (fun p hp => by rw [siteApps_eq_keysApply (List.getElem?_eq_getElem hp)])]
    apply List.sum_le_sum
    intro x _
    rw [Nat.mul_comm]
    exact keysApply_frames_le A x.2 x.1 g _
  suffices ∀ k g, (applications P A (concreteSeeds P A rows) k g).length ≤ F g from this _ _
  intro k
  induction k with
  | zero => intro g; exact Nat.zero_le _
  | succ k ih =>
    intro g
    rw [applications, List.length_append]
    have h := (children_length P A false ih g).trans (bound g)
    change _ ≤ P.framesOf A N g
    rw [framesOf_eq hsc]
    unfold stepFrames
    have hs : (concreteSeeds P A rows g).length ≤
        (if g = P.root then 1 else 0) + (if P.RequestRows A g then 2 * N else 0) := by
      unfold concreteSeeds
      rw [List.length_append]
      split_ifs <;> simp only [List.length_cons, List.length_nil, positiveRows_length] <;> omega
    dsimp only [F] at h
    omega

end Lemma.Ir.Room.SuppliedSites
