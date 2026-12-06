module
public import Proofs.QueryRank

/-! Part Fin of the finite world (`sim_plan.md` section F), the reduction: in a ranked world
(`RankedWorld`, part R) every read goes from a good place to a good place strictly below it in the
well-founded order `μ`, so the places reached from a good place are finitely many as soon as every
good place reads finitely many places (`finBranch`). The outcomes, elements and keys of the reached
places are then finite when every good place has finitely many instances, lists and elements.

What remains is `finBranch` itself for the widening and the accepting world: that every good place
reads finitely many places and has finitely many instances, lists and elements. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

/-- Every good place reads finitely many places, and has finitely many elements, instances and
lists. -/
def finBranch (w : World) (A : Annotations) : Prop :=
  ∀ π, GoodP w A π →
    {ρ | MayRead' w π ρ}.Finite ∧ {t | ElemFrom w π t}.Finite ∧
      {j | MayOut w π (.val (.inst j))}.Finite ∧ {ts | MayOut w π (.val (.list ts))}.Finite

/-- A chain of reads from `π` is `π` itself or starts with a read of `π`. -/
theorem fin_reaches_head {w : World} {π ρ : Place} (h : Reaches w π ρ) :
    ρ = π ∨ ∃ ρ₁, MayRead' w π ρ₁ ∧ Reaches w ρ₁ ρ := by
  induction h with
  | here => exact Or.inl rfl
  | read _ hr ih =>
    rcases ih with rfl | ⟨ρ₁, h₁, hc⟩
    · exact Or.inr ⟨_, hr, .here⟩
    · exact Or.inr ⟨ρ₁, h₁, .read hc hr⟩

/-- The places reached from a good place are good. -/
theorem fin_reaches_good {w : World} {A : Annotations} (hR : RankedWorld w A) {π ρ : Place}
    (hg : GoodP w A π) (h : Reaches w π ρ) : GoodP w A ρ := by
  induction h with
  | here => exact hg
  | read _ hr ih => exact (hR.read ih hr).1

/-- In a ranked world in which every good place reads finitely many places, a good place reaches
finitely many places: by well-founded induction on `μ`. -/
theorem fin_reach_of_branch {w : World} {A : Annotations} (hR : RankedWorld w A)
    (hB : ∀ π, GoodP w A π → {ρ | MayRead' w π ρ}.Finite) :
    ∀ π, GoodP w A π → {ρ | Reaches w π ρ}.Finite := by
  intro π
  induction π using (InvImage.wf (μ w A) wellFounded_lt).induction with
  | _ π ih =>
    intro hg
    have hU : {ρ | Reaches w π ρ} ⊆
        {π} ∪ ⋃ ρ₁ ∈ {ρ | MayRead' w π ρ}, {ρ | Reaches w ρ₁ ρ} := by
      intro ρ hρ
      rcases fin_reaches_head hρ with rfl | ⟨ρ₁, h₁, hc⟩
      · exact Or.inl rfl
      · exact Or.inr (Set.mem_biUnion h₁ hc)
    refine Set.Finite.subset (Set.Finite.union (Set.finite_singleton π) ?_) hU
    refine Set.Finite.biUnion (hB π hg) fun ρ₁ h₁ => ?_
    have hlt := hR.read hg h₁
    exact ih ρ₁ hlt.2 hlt.1

/-- The key of the `given` of a place, if it is one. -/
def finGivenKey (ρ : Place) : Key :=
  match ρ.expr with
  | .given l _ => ρ.frame.keyOf l
  | _ => []

/-- The keys of the `given`s among finitely many places are finitely many. -/
theorem fin_keys_of_reach {w : World} {π : Place} (h : {ρ | Reaches w π ρ}.Finite) :
    {k | ∃ ρ Φ l fb, Reaches w π ρ ∧ ρ = ⟨Φ, .given l fb⟩ ∧ k = Φ.keyOf l}.Finite := by
  refine Set.Finite.subset (h.image finGivenKey) ?_
  rintro k ⟨ρ, Φ, l, fb, hr, rfl, rfl⟩
  exact ⟨_, hr, rfl⟩

/-- The five finiteness statements of Fin, for a good place of a ranked world with `finBranch`. -/
theorem fin_all_of_branch {w : World} {A : Annotations} (hR : RankedWorld w A)
    (hB : finBranch w A) {π : Place} (hg : GoodP w A π) :
    {ρ | Reaches w π ρ}.Finite ∧
    (∀ ρ, Reaches w π ρ → {j | MayOut w ρ (.val (.inst j))}.Finite) ∧
    (∀ ρ, Reaches w π ρ → {t | ElemFrom w ρ t}.Finite) ∧
    (∀ ρ, Reaches w π ρ → {ts | MayOut w ρ (.val (.list ts))}.Finite) ∧
    {k | ∃ ρ Φ l fb, Reaches w π ρ ∧ ρ = ⟨Φ, .given l fb⟩ ∧ k = Φ.keyOf l}.Finite := by
  have hr := fin_reach_of_branch hR (fun ρ h => (hB ρ h).1) π hg
  refine ⟨hr, fun ρ h => ?_, fun ρ h => ?_, fun ρ h => ?_, fin_keys_of_reach hr⟩
  · exact (hB ρ (fin_reaches_good hR hg h)).2.2.1
  · exact (hB ρ (fin_reaches_good hR hg h)).2.1
  · exact (hB ρ (fin_reaches_good hR hg h)).2.2.2

/-- Fin for the widening world, from `finBranch` of it. -/
theorem fin_widening_of_branch {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {e : Entry} (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hB : finBranch (c.widening A L) A) :
    {ρ | Reaches (c.widening A L) e.place ρ}.Finite ∧
    (∀ ρ, Reaches (c.widening A L) e.place ρ →
      {j | MayOut (c.widening A L) ρ (.val (.inst j))}.Finite) ∧
    (∀ ρ, Reaches (c.widening A L) e.place ρ → {t | ElemFrom (c.widening A L) ρ t}.Finite) ∧
    (∀ ρ, Reaches (c.widening A L) e.place ρ →
      {ts | MayOut (c.widening A L) ρ (.val (.list ts))}.Finite) ∧
    {k | ∃ ρ Φ l fb, Reaches (c.widening A L) e.place ρ ∧ ρ = ⟨Φ, .given l fb⟩ ∧
      k = Φ.keyOf l}.Finite :=
  fin_all_of_branch (ranked_widening hS _) hB (answer_good_widening hS _ hT e he)

/-- Fin for the accepting world, from `finBranch` of it. -/
theorem fin_accepting_of_branch {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {e : Entry} (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hB : finBranch (c.accepting A L) A) :
    {ρ | Reaches (c.accepting A L) e.place ρ}.Finite ∧
    (∀ ρ, Reaches (c.accepting A L) e.place ρ →
      {j | MayOut (c.accepting A L) ρ (.val (.inst j))}.Finite) ∧
    (∀ ρ, Reaches (c.accepting A L) e.place ρ → {t | ElemFrom (c.accepting A L) ρ t}.Finite) ∧
    (∀ ρ, Reaches (c.accepting A L) e.place ρ →
      {ts | MayOut (c.accepting A L) ρ (.val (.list ts))}.Finite) ∧
    {k | ∃ ρ Φ l fb, Reaches (c.accepting A L) e.place ρ ∧ ρ = ⟨Φ, .given l fb⟩ ∧
      k = Φ.keyOf l}.Finite :=
  fin_all_of_branch (ranked_accepting hS _) hB (answer_good_accepting hS _ hT e he)

end Rank

end QueryDepthW

end Lemma.Ir
