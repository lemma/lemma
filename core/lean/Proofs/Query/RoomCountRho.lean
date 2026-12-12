module
public import Proofs.Query.RoomCountWalk

/-! Layer 9 of the room (route B), the field `sup` of `PlaceCounts`: **the rows on a site are
within `rho`** (`Room.lean`, `rhoF`, `rho`, `rhoU`).

`rhoStep` follows the edges of `Site`: an application keeps the rows of its scope (a definition
whose occurrences apply `g`), a row adds one (a `given` member of rows of `g`), capped at `N + 1`.
Along a site key, an application goes to a definition with a smaller number (`Program.dnum`,
`Acyclic`), so `k` steps of `rhoF` follow a key as far as `(k + dnum g) / (D + 1)` rows: the fuel
`depthFuel = (N + 1) * (D + 1)` reaches `N + 1` rows. So a site of `g` with `r` rows has
`min N r ≤ rho g` (`site_rho`), and `rho g ≤ rhoU` for a definition with a unit table
(`rho_le_rhoU`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room

/-- An element of a list is at most the maximum of the list. -/
theorem le_foldr_max' {x : Nat} {l : List Nat} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

/-- The term of the definition `p` is at most a step of the rows. -/
theorem le_rhoStep {P : Program} {A : Annotations} {N : Nat} {val : Nat → Nat} {g : Nat}
    {p : Definition × Nat} (hp : p ∈ P.definitions.zipIdx) :
    max (if (p.1.occs A p.2 0).any (fun o => match o.1 with
          | .apply f _ _ => decide (f = g)
          | _ => false) then val p.2 else 0)
      (if 0 < rowMembers P p.2 g then min (val p.2 + 1) (N + 1) else 0) ≤
      rhoStep P A N val g :=
  le_foldr_max' (List.mem_map_of_mem hp)

/-- An application of `g` in the definition `d` keeps the rows of `d`. -/
theorem rhoStep_app {P : Program} {A : Annotations} {N : Nat} {val : Nat → Nat} {d g : Nat}
    (h : P.Applies A d g) : val d ≤ rhoStep P A N val g := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  unfold Program.applications at ha
  obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp ha
  obtain ⟨o, ho, hoa⟩ := List.mem_filterMap.mp hx
  have key : ∃ f n args, o.1 = .apply f n args ∧ a.2.1 = f ∧ a.1 = p.2 := by
    split at hoa
    · rename_i f n args heq
      simp only [Option.some.injEq] at hoa
      subst hoa
      exact ⟨f, n, args, heq, rfl, rfl⟩
    · cases hoa
  obtain ⟨f, n, args, ho1, hf, hpd⟩ := key
  have := le_rhoStep (A := A) (N := N) (val := val) (g := a.2.1) hp
  split_ifs at this with hc hc2
  · rw [hpd]
    exact le_trans (le_max_left _ _) this
  · rw [hpd]
    exact le_trans (le_max_left _ _) this
  · exact absurd (List.any_eq_true.mpr ⟨o, ho, by simp [ho1, hf]⟩) hc
  · exact absurd (List.any_eq_true.mpr ⟨o, ho, by simp [ho1, hf]⟩) hc

/-- A `given` member of rows of `g` in the definition `d` adds a row to the rows of `d`. -/
theorem rhoStep_row {P : Program} {A : Annotations} {N : Nat} {val : Nat → Nat} {d g l : Nat}
    {D : Definition} {m : MemberDecl} (hD : P.definitions[d]? = some D) (hm : D.member l = some m)
    (hg : m.expr.IsGiven) (ht : m.ty = .list (.inst {g}) ∨ m.ty = .list (.row g)) :
    min (val d + 1) (N + 1) ≤ rhoStep P A N val g := by
  have hp : (D, d) ∈ P.definitions.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hD
  have hpos : 0 < rowMembers P d g := by
    unfold rowMembers
    rw [hD]
    simp only
    refine List.length_pos_of_mem (a := m) (List.mem_filter.mpr ⟨?_, ?_⟩)
    · exact List.mem_of_find?_eq_some hm
    · exact decide_eq_true ⟨hg, ht⟩
  have := le_rhoStep (A := A) (N := N) (val := val) (g := g) hp
  simp only [hpos, ↓reduceIte] at this
  exact le_trans (le_max_right _ _) this

/-- **The rows on a site of `g` that `k` steps of `rhoF` follow.** -/
theorem site_rhoF {P : Program} {A : Annotations} {N : Nat} (hsh : Shaped P A) (hsc : Scoped P A)
    {q : Key} {g : Nat} (h : Site P (Evidence.ofPlan P A) q g) :
    ∀ k, min (N + 1) (min (Key.rows q) ((k + P.dnum A g) / (P.definitions.length + 1))) ≤
      rhoF P A N k g := by
  have hD : ∀ d, P.dnum A d ≤ P.definitions.length := QueryDepthW.Rank.finC_dnum_le P A
  have hz : ∀ d, (0 + P.dnum A d) / (P.definitions.length + 1) = 0 := fun d =>
    Nat.div_eq_of_lt (by have := hD d; omega)
  induction h with
  | root =>
    intro k
    simp [Key.rows, Key.rowsRev]
  | @app p d n f args hs ha ih =>
    intro k
    cases k with
    | zero => rw [hz]; simp
    | succ k =>
      obtain ⟨l, hl⟩ := ha
      obtain ⟨f', args', he, happ⟩ := QueryDepthW.Rank.finC_applies hsh hl
      simp only [Expr.apply.injEq] at he
      obtain ⟨rfl, -, -⟩ := he
      have hlt := Program.dnum_lt hsc happ
      have h1 := ih k
      have h2 : rhoF P A N k d ≤ rhoF P A N (k + 1) f := rhoStep_app happ
      have h3 : (k + 1 + P.dnum A f) / (P.definitions.length + 1) ≤
          (k + P.dnum A d) / (P.definitions.length + 1) := Nat.div_le_div_right (by omega)
      rw [QueryDepthW.Rank.finC_rows_app]
      omega
  | @row p d l f j D m hs hDd hm hg ht hj ih =>
    intro k
    cases k with
    | zero => rw [hz]; simp
    | succ k =>
      have h1 := ih k
      have h2 : min (rhoF P A N k d + 1) (N + 1) ≤ rhoF P A N (k + 1) f :=
        rhoStep_row hDd hm hg ht
      have h3 : (k + 1 + P.dnum A f) / (P.definitions.length + 1) ≤
          (k + P.dnum A d) / (P.definitions.length + 1) + 1 := by
        rw [← Nat.add_div_right _ (Nat.succ_pos _)]
        exact Nat.div_le_div_right (by have := hD f; omega)
      rw [QueryDepthW.Rank.finC_rows_row]
      omega

/-- **A site of `g` with `r` rows has `min N r ≤ rho g`.** -/
theorem site_rho {P : Program} {A : Annotations} {N : Nat} (hsh : Shaped P A) (hsc : Scoped P A)
    {q : Key} {g : Nat} (h : Site P (Evidence.ofPlan P A) q g) :
    min N (Key.rows q) ≤ rho P A N g := by
  have h1 := site_rhoF (N := N) hsh hsc h (depthFuel P N)
  have h2 : N + 1 ≤ (depthFuel P N + P.dnum A g) / (P.definitions.length + 1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]
    unfold depthFuel
    exact Nat.le_add_right _ _
  unfold rho
  omega

/-- **The rows of a definition with a unit table are at most `rhoU`.** -/
theorem rho_le_rhoU {P : Program} {A : Annotations} {N dd : Nat} {D : Definition}
    (hD : P.definitions[dd]? = some D) (ht : 0 < (D.tables.map (·.rows.length)).sum) :
    rho P A N dd ≤ rhoU P A N := by
  have hdd : dd < P.definitions.length := by
    rcases Nat.lt_or_ge dd P.definitions.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hD
      cases hD
  have := le_foldr_max' (List.mem_map_of_mem (f := fun d =>
    match P.definitions[d]? with
    | some D => if 0 < (D.tables.map (·.rows.length)).sum then rho P A N d else 0
    | none => 0) (List.mem_range.mpr hdd))
  simp only [hD, ht, ↓reduceIte] at this
  exact this

/-- A definition with the size of a unit has a unit table with a row. -/
theorem size_tables {D : Definition} {m u : Nat} {e : Expr} (h : D.size m u = some e) :
    0 < (D.tables.map (·.rows.length)).sum := by
  unfold Definition.size at h
  obtain ⟨t, ht, hr⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨row, hrow, -⟩ := Option.map_eq_some_iff.mp hr
  have htm := List.mem_of_find?_eq_some ht
  have hrm := List.mem_of_find?_eq_some hrow
  have h1 : 0 < t.rows.length := List.length_pos_of_mem hrm
  have h2 : t.rows.length ≤ (D.tables.map (·.rows.length)).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem htm)
  omega

/-- `Kd` grows with the rows. -/
theorem kd_mono (P : Program) {r s : Nat} (h : r ≤ s) : Kd P r ≤ Kd P s := by
  unfold Kd
  have := Nat.mul_le_mul_right P.definitions.length (Nat.add_le_add_right h 1)
  omega

end Lemma.Link.RoomCount
