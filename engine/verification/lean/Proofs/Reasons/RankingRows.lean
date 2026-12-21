module
public import Proofs.Plan.ReportsSpots
public import Proofs.Plan.Pl2Roots
public import Proofs.Reasons.RankingAddRust
public import Proofs.Reasons.ScopeSpot
public import Proofs.Reasons.ScopeRows
public import Proofs.Reasons.TypingSizeSpot
@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

open Classical
theorem Agg.congr {fs : List (List Nat × Bool)} {F S F' S' : List Nat → Prop} (h : Agg fs F S)
    (hF : ∀ ns, F ns ↔ F' ns) (hS : ∀ ns, S ns ↔ S' ns) : Agg fs F' S' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, fun g hg => ⟨(hF _).mp (h2 g hg).1, (h2 g hg).2.trans (hS _)⟩,
    fun ns hns => h3 ns ((hF _).mpr hns), fun ns hns => (hF _).mp (h4 ns ((hS _).mpr hns))⟩

theorem secondaryAt_failsAt {P : Program} {A : Annotations} {Γ : Scope} {e : Expr} {a : Ann}
    {ns : List Nat} (h : Ranked.SecondaryAt P A Γ e a ns) : Ranked.FailsAt P A Γ e a ns := by
  rcases h with ⟨h0, c, n, hw, hin, -⟩ | ⟨h, -⟩
  · exact ⟨h0, c, n, hw, hin⟩
  · exact h

/-- The row predicates of the failures, for a row of the unit. -/
def RowF (P : Program) (A : Annotations) (dl ml ul : Nat) (paths : Bool) (rw : UnitRow)
    (ns : List Nat) : Prop :=
  paths = true ∧ Ranked.FailsAt P A ⟨dl, []⟩ rw.size (A.size dl ml ul) ns

def RowS (P : Program) (A : Annotations) (dl ml ul : Nat) (paths : Bool) (rw : UnitRow)
    (ns : List Nat) : Prop :=
  paths = true ∧ Ranked.SecondaryAt P A ⟨dl, []⟩ rw.size (A.size dl ml ul) ns

/-- One row joins the failures found. -/
theorem rr_row_join {P : Program} {A : Annotations} {dl ml ul : Nat} {paths : Bool} {rw : UnitRow}
    {fs fsr : List (List Nat × Bool)} {F S : List Nat → Prop} (h : Agg fs F S)
    (hr : paths = true → RankOut P A dl rw.size (A.size dl ml ul) fsr) (hnr : paths = false → fsr = []) :
    Agg (addFound fs fsr) (fun ns => F ns ∨ RowF P A dl ml ul paths rw ns)
      (fun ns => S ns ∨ RowS P A dl ml ul paths rw ns) := by
  have h1 := addFound_agg h fsr
  refine h1.congr (fun ns => ?_) (fun ns => ?_)
  · apply or_congr_right
    unfold RowF
    by_cases hp : paths = true
    · obtain ⟨-, hm, hc⟩ := hr hp
      simp only [hp, true_and]
      constructor
      · rintro ⟨g, hg, rfl⟩; exact (hm g hg).1
      · intro hf; obtain ⟨b, hb⟩ := hc ns hf; exact ⟨_, hb, rfl⟩
    · have : paths = false := by simpa using hp
      simp [this, hnr this]
  · apply or_congr_right
    unfold RowS
    by_cases hp : paths = true
    · obtain ⟨-, hm, hc⟩ := hr hp
      simp only [hp, true_and]
      constructor
      · rintro ⟨g, hg, rfl, hb⟩; exact ((hm g hg).2.mp hb)
      · intro hs
        obtain ⟨b, hb⟩ := hc ns (secondaryAt_failsAt hs)
        exact ⟨_, hb, rfl, ((hm _ hb).2.mpr hs)⟩
    · have : paths = false := by simpa using hp
      simp [this, hnr this]

/-- The path of a failure is a path of the evidence. -/
theorem rr_walk_follow {P : Program} :
    ∀ (ns : List Nat) (c : Scope × List (Nat × Nat)) (n : Expr × Ann) (c' : Scope × List (Nat × Nat))
      (n' : Expr × Ann), Walk P.RankStep ns c n c' n' → SC.follow SC.annKids ns n.2 = some n'.2
  | [], c, n, c', n', h => by obtain ⟨rfl, rfl⟩ := h; rfl
  | i :: ns, c, n, c', n', h => by
    obtain ⟨c1, n1, hs, hw⟩ := h
    have := rr_walk_follow ns c1 n1 c' n' hw
    simp only [SC.follow, SC.annKids, hs.2.1, Option.bind_some]
    exact this

theorem rr_failsAt_follow {P : Program} {A : Annotations} {Γ : Scope} {e : Expr} {a : Ann}
    {ns : List Nat} (h : Ranked.FailsAt P A Γ e a ns) : (SC.follow SC.annKids ns a).isSome := by
  obtain ⟨-, c, n, hw, -⟩ := h
  rw [rr_walk_follow ns _ _ _ _ hw]
  rfl

/-- A row contributes a path once. The flag is the disjunction of its
secondary causes over all rows that have already been visited. -/
def RankRows (P : Program) (A : Annotations) (D : Definition) (dl ml ul : Nat)
    (paths : Bool) (rows : Slice RowCursor) (k : Nat) (fs : List (List Nat × Bool)) :=
  Agg fs (fun ns => RowsEx D rows k (fun _ rw => RowF P A dl ml ul paths rw ns))
    (fun ns => RowsEx D rows k (fun _ rw => RowS P A dl ml ul paths rw ns))

namespace RankRows

variable {P : Program} {A : Annotations} {D : Definition} {dl ml ul k : Nat}
    {paths : Bool} {rows : Slice RowCursor} {fs : List (List Nat × Bool)}

theorem start : RankRows P A D dl ml ul paths rows 0 [] := by
  simp [RankRows,Agg,RowsEx]

theorem step (old : RankRows P A D dl ml ul paths rows k fs)
    {i j : Usize} {t : Table} {rw : UnitRow} (hit : rows.val[k]? = some (i,j))
    (table : D.tables[i.val]? = some t) (row : t.rows[j.val]? = some rw)
    {more : List (List Nat × Bool)}
    (yes : paths = true → RankOut P A dl rw.size (A.size dl ml ul) more)
    (no : paths = false → more = []) :
    RankRows P A D dl ml ul paths rows (k+1) (addFound fs more) := by
  exact (rr_row_join old yes no).congr
    (fun _ => (rowsEx_succ hit table row _).symm)
    (fun _ => (rowsEx_succ hit table row _).symm)

theorem bound (old : RankRows P A D dl ml ul paths rows k fs) :
    fs.length ≤ (A.size dl ml ul).size := by
  apply snrep_length_le
  · rw [List.Nodup,List.pairwise_map]
    exact old.1
  intro f mem
  obtain ⟨_,_,_,_,_,_,_,_,_,_,failed⟩ := (old.2.1 f mem).1
  exact rr_failsAt_follow failed

theorem finish (old : RankRows P A D dl ml ul paths rows rows.val.length fs)
    (pairs : rows.val.map (fun p => (p.1.val,p.2.val)) = rowPairsIn D ml ul) :
    Agg fs (fun ns => ∃ t ∈ D.tables, t.measure = ml ∧
        ∃ rw ∈ t.rows, rw.name = ul ∧ RowF P A dl ml ul paths rw ns)
      (fun ns => ∃ t ∈ D.tables, t.measure = ml ∧
        ∃ rw ∈ t.rows, rw.name = ul ∧ RowS P A dl ml ul paths rw ns) :=
  Agg.congr old (fun _ => (rows_exists_iff pairs _).symm)
    (fun _ => (rows_exists_iff pairs _).symm)

end RankRows
end Lemma.Link
