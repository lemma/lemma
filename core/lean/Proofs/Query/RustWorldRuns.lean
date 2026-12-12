module
public import Proofs.QueryDemandRunLoop

/-! Part C9a of goal 5, continued: the bound `K` on the classes that a run meets, and the places
that `ensure` puts on its stack in a run are finitely many.

The table of a run (`Run`) holds no two roots of one class: `ins` adds a root only when no root of
its key is in it. Each root in it is a root (`GoodMet`) of a definition `dd` that a member of the
program declares a list of (`RootDefs`, finite), with at least one row and at most
`World.rowLimit`: the root is met at a state of the loop of a good place, below its path
(`meets_props`). Two roots of one definition, with as many rows, both reached or neither, are of one
class (`oneClass_iff`). So a table of a run has at most `2 * rowLimit * |RootDefs|` roots
(**`run_length_le`**). No premise is new: what the run asks for is good and of a region, as for
`run_good`.

With that, the tables of a run are finitely many (**`run_tables_finite`**): a table with one more
root is the table of a shorter one with a root met by the loop of a place it asks for, or by the
global walk, and those are finitely many (`meets_finite`, `globalRoot_finite`). So the places on the stack of `ensure` over the whole run, the
places asked for and their canonical places, are finitely many (**`stack_finite`**). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Demand

open Ren FramesSitedProof QueryDepthW QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The definitions of the roots -/

/-- The definitions that a member of the program declares a list of instances or rows of. -/
def RootDefs (w : World) : Set Nat :=
  {dd | ∃ D ∈ w.ctx.prog.definitions, ∃ m ∈ D.members,
    m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)}

theorem rootDefs_finite (w : World) : (RootDefs w).Finite := by
  have hsub : RootDefs w ⊆ ⋃ D ∈ {D | D ∈ w.ctx.prog.definitions}, ⋃ m ∈ {m | m ∈ D.members},
      ({dd | m.ty = .list (.inst {dd})} ∪ {dd | m.ty = .list (.row dd)}) := by
    rintro dd ⟨D, hD, m, hm, h⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_union]
    exact ⟨D, hD, m, hm, h⟩
  refine Set.Finite.subset ?_ hsub
  refine (List.finite_toSet _).biUnion fun D _ => (List.finite_toSet _).biUnion fun m _ => ?_
  refine Set.Finite.union (Set.Subsingleton.finite ?_) (Set.Subsingleton.finite ?_)
  · intro a ha b hb
    have := ha.symm.trans hb
    simp only [Ty.list.injEq, Elem.inst.injEq, Finset.singleton_inj] at this
    exact this
  · intro a ha b hb
    have := ha.symm.trans hb
    simp only [Ty.list.injEq, Elem.row.injEq] at this
    exact this

/-- The definition of a root is one of `RootDefs`. -/
theorem isRoot_defs {R : Key} {dd : Nat} (h : IsRoot w R dd) : dd ∈ RootDefs w := by
  obtain ⟨Φ, l, D, m, -, -, hD, hm, hty, -⟩ := h
  exact ⟨D, List.mem_of_getElem? hD, m, List.mem_of_find?_eq_some hm, hty⟩

/-- A root has a row: its last parts are a label and the position `0`. -/
theorem isRoot_rows_one {R : Key} {dd : Nat} (h : IsRoot w R dd) : 1 ≤ Key.rows R := by
  obtain ⟨Φ, l, D, m, rfl, -⟩ := h
  have : Φ.keyOf l ++ [.position 0] = Φ.instance.path ++ [.label l, .position 0] := by
    simp [Frame.keyOf]
  rw [this, QueryDepthW.Rank.finC_rows_row]
  omega

/-! ## The tables of a run -/

/-- No two roots of the table are of one key. -/
theorem ins_distinct {T : List Key} (h : T.Pairwise (fun x y => ¬ SameKey w x y)) (R : Key) :
    (ins w T R).Pairwise (fun x y => ¬ SameKey w x y) := by
  unfold ins
  split
  · exact h
  · rename_i hn
    rw [List.pairwise_append]
    refine ⟨h, List.pairwise_singleton _ _, fun x hx y hy hs => ?_⟩
    have : y = R := by simpa using hy
    subst this
    exact hn ⟨x, hx, sameKey_symm hs⟩

/-- The loop ends at one place (as `loop_done_unique` of `RustWorldCanon.lean`, without the Rust). -/
theorem loop_end_same {T : List Key} {s s1 s2 : Nat} {ρ c1 c2 : Place}
    (h1 : Loop w T s ρ s1 c1) (hn1 : ∀ n, RootAt (Place.path c1) n → n ≤ s1)
    (h2 : Loop w T s ρ s2 c2) (hn2 : ∀ n, RootAt (Place.path c2) n → n ≤ s2) : c1 = c2 := by
  induction h1 with
  | refl =>
    cases h2 with
    | refl => rfl
    | step hf _ _ _ _ =>
      have := hn1 _ hf.1
      have := hf.2.1
      omega
  | step hf _ _ _ _ ih =>
    cases h2 with
    | refl =>
      have := hn2 _ hf.1
      have := hf.2.1
      omega
    | step hf' _ _ _ h2' =>
      have e := FirstRoot.unique hf hf'
      subst e
      exact ih hn1 h2'

theorem done_same {T : List Key} {ρ c1 c2 : Place} (h1 : Done w T ρ c1) (h2 : Done w T ρ c2) :
    c1 = c2 := by
  obtain ⟨s1, l1, n1⟩ := h1
  obtain ⟨s2, l2, n2⟩ := h2
  exact loop_end_same l1 n1 l2 n2

section Runs

variable {Ask : List Key → Place → Prop}

theorem run_distinct {T : List Key} (h : Run w Ask T) :
    T.Pairwise (fun x y => ¬ SameKey w x y) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | meet _ _ _ _ ih => exact ins_distinct ih _
  | global _ _ _ _ _ _ _ _ _ ih => exact ins_distinct ih _

variable (E : Env w A L)
  (hAsk : ∀ T, GoodMet w T → ∀ ρ, Ask T ρ → GoodP w A ρ ∧ HoldF (Region w) ρ.frame)

include E hAsk

theorem run_goodMet {T : List Key} (h : Run w Ask T) : GoodMet w T :=
  run_good E (fun T hG ρ hρ => (hAsk T hG ρ hρ).2) h

/-- The root that the loop of a place asked for meets is met from the place (`Meets`). -/
theorem run_meets {T : List Key} (hT : Run w Ask T) {ρ π : Place} {s n : Nat} (hρ : Ask T ρ)
    (hl : Loop w T 0 ρ s π) (hf : FirstRoot (Place.path π) s n) :
    Meets w (firstMet w T) 0 ρ ((Place.path π).take n) := by
  have hG := run_goodMet E hAsk hT
  have hch := firstMet_choice E (goodMet_roots hG)
  exact (state_good E hG hch hl (hAsk T hG ρ hρ).2 hf).2.2.2

/-- **Every root of a table of a run has at most `World.rowLimit` rows.** -/
theorem run_rows {T : List Key} (h : Run w Ask T) : ∀ R ∈ T, Key.rows R ≤ w.rowLimit := by
  induction h with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | @meet T ρ π s n hT hρ hl hf ih =>
    intro x hx
    have hx' : x ∈ T ∨ x = (Place.path π).take n := by
      unfold ins at hx
      split at hx
      · exact Or.inl hx
      · simpa using hx
    rcases hx' with hx' | rfl
    · exact ih x hx'
    · have hG := run_goodMet E hAsk hT
      have hch := firstMet_choice E (goodMet_roots hG)
      have hm := run_meets E hAsk hT hρ hl hf
      exact (meets_props E hch hm).2.2.trans (finC_good_rows (hAsk T hG ρ hρ).1)
  | @global T ρ c f κ i rs n hT _ _ _ hi hs hn _ _ ih =>
    intro x hx
    have hx' : x ∈ T ∨ x = κ.take n := by
      unfold ins at hx
      split at hx
      · exact Or.inl hx
      · simpa using hx
    rcases hx' with hx' | rfl
    · exact ih x hx'
    · exact (globalRoot_good E hi hs hn).2.2

/-- The class key of a root: its definition, its rows, whether it is reached. -/
noncomputable def classOf (w : World) (R : Key) : Nat × Nat × Bool :=
  ((w.ctx.evidence.site (zeroToOne R)).getD 0, Key.rows R,
    decide (Ren.Reached w R ((w.ctx.evidence.site (zeroToOne R)).getD 0)))

/-- **The bound `K` on the classes a run meets**: a table of a run has at most
`2 * rowLimit * |RootDefs|` roots. -/
theorem run_length_le {T : List Key} (h : Run w Ask T) :
    T.length ≤ 2 * w.rowLimit * (rootDefs_finite w).toFinset.card := by
  have hG := run_goodMet E hAsk h
  have hd := run_distinct h
  have hr := run_rows E hAsk h
  have hsite : ∀ x ∈ T, ∃ dd, w.ctx.evidence.site (zeroToOne x) = some dd ∧ IsRoot w x dd := by
    intro x hx
    obtain ⟨dd, hR⟩ := (hG x hx).1
    exact ⟨dd, isRoot_site E hR, hR⟩
  have hinj : (T.map (classOf w)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hd
    intro x y hx hy hn he
    apply hn
    obtain ⟨dx, hsx, -⟩ := hsite x hx
    obtain ⟨dy, hsy, -⟩ := hsite y hy
    simp only [classOf, hsx, hsy, Option.getD_some, Prod.mk.injEq, decide_eq_decide] at he
    obtain ⟨rfl, hrows, hre⟩ := he
    refine ⟨hsx.trans hsy.symm, hrows, fun d hd' => ?_⟩
    rw [hsx] at hd'
    cases hd'
    exact hre
  have hsub : (T.map (classOf w)).toFinset ⊆
      (rootDefs_finite w).toFinset ×ˢ (Finset.Icc 1 w.rowLimit ×ˢ (Finset.univ : Finset Bool)) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    obtain ⟨dd, hs, hR⟩ := hsite x hx
    simp only [classOf, hs, Option.getD_some, Finset.mem_product, Set.Finite.mem_toFinset,
      Finset.mem_Icc, Finset.mem_univ, and_true]
    exact ⟨isRoot_defs hR, isRoot_rows_one hR, hr x hx⟩
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hinj, List.length_map] at hc
  simp only [Finset.card_product, Nat.card_Icc, Finset.card_univ, Fintype.card_bool] at hc
  calc T.length ≤ (rootDefs_finite w).toFinset.card * ((w.rowLimit + 1 - 1) * 2) := hc
    _ = 2 * w.rowLimit * (rootDefs_finite w).toFinset.card := by
      rw [Nat.add_sub_cancel]; ring

/-- A table of a run with `k + 1` roots is the table of a shorter one with a root that the loop of
a place it asks for meets, or a root that the global walk meets. -/
theorem run_succ {T' : List Key} (h : Run w Ask T') : ∀ k, T'.length = k + 1 →
    ∃ T ρ R, Run w Ask T ∧ T.length ≤ k ∧ Ask T ρ ∧
      (Meets w (firstMet w T) 0 ρ R ∨ GlobalRoot w R) ∧ T' = ins w T R := by
  induction h with
  | nil => intro k hk; simp at hk
  | @meet T ρ π s n hT hρ hl hf ih =>
    intro k hk
    by_cases hin : InT w T ((Place.path π).take n)
    · have e : ins w T ((Place.path π).take n) = T := by unfold ins; simp [hin]
      rw [e] at hk ⊢
      exact ih k hk
    · have e : ins w T ((Place.path π).take n) = T ++ [(Place.path π).take n] := by
        unfold ins; simp [hin]
      have hl' : T.length = k := by rw [e] at hk; simpa using hk
      exact ⟨T, ρ, _, hT, hl'.le, hρ, Or.inl (run_meets E hAsk hT hρ hl hf), rfl⟩
  | @global T ρ c f κ i rs n hT hρ _ _ hi hs hn _ _ ih =>
    intro k hk
    by_cases hin : InT w T (κ.take n)
    · have e : ins w T (κ.take n) = T := by unfold ins; simp [hin]
      rw [e] at hk ⊢
      exact ih k hk
    · have e : ins w T (κ.take n) = T ++ [κ.take n] := by
        unfold ins; simp [hin]
      have hl' : T.length = k := by rw [e] at hk; simpa using hk
      exact ⟨T, ρ, _, hT, hl'.le, hρ, Or.inr ⟨κ, i, rs, n, hi, hs, hn, rfl⟩, rfl⟩

/-- **The tables of a run are finitely many**, when it asks for finitely many places under each. -/
theorem run_tables_finite (hfin : ∀ T, GoodMet w T → {ρ | Ask T ρ}.Finite) :
    {T | Run w Ask T}.Finite := by
  have hS : ∀ k, {T | Run w Ask T ∧ T.length ≤ k}.Finite := by
    intro k
    induction k with
    | zero =>
      refine (Set.finite_singleton []).subset ?_
      rintro T ⟨-, hl⟩
      simpa using hl
    | succ k ih =>
      refine ((ih.union (ih.biUnion fun T hT => (hfin T (run_goodMet E hAsk hT.1)).biUnion
        fun ρ _ => (meets_finite (w := w) (ch := firstMet w T) (Place.path ρ).length 0 ρ (by omega)).image
          (ins w T))).union (ih.biUnion fun T _ => (globalRoot_finite E).image (ins w T))).subset ?_
      rintro T' ⟨hT', hl⟩
      rcases Nat.lt_or_ge T'.length (k + 1) with hlt | hge
      · exact Or.inl (Or.inl ⟨hT', by omega⟩)
      · obtain ⟨T, ρ, R, hT, hTl, hρ, hm | hm, rfl⟩ := run_succ E hAsk hT' k (by omega)
        · refine Or.inl (Or.inr (Set.mem_biUnion (x := T) ⟨hT, hTl⟩ (Set.mem_biUnion (x := ρ) hρ ?_)))
          exact ⟨R, hm, rfl⟩
        · exact Or.inr (Set.mem_biUnion (x := T) ⟨hT, hTl⟩ ⟨R, hm, rfl⟩)
  refine (hS (2 * w.rowLimit * (rootDefs_finite w).toFinset.card)).subset ?_
  intro T hT
  exact ⟨hT, run_length_le E hAsk hT⟩

/-- The places on the stack of `ensure` under a table: a place asked for, or the canonical place of
one (`advance` asks for it when it is not the place). -/
def OnStack (w : World) (Ask : List Key → Place → Prop) (T : List Key) (σ : Place) : Prop :=
  Ask T σ ∨ ∃ ρ, Ask T ρ ∧ Done w T ρ σ

/-- **The places on the stack of `ensure` over a run are finitely many.** -/
theorem stack_finite (hfin : ∀ T, GoodMet w T → {ρ | Ask T ρ}.Finite) :
    {σ | ∃ T, Run w Ask T ∧ OnStack w Ask T σ}.Finite := by
  refine ((run_tables_finite E hAsk hfin).biUnion fun T hT =>
    (hfin T (run_goodMet E hAsk hT)).union ((hfin T (run_goodMet E hAsk hT)).biUnion
      fun ρ _ => Set.Subsingleton.finite (s := {σ | Done w T ρ σ})
        fun a ha b hb => done_same ha hb)).subset ?_
  rintro σ ⟨T, hT, hσ⟩
  refine Set.mem_biUnion (x := T) hT ?_
  rcases hσ with hσ | ⟨ρ, hρ, hd⟩
  · exact Or.inl hσ
  · exact Or.inr (Set.mem_biUnion (x := ρ) hρ hd)

end Runs

/-! ## `query` -/

section Query

variable {c : Ctx} {es : List Entry} {e : Entry}

/-- What the run of `query` asks for is good and of a region, and finitely many places. -/
theorem asked_query (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) :
    (∀ T, GoodMet (c.widening A L) T → ∀ ρ, Asked (c.widening A L) T e.place ρ →
      GoodP (c.widening A L) A ρ ∧ HoldF (Region (c.widening A L)) ρ.frame) ∧
    (∀ T, GoodMet (c.widening A L) T → {ρ | Asked (c.widening A L) T e.place ρ}.Finite) := by
  have E := env_widening hS
  have hg : GoodP (c.widening A L) A e.place := answer_good_widening hS _ hT e he
  have hF := entry_region_widening hS hT he
  refine ⟨fun T hG ρ hρ => ?_, fun T hG => ?_⟩
  · have hch := firstMet_choice E (goodMet_roots hG)
    have hD := asked_demRaw E hG hg hF hρ
    exact ⟨demRaw_good E hch hg hD, (demRaw_metGood E hG hch hg hF hD).1⟩
  · have hch := firstMet_choice E (goodMet_roots hG)
    exact (demRaw_finite E hch hg).subset fun ρ hρ => asked_demRaw E hG hg hF hρ

/-- **`K` for `query`**: a table of the run of an entry has at most `2 * rowLimit * |RootDefs|`
roots. -/
theorem run_length_query (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {T : List Key}
    (h : Run (c.widening A L) (fun T ρ => Asked (c.widening A L) T e.place ρ) T) :
    T.length ≤ 2 * (c.widening A L).rowLimit * (rootDefs_finite (c.widening A L)).toFinset.card :=
  run_length_le (env_widening hS) (asked_query hS hT he).1 h

/-- **The places on the stack of `ensure` over the run of an entry of `query` are finitely many.** -/
theorem stack_finite_query (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) :
    {σ | ∃ T, Run (c.widening A L) (fun T ρ => Asked (c.widening A L) T e.place ρ) T ∧
      OnStack (c.widening A L) (fun T ρ => Asked (c.widening A L) T e.place ρ) T σ}.Finite :=
  stack_finite (env_widening hS) (asked_query hS hT he).1 (asked_query hS hT he).2

end Query

end Demand

end Lemma.Ir
