module
public import Proofs.QueryDemandRun

/-! The run of `World::ensure` (part B3d, items 3 and 4): a model of the table `classes` and of the
loop of `World::canonicalize`, and what the run computes.

The model follows `world.rs`:

- `classes` is a list of roots in the order inserted; `class_root` inserts the root met when no
  root of its key is in it (`ins`, `KeyTable::insert` keeps the first value at a key) and gives the
  first root of the list with its key (`firstMet`);
- the loop of `canonicalize` goes from `(start, cur)` to the next state: the first root after
  `start` (`first_root`), at a site (`class_root`), whose class is in the table after `class_root`,
  is swapped for its representative when that differs, the place below it (`all_below`), and
  `start` moves to the end of the representative (`Loop`); it ends when no root is after `start`
  (`Done`); a run that stops in it (`Err` of `root_reached`) starts again from `start = 0` later;
- the places that `ensure` asks for (`Asked`): the entry, the places of the walk to a root that the
  loop meets (`root_reached`, `walk`), and the places that the record of the canonical place of a
  place asked for demands (`compute`); the canonical place itself is computed, not canonicalized
  (`self.canon[c] = Some(c)`); for `must`, the places its rules need from the canonical places of
  the places on its stack (`AskedMust`);
- a run is the sequence of the roots `class_root` met (`Run`).

Proven, for every table of a run (`run_query`, `run_must`): it is a table the run keeps
(`GoodMet`), so `firstMet` is a `ClassChoice` and the premises `RepsOK`, `RepsFixed` hold on the
roots met; every place asked for is a place of `DemRaw` (or of `MustDem`) under the representatives of
the table, and every canonical place computed one of `DemCanon` (or of the canonical places of
`MustDem`), its own canonical place; and the panics of the loop are unreachable: the root met is at
a site (`class_root`), a root (`IsRoot`), reached in the widening world (`class_root`), and the
place is below it (`all_below`). The tables only grow, and what a table gives stays under a larger
one (`loop_ins`, `done_ins`, `asked_ins`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Demand

open Ren FramesSitedProof QueryDepthW QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The table `classes` -/

/-- The class of the root is in the table. -/
def InT (w : World) (T : List Key) (R : Key) : Prop := ∃ x ∈ T, SameKey w R x

/-- The table after `class_root` meets `R`: the first value inserted at a key stays. -/
noncomputable def ins (w : World) (T : List Key) (R : Key) : List Key :=
  if InT w T R then T else T ++ [R]

theorem inT_ins_self (T : List Key) (R : Key) : InT w (ins w T R) R := by
  unfold ins
  split
  · assumption
  · exact ⟨R, by simp, sameKey_refl R⟩

theorem inT_ins {T : List Key} {R y : Key} (hy : InT w T y) : InT w (ins w T R) y := by
  unfold ins
  split
  · exact hy
  · obtain ⟨x, hx, hk⟩ := hy
    exact ⟨x, List.mem_append_left _ hx, hk⟩

theorem find_append {T T' : List Key} {y x : Key}
    (h : T.find? (fun z => decide (SameKey w y z)) = some x) :
    (T ++ T').find? (fun z => decide (SameKey w y z)) = some x := by
  rw [List.find?_append, h]
  rfl

theorem find_ins {T : List Key} {R y x : Key}
    (h : T.find? (fun z => decide (SameKey w y z)) = some x) :
    (ins w T R).find? (fun z => decide (SameKey w y z)) = some x := by
  unfold ins
  split
  · exact h
  · exact find_append h

/-- **A larger table keeps the representatives of the classes in it.** -/
theorem firstMet_ins {T : List Key} {R y : Key} (hy : InT w T y) :
    firstMet w (ins w T R) y = firstMet w T y :=
  firstMet_find (find_ins (firstMet_met hy))

theorem next_congr {ch ch' : Key → Key} {R : Key} {π : Place} (h : ch' R = ch R) :
    next ch' R π = next ch R π := by
  unfold next
  rw [h]

/-- **Inserting a root that can be met keeps a table the run keeps.** -/
theorem goodMet_ins {T : List Key} (hG : GoodMet w T) {R : Key} {dd : Nat} (hR : IsRoot w R dd)
    (hok : RootsOK w R) (hfx : ∀ n, RootAt R n → n < R.length →
      T.find? (fun y => decide (SameKey w (R.take n) y)) = some (R.take n)) :
    GoodMet w (ins w T R) := by
  unfold ins
  split
  · exact hG
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨h1, h2, h3⟩ := hG x hx
      exact ⟨h1, h2, fun n hn hlt => find_append (h3 n hn hlt)⟩
    · have : x = R := by simpa using hx
      subst this
      exact ⟨⟨dd, hR⟩, hok, fun n hn hlt => find_append (hfx n hn hlt)⟩

/-! ## The loop of `canonicalize` -/

/-- The loop of `World::canonicalize` from the state `(s, π)` (`start`, `cur`) to the state
`(s', π')`: at each step, the first root after `start` (`first_root`) is at a site (`class_root`),
its class is in the table, the place is below it when its representative differs (`all_below`), it
is swapped for it, and `start` moves to the end of the representative. -/
inductive Loop (w : World) (T : List Key) : Nat → Place → Nat → Place → Prop where
  | refl {s : Nat} {π : Place} : Loop w T s π s π
  | step {s n s' : Nat} {π π' : Place} (hf : FirstRoot (Place.path π) s n)
      (hs : Sited w ((Place.path π).take n)) (hin : InT w T ((Place.path π).take n))
      (hb : firstMet w T ((Place.path π).take n) ≠ (Place.path π).take n →
        oP (Below ((Place.path π).take n) ((Place.path π).take n)) π)
      (h : Loop w T (firstMet w T ((Place.path π).take n)).length
        (next (firstMet w T) ((Place.path π).take n) π) s' π') :
      Loop w T s π s' π'

/-- `canonicalize` of `ρ` ends at `c`: no root is after `start` (`first_root` gives `None`). -/
def Done (w : World) (T : List Key) (ρ c : Place) : Prop :=
  ∃ s, Loop w T 0 ρ s c ∧ ∀ n, RootAt (Place.path c) n → n ≤ s

/-- The places that `ensure`, from the entry `π₀`, asks for: the entry; a place on the walk to the
root that the loop meets (`root_reached`); a place that the record of the canonical place of a place
asked for demands (`compute`); the canonical place of a global read of the canonical place of a
place asked for (`close` records it: `Machine::globals` follows the places of the `Globals` of the
`given`, the canonical places of its global reads). -/
inductive Asked (w : World) (T : List Key) (π₀ : Place) : Place → Prop where
  | entry : Asked w T π₀ π₀
  | walk {ρ π σ : Place} {s n : Nat} (hρ : Asked w T π₀ ρ) (hl : Loop w T 0 ρ s π)
      (hf : FirstRoot (Place.path π) s n) (hw : WalkDem w (ToRoot ((Place.path π).take n)) σ) :
      Asked w T π₀ σ
  | demand {ρ c σ : Place} (hρ : Asked w T π₀ ρ) (hd : Done w T ρ c) (hq : Demands w c σ) :
      Asked w T π₀ σ
  | global {ρ c τ x : Place} (hρ : Asked w T π₀ ρ) (hd : Done w T ρ c) (hq : OpenRead w c τ)
      (hx : Done w T τ x) : Asked w T π₀ x

/-- The places on the stack of `must` from the entry `π₀`: the entry, and a place that the rules of
the canonical place of one need (`push_needs`). -/
inductive AskedMust (w : World) (T : List Key) (π₀ : Place) : Place → Prop where
  | entry : AskedMust w T π₀ π₀
  | need {ρ c σ : Place} (hρ : AskedMust w T π₀ ρ) (hd : Done w T ρ c) (hn : MustNeeds w c σ) :
      AskedMust w T π₀ σ

/-- The places that `ensure` asks for in a run of `must`: from a place on its stack. -/
def AskedM (w : World) (T : List Key) (π₀ σ : Place) : Prop :=
  ∃ ρ, AskedMust w T π₀ ρ ∧ Asked w T ρ σ

/-- The tables of a run: `class_root` meets the first root after `start` of a state of the loop of a
place asked for (`Ask`), and inserts it (`meet`); or the global walk of the `given` of the canonical
place `c` of a place asked for (`World::global_reads_of`, `canonical_child`) meets a root `R` of an
instance that `AInstanceAt` reaches at a sited key `κ` on the way to a unit that the `given` reads
(`UnitKey`, `ToUnit`), the roots of `κ` shorter than `R` the first of the table with their keys
(the instance is one part below a canonical instance), and inserts it (`global`). -/
inductive Run (w : World) (Ask : List Key → Place → Prop) : List Key → Prop where
  | nil : Run w Ask []
  | meet {T : List Key} {ρ π : Place} {s n : Nat} (hT : Run w Ask T) (hρ : Ask T ρ)
      (hl : Loop w T 0 ρ s π) (hf : FirstRoot (Place.path π) s n) :
      Run w Ask (ins w T ((Place.path π).take n))
  | global {T : List Key} {ρ c : Place} {f : Key × Nat × Nat × Int} {κ : Key} {i : Instance}
      {rs : List Place} {n : Nat} (hT : Run w Ask T) (hρ : Ask T ρ) (hd : Done w T ρ c)
      (hf : UnitKey w c f) (hi : AInstanceAt w κ i rs) (hs : Sited w κ) (hn : RootAt κ n)
      (hu : ToUnit f.1 κ)
      (hfx : ∀ n', RootAt κ n' → n' < n →
        T.find? (fun y => decide (SameKey w (κ.take n') y)) = some (κ.take n')) :
      Run w Ask (ins w T (κ.take n))

/-! ## The roots the global walk meets -/

/-- A root of a sited key that `AInstanceAt` reaches. -/
def GlobalRoot (w : World) (R : Key) : Prop :=
  ∃ κ i rs n, AInstanceAt w κ i rs ∧ Sited w κ ∧ RootAt κ n ∧ R = κ.take n

theorem aInst_path {κ : Key} {i : Instance} {rs : List Place} (h : AInstanceAt w κ i rs) :
    i.path = κ := by
  cases h with
  | root => rfl
  | app _ _ _ hp => exact hp
  | row _ _ _ _ _ _ hp => exact hp

/-- **A root that the global walk meets is a root whose roots are roots, with at most
`World.rowLimit` rows.** -/
theorem globalRoot_good (E : Env w A L) {κ : Key} {i : Instance} {rs : List Place} {n : Nat}
    (hi : AInstanceAt w κ i rs) (hs : Sited w κ) (hn : RootAt κ n) :
    (∃ dd, IsRoot w (κ.take n) dd) ∧ RootsOK w (κ.take n) ∧ Key.rows (κ.take n) ≤ w.rowLimit := by
  have hok : RootsOK w κ := by
    have h := (region_inst (aInst_region E hi hs).1).2.1
    rwa [aInst_path hi] at h
  have hgi := (chain_good E hi hs).1
  have hr : Key.rows i.path ≤ w.rowLimit := by
    cases hgi with
    | mk hr _ => exact hr
  rw [aInst_path hi] at hr
  exact ⟨hok n hn, rootsOK_take hok hn, (rows_le_prefix (List.take_prefix n κ)).trans hr⟩

/-- **The roots the global walk meets are finitely many.** -/
theorem globalRoot_finite (E : Env w A L) : {R | GlobalRoot w R}.Finite := by
  refine ((chains_finite E (finCBound w)).biUnion fun y _ =>
    (Set.finite_range (fun n : Fin (y.1.length + 1) => y.1.take n))).subset ?_
  rintro R ⟨κ, i, rs, n, hi, hs, hn, rfl⟩
  exact Set.mem_biUnion (x := (κ, i, rs))
    ⟨hi, chain_len E hi fun r hr => ((chain_good E hi hs).2.2.2 r hr).1, hs⟩
    ⟨⟨n, Nat.lt_succ_of_le hn.le_length⟩, rfl⟩

theorem walkDem_mono {K K' : Key → Prop} (hK : ∀ k, K k → K' k) {σ : Place}
    (h : WalkDem w K σ) : WalkDem w K' σ := by
  cases h with
  | app hi hk he => exact .app hi (hK _ hk) he
  | list hi hk hD hm hr => exact .list hi (hK _ hk) hD hm hr
  | elem hi hk hD hm hr ht => exact .elem hi (hK _ hk) hD hm hr ht

/-- A key on the way to a root of a key on the way to a unit is on the way to the unit. -/
theorem toUnit_of_toRoot {f κ k : Key} {n : Nat} (hu : ToUnit f κ) (hk : ToRoot (κ.take n) k) :
    ToUnit f k := by
  obtain ⟨q, hq, hm⟩ := hu
  have hk : k <+: κ := hk.trans (List.take_prefix n κ)
  obtain ⟨t, rfl⟩ := hk
  refine ⟨q.take k.length, (List.take_prefix _ q).trans hq, ?_⟩
  have h := List.forall₂_take k.length hm
  rwa [List.take_left] at h

/-- **The walk to a root that the global walk meets is a walk that the `given` demands**: the
root is on the way to the unit, so the places of `class_root`'s walk to it are places of the walk
for the key of the unit (`Demands.unit`). -/
theorem toRoot_demands {c σ : Place} {f : Key × Nat × Nat × Int} {κ : Key} {n : Nat}
    (hf : UnitKey w c f) (hu : ToUnit f.1 κ) (hw : WalkDem w (ToRoot (κ.take n)) σ) :
    Demands w c σ :=
  .unit hf (walkDem_mono (fun _ hk => toUnit_of_toRoot hu hk) hw)

/-! ## Larger tables -/

theorem loop_ins {T : List Key} {R : Key} {s s' : Nat} {π π' : Place} (h : Loop w T s π s' π') :
    Loop w (ins w T R) s π s' π' := by
  induction h with
  | refl => exact .refl
  | step hf hs hin hb _ ih =>
    have he := firstMet_ins (R := R) hin
    refine .step hf hs (inT_ins hin) (by rw [he]; exact hb) ?_
    rw [he, next_congr he]
    exact ih

theorem done_ins {T : List Key} {R : Key} {ρ c : Place} (h : Done w T ρ c) :
    Done w (ins w T R) ρ c :=
  let ⟨s, hl, hn⟩ := h
  ⟨s, loop_ins hl, hn⟩

theorem asked_ins {T : List Key} {R : Key} {π₀ σ : Place} (h : Asked w T π₀ σ) :
    Asked w (ins w T R) π₀ σ := by
  induction h with
  | entry => exact .entry
  | walk _ hl hf hw ih => exact .walk ih (loop_ins hl) hf hw
  | demand _ hd hq ih => exact .demand ih (done_ins hd) hq
  | global _ hd hq hx ih => exact .global ih (done_ins hd) hq (done_ins hx)

theorem askedMust_ins {T : List Key} {R : Key} {π₀ σ : Place} (h : AskedMust w T π₀ σ) :
    AskedMust w (ins w T R) π₀ σ := by
  induction h with
  | entry => exact .entry
  | need _ hd hn ih => exact .need ih (done_ins hd) hn

theorem askedM_ins {T : List Key} {R : Key} {π₀ σ : Place} (h : AskedM w T π₀ σ) :
    AskedM w (ins w T R) π₀ σ :=
  let ⟨ρ, h1, h2⟩ := h
  ⟨ρ, askedMust_ins h1, asked_ins h2⟩

/-! ## The loop keeps the regions -/

/-- The roots of a key up to `s` are the first of the table with their keys. -/
def FixedIn (w : World) (T : List Key) (s : Nat) (k : Key) : Prop :=
  ∀ n, RootAt k n → n ≤ s → T.find? (fun y => decide (SameKey w (k.take n) y)) = some (k.take n)

theorem fixedIn_to {T : List Key} {s : Nat} {k : Key} (h : FixedIn w T s k) :
    FixedTo (firstMet w T) s k :=
  fun n hn hle => firstMet_find (h n hn hle)

theorem fixedIn_zero (T : List Key) (k : Key) : FixedIn w T 0 k := fun _ hn hle => by
  have := hn.1
  omega

/-- After meeting a root whose class is in the table, the roots up to the representative are the
first of the table with their keys. -/
theorem fixedIn_next {T : List Key} (hG : GoodMet w T) {s n : Nat} {π : Place}
    (hf : FirstRoot (Place.path π) s n) (hfx : FixedIn w T s (Place.path π))
    (hin : InT w T ((Place.path π).take n)) :
    FixedIn w T (firstMet w T ((Place.path π).take n)).length
      (Place.path (next (firstMet w T) ((Place.path π).take n) π)) := by
  have hn := hf.1.le_length
  have hfind := firstMet_met hin
  by_cases he : firstMet w T ((Place.path π).take n) = (Place.path π).take n
  · rw [next_self he, he, List.length_take, min_eq_left hn]
    intro n' hr' hle
    by_cases hle' : n' ≤ s
    · exact hfx n' hr' hle'
    by_cases heq : n' = n
    · subst heq
      rw [hfind, he]
    · exact absurd (hf.2.2 n' hr' (by omega)) (by omega)
  · rw [next_swap he, path_rP, swap_one (List.take_prefix _ _), List.length_take,
      min_eq_left hn]
    intro n' hr' hle
    have hr'' := (rootAt_append hle).mp hr'
    rw [List.take_append_of_le_length hle]
    have hx := hG _ (List.mem_of_find?_eq_some hfind)
    rcases Nat.lt_or_ge n' (firstMet w T ((Place.path π).take n)).length with hlt | hge
    · exact hx.2.2 n' hr'' hlt
    · have heq : n' = (firstMet w T ((Place.path π).take n)).length := by omega
      rw [heq, List.take_length]
      have hk0 := List.find?_some hfind
      have hk : SameKey w ((Place.path π).take n) (firstMet w T ((Place.path π).take n)) :=
        of_decide_eq_true hk0
      rw [← sameKey_pred hk]
      exact hfind

/-- **The loop of `canonicalize` keeps the check of the regions and the roots up to `start` the
first of the table; a root that it meets next, or a canonical place that it ends at, is one of
canonicalizing the place it started from.** -/
theorem loop_inv {T : List Key} (E : Env w A L) (hG : GoodMet w T)
    (hch : ClassChoice w (firstMet w T)) {s s' : Nat} {π π' : Place} (h : Loop w T s π s' π') :
    HoldF (Region w) π.frame → FixedIn w T s (Place.path π) →
      HoldF (Region w) π'.frame ∧ FixedIn w T s' (Place.path π') ∧
        (∀ R, Meets w (firstMet w T) s' π' R → Meets w (firstMet w T) s π R) ∧
        (∀ c, Canon w (firstMet w T) s' π' c → Canon w (firstMet w T) s π c) := by
  induction h with
  | refl => exact fun hF hfx => ⟨hF, hfx, fun _ h => h, fun _ h => h⟩
  | @step s n s' π π' hf hs hin hb _ ih =>
    intro hF hfx
    have hg := first_good hF hf (fixedIn_to hfx)
    have hr : firstMet w T ((Place.path π).take n) ≠ (Place.path π).take n →
        ∃ dd, IsRoot w ((Place.path π).take n) dd := fun _ => hg.1
    obtain ⟨h1, h2, h3, h4⟩ := ih (region_next E hG hch hg hb hF) (fixedIn_next hG hf hfx hin)
    exact ⟨h1, h2, fun R hm => Meets.next hf hs hr hb (h3 R hm),
      fun c hc => Canon.swap hf hs hr hb (h4 c hc)⟩

/-- At a state of the loop of a place of a region, the root met next can be met and its shorter
roots are the first of the table with their keys, and the place is of a region. -/
theorem state_good {T : List Key} (E : Env w A L) (hG : GoodMet w T)
    (hch : ClassChoice w (firstMet w T)) {ρ π : Place} {s n : Nat} (hl : Loop w T 0 ρ s π)
    (hF : HoldF (Region w) ρ.frame) (hf : FirstRoot (Place.path π) s n) :
    HoldF (Region w) π.frame ∧ MetGood w (firstMet w T) ((Place.path π).take n) ∧
      (∀ n', RootAt ((Place.path π).take n) n' → n' < ((Place.path π).take n).length →
        T.find? (fun y => decide (SameKey w (((Place.path π).take n).take n') y)) =
          some (((Place.path π).take n).take n')) ∧
      Meets w (firstMet w T) 0 ρ ((Place.path π).take n) := by
  obtain ⟨hFπ, hfx, hm, -⟩ := loop_inv E hG hch hl hF (fixedIn_zero T _)
  have hn := hf.1.le_length
  refine ⟨hFπ, first_good hFπ hf (fixedIn_to hfx), fun n' hn' hlt => ?_,
    hm _ (Meets.here hf (sited_iff.mpr ?_))⟩
  · obtain ⟨hr, hle, he⟩ := rootAt_take hn hn'
    rw [List.length_take, min_eq_left hn] at hlt
    have hs : n' ≤ s := by
      by_contra hc
      have := hf.2.2 n' hr (by omega)
      omega
    rw [he]
    exact hfx n' hr hs
  · obtain ⟨dd, hR⟩ := (first_good hFπ hf (fixedIn_to hfx)).1
    exact ⟨dd, isRoot_site E hR⟩

/-- A place that canonicalizing ends at is its canonical place. -/
theorem done_canon {T : List Key} (E : Env w A L) (hG : GoodMet w T)
    (hch : ClassChoice w (firstMet w T)) {ρ c : Place} (hF : HoldF (Region w) ρ.frame)
    (h : Done w T ρ c) : Canon w (firstMet w T) 0 ρ c := by
  obtain ⟨s, hl, hn⟩ := h
  exact (loop_inv E hG hch hl hF (fixedIn_zero T _)).2.2.2 c (Canon.stop hn)

/-! ## What the run asks for -/

/-- **Every place that `ensure` asks for is one that `query` asks for**, under the representatives
of the table. -/
theorem asked_demRaw {T : List Key} (E : Env w A L) (hG : GoodMet w T) {π₀ : Place}
    (hg : GoodP w A π₀) (hF : HoldF (Region w) π₀.frame) {σ : Place} (h : Asked w T π₀ σ) :
    DemRaw w (firstMet w T) π₀ σ := by
  have hch := firstMet_choice E (goodMet_roots hG)
  induction h with
  | entry => exact .refl
  | walk _ hl hf hw ih =>
    have hFρ := (demRaw_metGood E hG hch hg hF ih).1
    exact .tail ih (Or.inr (Or.inl ⟨_, (state_good E hG hch hl hFρ hf).2.2.2, hw⟩))
  | demand _ hd hq ih =>
    have hFρ := (demRaw_metGood E hG hch hg hF ih).1
    exact .tail ih (Or.inl ⟨_, done_canon E hG hch hFρ hd, hq⟩)
  | global _ hd hq hx ih =>
    have hFρ := (demRaw_metGood E hG hch hg hF ih).1
    have hc := done_canon E hG hch hFρ hd
    have hτ : DemRaw w (firstMet w T) π₀ _ :=
      .tail ih (Or.inl ⟨_, hc, .read (Ren.openRead_mayRead hq)⟩)
    have hFτ := (demRaw_metGood E hG hch hg hF hτ).1
    exact .tail ih (Or.inr (Or.inr ⟨_, _, hc, hq, done_canon E hG hch hFτ hx⟩))

/-- The places on the stack of `must` are on its way, under the representatives of the table. -/
theorem askedMust_chain {T : List Key} (E : Env w A L) (hG : GoodMet w T) {π₀ : Place}
    (hg : GoodP w A π₀) (hF : HoldF (Region w) π₀.frame) {σ : Place}
    (h : AskedMust w T π₀ σ) : Relation.ReflTransGen (MustStep w (firstMet w T)) π₀ σ := by
  have hch := firstMet_choice E (goodMet_roots hG)
  induction h with
  | entry => exact .refl
  | need _ hd hn ih =>
    have hFρ := (mustChain_region E hG hch hg hF ih).2
    exact .tail ih ⟨_, done_canon E hG hch hFρ hd, hn⟩

/-- **Every place that `ensure` asks for in a run of `must` is one that `must` asks for**, under
the representatives of the table. -/
theorem askedM_mustDem {T : List Key} (E : Env w A L) (hG : GoodMet w T) {π₀ : Place}
    (hg : GoodP w A π₀) (hF : HoldF (Region w) π₀.frame) {σ : Place} (h : AskedM w T π₀ σ) :
    MustDem w (firstMet w T) π₀ σ := by
  have hch := firstMet_choice E (goodMet_roots hG)
  obtain ⟨ρ, h1, h2⟩ := h
  have hρ := askedMust_chain E hG hg hF h1
  obtain ⟨hgρ, hFρ⟩ := mustChain_region E hG hch hg hF hρ
  exact ⟨ρ, hρ, asked_demRaw E hG hgρ hFρ h2⟩

/-! ## Runs -/

/-- **Every table of a run is a table the run keeps**, when the places asked for under a table the
run keeps are good and of a region. -/
theorem run_good (E : Env w A L) {Ask : List Key → Place → Prop}
    (hAsk : ∀ T, GoodMet w T → ∀ ρ, Ask T ρ → HoldF (Region w) ρ.frame) {T : List Key}
    (h : Run w Ask T) : GoodMet w T := by
  induction h with
  | nil => exact fun _ h => absurd h (List.not_mem_nil)
  | meet _ hρ hl hf ih =>
    have hch := firstMet_choice E (goodMet_roots ih)
    obtain ⟨-, ⟨⟨dd, hR⟩, hok, -⟩, hfx, -⟩ := state_good E ih hch hl (hAsk _ ih _ hρ) hf
    exact goodMet_ins ih hR hok hfx
  | @global T ρ c f κ i rs n _ _ _ _ hi hs hn _ hfx ih =>
    obtain ⟨⟨dd, hR⟩, hok, -⟩ := globalRoot_good E hi hs hn
    refine goodMet_ins ih hR hok fun n' hr' hlt => ?_
    have hle := hn.le_length
    obtain ⟨hr, -, he⟩ := rootAt_take hle hr'
    rw [List.length_take, min_eq_left hle] at hlt
    rw [he]
    exact hfx n' hr hlt

/-- The panics of the loop at a state of a place asked for, under a table the run keeps: the root
met is at a site (`class_root`), a root, and the place is below it (`all_below`). -/
theorem state_panics {T : List Key} (E : Env w A L) (hG : GoodMet w T) {ρ π : Place} {s n : Nat}
    (hF : HoldF (Region w) ρ.frame) (hl : Loop w T 0 ρ s π) (hf : FirstRoot (Place.path π) s n) :
    (∃ d, w.ctx.evidence.site (zeroToOne ((Place.path π).take n)) = some d) ∧
      (∃ dd, IsRoot w ((Place.path π).take n) dd) ∧
      oP (Below ((Place.path π).take n) ((Place.path π).take n)) π := by
  have hch := firstMet_choice E (goodMet_roots hG)
  obtain ⟨hFπ, ⟨⟨dd, hR⟩, -⟩, -, -⟩ := state_good E hG hch hl hF hf
  exact ⟨⟨dd, isRoot_site E hR⟩, ⟨dd, hR⟩, region_frame hFπ hf.1⟩

variable {c : Ctx} {es : List Entry} {e : Entry}

/-- **The run of `query`** (one entry, the widening world): every table of the run is a table the
run keeps, its representatives are a `ClassChoice` with the premises on the roots met; every place
asked for is of `DemRaw` and every canonical place computed of `DemCanon`, its own canonical place;
at every state of the loop of a place asked for the root met is at a site, a root, reached, and the
place is below it. -/
theorem run_query (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {T : List Key} (hR : Run (c.widening A L) (fun T ρ => Asked (c.widening A L) T e.place ρ) T) :
    GoodMet (c.widening A L) T ∧ ClassChoice (c.widening A L) (firstMet (c.widening A L) T) ∧
      RepsOK (c.widening A L) (firstMet (c.widening A L) T)
        (MetBy (c.widening A L) (firstMet (c.widening A L) T) e.place) ∧
      RepsFixed (c.widening A L) (firstMet (c.widening A L) T)
        (MetBy (c.widening A L) (firstMet (c.widening A L) T) e.place) ∧
      (∀ σ, Asked (c.widening A L) T e.place σ →
        DemRaw (c.widening A L) (firstMet (c.widening A L) T) e.place σ) ∧
      (∀ ρ c', Asked (c.widening A L) T e.place ρ → Done (c.widening A L) T ρ c' →
        DemCanon (c.widening A L) (firstMet (c.widening A L) T) e.place c' ∧
        Canon (c.widening A L) (firstMet (c.widening A L) T) 0 c' c') ∧
      (∀ ρ π s n, Asked (c.widening A L) T e.place ρ → Loop (c.widening A L) T 0 ρ s π →
        FirstRoot (Place.path π) s n →
        (∃ d, (c.widening A L).ctx.evidence.site (zeroToOne ((Place.path π).take n)) = some d) ∧
        (∃ dd, IsRoot (c.widening A L) ((Place.path π).take n) dd ∧
          Ren.Reached (c.widening A L) ((Place.path π).take n) dd) ∧
        oP (Below ((Place.path π).take n) ((Place.path π).take n)) π) := by
  have E := env_widening hS
  have hg : GoodP (c.widening A L) A e.place := answer_good_widening hS _ hT e he
  have hF := entry_region_widening hS hT he
  have hG : GoodMet (c.widening A L) T :=
    run_good E (fun T hG ρ hρ => (demRaw_metGood E hG (firstMet_choice E (goodMet_roots hG)) hg hF
      (asked_demRaw E hG hg hF hρ)).1) hR
  have hch := firstMet_choice E (goodMet_roots hG)
  obtain ⟨hok, hfx⟩ := reps_metBy E hG hg hF
  have hD := fun σ (h : Asked (c.widening A L) T e.place σ) => asked_demRaw E hG hg hF h
  refine ⟨hG, hch, hok, hfx, hD, fun ρ c' hρ hd => ?_, fun ρ π s n hρ hl hf => ?_⟩
  · have hFρ := (demRaw_metGood E hG hch hg hF (hD ρ hρ)).1
    have hc := done_canon E hG hch hFρ hd
    exact ⟨⟨ρ, hD ρ hρ, hc⟩, canon_idem E hch hfx hc fun R hm => ⟨ρ, hD ρ hρ, hm⟩⟩
  · have hFρ := (demRaw_metGood E hG hch hg hF (hD ρ hρ)).1
    obtain ⟨hs, -, hb⟩ := state_panics E hG hFρ hl hf
    have hm := (state_good E hG hch hl hFρ hf).2.2.2
    exact ⟨hs, demand_reached hS hT he hch (hD ρ hρ) hm, hb⟩

/-- **The run of `must`** (one entry, the accepting world): every table of the run is a table the
run keeps, its representatives are a `ClassChoice` with the premises on the roots met; every place
asked for is of `MustDem` and every canonical place computed one of its canonical places, its own
canonical place; at every state of the loop of a place asked for the root met is at a site, a root,
and the place is below it. -/
theorem run_must (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {T : List Key} (hR : Run (c.accepting A L) (fun T ρ => AskedM (c.accepting A L) T e.place ρ) T) :
    GoodMet (c.accepting A L) T ∧ ClassChoice (c.accepting A L) (firstMet (c.accepting A L) T) ∧
      RepsOK (c.accepting A L) (firstMet (c.accepting A L) T)
        (MetByMust (c.accepting A L) (firstMet (c.accepting A L) T) e.place) ∧
      RepsFixed (c.accepting A L) (firstMet (c.accepting A L) T)
        (MetByMust (c.accepting A L) (firstMet (c.accepting A L) T) e.place) ∧
      (∀ σ, AskedM (c.accepting A L) T e.place σ →
        MustDem (c.accepting A L) (firstMet (c.accepting A L) T) e.place σ) ∧
      (∀ ρ c', AskedM (c.accepting A L) T e.place ρ → Done (c.accepting A L) T ρ c' →
        (∃ σ, MustDem (c.accepting A L) (firstMet (c.accepting A L) T) e.place σ ∧
          Canon (c.accepting A L) (firstMet (c.accepting A L) T) 0 σ c') ∧
        Canon (c.accepting A L) (firstMet (c.accepting A L) T) 0 c' c') ∧
      (∀ ρ π s n, AskedM (c.accepting A L) T e.place ρ → Loop (c.accepting A L) T 0 ρ s π →
        FirstRoot (Place.path π) s n →
        (∃ d, (c.accepting A L).ctx.evidence.site (zeroToOne ((Place.path π).take n)) = some d) ∧
        (∃ dd, IsRoot (c.accepting A L) ((Place.path π).take n) dd) ∧
        oP (Below ((Place.path π).take n) ((Place.path π).take n)) π) := by
  have E := env_accepting hS
  have hg : GoodP (c.accepting A L) A e.place := answer_good_accepting hS _ hT e he
  have hF := entry_region_accepting hS hT he
  have hRegion : ∀ T, GoodMet (c.accepting A L) T → ∀ σ,
      MustDem (c.accepting A L) (firstMet (c.accepting A L) T) e.place σ →
      HoldF (Region (c.accepting A L)) σ.frame := by
    intro T hG σ hσ
    have hch := firstMet_choice E (goodMet_roots hG)
    obtain ⟨ρ, hρ, hd⟩ := hσ
    obtain ⟨hgρ, hFρ⟩ := mustChain_region E hG hch hg hF hρ
    exact (demRaw_metGood E hG hch hgρ hFρ hd).1
  have hG : GoodMet (c.accepting A L) T :=
    run_good E (fun T hG ρ hρ => hRegion T hG ρ (askedM_mustDem E hG hg hF hρ)) hR
  have hch := firstMet_choice E (goodMet_roots hG)
  obtain ⟨hok, hfx⟩ := reps_metByMust E hG hg hF
  have hD := fun σ (h : AskedM (c.accepting A L) T e.place σ) => askedM_mustDem E hG hg hF h
  refine ⟨hG, hch, hok, hfx, hD, fun ρ c' hρ hd => ?_, fun ρ π s n hρ hl hf => ?_⟩
  · have hc := done_canon E hG hch (hRegion T hG ρ (hD ρ hρ)) hd
    obtain ⟨ρ', h1, h2⟩ := hD ρ hρ
    exact ⟨⟨ρ, hD ρ hρ, hc⟩, canon_idem E hch hfx hc fun R hm => ⟨ρ, ⟨ρ', h1, h2⟩, hm⟩⟩
  · exact state_panics E hG (hRegion T hG ρ (hD ρ hρ)) hl hf

end Demand

end Lemma.Ir
