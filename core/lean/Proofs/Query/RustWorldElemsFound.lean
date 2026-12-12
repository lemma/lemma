module
public import Proofs.Query.RustWorldElemsFind
public import Proofs.Query.RustWorldElemsPicked

/-! Part C9c of goal 5, run 2: **`found_elements`** (`world.rs`; `ElemFromE.found` over one list of
`find l c`) against `foundIn` (QueryRecord.lean): `conditions`, then over the elements up to the
first condition that may not be `false`, the record of each pending element that may be found
(`found_at`, `foundAt`) recalled and its elements and families added.

`condFin R π c ts`: the places `conditions` finishes, against the map `R` of the records of the
world after it. The map of a later world that keeps these records gives the same prefix, the same
places (`condFin_congr`) and the same `foundIn` (`foundIn_congr`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {nodes : List ir.program.Node} {w : World} {wid : Bool} {g : Nat → Nat}

/-! ## The places of the conditions, against a map of records -/

/-- The places that `conditions` over the elements `ts` finishes, against the map `R`: those of
the elements up to the first condition that may not be `false`. -/
def condFin (R : Place → ARec) (π : Place) (c : Expr) (ts : List Thunk) : List Place :=
  condFinL R π c (ts.take (findPrefix (condReps R π c ts)).length)

theorem findPrefix_dropLast : ∀ rs : List ARep, (findPrefix rs).dropLast.all (ARep.mayBool false)
  | [] => rfl
  | r :: rs => by
    simp only [findPrefix]
    split
    · rename_i hb
      cases hfp : findPrefix rs with
      | nil => simp
      | cons x xs =>
        rw [List.dropLast_cons_of_ne_nil (by simp), List.all_cons, hb, Bool.true_and, ← hfp]
        exact findPrefix_dropLast rs
    · simp

/-- Two lists of conditions that agree up to where the first stops have the same prefix. -/
theorem findPrefix_congr (rs1 rs2 : List ARep) (hl : rs2.length = rs1.length)
    (ht : rs2.take (findPrefix rs1).length = rs1.take (findPrefix rs1).length) :
    findPrefix rs2 = findPrefix rs1 := by
  have hm : (findPrefix rs1).length ≤ rs1.length := AbsStep.findPrefix_length_le rs1
  have hp1 : findPrefix rs1 = rs1.take (findPrefix rs1).length := findPrefix_eq_take rs1
  rw [findPrefix_of_stop rs2 (findPrefix rs1).length (by omega) ?_ ?_, ht, ← hp1]
  · rw [ht, ← hp1]; exact findPrefix_dropLast rs1
  · by_cases he : (findPrefix rs1).length = rs1.length
    · exact Or.inl (by omega)
    · right
      obtain ⟨i, hi, him, hf⟩ := findPrefix_stop rs1 (by omega)
      rw [ht, List.all_eq_false]
      exact ⟨rs1[i], List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩, by simp [hf]⟩

theorem prefix_congr {R1 R2 : Place → ARec} {π : Place} {c : Expr} {ts : List Thunk}
    (h : ∀ σ ∈ condFin R1 π c ts, R2 σ = R1 σ) :
    findPrefix (condReps R2 π c ts) = findPrefix (condReps R1 π c ts) := by
  refine findPrefix_congr _ _ (by simp [condReps_length]) ?_
  rw [← condReps_take, ← condReps_take]
  exact condReps_congr h

theorem condFin_congr {R1 R2 : Place → ARec} {π : Place} {c : Expr} {ts : List Thunk}
    (h : ∀ σ ∈ condFin R1 π c ts, R2 σ = R1 σ) : condFin R2 π c ts = condFin R1 π c ts := by
  unfold condFin
  rw [prefix_congr h]
  exact condFinL_congr h

/-- `condFin` is `condFinP` over the stopped prefix of the conditions. -/
theorem condFin_eq (R : Place → ARec) (π : Place) (c : Expr) (ts : List Thunk) :
    condFin R π c ts = condFinP (findPrefix (condReps R π c ts)) π c
      (ts.take (findPrefix (condReps R π c ts)).length) := by
  unfold condFin
  rw [condFinL_take, ← findPrefix_eq_take]

/-- `foundIn` against the map `R1` of the world after `conditions`. -/
theorem foundIn_of {R1 R2 : Place → ARec} {π : Place} {c : Expr} {ts : List Thunk}
    (h : ∀ σ ∈ condFin R1 π c ts, R2 σ = R1 σ) :
    foundIn R2 π c ts = foundUpTo (findPrefix (condReps R1 π c ts))
      ((ts.map (forcedB R1)).take (findPrefix (condReps R1 π c ts)).length) ts
      (findPrefix (condReps R1 π c ts)).length := by
  rw [foundIn_prefix, prefix_congr h]
  have hP : findPrefix (condReps R1 π c ts) =
      condReps R1 π c (ts.take (findPrefix (condReps R1 π c ts)).length) := by
    rw [condReps_take]; exact findPrefix_eq_take _
  have hm := maskF_congr h
  rw [condReps_congr h, ← hP] at hm
  rw [← foundUpTo_maskF _ ((ts.map (forcedB R2)).take _),
    ← foundUpTo_maskF _ ((ts.map (forcedB R1)).take _), ← List.map_take, ← List.map_take, hm]

theorem foundIn_congr {R1 R2 : Place → ARec} {π : Place} {c : Expr} {ts : List Thunk}
    (h : ∀ σ ∈ condFin R1 π c ts, R2 σ = R1 σ) : foundIn R2 π c ts = foundIn R1 π c ts := by
  rw [foundIn_of h, foundIn_of (R2 := R1) (fun _ _ => rfl)]

/-! ## The loop of `found_elements` -/

/-- The fixed data of the loop of `found_elements`: from the world `W1` after `conditions`, the
conditions `P` (as many as `m`), whether each element may be forced (`fs`), over the elements `ts`
of the list. -/
structure FoundCtx where
  T : List Key
  W1 : eval.query.world.World
  heap1 : eval.heap.Heap
  ps1 : List Place
  B1 : Nat
  π : Place
  c : Expr
  ts : List Thunk
  P : List ARep
  fs : List Bool
  E0 : Thunk → Prop
  F0 : Place → Prop

/-- The invariant of the loop of `found_elements` after `k` elements. -/
def FoundInvP (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat) (c : FoundCtx)
    (ps : List Place) (Wk : eval.query.world.World) (hk : eval.heap.Heap)
    (ek : eval.query.world.Elems) (k : Nat) : Prop :=
  StpR nodes w wid c.T c.W1 c.heap1 c.ps1 Wk hk ps ∧ k ≤ c.P.length ∧
    load Wk hk ps ≤ (condStep g)^[k] c.B1 ∧ (CellsSmall c.heap1 → CellsSmall hk) ∧
    (∀ σ ∈ condFinP c.P c.π c.c (c.ts.take c.P.length), ∃ a, FinRec nodes Wk hk ps σ a) ∧
    ThunksOf nodes hk ek.elems (fun t => c.E0 t ∨
      ∃ ρ ∈ foundUpTo c.P c.fs c.ts k, t ∈ (recOf nodes Wk hk ps ρ).elems) ∧
    PlacesOf ps ek.families (fun σ => c.F0 σ ∨
      ∃ ρ ∈ foundUpTo c.P c.fs c.ts k, σ ∈ (recOf nodes Wk hk ps ρ).families)

/-- The post of the loop of `found_elements`. -/
def FoundPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat)
    (c : FoundCtx)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems) : Prop :=
  ∃ ps', StpR nodes w wid c.T c.W1 c.heap1 c.ps1 q.2.1 q.2.2.1 ps' ∧
    load q.2.1 q.2.2.1 ps' ≤ (condStep g)^[c.P.length] c.B1 ∧
    (CellsSmall c.heap1 → CellsSmall q.2.2.1) ∧
    (∀ σ ∈ condFinP c.P c.π c.c (c.ts.take c.P.length), ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' σ a) ∧
    (q.1 = .Ok () →
      ThunksOf nodes q.2.2.1 q.2.2.2.elems (fun t => c.E0 t ∨
        ∃ ρ ∈ foundUpTo c.P c.fs c.ts c.P.length, t ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).elems) ∧
      PlacesOf ps' q.2.2.2.families (fun σ => c.F0 σ ∨
        ∃ ρ ∈ foundUpTo c.P c.fs c.ts c.P.length,
          σ ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).families)) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      σ ∈ condFinP c.P c.π c.c (c.ts.take c.P.length))

/-- The post of a turn of the loop of `found_elements` from `k` elements. -/
def FoundTurn (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat)
    (c : FoundCtx) (k : Nat) (r : ControlFlow (eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems × Usize) ((core.result.Result Unit
      eval.outcome.Place) × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems)) : Prop :=
  match r with
  | .done y => FoundPost nodes w wid g c y
  | .cont x' => (∃ ps, FoundInvP nodes w wid g c ps x'.1 x'.2.1 x'.2.2.1 x'.2.2.2.val) ∧
      c.P.length - x'.2.2.2.val < c.P.length - k

theorem foundTurn_cont_of {c : FoundCtx} {k : Nat} {W : eval.query.world.World}
    {h : eval.heap.Heap} {e : eval.query.world.Elems} {k' : Usize} (hk' : k'.val = k + 1)
    (hlt : k + 1 ≤ c.P.length) (hi : ∃ ps, FoundInvP nodes w wid g c ps W h e (k + 1)) :
    FoundTurn nodes w wid g c k (.cont (W, h, e, k')) := by
  refine ⟨?_, ?_⟩
  · show ∃ ps, FoundInvP nodes w wid g c ps W h e k'.val
    rw [hk']
    exact hi
  · show c.P.length - k'.val < c.P.length - k
    omega

theorem foundInv_stable {c : FoundCtx} {ps : List Place} {Wk : eval.query.world.World}
    {hk : eval.heap.Heap} {ek : eval.query.world.Elems} {k : Nat}
    (h : FoundInvP nodes w wid g c ps Wk hk ek k) {W' : eval.query.world.World}
    {h' : eval.heap.Heap} {ps' : List Place} (hS : StpR nodes w wid c.T Wk hk ps W' h' ps') :
    StpR nodes w wid c.T c.W1 c.heap1 c.ps1 W' h' ps' ∧
    (∀ σ ∈ condFinP c.P c.π c.c (c.ts.take c.P.length), ∃ a, FinRec nodes W' h' ps' σ a) ∧
    ThunksOf nodes h' ek.elems (fun t => c.E0 t ∨
      ∃ ρ ∈ foundUpTo c.P c.fs c.ts k, t ∈ (recOf nodes W' h' ps' ρ).elems) ∧
    PlacesOf ps' ek.families (fun σ => c.F0 σ ∨
      ∃ ρ ∈ foundUpTo c.P c.fs c.ts k, σ ∈ (recOf nodes W' h' ps' ρ).families) := by
  obtain ⟨hSk, hkm, -, -, hFin, hEk, hFk⟩ := h
  have hrk := hSk.1.rep
  obtain ⟨hFin', hrec'⟩ := fin_stable hrk hS
    (L := fun σ => σ ∈ condFinP c.P c.π c.c (c.ts.take c.P.length)) hFin
  have hrec : ∀ ρ ∈ foundUpTo c.P c.fs c.ts k, recOf nodes W' h' ps' ρ = recOf nodes Wk hk ps ρ :=
    fun ρ hρ => hrec' ρ (foundUpTo_sub hkm hρ)
  refine ⟨hSk.trans hS, hFin', ?_, ?_⟩
  · refine thunksOf_iff (thunksOf_mono hS.1.ext hEk) fun t => ?_
    exact or_congr Iff.rfl (exists_mem_congr hrec (fun x => t ∈ x.elems)).symm
  · refine placesOf_iff (placesOf_mono hS.1.pre hFk) fun σ => ?_
    exact or_congr Iff.rfl (exists_mem_congr hrec (fun x => σ ∈ x.families)).symm

theorem foundUpTo_succ {reps : List ARep} {fs : List Bool} {ts : List Thunk} {k : Nat}
    (hk : k < ts.length) {σ : Place} :
    σ ∈ foundUpTo reps fs ts (k + 1) ↔ σ ∈ foundUpTo reps fs ts k ∨
      (foundAt reps fs k = true ∧ pendingPlace ts[k] = some σ) := by
  rw [mem_foundUpTo, mem_foundUpTo]
  constructor
  · rintro ⟨i, hi, hik, hf, hp⟩
    by_cases hlt : i < k
    · exact Or.inl ⟨i, hi, hlt, hf, hp⟩
    · have : i = k := by omega
      subst this
      exact Or.inr ⟨hf, hp⟩
  · rintro (⟨i, hi, hik, hf, hp⟩ | ⟨hf, hp⟩)
    · exact ⟨i, hi, by omega, hf, hp⟩
    · exact ⟨k, hk, by omega, hf, hp⟩

/-- A turn that adds nothing: the element not pending, or not found. -/
theorem found_skip (hg : Grows g) {c : FoundCtx} {ps : List Place} {Wk : eval.query.world.World}
    {hk : eval.heap.Heap} {ek : eval.query.world.Elems} {k : Nat}
    (h : FoundInvP nodes w wid g c ps Wk hk ek k) (hkl : k < c.P.length) (hkt : k < c.ts.length)
    (hn : foundAt c.P c.fs k = false ∨ pendingPlace c.ts[k] = none) :
    FoundInvP nodes w wid g c ps Wk hk ek (k + 1) := by
  obtain ⟨hSk, -, hlk, hcsk, hFin, hEk, hFk⟩ := h
  have hsame : ∀ σ, σ ∈ foundUpTo c.P c.fs c.ts (k + 1) ↔ σ ∈ foundUpTo c.P c.fs c.ts k := by
    intro σ
    rw [foundUpTo_succ hkt]
    constructor
    · rintro (h | ⟨hf, hp⟩)
      · exact h
      · rcases hn with hn | hn
        · rw [hn] at hf; cases hf
        · rw [hn] at hp; cases hp
    · exact Or.inl
  refine ⟨hSk, hkl, ?_, hcsk, hFin, ?_, ?_⟩
  · have h4 := (condStep_ge hg ((condStep g)^[k] c.B1)).2
    rw [Function.iterate_succ_apply']
    omega
  · exact thunksOf_iff hEk fun t => or_congr Iff.rfl
      (exists_congr fun ρ => and_congr (hsame ρ).symm Iff.rfl)
  · exact placesOf_iff hFk fun σ => or_congr Iff.rfl
      (exists_congr fun ρ => and_congr (hsame ρ).symm Iff.rfl)

/-- A turn whose element is pending at the place `p` of `π` and may be found: recalled. -/
theorem found_recall_spec (hR : RecallFSpec nodes w wid g) (hg : Grows g) {c : FoundCtx}
    {ps : List Place} {Wk : eval.query.world.World} {hk : eval.heap.Heap}
    {ek : eval.query.world.Elems} {k : Usize}
    (h : FoundInvP nodes w wid g c ps Wk hk ek k.val) (hkl : k.val < c.P.length)
    (hkt : k.val < c.ts.length) (hkm : k.val + 1 ≤ Usize.max)
    (hroom : 2 * (condStep g)^[c.P.length] c.B1 + 3 ≤ Usize.max)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes hk p π)
    (hπ : pendingPlace c.ts[k.val] = some π) (hf : foundAt c.P c.fs k.val = true) :
    pickRecall Wk hk ek k p ⦃ FoundTurn nodes w wid g c k.val ⦄ := by
  have hrk := h.1.1.rep
  have hwk := h.1.1.wf
  have hlk := h.2.2.1
  have hcsk := h.2.2.2.1
  have hRf := grows_recF hg
  have hGs := grows_condStep hg
  have hlk1 : (condStep g)^[k.val + 1] c.B1 ≤ (condStep g)^[c.P.length] c.B1 :=
    iterate_le_iterate hGs hkl _
  have hrec : recF g (load Wk hk ps) ≤ (condStep g)^[k.val + 1] c.B1 := by
    have := hRf.1 (show load Wk hk ps ≤ (condStep g)^[k.val] c.B1 + 8 by omega)
    have h2 := (condStep_ge hg ((condStep g)^[k.val] c.B1)).1
    rw [Function.iterate_succ_apply']
    omega
  have hπm : π ∈ condFinP c.P c.π c.c (c.ts.take c.P.length) :=
    mem_condFinP_take.mpr ⟨k.val, hkt, hkl, Or.inr ⟨foundAt_any hf, hπ⟩⟩
  have hroomR : recF g (load Wk hk ps) + 2 ≤ Usize.max := by
    have := hrec.trans hlk1
    omega
  unfold pickRecall
  step with hR Wk hk ps c.T p π hwk hrk hp hroomR
    as ⟨r, W2, h2, ps2, hS2, hm2, hl2, hok2, herr2, hfo2, hcs2⟩
  obtain ⟨hS02, hFin2, hE2, hFm2⟩ := foundInv_stable h hS2
  cases r with
  | Err e =>
    obtain ⟨rfl, hu⟩ := herr2 _ rfl
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    refine ⟨ps2, hS02, hl2.trans (hrec.trans hlk1), fun x => hcs2 (hcsk x), hFin2,
      fun hc => by simp at hc,
      fun e' he' => ?_⟩
    have he : e = e' := by simpa using he'
    subst he
    exact ⟨π, heapExtends_place hS2.1.ext hp, hu, hπm⟩
  | Ok val =>
    obtain ⟨a2, hra2, hF2⟩ := hok2 val rfl
    rw [branch_ok', bind_ok]
    dsimp only
    have hR2 : recOf nodes W2 h2 ps2 π = a2 := recOf_eq hS2.1.rep.table.2.1 hF2
    have hc2 : h2.cells.val.length + ps2.length ≤ load W2 h2 ps2 := by unfold load; omega
    step with elems_add_spec hE2 hFm2 hra2 (by omega) (by omega) as ⟨el2, hE3, hF3⟩
    step as ⟨k', hk'⟩
    have hsrc : ∀ (Q : ARec → Prop), (∃ ρ ∈ foundUpTo c.P c.fs c.ts (k.val + 1),
        Q (recOf nodes W2 h2 ps2 ρ)) ↔
        (∃ ρ ∈ foundUpTo c.P c.fs c.ts k.val, Q (recOf nodes W2 h2 ps2 ρ)) ∨ Q a2 := by
      intro Q
      constructor
      · rintro ⟨ρ, hm, hq⟩
        rcases (foundUpTo_succ hkt).mp hm with hm | ⟨-, hm⟩
        · exact Or.inl ⟨ρ, hm, hq⟩
        · rw [hπ] at hm
          cases hm
          rw [hR2] at hq
          exact Or.inr hq
      · rintro (⟨ρ, hm, hq⟩ | hq)
        · exact ⟨ρ, (foundUpTo_succ hkt).mpr (Or.inl hm), hq⟩
        · exact ⟨π, (foundUpTo_succ hkt).mpr (Or.inr ⟨hf, hπ⟩), by rw [hR2]; exact hq⟩
    refine foundTurn_cont_of hk' hkl ⟨ps2, hS02, hkl, by omega, fun x => hcs2 (hcsk x), hFin2,
      ?_, ?_⟩
    · refine thunksOf_iff hE3 fun t => ?_
      exact or_assoc.trans (or_congr Iff.rfl (hsrc (fun x => t ∈ x.elems)).symm)
    · refine placesOf_iff hF3 fun σ => ?_
      exact or_assoc.trans (or_congr Iff.rfl (hsrc (fun x => σ ∈ x.families)).symm)

/-- The Rust lists of `conditions` stand for the conditions of the loop context. -/
structure FoundIn (nodes : List ir.program.Node) (c : FoundCtx)
    (cs : eval.query.world.Conditions) : Prop where
  ts : List.Forall₂ (fun (i : Usize) t => ThunkRep nodes c.heap1 i.val t) cs.ts.val
    (c.ts.take c.P.length)
  reps : List.Forall₂ (RepRep nodes c.heap1) cs.reps.val c.P
  forced : cs.forced.val = c.fs
  fsl : c.fs.length = c.P.length
  le : c.P.length ≤ c.ts.length

/-- A turn of the loop of `found_elements`. -/
theorem found_body_spec (hR : RecallFSpec nodes w wid g) (hg : Grows g) {c : FoundCtx}
    {cs : eval.query.world.Conditions} (hin : FoundIn nodes c cs)
    (hroom : 2 * (condStep g)^[c.P.length] c.B1 + 3 ≤ Usize.max)
    {ps : List Place} {Wk : eval.query.world.World} {hk : eval.heap.Heap}
    {ek : eval.query.world.Elems} {k : Usize} (h : FoundInvP nodes w wid g c ps Wk hk ek k.val) :
    eval.query.world.World.found_elements_loop.body cs Wk hk ek k ⦃
      FoundTurn nodes w wid g c k.val ⦄ := by
  have hrl : cs.reps.val.length = c.P.length := hin.reps.length_eq
  have htl : cs.ts.val.length = c.P.length := by
    rw [hin.ts.length_eq]; simp; exact hin.le
  unfold eval.query.world.World.found_elements_loop.body
  dsimp only
  split_ifs with hlt
  · have hkl : k.val < c.P.length := by scalar_tac
    have hkt : k.val < c.ts.length := by have := hin.le; omega
    have hil : k.val < cs.ts.val.length := by omega
    have hkm : k.val + 1 ≤ Usize.max := by scalar_tac
    step as ⟨i1, hi1⟩
    have ht1 : ThunkRep nodes c.heap1 i1.val c.ts[k.val] := by
      have := (List.forall₂_iff_get.mp hin.ts).2 k.val hil (by simp; omega)
      simpa [← hi1] using this
    have htk : ThunkRep nodes hk i1.val c.ts[k.val] := heapExtends_thunk h.1.1.ext ht1
    step with pending_place_spec htk as ⟨o1, ho1r, ho1p⟩
    cases hτv : c.ts[k.val] with
    | ready v =>
      rw [ho1r v hτv]
      dsimp only
      step as ⟨k', hk'⟩
      have hn : pendingPlace c.ts[k.val] = none := by rw [hτv]; rfl
      exact foundTurn_cont_of hk' hkl ⟨ps, found_skip hg h hkl hkt (Or.inr hn)⟩
    | pending ex Ψ =>
      obtain ⟨pp, rfl, hpp⟩ := ho1p ex Ψ hτv
      dsimp only
      have hρ : pendingPlace c.ts[k.val] = some ⟨Ψ, ex⟩ := by rw [hτv]; rfl
      have hd1 : (alloc.vec.Vec.deref cs.reps).val = cs.reps.val := by
        simp [alloc.vec.Vec.deref]
      have hd2 : (alloc.vec.Vec.deref cs.forced).val = cs.forced.val := by
        simp [alloc.vec.Vec.deref]
      have hreps : List.Forall₂ (RepRep nodes hk) (alloc.vec.Vec.deref cs.reps).val c.P := by
        rw [hd1]; exact hin.reps.imp fun _ _ x => repRep_mono h.1.1.ext x
      have hfl : (alloc.vec.Vec.deref cs.forced).val.length = c.P.length := by
        rw [hd2, hin.forced, hin.fsl]
      step with QueryDecide.found_at_spec _ _ hreps hfl k as ⟨b, hb⟩
      have hbv : b = foundAt c.P c.fs k.val := by
        rw [hb, hd2, hin.forced]
      split_ifs with hbt
      · exact found_recall_spec hR hg h hkl hkt hkm hroom hpp hρ (hbv ▸ hbt)
      · step as ⟨k', hk'⟩
        have hn : foundAt c.P c.fs k.val = false := by rw [← hbv]; simpa using hbt
        exact foundTurn_cont_of hk' hkl ⟨ps, found_skip hg h hkl hkt (Or.inl hn)⟩
  · simp only [spec_ok]
    have hke : k.val = c.P.length := by have := h.2.1; scalar_tac
    obtain ⟨hSk, -, hlk, hcsk, hFin, hEk, hFk⟩ := h
    rw [hke] at hEk hFk hlk
    exact ⟨ps, hSk, hlk, hcsk, hFin, fun _ => ⟨hEk, hFk⟩, fun e he => nomatch he⟩

/-- **The loop of `found_elements`**. -/
theorem found_loop_spec (hR : RecallFSpec nodes w wid g) (hg : Grows g) {c : FoundCtx}
    {cs : eval.query.world.Conditions} (hin : FoundIn nodes c cs)
    (hroom : 2 * (condStep g)^[c.P.length] c.B1 + 3 ≤ Usize.max)
    (x : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize)
    (hx : ∃ ps, FoundInvP nodes w wid g c ps x.1 x.2.1 x.2.2.1 x.2.2.2.val) :
    loop (fun (s1, h1, e1, k1) =>
        eval.query.world.World.found_elements_loop.body cs s1 h1 e1 k1) x ⦃
      FoundPost nodes w wid g c ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize) =>
      c.P.length - q.2.2.2.val)
    (inv := fun q => ∃ ps, FoundInvP nodes w wid g c ps q.1 q.2.1 q.2.2.1 q.2.2.2.val)
  · rintro ⟨Wk, hk, ek, k⟩ ⟨ps, h⟩
    dsimp only
    refine spec_mono (found_body_spec hR hg hin hroom h) ?_
    rintro (y | y) hr <;> exact hr
  · exact hx

/-! ## `found_elements` -/

/-- **`found_elements`** over one list (whose elements are `ts`) of `find` at `π` with the
condition `c`: from a world with the load at most `B`, the places of `condFin` finished, and the
elements and families of the records of `foundIn` added; on `Err`, a place of `condFin` not
finished. The bound is two turns per element. -/
theorem found_elements_R (hR : RecallFSpec nodes w wid g) (hg : Grows g) (hwe : WfExprs nodes)
    {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    {pi : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap pi π)
    {list cond : Usize} {v : Value} {ts : List Thunk} {c : Expr}
    (hv : ValueRep nodes heap list.val v) (hts : v.asList? = some ts)
    (hc : ExprRep nodes cond.val c) {B : Nat} (hl : load W heap ps ≤ B) (hlen : ts.length ≤ B)
    (hsmall : ts.length ≤ 2 ^ 30) {el : eval.query.world.Elems} {E0 : Thunk → Prop}
    {F0 : Place → Prop} (hE : ThunksOf nodes heap el.elems E0) (hF : PlacesOf ps el.families F0)
    (hroom : 2 * (condStep g)^[2 * ts.length] B + 3 ≤ Usize.max) :
    eval.query.world.World.found_elements W heap pi list cond el ⦃ ElemsPost nodes w wid T W heap ps
      ((condStep g)^[2 * ts.length] B) (fun R => condFin R π c ts) (fun R => foundIn R π c ts)
      E0 F0 (fun R σ => σ ∈ condFin R π c ts) ⦄ := by
  have hGs := grows_condStep hg
  have hB1 : (condStep g)^[ts.length] B ≤ (condStep g)^[2 * ts.length] B :=
    iterate_le_iterate hGs (by omega) _
  unfold eval.query.world.World.found_elements
  refine spec_bind (conditions_spec (c := ⟨T, W, heap, ps, B, π, c, ts⟩) hR hg hwe
      ⟨⟨v, hv, hts⟩, hp, hc, hlen, hsmall⟩ hw h hl (by dsimp only; omega)) ?_
  rintro ⟨r, W1, heap1⟩ ⟨ps1, hS1, hl1, hcs1, hok1, herr1⟩
  dsimp only at hS1 hl1 hcs1 hok1 herr1
  simp only [Std.uncurry_apply_pair]
  cases r with
  | Err e =>
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    refine ⟨ps1, hS1, hl1.trans hB1, hcs1, fun hc => by simp at hc, fun e' he' => ?_⟩
    have he : e = e' := by simpa using he'
    subst he
    exact herr1 e rfl
  | Ok cs =>
    obtain ⟨hts1, hreps1, hfs1, hFin1⟩ := hok1 cs rfl
    rw [branch_ok', bind_ok]
    dsimp only
    set R1 := recOf nodes W1 heap1 ps1 with hR1
    set P1 := findPrefix (condReps R1 π c ts) with hP1
    have hPl : P1.length ≤ ts.length := by
      have := AbsStep.findPrefix_length_le (condReps R1 π c ts)
      rw [condReps_length] at this; exact this
    have hB2 : (condStep g)^[P1.length] ((condStep g)^[ts.length] B) ≤
        (condStep g)^[2 * ts.length] B := by
      rw [← Function.iterate_add_apply]
      exact iterate_le_iterate hGs (by omega) _
    let fc : FoundCtx := ⟨T, W1, heap1, ps1, (condStep g)^[ts.length] B, π, c, ts, P1,
      maskF P1 ((ts.map (forcedB R1)).take P1.length), E0, F0⟩
    have hFinP : condFin R1 π c ts = condFinP P1 π c (ts.take P1.length) := condFin_eq R1 π c ts
    have hw1 := hS1.1.wf
    have hr1 := hS1.1.rep
    unfold eval.query.world.World.found_elements_loop
    refine spec_mono (found_loop_spec (c := fc) hR hg
      ⟨hts1, hreps1, hfs1, by
        show (maskF P1 ((ts.map (forcedB R1)).take P1.length)).length = P1.length
        rw [maskF_length]; simp; omega, hPl⟩ (by dsimp only [fc]; omega)
      (W1, heap1, el, 0#usize) ⟨ps1, StpR.refl hw1 hr1, Nat.zero_le _, by simpa using hl1, id,
        fun σ hσ => hFin1 σ (by
          show σ ∈ condFin R1 π c ts
          rw [hFinP]; exact hσ), ?_, ?_⟩) ?_
    · refine thunksOf_iff (thunksOf_mono hS1.1.ext hE) fun t => ?_
      simp [foundUpTo]
      exact Iff.rfl
    · refine placesOf_iff (placesOf_mono hS1.1.pre hF) fun σ => ?_
      simp [foundUpTo]
      exact Iff.rfl
    · rintro q ⟨ps', hS, hlq, hcsq, hFinq, hokq, herrq⟩
      have hag : ∀ σ ∈ condFin R1 π c ts, recOf nodes q.2.1 q.2.2.1 ps' σ = R1 σ :=
        (fin_stable hr1 hS (L := fun σ => σ ∈ condFin R1 π c ts) hFin1).2
      have hcf : condFin (recOf nodes q.2.1 q.2.2.1 ps') π c ts = condFin R1 π c ts :=
        condFin_congr hag
      have hfi : foundIn (recOf nodes q.2.1 q.2.2.1 ps') π c ts =
          foundUpTo P1 (maskF P1 ((ts.map (forcedB R1)).take P1.length)) ts P1.length := by
        rw [foundUpTo_maskF]; exact foundIn_of hag
      refine ⟨ps', hS1.trans hS, hlq.trans hB2, fun x => hcsq (hcs1 x), fun hq => ?_,
        fun e he => ?_⟩
      · obtain ⟨hE', hF'⟩ := hokq hq
        refine ⟨?_, ?_, ?_⟩
        · beta_reduce
          rw [hcf, hFinP]
          exact hFinq
        · beta_reduce
          rw [hfi]
          exact hE'
        · beta_reduce
          rw [hfi]
          exact hF'
      · obtain ⟨σ, hpσ, hu, hm⟩ := herrq e he
        refine ⟨σ, hpσ, hu, ?_⟩
        beta_reduce
        rw [hcf, hFinP]
        exact hm

end Lemma.Link.QueryWorld
