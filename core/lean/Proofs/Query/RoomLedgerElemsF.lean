module
public import Proofs.Query.RoomLedgerElemsE
public import Proofs.Query.RustWorldElemsFindAll

/-! The room of `compute`, route B, layer 4 (rd-run-13): **`found_elements` and `find_elements` in
the ledger** (`found_elements_L`, `find_elements_L`). `found_elements` over one list `v` of
`find l c` is `conditions` (`conditions_L`: `condCount w π c ts 0 * (elemCost v + 1)` cells),
then the recall of each pending element that may be found, which interns no cell of its own.
`find_elements` at `π` recalls the list place, then runs `found_elements` over each of its lists:
`findS w π c vs` cells over the lists `vs` of the exact record of the list place. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record Lemma.Link.RoomLedger Lemma.Ir.Room

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {rs : Runs}

/-! ## The loop of `found_elements` in the ledger -/

/-- The invariant of the loop of `found_elements` in the ledger after `k` elements. -/
def FoundInvL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (c : FoundCtx)
    (ps : List Place) (Wk : eval.query.world.World) (hk : eval.heap.Heap)
    (ek : eval.query.world.Elems) (k : Nat) : Prop :=
  ReadStep P A N nodes w wid c.T c.W1 c.heap1 c.ps1 Wk hk ps ∧ k ≤ c.P.length ∧ CellsSmall hk ∧
    WL nodes P A N U heapB w wid c.T rs Wk hk ps ∧ ps = c.ps1 ∧
    (∀ σ ∈ condFinP c.P c.π c.c (c.ts.take c.P.length), ∃ a, FinRec nodes Wk hk ps σ a) ∧
    ThunksOf nodes hk ek.elems (fun t => c.E0 t ∨
      ∃ ρ ∈ foundUpTo c.P c.fs c.ts k, t ∈ (recOf nodes Wk hk ps ρ).elems) ∧
    PlacesOf ps ek.families (fun σ => c.F0 σ ∨
      ∃ ρ ∈ foundUpTo c.P c.fs c.ts k, σ ∈ (recOf nodes Wk hk ps ρ).families)

/-- The post of the loop of `found_elements` in the ledger. -/
def FoundPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (c : FoundCtx)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems) : Prop :=
  CellsSmall q.2.2.1 ∧ ∃ ps', ReadStep P A N nodes w wid c.T c.W1 c.heap1 c.ps1 q.2.1 q.2.2.1 ps' ∧
    WL nodes P A N U heapB w wid c.T rs q.2.1 q.2.2.1 ps' ∧ ps' = c.ps1 ∧
    (∀ σ ∈ condFinP c.P c.π c.c (c.ts.take c.P.length), ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' σ a) ∧
    (q.1 = .Ok () →
      ThunksOf nodes q.2.2.1 q.2.2.2.elems (fun t => c.E0 t ∨
        ∃ ρ ∈ foundUpTo c.P c.fs c.ts c.P.length, t ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).elems) ∧
      PlacesOf ps' q.2.2.2.families (fun σ => c.F0 σ ∨
        ∃ ρ ∈ foundUpTo c.P c.fs c.ts c.P.length,
          σ ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).families)) ∧
    (∀ e, q.1 = .Err e →
      (∃ E F, ThunksOf nodes q.2.2.1 q.2.2.2.elems E ∧ PlacesOf ps' q.2.2.2.families F) ∧
      ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      σ ∈ condFinP c.P c.π c.c (c.ts.take c.P.length))

/-- The post of a turn of the loop of `found_elements` in the ledger from `k` elements. -/
def FoundTurnL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (c : FoundCtx)
    (k : Nat) (r : ControlFlow (eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems × Usize) ((core.result.Result Unit
      eval.outcome.Place) × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems)) : Prop :=
  match r with
  | .done y => FoundPostL nodes P A N U heapB w wid rs c y
  | .cont x' => (∃ ps, FoundInvL nodes P A N U heapB w wid rs c ps x'.1 x'.2.1 x'.2.2.1
      x'.2.2.2.val) ∧ c.P.length - x'.2.2.2.val < c.P.length - k

theorem foundTurnL_cont_of {c : FoundCtx} {k : Nat} {W : eval.query.world.World}
    {h : eval.heap.Heap} {e : eval.query.world.Elems} {k' : Usize} (hk' : k'.val = k + 1)
    (hlt : k + 1 ≤ c.P.length)
    (hi : ∃ ps, FoundInvL nodes P A N U heapB w wid rs c ps W h e (k + 1)) :
    FoundTurnL nodes P A N U heapB w wid rs c k (.cont (W, h, e, k')) := by
  refine ⟨?_, ?_⟩
  · show ∃ ps, FoundInvL nodes P A N U heapB w wid rs c ps W h e k'.val
    rw [hk']
    exact hi
  · show c.P.length - k'.val < c.P.length - k
    omega

theorem foundInvL_stable {c : FoundCtx} {ps : List Place} {Wk : eval.query.world.World}
    {hk : eval.heap.Heap} {ek : eval.query.world.Elems} {k : Nat}
    (h : FoundInvL nodes P A N U heapB w wid rs c ps Wk hk ek k) {W' : eval.query.world.World}
    {h' : eval.heap.Heap} {ps' : List Place} (hS : ReadStep P A N nodes w wid c.T Wk hk ps W' h' ps') :
    ReadStep P A N nodes w wid c.T c.W1 c.heap1 c.ps1 W' h' ps' ∧
    (∀ σ ∈ condFinP c.P c.π c.c (c.ts.take c.P.length), ∃ a, FinRec nodes W' h' ps' σ a) ∧
    ThunksOf nodes h' ek.elems (fun t => c.E0 t ∨
      ∃ ρ ∈ foundUpTo c.P c.fs c.ts k, t ∈ (recOf nodes W' h' ps' ρ).elems) ∧
    PlacesOf ps' ek.families (fun σ => c.F0 σ ∨
      ∃ ρ ∈ foundUpTo c.P c.fs c.ts k, σ ∈ (recOf nodes W' h' ps' ρ).families) := by
  obtain ⟨hSk, hkm, -, -, -, hFin, hEk, hFk⟩ := h
  have hrk := hSk.1.rep
  obtain ⟨hFin', hrec'⟩ := fin_stable hrk hS.toR
    (L := fun σ => σ ∈ condFinP c.P c.π c.c (c.ts.take c.P.length)) hFin
  have hrec : ∀ ρ ∈ foundUpTo c.P c.fs c.ts k, recOf nodes W' h' ps' ρ = recOf nodes Wk hk ps ρ :=
    fun ρ hρ => hrec' ρ (foundUpTo_sub hkm hρ)
  refine ⟨hSk.trans hS, hFin', ?_, ?_⟩
  · refine thunksOf_iff (thunksOf_mono hS.1.ext hEk) fun t => ?_
    exact or_congr Iff.rfl (exists_mem_congr hrec (fun x => t ∈ x.elems)).symm
  · refine placesOf_iff (placesOf_mono hS.1.pre hFk) fun σ => ?_
    exact or_congr Iff.rfl (exists_mem_congr hrec (fun x => σ ∈ x.families)).symm

/-- A turn that adds nothing in the ledger: the element not pending, or not found. -/
theorem found_skip_L {c : FoundCtx} {ps : List Place} {Wk : eval.query.world.World}
    {hk : eval.heap.Heap} {ek : eval.query.world.Elems} {k : Nat}
    (h : FoundInvL nodes P A N U heapB w wid rs c ps Wk hk ek k) (hkl : k < c.P.length)
    (hkt : k < c.ts.length) (hn : foundAt c.P c.fs k = false ∨ pendingPlace c.ts[k] = none) :
    FoundInvL nodes P A N U heapB w wid rs c ps Wk hk ek (k + 1) := by
  obtain ⟨hSk, -, hcsk, hlk, quiet, hFin, hEk, hFk⟩ := h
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
  refine ⟨hSk, hkl, hcsk, hlk, quiet, hFin, ?_, ?_⟩
  · exact thunksOf_iff hEk fun t => or_congr Iff.rfl
      (exists_congr fun ρ => and_congr (hsame ρ).symm Iff.rfl)
  · exact placesOf_iff hFk fun σ => or_congr Iff.rfl
      (exists_congr fun ρ => and_congr (hsame ρ).symm Iff.rfl)

/-- A turn whose element is pending at the place `p` of `π` and may be found, in the ledger:
recalled. -/
theorem found_recall_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {c : FoundCtx} (hroom : 4 * S P A N + 2 ≤ Usize.max)
    {ps : List Place} {Wk : eval.query.world.World} {hk : eval.heap.Heap}
    {ek : eval.query.world.Elems} {k : Usize}
    (h : FoundInvL nodes P A N U heapB w wid rs c ps Wk hk ek k.val) (hkl : k.val < c.P.length)
    (hkt : k.val < c.ts.length) (hkm : k.val + 1 ≤ Usize.max) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes hk p π) (hπ : pendingPlace c.ts[k.val] = some π) (hfd : foundAt c.P c.fs k.val = true)
    (hU : π ∈ U.places) :
    pickRecall Wk hk ek k p ⦃ FoundTurnL nodes P A N U heapB w wid rs c k.val ⦄ := by
  have hwk := h.1.1.wf
  have hcsk := h.2.2.1
  have hlk := h.2.2.2.1
  have hπm : π ∈ condFinP c.P c.π c.c (c.ts.take c.P.length) :=
    mem_condFinP_take.mpr ⟨k.val, hkt, hkl, Or.inr ⟨foundAt_any hfd, hπ⟩⟩
  unfold pickRecall
  step with recall_slots_L E h64 hf hwe hwk hcsk hlk hp hU hroom
    as ⟨r, W2, h2, hcs2, ps2, slots, hS2, hm2, hl2, hok2, herr2, hfo2⟩
  obtain ⟨hS02, hFin2, hE2, hFm2⟩ := foundInvL_stable h hS2
  obtain ⟨a,i,rec,atI,fin,_⟩ := h.2.2.2.2.2.1 π hπm
  have quiet := (slots.1 i atI fin).trans h.2.2.2.2.1
  cases r with
  | Err e =>
    obtain ⟨rfl, hu⟩ := herr2 _ rfl
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    refine ⟨hcs2, ps2, hS02, hl2, quiet, hFin2, fun hc => by simp at hc, fun e' he' => ?_⟩
    have he : e = e' := by simpa using he'
    subst he
    exact ⟨⟨_,_,hE2,hFm2⟩,π, heapExtends_place hS2.1.ext hp, hu, hπm⟩
  | Ok val =>
    obtain ⟨a2, hra2, -, hF2⟩ := hok2 val rfl
    rw [branch_ok', bind_ok]
    dsimp only
    have hR2 : recOf nodes W2 h2 ps2 π = a2 := recOf_eq hS2.1.rep.table.2.1 hF2
    have hL2 := wl_load hl2 hS2.1.wf hf
    unfold wlR at hL2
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
        · exact ⟨π, (foundUpTo_succ hkt).mpr (Or.inr ⟨hfd, hπ⟩), by rw [hR2]; exact hq⟩
    refine foundTurnL_cont_of hk' hkl ⟨ps2, hS02, hkl, hcs2, hl2, quiet, hFin2, ?_, ?_⟩
    · refine thunksOf_iff hE3 fun t => ?_
      exact or_assoc.trans (or_congr Iff.rfl (hsrc (fun x => t ∈ x.elems)).symm)
    · refine placesOf_iff hF3 fun σ => ?_
      exact or_assoc.trans (or_congr Iff.rfl (hsrc (fun x => σ ∈ x.families)).symm)

/-- A turn of the loop of `found_elements` in the ledger. -/
theorem found_body_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {c : FoundCtx} {cs : eval.query.world.Conditions} (hin : FoundIn nodes c cs)
    (hU : ∀ σ ∈ condFinP c.P c.π c.c (c.ts.take c.P.length), σ ∈ U.places)
    (hroom : 4 * S P A N + 2 ≤ Usize.max)
    {ps : List Place} {Wk : eval.query.world.World} {hk : eval.heap.Heap}
    {ek : eval.query.world.Elems} {k : Usize}
    (h : FoundInvL nodes P A N U heapB w wid rs c ps Wk hk ek k.val) :
    eval.query.world.World.found_elements_loop.body cs Wk hk ek k ⦃
      FoundTurnL nodes P A N U heapB w wid rs c k.val ⦄ := by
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
      exact foundTurnL_cont_of hk' hkl ⟨ps, found_skip_L h hkl hkt (Or.inr hn)⟩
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
      · have hfd : foundAt c.P c.fs k.val = true := hbv ▸ hbt
        exact found_recall_L E h64 hf hwe hroom h hkl hkt hkm hpp hρ hfd
          (hU _ (mem_condFinP_take.mpr ⟨k.val, hkt, hkl, Or.inr ⟨foundAt_any hfd, hρ⟩⟩))
      · step as ⟨k', hk'⟩
        have hn : foundAt c.P c.fs k.val = false := by rw [← hbv]; simpa using hbt
        exact foundTurnL_cont_of hk' hkl ⟨ps, found_skip_L h hkl hkt (Or.inl hn)⟩
  · simp only [spec_ok]
    have hke : k.val = c.P.length := by have := h.2.1; scalar_tac
    obtain ⟨hSk, -, hcsk, hlk, quiet, hFin, hEk, hFk⟩ := h
    rw [hke] at hEk hFk
    exact ⟨hcsk, ps, hSk, hlk, quiet, hFin, fun _ => ⟨hEk, hFk⟩, fun e he => nomatch he⟩

/-- **The loop of `found_elements` in the ledger.** -/
theorem found_loop_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {c : FoundCtx} {cs : eval.query.world.Conditions} (hin : FoundIn nodes c cs)
    (hU : ∀ σ ∈ condFinP c.P c.π c.c (c.ts.take c.P.length), σ ∈ U.places)
    (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (x : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize)
    (hx : ∃ ps, FoundInvL nodes P A N U heapB w wid rs c ps x.1 x.2.1 x.2.2.1 x.2.2.2.val) :
    loop (fun (s1, h1, e1, k1) =>
        eval.query.world.World.found_elements_loop.body cs s1 h1 e1 k1) x ⦃
      FoundPostL nodes P A N U heapB w wid rs c ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize) =>
      c.P.length - q.2.2.2.val)
    (inv := fun q => ∃ ps, FoundInvL nodes P A N U heapB w wid rs c ps q.1 q.2.1 q.2.2.1 q.2.2.2.val)
  · rintro ⟨Wk, hk, ek, k⟩ ⟨ps, h⟩
    dsimp only
    refine spec_mono (found_body_L E h64 hf hwe hin hU hroom h) ?_
    rintro (y | y) hr <;> exact hr
  · exact hx

/-! ## `found_elements` in the ledger -/

/-- **`found_elements` in the ledger** over one list `v` (with the elements `ts`) of `find` at `π`
with the condition `c`: `found_elements_R` without a bound on the load, the open run at `π0` grown by
at most `condCount w π c ts 0 * (elemCost v + 1)` (the turns of `conditions`). -/
theorem found_elements_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB)
    (hwe : WfExprs nodes) {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} (hw : WfHeap nodes heap) (hcs : CellsSmall heap) {π0 : Place} {u : Nat}
    (h : WL nodes P A N U heapB w wid T (rs ++ [(π0, u)]) W heap ps)
    {pi : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap pi π)
    {list cond : Usize} {v : Value} {ts : List Thunk} {c : Expr}
    (hv : ValueRep nodes heap list.val v) (hts : v.asList? = some ts)
    (hc : ExprRep nodes cond.val c) (hsmall : ts.length ≤ 2 ^ 30)
    {el : eval.query.world.Elems} {E0 : Thunk → Prop} {F0 : Place → Prop}
    (hE : ThunksOf nodes heap el.elems E0) (hF : PlacesOf ps el.families F0)
    (hU : ∀ σ, CondTouch w π c ts σ → σ ∈ U.places)
    (hD : u + condCount w π c ts 0 * (elemCost v + 1) ≤ U.dr π0)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.found_elements W heap pi list cond el ⦃ q =>
      ElemBudget P A N (fun C => FoundBuffers C W heap pi list cond el q) ∧
      ElemsPostL nodes P A N U heapB
      w wid T rs π0 u (condCount w π c ts 0 * (elemCost v + 1)) W heap ps
      (fun R => condFin R π c ts) (fun R => foundIn R π c ts) E0 F0
      (fun R σ => σ ∈ condFin R π c ts) q ∧ ∀ out, WorldRep nodes q.2.2.1 q.2.1 w wid out T →
        ReadSlots nodes W.ctx w wid T (· ∈ condFin (recOf nodes q.2.1 q.2.2.1 out) π c ts) ps out ⦄ := by
  unfold eval.query.world.World.found_elements
  refine spec_bind (with_call (conditions_L (c := ⟨T, W, heap, ps, 0, π, c, ts⟩) E h64 hf hwe hv hts hp hc
    hsmall hw hcs h hU hD hroom)) ?_
  rintro ⟨r, W1, heap1⟩ ⟨condCall,trace,hcs1, ps1, u1, hu1, hS1, hl1, condSlots, hok1, herr1⟩
  dsimp only at hcs1 hu1 hS1 hl1 hok1 herr1
  simp only [Std.uncurry_apply_pair]
  cases r with
  | Err e =>
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    refine ⟨fun plan B fund => ⟨_,_,_,condCall,trace plan B fund,rfl⟩,
      ⟨hcs1, ps1, u1, hu1, hS1, hl1, fun hc => by simp at hc, fun e' he' => ?_⟩,?_⟩
    swap
    · intro out rep
      obtain rfl := forall₂_placeRep_fun hl1.rep.table.1 rep.table.1
      exact condSlots
    have he : e = e' := by simpa using he'
    subst he
    exact ⟨⟨_,_,thunksOf_mono hS1.1.ext hE,placesOf_mono hS1.1.pre hF⟩,herr1 e rfl⟩
  | Ok cs =>
    obtain ⟨hts1, hreps1, hfs1, hFin1, hPK⟩ := hok1 cs rfl
    rw [branch_ok', bind_ok]
    dsimp only
    set R1 := recOf nodes W1 heap1 ps1 with hR1
    set P1 := findPrefix (condReps R1 π c ts) with hP1
    have hPl : P1.length ≤ ts.length := by
      have := AbsStep.findPrefix_length_le (condReps R1 π c ts)
      rw [condReps_length] at this; exact this
    let fc : FoundCtx := ⟨T, W1, heap1, ps1, 0, π, c, ts, P1,
      maskF P1 ((ts.map (forcedB R1)).take P1.length), E0, F0⟩
    have hFinP : condFin R1 π c ts = condFinP P1 π c (ts.take P1.length) := condFin_eq R1 π c ts
    have hw1 := hS1.1.wf
    have hr1 := hS1.1.rep
    -- the places the loop recalls are touched
    have hUf : ∀ σ ∈ condFinP P1 π c (ts.take P1.length), σ ∈ U.places := by
      intro σ hσ
      have hσ' : σ ∈ condFinL R1 π c (ts.take P1.length) := by
        show σ ∈ condFin R1 π c ts
        rw [hFinP]; exact hσ
      obtain ⟨i, hi, hik, hor⟩ := mem_condFinL_take.mp hσ'
      refine hU σ ⟨i, ts[i], List.getElem?_eq_getElem hi, by omega, ?_⟩
      rcases hor with rfl | ⟨hb, hpσ⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨?_, hpσ⟩
        obtain ⟨a, ha⟩ := hFin1 _ (mem_condFinL_take.mpr ⟨i, hi, hik, Or.inl rfl⟩)
        have hRa : R1 (condPlace π c ts[i] i) = a := recOf_eq hr1.table.2.1 ha
        rw [hRa] at hb
        exact ⟨a, finRec_exact hr1 ha, hb⟩
    unfold eval.query.world.World.found_elements_loop
    refine spec_mono (with_call (found_loop_L (rs := rs ++ [(π0, u1)]) (c := fc) E h64 hf hwe
      ⟨hts1, hreps1, hfs1, by
        show (maskF P1 ((ts.map (forcedB R1)).take P1.length)).length = P1.length
        rw [maskF_length]; simp; omega, hPl⟩ hUf hroom
      (W1, heap1, el, 0#usize) ⟨ps1, ReadStep.refl hw1 hr1, Nat.zero_le _, hcs1, hl1, rfl,
        fun σ hσ => hFin1 σ (by
          show σ ∈ condFin R1 π c ts
          rw [hFinP]; exact hσ), ?_, ?_⟩)) ?_
    · refine thunksOf_iff (thunksOf_mono hS1.1.ext hE) fun t => ?_
      simp [foundUpTo]
      exact Iff.rfl
    · refine placesOf_iff (placesOf_mono hS1.1.pre hF) fun σ => ?_
      simp [foundUpTo]
      exact Iff.rfl
    · rintro q ⟨scan,hcsq, ps', hS, hlq, quiet, hFinq, hokq, herrq⟩
      have hag : ∀ σ ∈ condFin R1 π c ts, recOf nodes q.2.1 q.2.2.1 ps' σ = R1 σ :=
        (fin_stable hr1 hS.toR (L := fun σ => σ ∈ condFin R1 π c ts) hFin1).2
      have hcf : condFin (recOf nodes q.2.1 q.2.2.1 ps') π c ts = condFin R1 π c ts :=
        condFin_congr hag
      have hfi : foundIn (recOf nodes q.2.1 q.2.2.1 ps') π c ts =
          foundUpTo P1 (maskF P1 ((ts.map (forcedB R1)).take P1.length)) ts P1.length := by
        rw [foundUpTo_maskF]; exact foundIn_of hag
      refine ⟨fun plan B fund => ⟨_,_,_,condCall,trace plan B fund,scan⟩,
        ⟨hcsq, ps', u1, hu1, hS1.trans hS, hlq, fun hq => ?_, fun e he => ?_⟩,?_⟩
      rotate_left 2
      · intro out rep
        obtain rfl := forall₂_placeRep_fun hlq.rep.table.1 rep.table.1
        rw [hcf]
        exact quiet.symm ▸ condSlots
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
      · obtain ⟨buffers,σ, hpσ, hu, hm⟩ := herrq e he
        refine ⟨buffers,σ, hpσ, hu, ?_⟩
        beta_reduce
        rw [hcf, hFinP]
        exact hm

/-! ## The charge of `find_elements` -/

/-- **The cells of `found_elements` over the lists `vs`** of `find` at `π` with the condition `c`:
over each list, its turns of `conditions` times its cells per turn. -/
noncomputable def findS (w : World) (π : Place) (c : Expr) (vs : List Value) : Nat :=
  (vs.map fun v => condCount w π c (valEls v) 0 * (elemCost v + 1)).sum

theorem findS_take_succ {π : Place} {c : Expr} {vs : List Value} {k : Nat} (hk : k < vs.length) :
    findS w π c (vs.take (k + 1)) =
      findS w π c (vs.take k) + condCount w π c (valEls vs[k]) 0 * (elemCost vs[k] + 1) := by
  unfold findS
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append,
    List.sum_append]
  simp

theorem findS_take_le {π : Place} {c : Expr} {vs : List Value} (k : Nat) :
    findS w π c (vs.take k) ≤ findS w π c vs := by
  unfold findS
  conv => rhs; rw [← List.take_append_drop k vs]
  rw [List.map_append, List.sum_append]
  omega

/-- **The bound of the charge of `find_elements` at `π`** by the exact records of the list place:
`findS` of its lists, `D` at most. -/
def FindDrLe (w : World) (π : Place) (D : Nat) : Prop :=
  ∀ l c a, findKind π.expr = some (l, c) → ARec.Rep w ⟨π.frame, l⟩ a →
    (listsOf a.rep).Nodup → findS w π c (listsOf a.rep) ≤ D

/-- **The places `find_elements` at `π` gives ids to**: the list place, and over each list of its
exact records, the places `conditions` gives ids to. -/
def FindTouch (w : World) (π : Place) (σ : Place) : Prop :=
  ∃ l c, findKind π.expr = some (l, c) ∧ (σ = ⟨π.frame, l⟩ ∨
    ∃ a, ARec.Rep w ⟨π.frame, l⟩ a ∧ ∃ v ∈ listsOf a.rep, CondTouch w π c (valEls v) σ)

/-! ## The loop of `find_elements` in the ledger -/

/-- The invariant of the loop of `find_elements` in the ledger after `k` lists: the open run at
`π0` has made at most `u0 + findS` of the first `k` lists. -/
def FindInvL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (π0 : Place) (u0 : Nat)
    (c : FindCtx) (ps : List Place) (Wk : eval.query.world.World) (hk : eval.heap.Heap)
    (ek : eval.query.world.Elems) (k : Nat) : Prop :=
  ReadStep P A N nodes w wid c.T c.W1 c.heap1 c.ps1 Wk hk ps ∧ k ≤ c.vs.length ∧ CellsSmall hk ∧
    (∃ u', u' ≤ u0 + findS w c.π c.c (c.vs.take k) ∧
      WL nodes P A N U heapB w wid c.T (rs ++ [(π0, u')]) Wk hk ps) ∧
    FinRec nodes Wk hk ps c.lp c.a ∧
    ReadSlots nodes c.W1.ctx w wid c.T (· ∈ findFinL (recOf nodes Wk hk ps) c.π c.c (c.vs.take k)) c.ps1 ps ∧
    (∀ σ ∈ findFinL (recOf nodes Wk hk ps) c.π c.c (c.vs.take k),
      ∃ b, FinRec nodes Wk hk ps σ b) ∧
    ThunksOf nodes hk ek.elems (fun t => c.E0 t ∨
      ∃ ρ ∈ findSrcL (recOf nodes Wk hk ps) c.π c.c (c.vs.take k),
        t ∈ (recOf nodes Wk hk ps ρ).elems) ∧
    PlacesOf ps ek.families (fun σ => c.F0 σ ∨
      ∃ ρ ∈ findSrcL (recOf nodes Wk hk ps) c.π c.c (c.vs.take k),
        σ ∈ (recOf nodes Wk hk ps ρ).families)

/-- The post of the loop of `find_elements` in the ledger. -/
def FindPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (π0 : Place) (u0 : Nat)
    (c : FindCtx)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems) : Prop :=
  CellsSmall q.2.2.1 ∧ ∃ ps' u', u' ≤ u0 + findS w c.π c.c c.vs ∧
    ReadStep P A N nodes w wid c.T c.W1 c.heap1 c.ps1 q.2.1 q.2.2.1 ps' ∧
    WL nodes P A N U heapB w wid c.T (rs ++ [(π0, u')]) q.2.1 q.2.2.1 ps' ∧
    FinRec nodes q.2.1 q.2.2.1 ps' c.lp c.a ∧
    ReadSlots nodes c.W1.ctx w wid c.T (· ∈ findFinL (recOf nodes q.2.1 q.2.2.1 ps') c.π c.c c.vs) c.ps1 ps' ∧
    (q.1 = .Ok () →
      (∀ σ ∈ findFinL (recOf nodes q.2.1 q.2.2.1 ps') c.π c.c c.vs,
        ∃ b, FinRec nodes q.2.1 q.2.2.1 ps' σ b) ∧
      ThunksOf nodes q.2.2.1 q.2.2.2.elems (fun t => c.E0 t ∨
        ∃ ρ ∈ findSrcL (recOf nodes q.2.1 q.2.2.1 ps') c.π c.c c.vs,
          t ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).elems) ∧
      PlacesOf ps' q.2.2.2.families (fun σ => c.F0 σ ∨
        ∃ ρ ∈ findSrcL (recOf nodes q.2.1 q.2.2.1 ps') c.π c.c c.vs,
          σ ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).families)) ∧
    (∀ e, q.1 = .Err e →
      (∃ E F, ThunksOf nodes q.2.2.1 q.2.2.2.elems E ∧ PlacesOf ps' q.2.2.2.families F) ∧
      ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      σ ∈ findFinL (recOf nodes q.2.1 q.2.2.1 ps') c.π c.c c.vs)

/-- The post of a turn of the loop of `find_elements` in the ledger from `k` lists. -/
def FindTurnL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (π0 : Place) (u0 : Nat)
    (c : FindCtx) (k : Nat) (r : ControlFlow (eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems × Usize) ((core.result.Result Unit
      eval.outcome.Place) × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems)) : Prop :=
  match r with
  | .done y => FindPostL nodes P A N U heapB w wid rs π0 u0 c y
  | .cont x' => (∃ ps, FindInvL nodes P A N U heapB w wid rs π0 u0 c ps x'.1 x'.2.1 x'.2.2.1
      x'.2.2.2.val) ∧ c.vs.length - x'.2.2.2.val < c.vs.length - k

/-- The Rust lists of the list place stand for `c.vs`, each list-like, each of at most `2 ^ 30`
elements. -/
structure FindInL (nodes : List ir.program.Node) (c : FindCtx) (ls : alloc.vec.Vec Usize) :
    Prop where
  ls : List.Forall₂ (fun (i : Usize) x => ValueRep nodes c.heap1 i.val x) ls.val c.vs
  like : ∀ v ∈ c.vs, v.IsListLike
  small : ∀ v ∈ c.vs, (valEls v).length ≤ 2 ^ 30

/-- A turn of the loop of `find_elements` in the ledger. -/
theorem find_body_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {π0 : Place} {u0 : Nat} {c : FindCtx} {ls : alloc.vec.Vec Usize} (hin : FindInL nodes c ls)
    {pi : eval.outcome.Place} (hp : PlaceRep nodes c.heap1 pi c.π) {cond : Usize}
    (hcc : ExprRep nodes cond.val c.c)
    (hU : ∀ v ∈ c.vs, ∀ σ, CondTouch w c.π c.c (valEls v) σ → σ ∈ U.places)
    (hD : u0 + findS w c.π c.c c.vs ≤ U.dr π0) (hroom : 4 * S P A N + 2 ≤ Usize.max)
    {ps : List Place} {Wk : eval.query.world.World} {hk : eval.heap.Heap}
    {ek : eval.query.world.Elems} {k : Usize}
    (h : FindInvL nodes P A N U heapB w wid rs π0 u0 c ps Wk hk ek k.val) :
    eval.query.world.World.find_elements_loop.body pi.frame pi.expr cond ls Wk hk ek k ⦃
      fun out => ElemBudget P A N (fun C => FindIteration C pi cond ls (Wk,hk,ek,k) out) ∧
        FindTurnL nodes P A N U heapB w wid rs π0 u0 c k.val out ⦄ := by
  have hlen : ls.val.length = c.vs.length := hin.ls.length_eq
  obtain ⟨hSk, hkv, hcsk, ⟨uk, huk, hlk⟩, hFa, seen, hFin, hEk, hFk⟩ := h
  unfold eval.query.world.World.find_elements_loop.body
  dsimp only
  split_ifs with hlt
  · have hkl : k.val < c.vs.length := by scalar_tac
    have hil : k.val < ls.val.length := by omega
    step as ⟨i1, hi1⟩
    have hx1 : ValueRep nodes c.heap1 i1.val c.vs[k.val] := by
      have := (List.forall₂_iff_get.mp hin.ls).2 k.val hil hkl
      simpa [← hi1] using this
    have hxk : ValueRep nodes hk i1.val c.vs[k.val] := heapExtends_value hSk.1.ext hx1
    obtain ⟨ts, hts⟩ := hin.like _ (List.getElem_mem hkl)
    have hve : valEls c.vs[k.val] = ts := by simp [valEls, hts]
    have hts2 : ts.length ≤ 2 ^ 30 := hve ▸ hin.small _ (List.getElem_mem hkl)
    have hrk := hSk.1.rep
    have hwk := hSk.1.wf
    have hpk : PlaceRep nodes hk { frame := pi.frame, expr := pi.expr } c.π :=
      heapExtends_place hSk.1.ext hp
    have hfs := findS_take_succ (w := w) (π := c.π) (c := c.c) hkl
    have hfl := findS_take_le (w := w) (π := c.π) (c := c.c) (vs := c.vs) (k.val + 1)
    rw [hve] at hfs
    have hUk : ∀ σ, CondTouch w c.π c.c ts σ → σ ∈ U.places := fun σ hσ =>
      hU _ (List.getElem_mem hkl) σ (by rw [hve]; exact hσ)
    refine spec_bind (with_call (found_elements_L E h64 hf hwe hwk hcsk hlk hpk hxk hts hcc hts2 hEk hFk
      hUk (by omega) hroom)) ?_
    rintro ⟨r, W2, h2, el2⟩ ⟨call,found,⟨hcs2, ps2, u2, hu2, hS2, hl2, hok2, herr2⟩,produced⟩
    dsimp only at hcs2 hu2 hS2 hl2 hok2 herr2
    simp only [Std.uncurry_apply_pair]
    set R2 := recOf nodes W2 h2 ps2
    obtain ⟨hFin2, hrec2⟩ := fin_stable hrk hS2.toR
      (L := fun σ => σ ∈ findFinL (recOf nodes Wk hk ps) c.π c.c (c.vs.take k.val)) hFin
    obtain ⟨hcF, hcS⟩ := findL_congr (vs := c.vs.take k.val) hrec2
    have hFa2 : FinRec nodes W2 h2 ps2 c.lp c.a :=
      (recOf_stable hS2.keepsR hS2.1.ext hS2.1.pre hrk.table.2.1 hS2.1.rep.table.2.1 hFa).1
    have hS02 := hSk.trans hS2
    obtain ⟨hTF, hTS⟩ := findL_take_succ R2 c.π c.c hkl
    rw [hve] at hTF hTS
    have seen2 : ReadSlots nodes c.W1.ctx w wid c.T (· ∈ findFinL R2 c.π c.c (c.vs.take (k.val+1))) c.ps1 ps2 := by
      rw [hTF]
      exact (seen.map fun _ mem => List.mem_append_left _ (hcF ▸ mem)).trans
        (hSk.ctx ▸ (produced ps2 hl2.rep).map fun _ mem => List.mem_append_right _ mem)
    have slot : ls.val[k.val]? = some i1 := by rw [List.getElem?_eq_getElem hil,hi1]
    have hu2' : u2 ≤ u0 + findS w c.π c.c (c.vs.take (k.val + 1)) := by omega
    cases r with
    | Err e =>
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      obtain ⟨buffers,σ, hpσ, hu, hm⟩ := herr2 e rfl
      refine ⟨fun plan B fund => .inr ⟨_,_,_,_,_,slot,call,found plan B fund,rfl⟩,
        hcs2, ps2, u2, by omega, hS02, hl2, hFa2, seen2.map (fun _ mem => findFinL_take_sub mem), fun hq => by simp at hq,
        fun e' he' => ?_⟩
      have he : e = e' := by simpa using he'
      subst he
      refine ⟨buffers,σ, hpσ, hu, findFinL_take_sub (k := k.val + 1) ?_⟩
      rw [hTF]
      exact List.mem_append_right _ hm
    | Ok u =>
      obtain ⟨hFk2, hE2, hF2⟩ := hok2 rfl
      rw [branch_ok', bind_ok]
      dsimp only
      step as ⟨k', hk'⟩
      have hsrc : ∀ (Q : ARec → Prop), (∃ ρ ∈ findSrcL R2 c.π c.c (c.vs.take (k.val + 1)),
          Q (R2 ρ)) ↔ (∃ ρ ∈ findSrcL (recOf nodes Wk hk ps) c.π c.c (c.vs.take k.val),
            Q (recOf nodes Wk hk ps ρ)) ∨ ∃ ρ ∈ foundIn R2 c.π c.c ts, Q (R2 ρ) := by
        intro Q
        rw [hTS]
        constructor
        · rintro ⟨ρ, hm, hq⟩
          rcases List.mem_append.mp hm with hm | hm
          · rw [hcS] at hm
            refine Or.inl ⟨ρ, hm, ?_⟩
            rw [← hrec2 ρ (findSrcL_sub hm)]
            exact hq
          · exact Or.inr ⟨ρ, hm, hq⟩
        · rintro (⟨ρ, hm, hq⟩ | ⟨ρ, hm, hq⟩)
          · refine ⟨ρ, List.mem_append_left _ (by rw [hcS]; exact hm), ?_⟩
            rw [show R2 ρ = recOf nodes Wk hk ps ρ from hrec2 ρ (findSrcL_sub hm)]
            exact hq
          · exact ⟨ρ, List.mem_append_right _ hm, hq⟩
      refine ⟨fun plan B fund => .inr ⟨_,_,_,_,_,slot,call,found plan B fund,k',hk',rfl⟩,
        ⟨ps2, hS02, by rw [hk']; omega, hcs2, ⟨u2, by rw [hk']; exact hu2', hl2⟩, hFa2, by rw [hk']; exact seen2,
        ?_, ?_, ?_⟩, by
        show c.vs.length - k'.val < c.vs.length - k.val
        omega⟩
      · rw [hk']
        intro σ hσ
        rw [hTF, hcF] at hσ
        rcases List.mem_append.mp hσ with hσ | hσ
        · exact hFin2 σ hσ
        · exact hFk2 σ hσ
      · rw [hk']
        refine thunksOf_iff hE2 fun t => ?_
        rw [hsrc (fun x => t ∈ x.elems)]
        exact or_assoc
      · rw [hk']
        refine placesOf_iff hF2 fun σ => ?_
        rw [hsrc (fun x => σ ∈ x.families)]
        exact or_assoc
  · simp only [spec_ok]
    have hke : k.val = c.vs.length := by scalar_tac
    rw [hke, List.take_length] at hFin hEk hFk huk seen
    exact ⟨fun _ _ _ => .inl ⟨by omega,rfl⟩,hcsk, ps, uk, huk, hSk, hlk, hFa, seen, fun _ => ⟨hFin, hEk, hFk⟩, fun e he => nomatch he⟩

/-- **The loop of `find_elements` in the ledger.** -/
theorem find_loop_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {π0 : Place} {u0 : Nat} {c : FindCtx} {ls : alloc.vec.Vec Usize} (hin : FindInL nodes c ls)
    {pi : eval.outcome.Place} (hp : PlaceRep nodes c.heap1 pi c.π) {cond : Usize}
    (hcc : ExprRep nodes cond.val c.c)
    (hU : ∀ v ∈ c.vs, ∀ σ, CondTouch w c.π c.c (valEls v) σ → σ ∈ U.places)
    (hD : u0 + findS w c.π c.c c.vs ≤ U.dr π0) (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (x : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize)
    (hx : ∃ ps, FindInvL nodes P A N U heapB w wid rs π0 u0 c ps x.1 x.2.1 x.2.2.1 x.2.2.2.val) :
    loop (fun (s1, h1, e1, k1) =>
        eval.query.world.World.find_elements_loop.body pi.frame pi.expr cond ls s1 h1 e1 k1) x ⦃
      fun q => ElemBudget P A N (fun C =>
        Machine.History (findBody pi cond ls) (FindIteration C pi cond ls) x q) ∧
        FindPostL nodes P A N U heapB w wid rs π0 u0 c q ⦄ := by
  apply fundedLoop
    (measure := fun (q : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize) =>
      c.vs.length - q.2.2.2.val)
    (inv := fun q => ∃ ps, FindInvL nodes P A N U heapB w wid rs π0 u0 c ps q.1 q.2.1 q.2.2.1
      q.2.2.2.val)
  · rintro ⟨Wk, hk, ek, k⟩ ⟨ps, h⟩
    dsimp only
    refine spec_mono (find_body_L E h64 hf hwe hin hp hcc hU hD hroom h) ?_
    rintro (y | y) hr <;> exact hr
  · exact hx

/-! ## `find_elements` in the ledger -/

/-- **`find_elements` in the ledger** at `π`: `find_elements_R` without a bound on the load, the
open run at `π0` grown by at most `Df`, which bounds `findS` over the lists of the exact records of
the list place (`FindDrLe`). -/
theorem find_elements_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB)
    (hwe : WfExprs nodes) {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} (hN : W.ctx.program.exprs.nodes.val = nodes) (hw : WfHeap nodes heap)
    (hcs : CellsSmall heap) {π0 : Place} {u : Nat}
    (h : WL nodes P A N U heapB w wid T (rs ++ [(π0, u)]) W heap ps) {p : eval.outcome.Place}
    {π : Place} (hp : PlaceRep nodes heap p π) {el : eval.query.world.Elems} {E0 : Thunk → Prop}
    {F0 : Place → Prop} (hE : ThunksOf nodes heap el.elems E0) (hF : PlacesOf ps el.families F0)
    (hU : ∀ σ, FindTouch w π σ → σ ∈ U.places) {Df : Nat} (hDf : FindDrLe w π Df)
    (hu : u + Df ≤ U.dr π0) (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.find_elements W heap p el ⦃ q =>
      ElemBudget P A N (fun C => FindBuffers C W heap p el q) ∧
      ElemsPostL nodes P A N U heapB w wid T
      rs π0 u Df W heap ps (fun R => findFin R π) (fun R => foundSrc R π) E0 F0
      (fun R σ => σ ∈ findFin R π) q ∧ ∀ out, WorldRep nodes q.2.2.1 q.2.1 w wid out T →
        ReadSlots nodes W.ctx w wid T (· ∈ findFin (recOf nodes q.2.1 q.2.2.1 out) π) ps out ⦄ := by
  obtain ⟨n, hn, hcase⟩ := findNode_of_expr hp.2
  rcases hcase with ⟨hk, hb⟩ | ⟨l, c, ul, uc, hk, hb, hul, huc⟩
  · rw [find_elements_none (hN ▸ hn) hb, spec_ok]
    refine ⟨fun _ _ _ => ⟨n,hN ▸ hn,by rw [hb]⟩,
      ⟨hcs, ps, u, Nat.le_add_right _ _, ReadStep.refl hw h.rep, h, fun _ => ⟨?_, ?_, ?_⟩,
      fun e he => nomatch he⟩,fun out rep => ?_⟩
    · simp [findFin, hk]
    · exact thunksOf_iff hE fun t => by simp [foundSrc_of_none hk]
    · exact placesOf_iff hF fun σ => by simp [foundSrc_of_none hk]
    · obtain rfl := forall₂_placeRep_fun h.rep.table.1 rep.table.1
      exact fun _ mem => .inl mem
  · rw [find_elements_some (hN ▸ hn) hb]
    unfold findCore
    have hp1 : PlaceRep nodes heap { p with expr := ul } ⟨π.frame, l⟩ := ⟨hp.1, hul⟩
    step with with_call (rep_source_L E h64 hf hwe hw hcs h hp1 (hU _ ⟨l, c, hk, Or.inl rfl⟩) hroom)
      as ⟨r, W1, heap1,call,source, hcs1, ps1, slots, hS1, hm1, hl1, hok1, herr1, _⟩
    have hfin_l : ∀ R : Place → ARec, ⟨π.frame, l⟩ ∈ findFin R π := fun R => by
      simp [findFin, hk]
    have fromList {S : Place → Prop} (src : S ⟨π.frame,l⟩) :=
      slots.readSlots src hS1.ctx hS1.wf hl1.rep hl1.choose_spec.fams
    cases r with
    | Err e =>
      obtain ⟨rfl, hu1⟩ := herr1 _ rfl
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      refine ⟨fun _ _ _ => ⟨n,hN ▸ hn,by rw [hb]; exact ⟨_,_,_,call,rfl⟩⟩,
        ⟨hcs1, ps1, u, Nat.le_add_right _ _, hS1, hl1, fun hc => by simp at hc,
        fun e he => ?_⟩,?_⟩
      swap
      · intro out rep
        obtain rfl := forall₂_placeRep_fun hl1.rep.table.1 rep.table.1
        exact fromList (hfin_l _)
      have he' : { p with expr := ul } = e := by simpa using he
      subst he'
      exact ⟨⟨_,_,thunksOf_mono hS1.1.ext hE,placesOf_mono hS1.1.pre hF⟩,⟨π.frame, l⟩, heapExtends_place hS1.1.ext hp1, hu1, hfin_l _⟩
    | Ok val =>
      obtain ⟨a, hra, hFa⟩ := hok1 val rfl
      rw [branch_ok', bind_ok]
      dsimp only
      rw [world_lists_of_eq]
      step with with_call (QueryLists.lists_of_spec hra) as ⟨ls,copy,hls⟩
      rw [← listsOf_eq_repLists] at hls
      have hw1 : WfHeap nodes heap1 := hS1.1.wf
      have hr1 : WorldRep nodes heap1 W1 w wid ps1 T := hS1.1.rep
      have hAR : ARec.Rep w ⟨π.frame, l⟩ a := finRec_exact hr1 hFa
      have hLL : ∀ v ∈ listsOf a.rep, v.IsListLike := fun v hv => by
        apply hAR.listsLike v
        cases hA : a.rep <;> simp_all [listsOf, ARep.parts]
      have hlsv : ∀ v ∈ listsOf a.rep, ∃ i, ValueRep nodes heap1 i v := fun v hv => by
        obtain ⟨i, -, hx⟩ := forall₂_right_ex hls v hv
        exact ⟨i.val, hx⟩
      let fc : FindCtx := ⟨T, W1, heap1, ps1, 0, ⟨π.frame, l⟩, a, π, c, listsOf a.rep, E0, F0⟩
      have hin : FindInL nodes fc ls := ⟨hls, hLL, fun v hv => by
        obtain ⟨i, hx⟩ := hlsv v hv
        exact valEls_length_le hcs1 hx⟩
      have hfD : findS w π c (listsOf a.rep) ≤ Df := hDf l c a hk hAR (listsOf_nodup_of_repRep hw1 hra)
      unfold eval.query.world.World.find_elements_loop
      refine spec_mono (with_call (find_loop_L (rs := rs) (π0 := π0) (u0 := u) (c := fc) E h64 hf hwe hin
        (heapExtends_place hS1.1.ext hp) huc
        (fun v hv σ hσ => hU σ ⟨l, c, hk, Or.inr ⟨a, hAR, v, hv, hσ⟩⟩) (by dsimp only [fc]; omega)
        hroom (W1, heap1, el, 0#usize) ⟨ps1, ReadStep.refl hw1 hr1, Nat.zero_le _, hcs1,
          ⟨u, by simp [findS], hl1⟩, hFa, (fun _ m => .inl m), by simp [findFinL], ?_, ?_⟩)) ?_
      · refine thunksOf_iff (thunksOf_mono hS1.1.ext hE) fun t => ?_
        simp [findSrcL]
        exact Iff.rfl
      · refine placesOf_iff (placesOf_mono hS1.1.pre hF) fun σ => ?_
        simp [findSrcL]
        exact Iff.rfl
      · rintro q ⟨loopCall,trace,hcsq, ps', u', hu', hS, hlq, hFaq, pending, hokq, herrq⟩
        have hRa : recOf nodes q.2.1 q.2.2.1 ps' ⟨π.frame, l⟩ = a :=
          recOf_eq hS.1.rep.table.2.1 hFaq
        have hfin : findFin (recOf nodes q.2.1 q.2.2.1 ps') π = ⟨π.frame, l⟩ ::
            findFinL (recOf nodes q.2.1 q.2.2.1 ps') π c (listsOf a.rep) := by
          simp only [findFin, hk]
          rw [hRa]
        have hsrc : foundSrc (recOf nodes q.2.1 q.2.2.1 ps') π =
            findSrcL (recOf nodes q.2.1 q.2.2.1 ps') π c (listsOf a.rep) := by
          rw [foundSrc_of_kind hk, hRa]
        refine ⟨fun plan B fund => ⟨n,hN ▸ hn,by
          rw [hb]
          obtain ⟨rc,recallCall,eq,child⟩ := source val rfl
          have cap := (hls.length_eq.le.trans (listsOf_length_le hra)).trans (givenCounts hf hl1 hw1 plan).1
          exact ⟨_,_,_,call,⟨call,rc,recallCall,eq,fund.copy (child plan)⟩,_,copy,
            fund.vec cap (by decide),loopCall,trace plan B fund⟩⟩,
          ⟨hcsq, ps', u', by dsimp only [fc] at hu'; omega, hS1.trans hS, hlq,
          fun hq1 => ?_, fun e he => ?_⟩,?_⟩
        rotate_left 2
        · intro out rep
          obtain rfl := forall₂_placeRep_fun hlq.rep.table.1 rep.table.1
          exact (fromList (hfin_l _)).trans (hS1.ctx ▸ pending.map fun _ mem => hfin ▸ List.mem_cons_of_mem _ mem)
        · obtain ⟨hFin, hE', hF'⟩ := hokq hq1
          beta_reduce
          rw [hfin, hsrc]
          refine ⟨fun σ hσ => ?_, hE', hF'⟩
          rcases List.mem_cons.mp hσ with rfl | hσ
          · exact ⟨a, hFaq⟩
          · exact hFin σ hσ
        · obtain ⟨buffers,σ, hpσ, hu, hm⟩ := herrq e he
          refine ⟨buffers,σ, hpσ, hu, ?_⟩
          beta_reduce
          rw [hfin]
          exact List.mem_cons_of_mem _ hm

end Lemma.Link.QueryWorld
