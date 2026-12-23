module

public import Proofs.Query.RuleElems
public import Proofs.Query.RuleRows
public import Proofs.Query.RuleFlows
public import Proofs.Query.RulePick
public import Proofs.Query.WorldInsts
public import Proofs.Machine.Roots

/-! **The places whose elements a place takes on** (`World::elements`, `world.rs`): those that it
reads and passes on (`pass_elements`), the members that a projection reads (`member_elements`), the
elements of a list that may be present which it picks from (`picked_elements`), and the first or
last element of a list (`end_elements`). Each adds the elements and the families of the records of
these places (`Added`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure
open plan.occurrences.Direct.Insts

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.Lists

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-! ## Records added -/

/-- The elements of `E` and the families of `F`, with those of the records of the places `src`. -/
def Added (nodes : List ir.program.Node) (R : Place → ARec) (heap : eval.heap.Heap)
    (ps : List Place) (el : eval.query.world.Elems) (T0 : Thunk → Prop) (F : Place → Prop)
    (src : Place → Prop) : Prop :=
  ElemsOf nodes heap ps el (fun t => T0 t ∨ ∃ ρ, src ρ ∧ t ∈ (R ρ).elems)
    (fun σ => F σ ∨ ∃ ρ, src ρ ∧ σ ∈ (R ρ).families)

theorem Added.congr {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F src src' : Place → Prop}
    (h : Added nodes R heap ps el T0 F src) (hs : ∀ ρ, src' ρ ↔ src ρ) :
    Added nodes R heap ps el T0 F src' := by
  have : src' = src := funext fun ρ => propext (hs ρ)
  rw [this]; exact h

theorem Added.none {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F src : Place → Prop}
    (h : ElemsOf nodes heap ps el T0 F) (hs : ∀ ρ, ¬ src ρ) : Added nodes R heap ps el T0 F src :=
  ⟨h.1.congr fun t => by simp [hs], h.2.congr fun t => by simp [hs]⟩

theorem Added.mono {heap' : eval.heap.Heap} {ps' : List Place} {el : eval.query.world.Elems}
    {T0 : Thunk → Prop} {F src : Place → Prop} (h : Added nodes R heap ps el T0 F src)
    (he : HeapExtends heap heap') (hp : ps <+: ps') : Added nodes R heap' ps' el T0 F src :=
  ElemsOf.mono he hp h

/-- Two sets of places added one after the other. -/
theorem Added.trans {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F s1 s2 : Place → Prop}
    (h : Added nodes R heap ps el (fun t => T0 t ∨ ∃ ρ, s1 ρ ∧ t ∈ (R ρ).elems)
      (fun σ => F σ ∨ ∃ ρ, s1 ρ ∧ σ ∈ (R ρ).families) s2) :
    Added nodes R heap ps el T0 F fun ρ => s1 ρ ∨ s2 ρ :=
  ⟨h.1.congr fun t => by simp only [or_and_right, exists_or, or_assoc],
    h.2.congr fun t => by simp only [or_and_right, exists_or, or_assoc]⟩

/-- **`Elems::try_add`** of the record of one place. -/
theorem added_one {W1 : eval.query.world.World} {el : eval.query.world.Elems} {T0 : Thunk → Prop}
    {F : Place → Prop} (hel : ElemsOf nodes heap ps el T0 F) {t : eval.query.table.Record} {ρ : Place}
    (hr : RecAt nodes heap ps W1.ways w ρ t (R ρ)) (hfit : Fit heap 1024)
    (hps : ps.length ≤ heapRoom + 1) :
    eval.query.world.Elems.try_add directIds el t () ⦃ e =>
      e.1 = .Ok () ∧ Added nodes R heap ps e.2.1 T0 F (· = ρ) ⦄ :=
  spec_mono (elems_try_add_spec hel hr.1 hfit hps) fun _ h =>
    ⟨h.1,h.2.1.congr fun t => by simp, h.2.2.congr fun t => by simp⟩

/-! ## `pass_elements` -/

/-- **`World::pass_elements`**: the places read whose value the place passes on. -/
theorem pass_elements_spec (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    (hfit : Fit heap 1024) {reads : eval.query.table.IdSet} {rd : List Place}
    (hr : PlacesOf ps reads (· ∈ rd)) (hrd : ∀ ρ ∈ rd, Late.MayRead' w π ρ)
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    eval.query.world.World.pass_elements Lemma_irEvalQueryWorldRecordBuffer directIds
      W heap pi reads el () ⦃ r => r.2.2.1 = heap ∧
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 heap fun _ ps' =>
        Added nodes R heap ps' r.2.2.2.1 T0 F (· ∈ passSrc π rd) ∧
        ∀ ρ ∈ rd, Place.Flows π ρ → Late.ARec.Rep w ρ (R ρ) ⦄ := by
  have H := hS.fam.ranked
  obtain ⟨xs, hxs, hxl, hS'⟩ := hr
  have hitems := hxs.1
  have hlen : xs.length = reads.items.val.length := by rw [← hitems]; simp
  -- the places of the first `k` ids that the place passes on
  let src : Nat → Place → Prop := fun k ρ =>
    ∃ i x : Nat, i < k ∧ xs[i]? = some x ∧ ps[x]? = some ρ ∧ Place.Flows π ρ
  have hsrc : ∀ ρ, ρ ∈ passSrc π rd ↔ src reads.items.val.length ρ := by
    intro ρ
    simp only [passSrc, List.mem_filter, decide_eq_true_eq, hS' ρ, src]
    constructor
    · rintro ⟨⟨x, hx, hp⟩, hf⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
      exact ⟨i, x, by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1, hi, hp, hf⟩
    · rintro ⟨i, x, -, hi, hp, hf⟩
      exact ⟨⟨x, List.mem_of_getElem? hi, hp⟩, hf⟩
  unfold eval.query.world.World.pass_elements
  refine spec_bind (Pₘ := fun r => Post nodes c w R E id.val π W heap ps r.1 r.2.1 heap fun _ ps' =>
        Added nodes R heap ps' r.2.2.1 T0 F (src reads.items.val.length) ∧
        ∀ ρ, src reads.items.val.length ρ → Late.ARec.Rep w ρ (R ρ)) ?_ ?_
  swap
  · rintro ⟨r, W1, el1, ⟨⟩⟩ h
    simp only [uncurry, spec_ok]
    refine ⟨trivial, h.mono fun _ ps' ⟨h1, h2⟩ => ⟨h1.congr hsrc, fun ρ hρ hf => ?_⟩⟩
    exact h2 ρ ((hsrc ρ).mp (by simp only [passSrc, List.mem_filter, decide_eq_true_eq]
                                exact ⟨hρ, hf⟩))
  unfold eval.query.world.World.pass_elements_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.query.world.World × eval.query.world.Elems × Unit × Usize =>
      reads.items.val.length - x.2.2.2.val)
    (inv := fun x => ∃ ps1 n, x.2.2.2.val ≤ reads.items.val.length ∧
      Move nodes c w id.val W heap ps x.1 heap ps1 n ∧ Known nodes c w R E id.val x.1 heap ps1 ∧
      Added nodes R heap ps1 x.2.1 T0 F (src x.2.2.2.val) ∧
      ∀ ρ, src x.2.2.2.val ρ → Late.ARec.Rep w ρ (R ρ))
  · rintro ⟨W1, el1, ⟨⟩, k⟩ ⟨ps1, n, hk, M, K, hel1, hex⟩
    dsimp only at hk M K hel1 hex ⊢
    have A1 := A.next M K
    unfold eval.query.world.World.pass_elements_loop.body
    dsimp only
    by_cases hlt : k < alloc.vec.Vec.len reads.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < reads.items.val.length := by simpa using hlt
      rw [vec_index_ok (List.getElem?_eq_getElem hlt'), bind_ok]
      obtain ⟨k', hk', hk'v⟩ := usize_add_ok (x := k) (y := 1#usize)
        (by have := alloc.vec.Vec.len_ineq reads.items; simp; omega)
      have hk'' : k'.val = k.val + 1 := by simpa using hk'v
      have hxi : xs[k.val]? = some reads.items.val[k.val].val := by
        rw [← hitems, List.getElem?_map, List.getElem?_eq_getElem hlt']; rfl
      generalize reads.items.val[k.val] = x at hxi ⊢
      have hxp := hxl _ (List.mem_of_getElem? hxi)
      obtain ⟨ρ, hρ⟩ : ∃ ρ, ps[x.val]? = some ρ := ⟨_, List.getElem?_eq_getElem hxp⟩
      have hstep : ∀ σ, src k'.val σ ↔ src k.val σ ∨ (σ = ρ ∧ Place.Flows π ρ) := by
        intro σ
        simp only [src, hk'']
        constructor
        · rintro ⟨i, y, hi, hy, hp, hf⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact Or.inl ⟨i, y, hi, hy, hp, hf⟩
          · rw [hxi] at hy; cases hy
            rw [hρ] at hp; cases hp
            exact Or.inr ⟨rfl, hf⟩
        · rintro (⟨i, y, hi, hy, hp, hf⟩ | ⟨rfl, hf⟩)
          · exact ⟨i, y, by omega, hy, hp, hf⟩
          · exact ⟨k.val, x.val, by omega, hxi, hρ, hf⟩
      refine spec_bind (placeTable_place_spec K.core.table (QueryWays.pre_get M.step.places hρ)) ?_
      rintro rho ⟨hrho, -⟩
      refine spec_bind (flows_spec A.exprs A.known.core.nodesEq A.known.wf A.rep hrho) ?_
      intro b hb
      cases b with
      | false =>
        have hnf : ¬ Place.Flows π ρ := by simpa using hb
        simp only [Bool.false_eq_true, ↓reduceIte, hk', bind_ok, spec_ok]
        refine ⟨⟨ps1, n, by omega, M, K, hel1.congr fun σ => by simp [hstep, hnf], fun σ h => ?_⟩,
          by omega⟩
        rcases (hstep σ).mp h with h | h
        · exact hex σ h
        · exact absurd h.2 hnf
      | true =>
        have hf : Place.Flows π ρ := by simpa using hb
        have hρr : ρ ∈ rd := (hS' ρ).mpr ⟨x.val, List.mem_of_getElem? hxi, hρ⟩
        simp only [↓reduceIte]
        simp only [eval.query.world.World.add_from,WorldStorage.try_recall_eq,Std.bind_assoc]
        refine spec_bind (recall_spec A1 hrho (below_read H A.good (hrd ρ hρr))) ?_
        rintro ⟨r1, W2⟩ hr1
        simp only [uncurry,bind_ok]
        cases r1 with
        | Err h =>
          simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
          exact hr1.err.after M
        | Ok t =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,Std.bind_assoc]
          obtain ⟨ps2, m, M2, K2, hrec⟩ := hr1
          dsimp only at M2 K2 hrec
          refine spec_bind (added_one (hel1.mono (heapExtends_refl _) M2.step.places) hrec hfit
            K2.core.placesRoom) ?_
          rintro ⟨res,el2,⟨⟩⟩ ⟨rfl,hel2⟩
          simp only [hk', bind_ok, spec_ok,uncurry,eval.query.astep.lists.allocated]
          refine ⟨⟨ps2, _, by omega, M.trans M2, K2, hel2.trans.congr fun σ => by simp [hstep, hf],
            fun σ h => ?_⟩, by omega⟩
          rcases (hstep σ).mp h with h | ⟨rfl, -⟩
          · exact hex σ h
          · exact hrec.2.1
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hke : k.val = reads.items.val.length := by
        have : ¬ k.val < reads.items.val.length := by simpa using hlt
        omega
      rw [hke] at hel1 hex
      exact ⟨ps1, n, M, K, hel1, hex⟩
  · refine ⟨ps, 0, by simp, A.refl, A.known, Added.none hel ?_, ?_⟩
    · rintro ρ ⟨i, x, hi, -⟩
      simp at hi
    · rintro ρ ⟨i, x, hi, -⟩
      simp at hi

/-! ## A loop over instances or lists -/

/-- The body of the loops of `member_elements`, `end_elements` and `found_in_lists`: `f` at each
item. -/
def eachBody {M : Type} (items : alloc.vec.Vec Usize)
    (f : eval.query.world.World → eval.heap.Heap → Usize → eval.query.world.Elems → M →
      Result (core.result.Result Unit eval.query.table.Halt × eval.query.world.World ×
        eval.heap.Heap × eval.query.world.Elems × M))
    (self : eval.query.world.World) (heap : eval.heap.Heap) (el : eval.query.world.Elems)
    (host : M) (k : Usize) :
    Result (ControlFlow (eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × M × Usize)
      (core.result.Result Unit eval.query.table.Halt × eval.query.world.World × eval.heap.Heap ×
        eval.query.world.Elems × M)) := do
  let i := alloc.vec.Vec.len items
  if k < i
  then
    let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) items k
    let (r, self1, heap1, el1, next) ← f self heap i1 el host
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let k1 ← k + 1#usize
      ok (cont (self1, heap1, el1, next, k1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame eval.query.table.Halt) residual
      ok (done (r1, self1, heap1, el1, next))
  else ok (done (core.result.Result.Ok (), self, heap, el, host))

/-- **A loop that adds the places of each item** by records `R'`: when `f` at the item `k` adds the
places `src k`, the loop adds those of every item. `Q k` is what else `f` gives at the item `k`, which
stays when the world moves on. -/
theorem each_move_spec {R' : Place → ARec} (A : At nodes c w R E id.val π pi W heap ps) (hfit : Fit heap 64)
    {items : alloc.vec.Vec Usize}
    {f : eval.query.world.World → eval.heap.Heap → Usize → eval.query.world.Elems → Unit →
      Result (core.result.Result Unit eval.query.table.Halt × eval.query.world.World ×
        eval.heap.Heap × eval.query.world.Elems × Unit)}
    {src : Nat → Place → Prop} {Q : Nat → eval.query.world.World → List Place → Prop}
    (hmono : ∀ k W1 heap1 ps1 W2 heap2 ps2 n, Move nodes c w id.val W1 heap1 ps1 W2 heap2 ps2 n →
      Q k W1 ps1 → Q k W2 ps2)
    (hf : ∀ (k : Nat) (x : Usize), items.val[k]? = some x →
      ∀ W1 heap1 ps1 n, Move nodes c w id.val W heap ps W1 heap1 ps1 n →
        Known nodes c w R E id.val W1 heap1 ps1 → Fit heap1 64 →
      ∀ el1 E1 F1, ElemsOf nodes heap1 ps1 el1 E1 F1 →
      f W1 heap1 x el1 () ⦃ r => Post nodes c w R E id.val π W1 heap1 ps1 r.1 r.2.1 r.2.2.1 fun _ ps' =>
        Fit r.2.2.1 64 ∧ Added nodes R' r.2.2.1 ps' r.2.2.2.1 E1 F1 (src k) ∧ Q k r.2.1 ps' ⦄)
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    loop (fun (x : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Unit × Usize) =>
        eachBody items f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (W, heap, el, (), 0#usize) ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' =>
        Fit r.2.2.1 64 ∧ Added nodes R' r.2.2.1 ps' r.2.2.2.1 T0 F
          (fun ρ => ∃ k < items.val.length, src k ρ) ∧ ∀ k < items.val.length, Q k r.2.1 ps' ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun x : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Unit × Usize =>
      items.val.length - x.2.2.2.2.val)
    (inv := fun x => ∃ ps1 n, x.2.2.2.2.val ≤ items.val.length ∧
      Move nodes c w id.val W heap ps x.1 x.2.1 ps1 n ∧ Known nodes c w R E id.val x.1 x.2.1 ps1 ∧
      Fit x.2.1 64 ∧
      Added nodes R' x.2.1 ps1 x.2.2.1 T0 F (fun ρ => ∃ k < x.2.2.2.2.val, src k ρ) ∧
      ∀ k < x.2.2.2.2.val, Q k x.1 ps1)
  · rintro ⟨W1, heap1, el1, ⟨⟩, k⟩ ⟨ps1, n, hk, M, K, hfit1, hel1, hQ⟩
    dsimp only at hk M K hfit1 hel1 hQ ⊢
    unfold eachBody
    dsimp only
    by_cases hlt : k < alloc.vec.Vec.len items
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < items.val.length := by simpa using hlt
      rw [vec_index_ok (List.getElem?_eq_getElem hlt'), bind_ok]
      obtain ⟨k', hk', hk'v⟩ := usize_add_ok (x := k) (y := 1#usize)
        (by have := alloc.vec.Vec.len_ineq items; simp; omega)
      have hk'' : k'.val = k.val + 1 := by simpa using hk'v
      refine spec_bind (hf k.val _ (List.getElem?_eq_getElem hlt') W1 heap1 ps1 n M K hfit1 el1 _ _
        hel1) ?_
      rintro ⟨r1, W2, heap2, el2, ⟨⟩⟩ hr1
      simp only [uncurry]
      cases r1 with
      | Err h =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
        exact hr1.err.after M
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hk', spec_ok]
        obtain ⟨ps2, m, M2, K2, hfit2, hel2, hq⟩ := hr1
        refine ⟨⟨ps2, _, by omega, M.trans M2, K2, hfit2, hel2.trans.congr fun ρ => ?_,
          fun j hj => ?_⟩, by omega⟩
        · rw [hk'']
          constructor
          · rintro ⟨j, hj, h⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
            · exact Or.inl ⟨j, hj, h⟩
            · exact Or.inr h
          · rintro (⟨j, hj, h⟩ | h)
            · exact ⟨j, by omega, h⟩
            · exact ⟨_, by omega, h⟩
        · rw [hk''] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hmono _ _ _ _ _ _ _ _ M2 (hQ j hj)
          · exact hq
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hke : k.val = items.val.length := by
        have : ¬ k.val < items.val.length := by simpa using hlt
        omega
      rw [hke] at hel1 hQ
      exact ⟨ps1, n, M, K, hfit1, hel1, hQ⟩
  · exact ⟨ps, 0, by simp, A.refl, A.known, hfit, Added.none hel (by simp), by simp⟩

/-- **A loop that adds the places of each item**: when `f` at the item `k` adds the places `src k`,
the loop adds those of every item. -/
theorem each_spec (A : At nodes c w R E id.val π pi W heap ps) (hfit : Fit heap 64)
    {items : alloc.vec.Vec Usize}
    {f : eval.query.world.World → eval.heap.Heap → Usize → eval.query.world.Elems → Unit →
      Result (core.result.Result Unit eval.query.table.Halt × eval.query.world.World ×
        eval.heap.Heap × eval.query.world.Elems × Unit)}
    {src : Nat → Place → Prop} {Q : Nat → Prop}
    (hf : ∀ (k : Nat) (x : Usize), items.val[k]? = some x →
      ∀ W1 heap1 ps1 n, Move nodes c w id.val W heap ps W1 heap1 ps1 n →
        Known nodes c w R E id.val W1 heap1 ps1 → Fit heap1 64 →
      ∀ el1 E1 F1, ElemsOf nodes heap1 ps1 el1 E1 F1 →
      f W1 heap1 x el1 () ⦃ r => Post nodes c w R E id.val π W1 heap1 ps1 r.1 r.2.1 r.2.2.1 fun _ ps' =>
        Fit r.2.2.1 64 ∧ Added nodes R r.2.2.1 ps' r.2.2.2.1 E1 F1 (src k) ∧ Q k ⦄)
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    loop (fun (x : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Unit × Usize) =>
        eachBody items f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (W, heap, el, (), 0#usize) ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' =>
        Fit r.2.2.1 64 ∧ Added nodes R r.2.2.1 ps' r.2.2.2.1 T0 F
          (fun ρ => ∃ k < items.val.length, src k ρ) ∧ ∀ k < items.val.length, Q k ⦄ :=
  each_move_spec A hfit (Q := fun k _ _ => Q k) (fun _ _ _ _ _ _ _ _ _ h => h) hf hel

/-! ## `member_elements` -/

/-- **`World::member_element`**: the member `l` of one instance, when its place is read. -/
theorem member_element_spec (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    {reads : eval.query.table.IdSet} {rd : List Place}
    (hr : PlacesOf ps reads (· ∈ rd)) (hrd : ∀ ρ ∈ rd, Late.MayRead' w π ρ)
    {j l : Usize} {J : Instance} {ln : Nat} (hJ : InstanceRep nodes heap j.val J)
    (hl : NatRep l ln)
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    eval.query.world.World.member_element Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalCellsFrameBuffer
      W heap j l reads el () ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' => Fit r.2.2.1 64 ∧
        Added nodes R r.2.2.1 ps' r.2.2.2.1 T0 F
          (fun ρ => memberPlace? w ln J = some ρ ∧ ρ ∈ rd) ∧
        ∀ ρ, memberPlace? w ln J = some ρ → ρ ∈ rd →
          Late.ARec.Rep w ρ (R ρ) ⦄ := by
  have hcx := hS.ctx
  subst hcx
  have H := hS.fam.ranked
  have hca := (A.env hS).agree
  unfold eval.query.world.World.member_element
  dsimp only
  refine spec_bind (table_room_spec _) ?_
  intro r0 hr0
  cases r0 with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    subst hr0
    rfl
  | Ok _ =>
  have hfit : Fit heap 0 := by unfold Fit; simpa using hr0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine spec_bind (gv_instance_definition hJ) ?_
  intro d hd
  refine spec_bind (given_member hca.prog hca.tables d l) ?_
  intro o ho
  rw [hd.1, hl.1] at ho
  have hnone : memberOf? w J ln = none → o = none →
      (ok (core.result.Result.Ok (), W, heap, el, ()) : Result (core.result.Result Unit
        eval.query.table.Halt × eval.query.world.World × eval.heap.Heap ×
        eval.query.world.Elems × Unit)) ⦃ r =>
      Post nodes w.ctx w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' => Fit r.2.2.1 64 ∧
        Added nodes R r.2.2.1 ps' r.2.2.2.1 T0 F
          (fun ρ => memberPlace? w ln J = some ρ ∧ ρ ∈ rd) ∧
        ∀ ρ, memberPlace? w ln J = some ρ → ρ ∈ rd →
          Late.ARec.Rep w ρ (R ρ) ⦄ := by
    intro hm _
    rw [spec_ok]
    exact A.ok ⟨hfit.mono (by omega), Added.none hel (by simp [memberPlace?, hm]),
      by simp [memberPlace?, hm]⟩
  cases hD : w.ctx.prog.definitions[J.definition]? with
  | none =>
    rw [hD] at ho
    dsimp only at ho
    subst ho
    exact hnone (by simp [memberOf?, show w.ctx.prog.definitions[J.definition]? =
      none from hD]) rfl
  | some D =>
  rw [hD] at ho
  dsimp only at ho
  cases hm : D.member ln with
  | none =>
    rw [hm] at ho
    dsimp only at ho
    subst ho
    exact hnone (by simp [memberOf?, show w.ctx.prog.definitions[J.definition]? =
      some D from hD, hm]) rfl
  | some m =>
  rw [hm] at ho
  obtain ⟨mr, rfl, hmr⟩ := ho
  have hmp : memberPlace? w ln J = some ⟨J.frame ln, m.expr⟩ := by
    simp [memberPlace?, memberOf?, show w.ctx.prog.definitions[J.definition]? =
      some D from hD, hm]
  simp only [hmp, Option.some.injEq]
  have hN := A.known.core.nodesEq
  have frame := Machine.member_place_spec (Machine.gvInternAt_of A.exprs) A.known.wf
    (hfit.room (by omega)) A.known.core.small hJ hl (by rw [← hN]; exact hmr.2.2.2.1)
  unfold eval.cells.member_place at frame
  obtain ⟨⟨p,heap1⟩,call,hext,hcl,hwf1,hsm1,hp⟩ := spec_imp_exists frame
  simp only [Lemma_irEvalCellsFrameBuffer.frame,Std.bind_assoc]
  obtain ⟨⟨i,h⟩,eq,hcall⟩ := Lemma.Link.s1_bind_ok_inv call
  simp only [uncurry,Result.ok.injEq,Prod.mk.injEq] at hcall
  obtain ⟨eqP,eqH⟩ := hcall
  subst p h
  simp only [eq,bind_ok,uncurry,eval.query.astep.lists.allocated]
  dsimp only at hext hcl hwf1 hsm1 hp
  obtain ⟨M1, A1⟩ := A.grow hext hwf1 hsm1
  have hfit1 : Fit heap1 64 := by unfold Fit at hfit ⊢; omega
  have hel1 := hel.mono hext (List.prefix_refl ps)
  have hskip : (⟨J.frame ln, m.expr⟩ : Place) ∉ rd →
      (ok (core.result.Result.Ok (), W, heap1, el, ()) : Result (core.result.Result Unit
        eval.query.table.Halt × eval.query.world.World × eval.heap.Heap ×
        eval.query.world.Elems × Unit)) ⦃ r =>
      Post nodes w.ctx w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' => Fit r.2.2.1 64 ∧
        Added nodes R r.2.2.1 ps' r.2.2.2.1 T0 F
          (fun ρ => (⟨J.frame ln, m.expr⟩ : Place) = ρ ∧ ρ ∈ rd) ∧
        ∀ ρ, (⟨J.frame ln, m.expr⟩ : Place) = ρ → ρ ∈ rd →
          Late.ARec.Rep w ρ (R ρ) ⦄ := by
    intro hn
    rw [spec_ok]
    refine ⟨ps, 0, M1, A1.known, hfit1, Added.none hel1 ?_, ?_⟩
    · rintro ρ ⟨rfl, h⟩; exact hn h
    · rintro ρ rfl h; exact absurd h hn
  refine spec_bind (placeTable_id_of_spec A.exprs hwf1 A1.known.core.table hp) ?_
  rintro o1 ⟨ho1, ho2⟩
  obtain ⟨xs, hxs, hxl, hS'⟩ := hr
  cases o1 with
  | none =>
    refine hskip fun h => ?_
    obtain ⟨x, -, hx⟩ := (hS' _).mp h
    exact ho1.mp rfl (List.mem_of_getElem? hx)
  | some pid =>
    have hpid := (ho2 pid rfl).1
    simp only
    refine spec_bind (idSet_contains_spec hxs pid) ?_
    intro b hb
    have hin : b = true ↔ (⟨J.frame ln, m.expr⟩ : Place) ∈ rd := by
      rw [hb, decide_eq_true_eq]
      refine Iff.trans ?_ (hS' _).symm
      constructor
      · exact fun h => ⟨pid.val, h, hpid⟩
      · rintro ⟨x, hx, hp'⟩
        have : x = pid.val := (A.known.core.table.2.1.getElem?_inj (hxl x hx)).mp
          (hp'.trans hpid.symm)
        exact this ▸ hx
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hskip fun h => by simpa using hin.mpr h
    | true =>
      have hmem := hin.mp rfl
      simp only [↓reduceIte]
      simp only [eval.query.world.World.add_from,WorldStorage.try_recall_eq,Std.bind_assoc]
      refine spec_bind (recall_spec A1 hp (below_read H A.good (hrd _ hmem))) ?_
      rintro ⟨r1, W2⟩ hr1
      simp only [uncurry,bind_ok]
      cases r1 with
      | Err h =>
        simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok, from_halt, spec_ok]
        exact hr1.err.after M1
      | Ok t =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Std.bind_assoc]
        obtain ⟨ps2, k, M2, K2, hrec⟩ := hr1
        dsimp only at M2 K2 hrec
        refine spec_bind (added_one (hel1.mono (heapExtends_refl _) M2.step.places) hrec
          (hfit1.mono (by omega)) K2.core.placesRoom) ?_
        rintro ⟨res,el2,⟨⟩⟩ ⟨rfl,hel2⟩
        simp only [uncurry,eval.query.astep.lists.allocated,bind_ok,spec_ok]
        refine ⟨ps2, _, M1.trans M2, K2, hfit1, hel2.congr fun ρ => ⟨fun h => h.1.symm,
          fun h => ⟨h.symm, h ▸ hmem⟩⟩, ?_⟩
        rintro ρ rfl -
        exact hrec.2.1

/-- The node of a projection, or of anything else. -/
theorem project_node {i : Nat} {x : Expr} (hx : ExprRep nodes i x) :
    (∃ e l a b E ln ds ty, nodes[i]? = some (.Project e l a b) ∧ x = .project E ln ds ty ∧
      ExprRep nodes e.val E ∧ NatRep l ln) ∨
    (∃ n, nodes[i]? = some n ∧ (∀ e l a b, n ≠ .Project e l a b) ∧
      ∀ e l ds ty, x ≠ .project e l ds ty) := by
  cases hx with
  | project h he hl => exact Or.inl ⟨_, _, _, _, _, _, _, _, h, rfl, he, hl⟩
  | _ =>
    refine Or.inr ⟨_, by assumption, ?_, ?_⟩ <;> intro _ _ _ _ h <;> cases h

/-- **`World::member_elements`**: the member of every instance that the operand of a projection may
be, when its place is read. -/
theorem member_elements_spec (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    (hfit : Fit heap 64) {reads : eval.query.table.IdSet} {rd : List Place}
    (hr : PlacesOf ps reads (· ∈ rd)) (hrd : ∀ ρ ∈ rd, Late.MayRead' w π ρ)
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    eval.query.world.World.member_elements Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) W heap pi reads el () ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' => Fit r.2.2.1 64 ∧
        Added nodes R r.2.2.1 ps' r.2.2.2.1 T0 F (· ∈ memberSrc w R π rd) ∧
        (∀ e l ds ty, π.expr = .project e l ds ty →
          Late.ARec.Rep w ⟨π.frame, e⟩ (R ⟨π.frame, e⟩)) ∧
        ∀ e l ds ty j m, π.expr = .project e l ds ty →
          Late.MayOut w ⟨π.frame, e⟩ (.val (.inst j)) →
          memberOf? w j l = some m → ⟨j.frame l, m.expr⟩ ∈ rd →
          Late.ARec.Rep w ⟨j.frame l, m.expr⟩ (R ⟨j.frame l, m.expr⟩) ⦄ := by
  have H := hS.fam.ranked
  have hN := A.known.core.nodesEq
  obtain ⟨Φ, x⟩ := π
  unfold eval.query.world.World.member_elements
  rcases project_node A.rep.2 with ⟨e, l, a, b, E0, ln, ds, ty, hnode, rfl, he, hl⟩ | ⟨n, hn, hG, hx⟩
  swap
  · rw [s1_node_index W.ctx pi n (hN ▸ hn), bind_ok]
    have hdone : (ok (core.result.Result.Ok (), W, heap, el, ()) : Result (core.result.Result Unit
        eval.query.table.Halt × eval.query.world.World × eval.heap.Heap ×
        eval.query.world.Elems × Unit)) ⦃ r =>
      Post nodes c w R E id.val ⟨Φ, x⟩ W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' => Fit r.2.2.1 64 ∧
        Added nodes R r.2.2.1 ps' r.2.2.2.1 T0 F
          (· ∈ memberSrc w R ⟨Φ, x⟩ rd) ∧
        (∀ e l ds ty, x = .project e l ds ty →
          Late.ARec.Rep w ⟨Φ, e⟩ (R ⟨Φ, e⟩)) ∧
        ∀ e l ds ty j m, x = .project e l ds ty →
          Late.MayOut w ⟨Φ, e⟩ (.val (.inst j)) →
          memberOf? w j l = some m → ⟨j.frame l, m.expr⟩ ∈ rd →
          Late.ARec.Rep w ⟨j.frame l, m.expr⟩ (R ⟨j.frame l, m.expr⟩) ⦄ := by
      rw [spec_ok]
      refine A.ok ⟨hfit, Added.none hel fun ρ => ?_, fun e l ds ty h => absurd h (hx _ _ _ _),
        fun e l ds ty _ _ h => absurd h (hx _ _ _ _)⟩
      cases x <;> first | exact absurd rfl (hx _ _ _ _) | simp [memberSrc]
    cases n <;> first | exact hdone | exact absurd rfl (hG _ _ _ _)
  rw [s1_node_index W.ctx pi _ (hN ▸ hnode), bind_ok]
  dsimp only
  simp only [WorldStorage.rep_eq,Std.bind_assoc]
  refine spec_bind (rep_spec A (p := { pi with expr := e }) (ρ := ⟨Φ, E0⟩) ⟨A.rep.1, he⟩
    (below_project H A.good)) ?_
  rintro ⟨r1, W1⟩ hr1
  simp only [uncurry,bind_ok]
  cases r1 with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact hr1.err
  | Ok t =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨ps1, n, M, K, hrep, hrec⟩ := hr1
    dsimp only at M K hrep hrec
    have A1 := A.next M K
    refine spec_bind (insts_checked _ hrep _ _ () trivial (QueryLists.direct_store _)) ?_
    rintro ⟨res,⟨⟩⟩ (⟨js,rfl,-,hjs,-⟩ | ⟨reason,-,bad⟩)
    case inr => contradiction
    simp only [uncurry,eval.query.astep.lists.allocated,bind_ok]
    have hlen := hjs.length_eq
    unfold eval.query.world.World.member_elements_loop
    have hloop := each_spec A1 hfit (items := js)
      (f := fun W h j el => eval.query.world.World.member_element Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalCellsFrameBuffer
        W h j l reads el)
      (src := fun k ρ => ∃ J, (R ⟨Φ, E0⟩).rep.parts.insts[k]? = some J ∧
        memberPlace? w ln J = some ρ ∧ ρ ∈ rd)
      (Q := fun k => ∀ J, (R ⟨Φ, E0⟩).rep.parts.insts[k]? = some J →
        ∀ ρ, memberPlace? w ln J = some ρ → ρ ∈ rd →
          Late.ARec.Rep w ρ (R ρ)) ?_ (hel.mono (heapExtends_refl _) M.step.places)
    · refine spec_mono (show _ ⦃ _ ⦄ from hloop) ?_
      rintro ⟨r2, W2, heap2, el2, ⟨⟩⟩ hr2
      refine (hr2.after M).mono fun _ ps' ⟨h1, h2, h3⟩ => ⟨h1, h2.congr fun ρ => ?_, ?_, ?_⟩
      · simp only [memberSrc, List.mem_filter, List.mem_filterMap, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨J, hJ, hp⟩, hρ⟩
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hJ
          exact ⟨k, by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hk).1, J, hk, hp, hρ⟩
        · rintro ⟨k, -, J, hk, hp, hρ⟩
          exact ⟨⟨J, List.mem_of_getElem? hk, hp⟩, hρ⟩
      · intro e' l' ds' ty' h
        cases h
        exact hrec
      · intro e' l' ds' ty' j m h hj hm hρ
        cases h
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ((hrec.insts j).mp hj)
        exact h3 k (by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hk).1) j hk _
          (by simp [memberPlace?, hm]) hρ
    · intro k j hj W2 heap2 ps2 n2 M2 K2 hfit2 el1 E1 F1 hel1
      obtain ⟨J, hJ, hJr⟩ := Lemma.Ir.forall₂_getElem? hjs hj
      refine spec_mono (member_element_spec hS (A1.next M2 K2)
        ((hr.mono M.step.places).mono M2.step.places) hrd
        (heapExtends_instance M2.step.heap hJr) hl hel1) fun r h => h.mono ?_
      rintro _ ps' ⟨h1, h2, h3⟩
      refine ⟨h1, h2.congr fun ρ => ?_, fun J' hJ' => ?_⟩
      · simp [hJ]
      · rw [hJ] at hJ'; cases hJ'
        exact h3

end Lemma.Link.WorldEnsure
