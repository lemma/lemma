module

public import Proofs.Query.RuleEnds
public import Proofs.Query.RuleSupplied
public import Proofs.Query.RustDecide
public import Proofs.QueryRecordElems
public import Proofs.CommonRust

/-! **The elements that `find` may find** (`find_elements`, `world.rs`): over each list that its
operand may be, the conditions at its elements up to the first that may not be `false`
(`conditions`), and the elements and families of each pending element that may be found there. The
places are those of `foundIn` over the whole list. -/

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

/-! ## The conditions -/

/-- The reps of the conditions `e` of `find` at `π` over the elements `ts`. -/
def findReps (R : Place → ARec) (π : Place) (e : Expr) (ts : List Thunk) : List ARep :=
  ts.mapIdx fun k t => (R (condPlace π e t k)).rep

theorem findReps_get (R : Place → ARec) (π : Place) (e : Expr) (ts : List Thunk) (k : Nat) :
    (findReps R π e ts)[k]? = ts[k]?.map fun t => (R (condPlace π e t k)).rep := by
  simp [findReps, List.getElem?_mapIdx]

/-- What `condition` says of whether an element may be forced: read only where its condition may be
`true`. -/
def maskB (R : Place → ARec) (π : Place) (e : Expr) (t : Thunk) (k : Nat) : Bool :=
  !(R (condPlace π e t k)).rep.mayBool true || forcedB R t

/-- The records that `condition` recalls are exact. -/
def CondExact (w : Late.World) (R : Place → ARec) (π : Place) (e : Expr) (t : Thunk) (k : Nat) : Prop :=
  Late.ARec.Rep w (condPlace π e t k) (R (condPlace π e t k)) ∧
    ∀ x Ψ, t = .pending x Ψ → (R (condPlace π e t k)).rep.mayBool true = true →
      Late.ARec.Rep w ⟨Ψ, x⟩ (R ⟨Ψ, x⟩)

/-- The places of the conditions of `find` over a list that its operand may be are below it. -/
theorem below_cond {c : Ctx} (hS : Stage c w) {Φ : Frame} {l e : Expr}
    (hg : Late.GoodP w c.ann ⟨Φ, .find l e⟩) {v : Value} {ts : List Thunk}
    (hn : ¬ Late.MayBePresent w ⟨Φ, l⟩) (hv : Late.MayOut w ⟨Φ, l⟩ (.val v)) (hts : v.asList? = some ts)
    {t : Thunk} {k : Nat} (ht : ts[k]? = some t) :
    Below w c.ann ⟨Φ, .find l e⟩ (condPlace ⟨Φ, .find l e⟩ e t k) := by
  refine below_element_place hS.fam hg (b := e) rfl (fun h => hn (hS.fam.changes _ h)) hv hts
    (List.mem_iff_getElem?.mpr ⟨k, ?_⟩)
  simp [elementPlaces, condPlace, ht]

/-- **`World::condition`**: the element `k` of a list, the rep of the condition there, and whether
the element may be forced. -/
theorem condition_spec (hS : Stage c w) {Φ : Frame} {l e : Expr}
    (A : At nodes c w R E id.val ⟨Φ, .find l e⟩ pi W heap ps) {i : Usize} {v : Value} {ts : List Thunk}
    (hnp : ¬ Late.MayBePresent w ⟨Φ, l⟩) (hm : Late.MayOut w ⟨Φ, l⟩ (.val v))
    (hv : ValueRep nodes heap i.val v)
    (hts : v.asList? = some ts) {ue : Usize} (hue : ExprRep nodes ue.val e) {k : Usize}
    (hk : k.val < ts.length) :
    eval.query.world.World.condition Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalSteps_listsMapBuffer
      W heap pi i ue k () ⦃ r =>
      Post nodes c w R E id.val ⟨Φ, .find l e⟩ W heap ps r.1 r.2.1 r.2.2.1 fun x _ => Fit r.2.2.1 64 ∧
        ThunkRep nodes r.2.2.1 x.1.val ts[k.val] ∧
        RepRep nodes r.2.2.1 x.2.1 (R (condPlace ⟨Φ, .find l e⟩ e ts[k.val] k.val)).rep ∧
        x.2.2 = maskB R ⟨Φ, .find l e⟩ e ts[k.val] k.val ∧
        CondExact w R ⟨Φ, .find l e⟩ e ts[k.val] k.val ⦄ := by
  have hbig := usize_big
  have H := hS.fam.ranked
  unfold eval.query.world.World.condition
  dsimp only
  refine spec_bind (table_room_spec _) ?_
  intro r0 hr0
  cases r0 with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    subst hr0
    rfl
  | Ok _ =>
  have hfit : heap.cells.val.length ≤ heapRoom := by simpa using hr0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [direct_row]
  simp only [Std.bind_assoc]
  refine spec_bind (element_spec heap i k v ts A.known.wf (by omega) hv hts hk) ?_
  rintro ⟨t, heap1⟩ ⟨hg1, ht1⟩
  dsimp only at hg1 ht1
  have hmem : ts[k.val] ∈ ts := List.getElem_mem hk
  have hidx : ts[k.val]? = some ts[k.val] := List.getElem?_eq_getElem hk
  generalize ts[k.val] = τ at ht1 hmem hidx ⊢
  obtain ⟨M1, A1⟩ := A.grow hg1.1 hg1.2.1 (hg1.2.2.2 A.known.core.small)
  have hl1 := hg1.2.2.1
  obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by
    have := list_len_some hv hts
    obtain ⟨n, -, hn⟩ := this
    simp; scalar_tac)
  have hk1' : k1.val = k.val + 1 := by simpa using hk1v
  simp only [hk1, uncurry,eval.query.astep.lists.allocated,bind_ok]
  obtain ⟨⟨cp,heap2⟩,call,hg2,hcp⟩ := spec_imp_exists (element_place_spec heap1 pi.expr pi.frame t k1 ue Φ (.find l e) τ (k.val + 1) e
    hg1.2.1 A.exprs (by omega) A1.rep.1 A.rep.2 ht1 (hk1' ▸ WordRep.of_val k1) hue)
  obtain ⟨bind,heq⟩ := direct_frame (p := pi) call
  simp only [bind,uncurry,bind_ok]
  rw [← heq]
  dsimp only at hg2 hcp
  obtain ⟨M2, A2⟩ := A1.grow hg2.1 hg2.2.1 (hg2.2.2.2 A1.known.core.small)
  have hl2 := hg2.2.2.1
  have hfit2 : Fit heap2 64 := by unfold Fit; omega
  have ht2 := heapExtends_thunk hg2.1 ht1
  have M12 := M1.trans M2
  simp only [WorldStorage.rep_eq,Std.bind_assoc]
  refine spec_bind (rep_spec A2 (ρ := condPlace ⟨Φ, .find l e⟩ e τ k.val) hcp
    (below_cond hS A.good hnp hm hts hidx)) ?_
  rintro ⟨r1, W1⟩ hr1
  simp only [uncurry,bind_ok]
  cases r1 with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    exact hr1.err.after M12
  | Ok val =>
  simp only [bind_ok]
  obtain ⟨ps3, n3, M3, K3, hval, hex⟩ := hr1
  dsimp only at M3 K3 hval hex
  have A3 := A2.next M3 K3
  refine spec_bind (pending_place_spec ht2) ?_
  rintro o ⟨ho1, ho2⟩
  cases τ with
  | ready x =>
    rw [ho1 x rfl]
    simp only [spec_ok]
    exact ⟨ps3, _, M12.trans M3, K3, hfit2, ht2, hval, by simp [maskB, forcedB], hex,
      fun _ _ h => (by cases h)⟩
  | pending x Ψ =>
    obtain ⟨q, rfl, hq⟩ := ho2 x Ψ rfl
    simp only
    refine spec_bind (QueryDecide.may_bool_spec hval true) ?_
    rintro b hb
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨ps3, _, M12.trans M3, K3, hfit2, ht2, hval, by simp [maskB, ← hb], hex,
        fun _ _ _ h => (by rw [← hb] at h; cases h)⟩
    | true =>
      simp only [↓reduceIte]
      simp only [WorldStorage.rep_eq,Std.bind_assoc]
      refine spec_bind (rep_spec A3 hq (below_listed H A.good (x := .find l e) rfl
        (fun _ hc => hnp (hS.fam.changes _ hc)) hm hts hmem)) ?_
      rintro ⟨r2, W2⟩ hr2
      simp only [uncurry,bind_ok]
      cases r2 with
      | Err h =>
        simp only [bind_ok, from_halt, spec_ok]
        exact hr2.err.after (M12.trans M3)
      | Ok val1 =>
        simp only [bind_ok]
        obtain ⟨ps4, n4, M4, K4, hval1, hex1⟩ := hr2
        dsimp only at M4 K4 hval1 hex1
        refine spec_bind (Lemma.Link.QuerySearch.rep_isEmptyB_spec hval1) ?_
        rintro b1 rfl
        simp only [spec_ok]
        refine ⟨ps4, _, (M12.trans M3).trans M4, K4, hfit2, ht2, hval, ?_, hex, ?_⟩
        · simp only [maskB, ← hb, forcedB, Bool.not_true, Bool.false_or]
          cases (R ⟨Ψ, x⟩).rep.isEmptyB <;> simp
        · intro x' Ψ' h _
          cases h
          exact hex1

/-- The first `m` elements of a list with their conditions, as `conditions` finds them. -/
structure CondsAt (nodes : List ir.program.Node) (heap : eval.heap.Heap) (w : Late.World)
    (R : Place → ARec) (π : Place) (e : Expr) (ts : List Thunk) (m : Nat)
    (us : List Usize) (reps : List eval.query.table.Rep) (forced : List Bool) : Prop where
  le : m ≤ ts.length
  thunks : List.Forall₂ (fun (i : Usize) t => ThunkRep nodes heap i.val t) us (ts.take m)
  reps : List.Forall₂ (RepRep nodes heap) reps ((findReps R π e ts).take m)
  len : forced.length = m
  forced : ∀ i t, i < m → ts[i]? = some t → forced[i]? = some (maskB R π e t i)
  exact : ∀ i t, i < m → ts[i]? = some t → CondExact w R π e t i

theorem CondsAt.mono {w : Late.World} {e : Expr} {ts : List Thunk} {m : Nat} {us : List Usize}
    {rs : List eval.query.table.Rep} {fs : List Bool} {heap' : eval.heap.Heap}
    (h : CondsAt nodes heap w R π e ts m us rs fs) (he : HeapExtends heap heap') :
    CondsAt nodes heap' w R π e ts m us rs fs :=
  ⟨h.le, h.thunks.imp fun _ _ x => heapExtends_thunk he x, h.reps.imp fun _ _ x =>
    WorldMono.repRep_mono he x, h.len, h.forced, h.exact⟩

theorem CondsAt.snoc {w : Late.World} {e : Expr} {ts : List Thunk} {m : Nat} {us : List Usize}
    {rs : List eval.query.table.Rep} {fs : List Bool}
    (h : CondsAt nodes heap w R π e ts m us rs fs) (hm : m < ts.length) {u : Usize}
    {r : eval.query.table.Rep} (hu : ThunkRep nodes heap u.val ts[m])
    (hr : RepRep nodes heap r (R (condPlace π e ts[m] m)).rep) (hx : CondExact w R π e ts[m] m) :
    CondsAt nodes heap w R π e ts (m + 1) (us ++ [u]) (rs ++ [r]) (fs ++ [maskB R π e ts[m] m]) := by
  have hrl : m < (findReps R π e ts).length := by simpa [findReps] using hm
  refine ⟨hm, ?_, ?_, by simp [h.len], ?_, ?_⟩
  · rw [List.take_succ_eq_append_getElem hm]
    exact List.rel_append h.thunks (.cons hu .nil)
  · rw [List.take_succ_eq_append_getElem hrl]
    refine List.rel_append h.reps (.cons ?_ .nil)
    simpa [findReps] using hr
  · intro i t hi ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [List.getElem?_append_left (by rw [h.len]; exact hi)]
      exact h.forced i t hi ht
    · rw [List.getElem?_eq_getElem hm, Option.some.injEq] at ht
      subst ht
      rw [List.getElem?_append_right (by rw [h.len]), h.len, Nat.sub_self]
      rfl
  · intro i t hi ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact h.exact i t hi ht
    · rw [List.getElem?_eq_getElem hm, Option.some.injEq] at ht
      subst ht
      exact hx

/-- `conditions` stops at the end of the list or after a condition that may not be `false`. -/
def CondsStop (R : Place → ARec) (π : Place) (e : Expr) (ts : List Thunk) (m : Nat) : Prop :=
  m = ts.length ∨ ∃ i t, i < m ∧ ts[i]? = some t ∧
    (R (condPlace π e t i)).rep.mayBool false = false

/-- **`World::conditions`**. -/
theorem conditions_spec (hS : Stage c w) {Φ : Frame} {l e : Expr}
    (A : At nodes c w R E id.val ⟨Φ, .find l e⟩ pi W heap ps) (hfit : Fit heap 64) {i : Usize}
    {v : Value} {ts : List Thunk}
    (hnp : ¬ Late.MayBePresent w ⟨Φ, l⟩) (hm : Late.MayOut w ⟨Φ, l⟩ (.val v))
    (hv : ValueRep nodes heap i.val v)
    (hts : v.asList? = some ts) {ue : Usize} (hue : ExprRep nodes ue.val e) :
    eval.query.world.World.conditions Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalSteps_listsMapBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      W heap pi i ue () ⦃ r =>
      Post nodes c w R E id.val ⟨Φ, .find l e⟩ W heap ps r.1 r.2.1 r.2.2.1 fun cs _ => Fit r.2.2.1 64 ∧
        ∃ m, CondsAt nodes r.2.2.1 w R ⟨Φ, .find l e⟩ e ts m cs.ts.val cs.reps.val
          cs.forced.val ∧ CondsStop R ⟨Φ, .find l e⟩ e ts m ⦄ := by
  unfold eval.query.world.World.conditions
  obtain ⟨n, hn, hnl⟩ := list_len_some hv hts
  have hnmax : ts.length ≤ Usize.max := by rw [← hnl]; scalar_tac
  simp only [hn, bind_ok, core.option.Option.expect, ofOption]
  unfold eval.query.world.World.conditions_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.query.world.World × eval.heap.Heap × Unit × alloc.vec.Vec Usize ×
        alloc.vec.Vec eval.query.table.Rep × alloc.vec.Vec Bool × Bool =>
      ts.length - x.2.2.2.2.1.val.length)
    (inv := fun x => ∃ ps1 k, Move nodes c w id.val W heap ps x.1 x.2.1 ps1 k ∧
      Known nodes c w R E id.val x.1 x.2.1 ps1 ∧ Fit x.2.1 64 ∧
      CondsAt nodes x.2.1 w R ⟨Φ, .find l e⟩ e ts x.2.2.2.2.1.val.length
        x.2.2.2.1.val x.2.2.2.2.1.val x.2.2.2.2.2.1.val ∧
      (x.2.2.2.2.2.2 = false → CondsStop R ⟨Φ, .find l e⟩ e ts x.2.2.2.2.1.val.length))
  · rintro ⟨W1, heap1, ⟨⟩, us, rs, fs, go⟩ ⟨ps1, k, M, K, hfit1, hc, hstop⟩
    dsimp only at M K hfit1 hc hstop ⊢
    unfold eval.query.world.World.conditions_loop.body
    dsimp only
    cases go with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨ps1, k, M, K, hfit1, _, hc, hstop rfl⟩
    | true =>
    simp only [↓reduceIte]
    by_cases hlt : alloc.vec.Vec.len rs < n
    swap
    · simp only [hlt, ↓reduceIte, spec_ok]
      refine ⟨ps1, k, M, K, hfit1, _, hc, Or.inl ?_⟩
      have h1 : ¬ rs.val.length < n.val := by simpa using hlt
      have := hc.le
      omega
    simp only [hlt, ↓reduceIte]
    have hlt' : rs.val.length < ts.length := by
      have : rs.val.length < n.val := by simpa using hlt
      omega
    have A1 := A.next M K
    refine spec_bind (condition_spec hS A1 hnp hm (heapExtends_value M.step.heap hv) hts hue
      (k := alloc.vec.Vec.len rs) (by simpa using hlt')) ?_
    rintro ⟨r1, W2, heap2, ⟨⟩⟩ hr1
    simp only [uncurry]
    cases r1 with
    | Err h =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
      exact hr1.err.after M
    | Ok x =>
      obtain ⟨t, r, f⟩ := x
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨ps2, j, M2, K2, hfit2, ht, hr, hf, hx⟩ := hr1
      simp only [alloc.vec.Vec.len_val] at ht hr hf hx
      dsimp only at M2 K2 hfit2 ht hr hf hx
      refine spec_bind (QueryDecide.may_bool_spec hr false) ?_
      rintro go1 hgo
      have hl1 : us.val.length = rs.val.length := by
        rw [hc.thunks.length_eq, List.length_take]; omega
      obtain ⟨us1, e1, hus1⟩ := Lemma.Link.gv_push_ok us t (by omega)
      obtain ⟨rs1, e2, hrs1⟩ := Lemma.Link.gv_push_ok rs r (by omega)
      obtain ⟨fs1, e3, hfs1⟩ := Lemma.Link.gv_push_ok fs f (by rw [hc.len]; omega)
      simp only [Lemma_irPlanTypingSlot.store,e1,e2,e3,uncurry,eval.query.astep.lists.allocated,bind_ok,spec_ok]
      have hl : rs1.val.length = rs.val.length + 1 := by simp [hrs1]
      refine ⟨⟨ps2, _, M.trans M2, K2, hfit2, ?_, fun h => ?_⟩, by omega⟩
      · rw [hl, hus1, hrs1, hfs1, hf]
        exact (hc.mono M2.step.heap).snoc hlt' ht hr hx
      · rw [hl]
        exact Or.inr ⟨rs.val.length, _, by omega, List.getElem?_eq_getElem hlt', by rw [← hgo, h]⟩
  · refine ⟨ps, 0, A.refl, A.known, hfit, ?_, by simp⟩
    refine ⟨by simp [alloc.vec.Vec.new], ?_, ?_, ?_, ?_, ?_⟩ <;> simp [alloc.vec.Vec.new]

/-! ## The elements that may be found -/

/-- `foundAt` over the conditions that `conditions` finds is `foundAt` over those of the whole list. -/
theorem foundAt_conds {w : Late.World} {e : Expr} {ts : List Thunk} {m : Nat} {us : List Usize}
    {rs : List eval.query.table.Rep} {fs : List Bool}
    (h : CondsAt nodes heap w R π e ts m us rs fs) {k : Nat} (hk : k < m) :
    foundAt ((findReps R π e ts).take m) fs k =
      foundAt (findReps R π e ts) (ts.map (forcedB R)) k := by
  have hkt : k < ts.length := lt_of_lt_of_le hk h.le
  unfold foundAt
  rw [List.take_take, Nat.min_eq_left (by omega), List.getElem?_take_of_lt hk,
    h.forced k _ hk (List.getElem?_eq_getElem hkt), findReps_get, List.getElem?_map,
    List.getElem?_eq_getElem hkt]
  simp only [Option.map_some, maskB]
  cases (R (condPlace π e ts[k] k)).rep.mayBool true <;> simp

/-- Behind a condition that may not be `false` nothing is found. -/
theorem foundAt_stop {e : Expr} {ts : List Thunk} {m : Nat} (h : CondsStop R π e ts m) {k : Nat}
    (hk : m ≤ k) (hkt : k < ts.length) (fs : List Bool) :
    foundAt (findReps R π e ts) fs k = false := by
  rcases h with rfl | ⟨i, t, hi, ht, hf⟩
  · omega
  · unfold foundAt
    have : ((findReps R π e ts).take k).all (ARep.mayBool false) = false := by
      rw [List.all_eq_false]
      refine ⟨(R (condPlace π e t i)).rep, ?_, by simp [hf]⟩
      refine List.mem_of_getElem? (i := i) ?_
      rw [List.getElem?_take_of_lt (by omega), findReps_get, ht]
      rfl
    rw [this, Bool.false_and]

/-- The conditions before one that `find` may reach are exact: `conditions` found them. -/
theorem conds_reach {w : Late.World} {e : Expr} {ts : List Thunk} {m : Nat} {us : List Usize}
    {rs : List eval.query.table.Rep} {fs : List Bool}
    (h : CondsAt nodes heap w R π e ts m us rs fs) (hs : CondsStop R π e ts m) {k : Nat}
    (hk : k < ts.length)
    (hpre : ∀ k' t', k' < k → ts[k']? = some t' →
      Late.MayOut w (condPlace π e t' k') (.val (.bool false))) : k < m := by
  by_contra hn
  rcases hs with rfl | ⟨i, t, hi, ht, hf⟩
  · exact hn hk
  · have := (Decide.rep_mayBool (h.exact i t hi ht).1 false).mpr (hpre i t (by omega) ht)
    rw [hf] at this
    cases this

/-- The records of one list that `find` needs are exact. -/
def FindExact (w : Late.World) (R : Place → ARec) (Φ : Frame) (l e : Expr) (ts : List Thunk) : Prop :=
  ∀ k t, ts[k]? = some t →
    (∀ k' t', k' < k → ts[k']? = some t' →
      Late.MayOut w (condPlace ⟨Φ, .find l e⟩ e t' k') (.val (.bool false))) →
    Late.ARec.Rep w (condPlace ⟨Φ, .find l e⟩ e t k) (R (condPlace ⟨Φ, .find l e⟩ e t k)) ∧
      ∀ x Ψ, t = .pending x Ψ →
        Late.MayOut w (condPlace ⟨Φ, .find l e⟩ e t k) (.val (.bool true)) →
        Late.ARec.Rep w ⟨Ψ, x⟩ (R ⟨Ψ, x⟩)

/-- **`World::found_elements`**: the pending elements of one list that may be found. -/
theorem found_elements_spec (hS : Stage c w) {Φ : Frame} {l e : Expr}
    (A : At nodes c w R E id.val ⟨Φ, .find l e⟩ pi W heap ps) (hfit : Fit heap 64) {i : Usize}
    {v : Value} {ts : List Thunk}
    (hnp : ¬ Late.MayBePresent w ⟨Φ, l⟩) (hm : Late.MayOut w ⟨Φ, l⟩ (.val v))
    (hv : ValueRep nodes heap i.val v)
    (hts : v.asList? = some ts) {ue : Usize} (hue : ExprRep nodes ue.val e)
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    eval.query.world.World.found_elements Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalSteps_listsMapBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      W heap pi i ue el () ⦃ r =>
      Post nodes c w R E id.val ⟨Φ, .find l e⟩ W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' =>
        Fit r.2.2.1 64 ∧
        Added nodes R r.2.2.1 ps' r.2.2.2.1 T0 F (· ∈ foundIn R ⟨Φ, .find l e⟩ e ts) ∧
        FindExact w R Φ l e ts ⦄ := by
  have H := hS.fam.ranked
  unfold eval.query.world.World.found_elements
  refine spec_bind (conditions_spec hS A hfit hnp hm hv hts hue) ?_
  rintro ⟨r1, W1, heap1, ⟨⟩⟩ hr1
  simp only [uncurry]
  cases r1 with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact hr1.err
  | Ok cs =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨ps1, n, M, K, hfit1, m, hc, hstop⟩ := hr1
  dsimp only at M K hfit1 hc hstop
  have A1 := A.next M K
  have hfe : FindExact w R Φ l e ts := by
    intro k t ht hpre
    have hkm := conds_reach hc hstop (List.getElem?_eq_some_iff.mp ht).1 hpre
    obtain ⟨h1, h2⟩ := hc.exact k t hkm ht
    exact ⟨h1, fun x Ψ hx hb => h2 x Ψ hx ((Decide.rep_mayBool h1 true).mpr hb)⟩
  -- the places found among the first `k` elements
  let src : Nat → Place → Prop := fun k ρ => ∃ j, j < k ∧ ts[j]? = some (.pending ρ.expr ρ.frame) ∧
    foundAt (findReps R ⟨Φ, .find l e⟩ e ts) (ts.map (forcedB R)) j = true
  have hsrc : ∀ ρ, ρ ∈ foundIn R ⟨Φ, .find l e⟩ e ts ↔ src m ρ := by
    intro ρ
    rw [mem_foundIn]
    constructor
    · rintro ⟨j, hj, hf⟩
      refine ⟨j, ?_, hj, hf⟩
      by_contra hn
      have h0 := foundAt_stop hstop (by omega) (List.getElem?_eq_some_iff.mp hj).1
        (ts.map (forcedB R))
      rw [show foundAt (findReps R ⟨Φ, .find l e⟩ e ts) (ts.map (forcedB R)) j = true from hf] at h0
      cases h0
    · rintro ⟨j, -, hj, hf⟩
      exact ⟨j, hj, hf⟩
  have hml := hc.le
  have hrl : cs.reps.val.length = m := by
    rw [hc.reps.length_eq, List.length_take]; simp [findReps]; omega
  obtain ⟨reads,run,count⟩ := spec_imp_exists (QueryDecide.find_reads_spec
    (nodes := nodes) (heap := heap1) (ar := (findReps R ⟨Φ, .find l e⟩ e ts).take m)
    (alloc.vec.Vec.deref cs.reps) (alloc.vec.Vec.deref cs.forced)
    (by rw [Lemma.Proofs.deref_val]; exact hc.reps)
    (by rw [Lemma.Proofs.deref_val,hc.len,← hc.reps.length_eq,hrl]))
  rw [run,bind_ok]
  refine spec_bind (Pₘ := fun r => Post nodes c w R E id.val ⟨Φ, .find l e⟩ W1 heap1 ps1 r.1 r.2.1 heap1
    fun _ ps' => Added nodes R heap1 ps' r.2.2.1 T0 F (src m)) ?_ ?_
  swap
  · rintro ⟨r, W2, el2, ⟨⟩⟩ h
    simp only [uncurry, spec_ok]
    exact (h.after M).mono fun _ _ h => ⟨hfit1, h.congr hsrc, hfe⟩
  unfold eval.query.world.World.found_elements_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.query.world.World × eval.query.world.Elems × Unit × Usize =>
      m - x.2.2.2.val)
    (inv := fun x => ∃ ps2 n, x.2.2.2.val ≤ m ∧
      Move nodes c w id.val W1 heap1 ps1 x.1 heap1 ps2 n ∧ Known nodes c w R E id.val x.1 heap1 ps2 ∧
      Added nodes R heap1 ps2 x.2.1 T0 F (src x.2.2.2.val))
  · rintro ⟨W2, el2, ⟨⟩, k⟩ ⟨ps2, n2, hk, M2, K2, hel2⟩
    dsimp only at hk M2 K2 hel2 ⊢
    have A2 := A1.next M2 K2
    unfold eval.query.world.World.found_elements_loop.body
    dsimp only
    by_cases hlt : k < alloc.vec.Vec.len cs.reps
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < m := by rw [← hrl]; simpa using hlt
      have hkt : k.val < ts.length := by omega
      have htk : (ts.take m)[k.val]? = some ts[k.val] := by
        rw [List.getElem?_take_of_lt hlt', List.getElem?_eq_getElem hkt]
      obtain ⟨t, ht, hth⟩ := Lemma.Link.forall₂_getElem?' hc.thunks htk
      rw [vec_index_ok ht, bind_ok]
      obtain ⟨k', hk', hk'v⟩ := usize_add_ok (x := k) (y := 1#usize)
        (by have := alloc.vec.Vec.len_ineq cs.reps; simp; omega)
      have hk'' : k'.val = k.val + 1 := by simpa using hk'v
      have hstep : ∀ ρ, src k'.val ρ ↔ src k.val ρ ∨ (ts[k.val] = .pending ρ.expr ρ.frame ∧
          foundAt (findReps R ⟨Φ, .find l e⟩ e ts) (ts.map (forcedB R)) k.val = true) := by
        intro ρ
        simp only [src, hk'']
        constructor
        · rintro ⟨j, hj, h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact Or.inl ⟨j, hj, h1, h2⟩
          · rw [List.getElem?_eq_getElem hkt, Option.some.injEq] at h1
            exact Or.inr ⟨h1, h2⟩
        · rintro (⟨j, hj, h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨j, by omega, h1, h2⟩
          · exact ⟨k.val, by omega, by rw [List.getElem?_eq_getElem hkt, h1], h2⟩
      have hmem : ts[k.val] ∈ ts := List.getElem_mem hkt
      generalize ts[k.val] = τ at hth hstep hmem
      refine spec_bind (pending_place_spec hth) ?_
      rintro o ⟨ho1, ho2⟩
      cases τ with
      | ready x =>
        rw [ho1 x rfl]
        simp only [hk', bind_ok, spec_ok]
        exact ⟨⟨ps2, n2, by omega, M2, K2, hel2.congr fun ρ => by simp [hstep]⟩, by omega⟩
      | pending x Ψ =>
        obtain ⟨q, rfl, hq⟩ := ho2 x Ψ rfl
        simp only
        refine spec_bind (QueryDecide.found_at_spec (alloc.vec.Vec.deref cs.reps)
          (alloc.vec.Vec.deref cs.forced)
          (ar := (findReps R ⟨Φ, .find l e⟩ e ts).take m) (by rw [Lemma.Proofs.deref_val]; exact hc.reps) (by
            rw [List.length_take, Lemma.Proofs.deref_val, hc.len]
            simp [findReps]; omega) reads k count) ?_
        intro b hb
        have hb' : b = foundAt (findReps R ⟨Φ, .find l e⟩ e ts) (ts.map (forcedB R)) k.val := by
          rw [hb, Lemma.Proofs.deref_val]; exact foundAt_conds hc hlt'
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hk', bind_ok, spec_ok]
          exact ⟨⟨ps2, n2, by omega, M2, K2, hel2.congr fun ρ => by simp [hstep, ← hb']⟩, by omega⟩
        | true =>
          simp only [↓reduceIte]
          simp only [eval.query.world.World.add_from,WorldStorage.try_recall_eq,Std.bind_assoc]
          refine spec_bind (recall_spec A2 hq (below_listed H A.good (x := .find l e) rfl
            (fun _ hc => hnp (hS.fam.changes _ hc)) hm hts hmem)) ?_
          rintro ⟨r2, W3⟩ hr2
          simp only [uncurry,bind_ok]
          cases r2 with
          | Err h =>
            simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
            exact hr2.err.after M2
          | Ok rec =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,Std.bind_assoc]
            obtain ⟨ps3, j, M3, K3, hrec3⟩ := hr2
            dsimp only at M3 K3 hrec3
            refine spec_bind (added_one (hel2.mono (heapExtends_refl _) M3.step.places) hrec3
              (hfit1.mono (by omega)) K3.core.placesRoom) ?_
            rintro ⟨res,el3,⟨⟩⟩ ⟨rfl,hel3⟩
            simp only [hk', uncurry,eval.query.astep.lists.allocated,bind_ok,spec_ok]
            refine ⟨⟨ps3, _, by omega, M2.trans M3, K3, hel3.trans.congr fun ρ => ?_⟩, by omega⟩
            rw [hstep, ← hb', Thunk.pending.injEq]
            obtain ⟨Φ', e'⟩ := ρ
            simp only [Place.mk.injEq, and_true]
            constructor
            · rintro (h | ⟨rfl, rfl⟩)
              · exact Or.inl h
              · exact Or.inr ⟨rfl, rfl⟩
            · rintro (h | ⟨rfl, rfl⟩)
              · exact Or.inl h
              · exact Or.inr ⟨rfl, rfl⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hke : k.val = m := by
        have : ¬ k.val < cs.reps.val.length := by simpa using hlt
        omega
      rw [hke] at hel2
      exact ⟨ps2, n2, M2, K2, hel2⟩
  · refine ⟨ps1, 0, by simp, A1.refl, A1.known,
      Added.none (hel.mono M.step.heap M.step.places) ?_⟩
    rintro ρ ⟨j, hj, -⟩
    simp at hj

/-! ## `find_elements` -/

/-- The loop of `found_in_lists` is a loop over the lists. -/
theorem found_in_lists_eq (ls : Slice Usize) (ue : Usize) :
    eval.query.world.World.found_in_lists Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalSteps_listsMapBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      W heap pi ls ue =
      fun el host => loop (fun (x : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems ×
          Unit × Usize) => eachBody ⟨ls⟩ (fun W h i el =>
            eval.query.world.World.found_elements Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalSteps_listsMapBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) W h pi i ue el) x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
        (W, heap, el, host, 0#usize) := by
  funext el host
  unfold eval.query.world.World.found_in_lists eval.query.world.World.found_in_lists_loop
  congr 1

/-- The node of `find`, or of anything else. -/
theorem find_node {i : Nat} {x : Expr} (hx : ExprRep nodes i x) :
    (∃ l e L E, nodes[i]? = some (.Find l e) ∧ x = .find L E ∧ ExprRep nodes l.val L ∧
      ExprRep nodes e.val E) ∨
    (∃ n, nodes[i]? = some n ∧ (∀ l e, n ≠ .Find l e) ∧ ∀ l e, x ≠ .find l e) := by
  cases hx with
  | find h hl he => exact Or.inl ⟨_, _, _, _, h, rfl, hl, he⟩
  | _ => refine Or.inr ⟨_, by assumption, ?_, ?_⟩ <;> intro _ _ h <;> cases h

/-- **`World::find_elements`**: the elements that `find` may find in each list that its operand may
be. -/
theorem find_elements_spec (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    (hfit : Fit heap 64) {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    eval.query.world.World.find_elements Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalSteps_listsMapBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      W heap pi el () ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' => Fit r.2.2.1 64 ∧
        Added nodes R r.2.2.1 ps' r.2.2.2.1 T0 F (· ∈ foundSrc R π) ∧
        ∀ l e v ts, π.expr = .find l e → ¬ Late.MayBePresent w ⟨π.frame, l⟩ →
          Late.MayOut w ⟨π.frame, l⟩ (.val v) → v.asList? = some ts →
          FindExact w R π.frame l e ts ⦄ := by
  have hN := A.known.core.nodesEq
  have H := hS.fam.ranked
  obtain ⟨Φ, x⟩ := π
  unfold eval.query.world.World.find_elements
  rcases find_node A.rep.2 with ⟨u, ue, l, e, hnode, rfl, hu, hue⟩ | ⟨n, hn, hG, hx⟩
  swap
  · rw [s1_node_index W.ctx pi n (hN ▸ hn), bind_ok]
    have hdone : (ok (core.result.Result.Ok (), W, heap, el, ()) : Result (core.result.Result Unit
        eval.query.table.Halt × eval.query.world.World × eval.heap.Heap ×
        eval.query.world.Elems × Unit)) ⦃ r =>
      Post nodes c w R E id.val ⟨Φ, x⟩ W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' => Fit r.2.2.1 64 ∧
        Added nodes R r.2.2.1 ps' r.2.2.2.1 T0 F (· ∈ foundSrc R ⟨Φ, x⟩) ∧
        ∀ l e v ts, x = .find l e → ¬ Late.MayBePresent w ⟨Φ, l⟩ →
          Late.MayOut w ⟨Φ, l⟩ (.val v) → v.asList? = some ts →
          FindExact w R Φ l e ts ⦄ := by
      rw [spec_ok]
      refine A.ok ⟨hfit, Added.none hel fun ρ => ?_, fun l e _ _ h => absurd h (hx _ _)⟩
      cases x <;> first | exact absurd rfl (hx _ _) | simp [foundSrc]
    cases n <;> first | exact hdone | exact absurd rfl (hG _ _)
  rw [s1_node_index W.ctx pi _ (hN ▸ hnode), bind_ok]
  dsimp only
  simp only [WorldStorage.rep_eq,Std.bind_assoc]
  refine spec_bind (rep_spec A (p := { pi with expr := u }) (ρ := ⟨Φ, l⟩) ⟨A.rep.1, hu⟩
    (below_operand H A.good (Or.inr (Or.inl rfl)))) ?_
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
    refine spec_bind (lists_of_spec hrep) ?_
    intro ls hls
    have hlen : (alloc.vec.Vec.mk ls).val.length = _ := hls.length_eq
    rw [found_in_lists_eq]
    refine spec_mono (each_spec A1 hfit (items := ⟨ls⟩)
      (src := fun k ρ => ∃ v, (listsOf (R ⟨Φ, l⟩).rep)[k]? = some v ∧
        ρ ∈ foundIn R ⟨Φ, .find l e⟩ e ((v.asList?).getD []))
      (Q := fun k => ∀ v, (listsOf (R ⟨Φ, l⟩).rep)[k]? = some v → ∀ ts, v.asList? = some ts →
        FindExact w R Φ l e ts) ?_
      (hel.mono (heapExtends_refl _) M.step.places)) ?_
    · intro k i hi W2 heap2 ps2 n2 M2 K2 hfit2 el1 E1 F1 hel1
      obtain ⟨v, hv, hvr⟩ := Lemma.Ir.forall₂_getElem? hls hi
      obtain ⟨hmv, ⟨ts, hts⟩, hn⟩ := (listsOf_rep hrec).mp (List.mem_of_getElem? hv)
      refine spec_mono (found_elements_spec hS (A1.next M2 K2) hfit2 hn hmv
        (heapExtends_value M2.step.heap hvr) hts hue hel1) fun r h => h.mono ?_
      rintro _ ps' ⟨h1, h2, h3⟩
      refine ⟨h1, h2.congr fun ρ => ?_, fun v' hv' ts' hts' => ?_⟩
      · simp [hv, hts]
      · rw [hv] at hv'; cases hv'
        rw [hts] at hts'; cases hts'
        exact h3
    · rintro ⟨r2, W2, heap2, el2, ⟨⟩⟩ hr2
      refine (hr2.after M).mono fun _ ps' ⟨h1, h2, h3⟩ => ⟨h1, h2.congr fun ρ => ?_, ?_⟩
      · simp only [foundSrc, List.mem_flatMap]
        constructor
        · rintro ⟨v, hv, hρ⟩
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hv
          exact ⟨k, by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hk).1, v, hk, hρ⟩
        · rintro ⟨k, -, v, hk, hρ⟩
          exact ⟨v, List.mem_of_getElem? hk, hρ⟩
      · intro l' e' v ts h hn hv hts
        cases h
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ((listsOf_rep hrec).mpr ⟨hv, ⟨ts, hts⟩, hn⟩)
        exact h3 k (by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hk).1) v hk ts hts

end Lemma.Link.WorldEnsure
