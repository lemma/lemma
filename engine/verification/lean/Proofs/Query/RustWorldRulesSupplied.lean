module
public import Proofs.Machine.History

public import Proofs.Query.RustWorldElemsAdd
public import Proofs.Query.RustWorldRulesGrow
public import Proofs.Query.RustSearchSupplied
public import Proofs.Query.RustWorldGlobalReq

/-! Part C9b of goal 5: **the loop of `World::supplied_rules`.** Over the outcomes `outs` that
`supplied_outcomes` gives, the rep gains each (`Rep::add`, `supAdd`) and the elements gain those of
each value (`add_elements`, `valEls`). Then `supplied_rules` itself (`supplied_rules_R`: the outcomes
are exactly `Supplied`, at most two, and `Top` is joined), and the two facts of the model that match
it with `givenRep` (`supplied_given_same`) and `suppliedEls` (`supEls_iff`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir Lemma.Ir.Record Lemma.Ir.RecordJoin Lemma.Link.Lists Lemma.Link.TableSpec
open Lemma.Link.QueryTable

variable {nodes : List ir.program.Node}

/-- The rep with the outcomes `Os` added in order (`Rep::add`). -/
noncomputable def supAdd (A : ARep) (Os : List Outcome) : ARep :=
  Os.foldl (fun a O => ARep.join eqvV a (ARep.ofOutcome O)) A

/-- The elements of the values among the outcomes `Os` (`add_elements`). -/
def SupEls (Os : List Outcome) (t : Thunk) : Prop :=
  ∃ x, Outcome.val x ∈ Os ∧ t ∈ valEls x

/-- The rows of a table that is the value of an outcome, none for a violation. -/
def outKeyed : Outcome → Nat
  | .val x => keyedLen x
  | .violation _ _ => 0

/-- The rows of the tables among the values of a list of outcomes (rd-run-12): the cells
`add_elements` makes are two a row (`add_elements_spec`). -/
def supKeyed (Os : List Outcome) : Nat := (Os.map outKeyed).sum

theorem supKeyed_take_succ {Os : List Outcome} {k : Nat} {O : Outcome} (hk : Os[k]? = some O) :
    supKeyed (Os.take (k + 1)) = supKeyed (Os.take k) + outKeyed O := by
  rw [supKeyed, supKeyed, List.take_add_one, hk, Option.toList_some, List.map_append,
    List.sum_append]
  simp

theorem supKeyed_take_le {Os : List Outcome} (k : Nat) : supKeyed (Os.take k) ≤ supKeyed Os := by
  have : supKeyed Os = supKeyed (Os.take k) + supKeyed (Os.drop k) := by
    rw [supKeyed, supKeyed, supKeyed, ← List.sum_append, ← List.map_append, List.take_append_drop]
  omega

/-- The outcomes `Supplied` hold no table: the violation `shape` and a list of one row. -/
theorem supKeyed_supplied {c : Ctx} {N : Nat} {Φ : Frame} {l : Nat} {T : Ty} {Os : List Outcome}
    (h : ∀ o, o ∈ Os ↔ Supplied c N Φ l T o) : supKeyed Os = 0 := by
  unfold supKeyed
  refine List.sum_eq_zero fun n hn => ?_
  obtain ⟨O, hO, rfl⟩ := List.mem_map.mp hn
  cases (h O).mp hO with
  | shape => rfl
  | rows => rfl

/-- The invariant of the loop of `supplied_rules`. -/
def SupInv (nodes : List ir.program.Node) (heap0 : eval.heap.Heap) (Os : List Outcome) (A : ARep)
    (el0 : eval.query.world.Elems) (E0 : Thunk → Prop)
    (x : eval.heap.Heap × eval.query.table.Rep × eval.query.world.Elems × Usize) : Prop :=
  ∃ (heap : eval.heap.Heap) (rep : eval.query.table.Rep) (el : eval.query.world.Elems) (k : Usize)
    (C : ARep), x = (heap, rep, el, k) ∧ k.val ≤ Os.length ∧
    Grew nodes heap0 heap (2 * supKeyed (Os.take k.val)) ∧ (CellsSmall heap0 → CellsSmall heap) ∧
    RepRep nodes heap rep C ∧ ARep.Same C (supAdd A (Os.take k.val)) ∧
    el.families = el0.families ∧
    ThunksOf nodes heap el.elems (fun t => E0 t ∨ SupEls (Os.take k.val) t)

/-- What the loop of `supplied_rules` gives. -/
def SupPost (nodes : List ir.program.Node) (heap0 : eval.heap.Heap) (Os : List Outcome) (A : ARep)
    (el0 : eval.query.world.Elems) (E0 : Thunk → Prop)
    (r : eval.heap.Heap × eval.query.table.Rep × eval.query.world.Elems) : Prop :=
  Grew nodes heap0 r.1 (2 * supKeyed Os) ∧ (CellsSmall heap0 → CellsSmall r.1) ∧
    (∃ C, RepRep nodes r.1 r.2.1 C ∧ ARep.Same C (supAdd A Os)) ∧
    r.2.2.families = el0.families ∧ ThunksOf nodes r.1 r.2.2.elems (fun t => E0 t ∨ SupEls Os t)

theorem supAdd_snoc (A : ARep) (Os : List Outcome) (O : Outcome) :
    supAdd A (Os ++ [O]) = ARep.join eqvV (supAdd A Os) (ARep.ofOutcome O) := by
  simp [supAdd, List.foldl_append]

abbrev SupCursor := eval.heap.Heap × eval.query.table.Rep × eval.query.world.Elems × Usize

abbrev SupHistory (outs : alloc.vec.Vec eval.outcome.Outcome) (check : SupCursor → Prop) :=
  Machine.History (fun (h,r,el,k) => eval.query.world.World.supplied_rules_loop.body outs h r el k)
    (fun z _ => check z)

/-- **The loop of `supplied_rules`**, for a small heap (each value holds at most `2^30` elements),
with the exact count of its cells: two a row of a table among the values (`supKeyed`). -/
theorem supplied_rules_loop_spec {heap0 : eval.heap.Heap} (hw0 : WfHeap nodes heap0)
    (hcs0 : CellsSmall heap0) (outs : alloc.vec.Vec eval.outcome.Outcome) {Os : List Outcome}
    (hO : List.Forall₂ (OutcomeRep nodes heap0) outs.val Os) {rep0 : eval.query.table.Rep}
    {A : ARep} (hA : RepRep nodes heap0 rep0 A) (el0 : eval.query.world.Elems) {E0 : Thunk → Prop}
    (hE : ThunksOf nodes heap0 el0.elems E0)
    (hroom : 3 * (heap0.cells.val.length + 2 * supKeyed Os) + 2 ^ 31 + 3 ≤ Usize.max) :
    eval.query.world.World.supplied_rules_loop heap0 rep0 el0 outs 0#usize
      ⦃ q => SupHistory outs (SupInv nodes heap0 Os A el0 E0) (heap0,rep0,el0,0#usize) q ∧
        SupPost nodes heap0 Os A el0 E0 q ⦄ := by
  have hlen : outs.val.length = Os.length := hO.length_eq
  have hmax := alloc.vec.Vec.len_ineq outs
  unfold eval.query.world.World.supplied_rules_loop
  apply invariantHistory
    (measure := fun q => Os.length + 1 - q.2.2.2.val)
    (inv := SupInv nodes heap0 Os A el0 E0)
  · rintro x ⟨heap1, rep1, el1, k, C1, rfl, hk, hG1, hsm1, hC1, hC1s, hfam1, hT1⟩
    dsimp only
    unfold eval.query.world.World.supplied_rules_loop.body
    by_cases hlt : k < alloc.vec.Vec.len outs
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < Os.length := by
        have : k.val < outs.val.length := by simpa using hlt
        omega
      obtain ⟨o, O, hu, hOk, ho⟩ := forall₂_getElem?_both hO (i := k.val) (by omega)
      rw [alloc.vec.Vec.index_slice_index, (vec_index_usize_eq_ok_iff _ _ _).mpr hu, bind_ok]
      have hw1 := hG1.2.1
      have ho1 : OutcomeRep nodes heap1 o O := heapExtends_outcome hG1.1 ho
      have hcs1 := hsm1 hcs0
      have hc1 : heap1.cells.val.length ≤ heap0.cells.val.length + 2 * supKeyed (Os.take k.val) :=
        hG1.2.2.1
      have hks := supKeyed_take_succ hOk
      have hkO := supKeyed_take_le (Os := Os) (k.val + 1)
      rw [hks] at hkO
      have hsz := repSize_le hC1
      step with rep_add_spec hw1 eqvV (eqvV_iff hw1) hC1 ho1 (by omega) as ⟨rep2, C2, hC2, hC2s⟩
      have htake := take_succ_of hOk
      obtain ⟨k2, hk2, hk2v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; omega)
      have hk2' : k2.val = k.val + 1 := by simpa using hk2v
      have hS2 : ARep.Same C2 (supAdd A (Os.take (k.val + 1))) := by
        rw [htake, supAdd_snoc]
        exact ARep.Same.trans' hC2s (ARep.Same.join' eqvV hC1s (ARep.Same.refl _))
      cases ho with
      | @val v x hx =>
        simp only [outKeyed] at hks hkO
        have hx1 : ValueRep nodes heap1 v.val x := heapExtends_value hG1.1 hx
        have hvl := valEls_length_le hcs1 hx1
        step with add_elements_spec hw1 hx1 hT1 (by omega) as ⟨heap2, el2, hG2, hHG2, hfam2, hT2⟩
        clear hHG2
        rw [hk2, bind_ok, spec_ok]
        refine ⟨⟨heap2, rep2, el2, k2, C2, rfl, by omega,
          (hG1.trans hG2).mono (by rw [hk2']; omega), fun h => hG2.2.2.2 (hsm1 h),
          repRep_mono hG2.1 hC2, by rw [hk2']; exact hS2, hfam2.trans hfam1, ?_⟩, ?_⟩
        · rw [hk2', htake]
          refine thunksOf_iff hT2 (fun t => ?_)
          simp only [SupEls, List.mem_append, List.mem_singleton]
          constructor
          · rintro ((h | ⟨y, hy, ht⟩) | h)
            · exact Or.inl h
            · exact Or.inr ⟨y, Or.inl hy, ht⟩
            · exact Or.inr ⟨x, Or.inr rfl, h⟩
          · rintro (h | ⟨y, hy | hy, ht⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr ⟨y, hy, ht⟩)
            · cases hy; exact Or.inr ht
        · show Os.length + 1 - k2.val < Os.length + 1 - k.val
          omega
      | violation hne hs =>
        simp only [outKeyed] at hks hkO
        rw [hk2]
        simp only [bind_ok]
        refine (spec_ok (cont (heap1, rep2, el1, k2))).mpr ?_
        refine ⟨⟨heap1, rep2, el1, k2, C2, rfl, by omega, hG1.mono (by rw [hk2']; omega), hsm1,
          hC2, by rw [hk2']; exact hS2, hfam1, ?_⟩, ?_⟩
        · rw [hk2', htake]
          refine thunksOf_iff hT1 (fun t => ?_)
          simp only [SupEls, List.mem_append, List.mem_singleton]
          constructor
          · rintro (h | ⟨y, hy, ht⟩)
            · exact Or.inl h
            · exact Or.inr ⟨y, Or.inl hy, ht⟩
          · rintro (h | ⟨y, hy | hy, ht⟩)
            · exact Or.inl h
            · exact Or.inr ⟨y, hy, ht⟩
            · cases hy
        · show Os.length + 1 - k2.val < Os.length + 1 - k.val
          omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : k.val = Os.length := by
        have : ¬ k.val < outs.val.length := by simpa using hlt
        omega
      rw [hie, List.take_length] at hC1s hT1
      rw [hie, List.take_length] at hG1
      exact ⟨hG1, hsm1, ⟨C1, hC1, hC1s⟩, hfam1, hT1⟩
  · refine ⟨heap0, rep0, el0, 0#usize, A, rfl, by simp, (Grew.refl hw0).mono (by omega), id, hA,
      by simpa [supAdd] using ARep.Same.refl A, rfl, ?_⟩
    exact thunksOf_iff hE (fun t => by simp [SupEls])

/-! ## `supplied_rules` -/

/-- The load bound of `supplied_rules`: at most `9 + 2^32` cells (`supplied_outcomes`, then the
elements of at most two values), each holding at most `2^52` and the count of the cells
(`heapGrow_of_small`). -/
def supF (n : Nat) : Nat := n + (2 ^ 32 + 9) * (2 ^ 52 + n + 2 ^ 32 + 10)

theorem grows_supF : Grows supF :=
  ⟨fun _ _ h => Nat.add_le_add h (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_left h _) _) _)), fun _ => Nat.le_add_right _ _⟩

/-- What `supplied_rules` gives at the `given` `l` of the frame `Φ` whose member is `m`: the world
kept, the heap grown within the bound `B`, and for the outcomes `Os` that are exactly `Supplied`,
the rep `Same` as `A` with `Os` added and `Top` joined, the families kept and the elements gained
those of the values of `Os`. -/
def SupRPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (B : Nat) (Φ : Frame)
    (l : Nat) (m : MemberDecl) (A : ARep) (el0 : eval.query.world.Elems) (E0 : Thunk → Prop)
    (r : eval.query.world.World × eval.heap.Heap × eval.query.table.Rep × eval.query.world.Elems) :
    Prop :=
  r.1 = W ∧ StpR nodes w wid T W heap ps W r.2.1 ps ∧ load W r.2.1 ps ≤ B ∧ CellsSmall r.2.1 ∧
    ∃ Os : List Outcome, Os.length ≤ 2 ∧ (∀ o, o ∈ Os ↔ Supplied w.ctx w.rowLimit Φ l m.ty o) ∧
      (∃ C, RepRep nodes r.2.1 r.2.2.1 C ∧ ARep.Same C (ARep.join eqvV (supAdd A Os) topR)) ∧
      r.2.2.2.families = el0.families ∧
      ThunksOf nodes r.2.1 r.2.2.2.elems (fun t => E0 t ∨ SupEls Os t)

/-- **`World::supplied_rules`** at a `given` that no argument binds, of a member `m` of the
definition of its instance. Premises: the context of the world against `w` (`CtxAgree`, `WHeap`,
`δRust`), the state (`WfHeap`, `WorldRep`, `CellsSmall`), and a room on the cells (it follows from
`HeapBytes` on a 64-bit target, `cells_le_of_bytes`, or from a room on the load). -/
theorem supplied_rules_R {w : World} {wid : Bool} {T : List Key} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place}
    (hca : Encode.CtxAgree W.ctx w.ctx.prog w.ctx.ann) (hH : WHeap nodes W.ctx heap w)
    (hδ : w.ctx.δ = δRust) (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    (hcs : CellsSmall heap) {p : eval.outcome.Place} {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hp : PlaceRep nodes heap p ⟨Φ, .given l fb⟩) (hb : Φ.instance.argument l = none)
    {D : Definition} {m : MemberDecl}
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    {rep : eval.query.table.Rep} {A : ARep} (hA : RepRep nodes heap rep A)
    {el : eval.query.world.Elems} {E0 : Thunk → Prop} (hE : ThunksOf nodes heap el.elems E0)
    (hroom : 3 * heap.cells.val.length + 2 ^ 34 ≤ Usize.max) :
    eval.query.world.World.supplied_rules W heap p rep el ⦃ SupRPost nodes w wid T W heap ps
      (supF (load W heap ps)) Φ l m A el E0 ⦄ := by
  have hwe := hH.wfExprs
  have hN := hH.nodes
  subst hN
  have hc0 : heap.cells.val.length ≤ load W heap ps := by unfold load; omega
  unfold eval.query.world.World.supplied_rules
  step with QuerySearch.supplied_outcomes_spec (c := w.ctx) ⟨hca.prog, hH.wfProg, hδ, hca.tables⟩
    (Lemma.Machine.gvInternAt_of hwe) hw hcs hp (fun _ => ⟨D, m, hD, hm⟩) W.rows_limit
    (by omega) as ⟨outs, heap1, _, hg1, hlen, hnb, hall⟩
  clear hnb
  obtain ⟨Os, hO, -, hOs⟩ := hall D m hb hD hm
  have hOl : Os.length ≤ 2 := by rw [← hO.length_eq]; exact hlen
  have hk0 := supKeyed_supplied hOs
  have hc1 := hg1.2.2.1
  have hcs1 := hg1.2.2.2 hcs
  step with supplied_rules_loop_spec hg1.2.1 hcs1 outs hO (repRep_mono hg1.1 hA) el
    (thunksOf_mono hg1.1 hE) (by omega) as ⟨heap2, rep1, el1, _, hpost⟩
  obtain ⟨hg2, hsm2, ⟨C1, hC1, hC1s⟩, hfam, hT⟩ := hpost
  have hcs2 := hsm2 hcs1
  have hc2 := hg2.2.2.1
  step with parts_empty_spec W.ctx.program.exprs.nodes.val heap2 as ⟨p0, hp0⟩
  have hsz := repSize_le hC1
  step with rep_join_spec eqvV (eqvV_iff hg2.2.1) hC1 (b := .Top p0) (B := topR) hp0
    (by have : topR.size = 0 := rfl; omega) as
    ⟨rep2, C2, hC2, hC2s⟩
  have hgr : HeapGrow W.ctx.program.exprs.nodes.val ((9 + 2 ^ 32) * (2 ^ 52 +
      heap.cells.val.length + (9 + 2 ^ 32) + 1)) heap heap2 :=
    heapGrow_of_small hw (heapExtends_trans hg1.1 hg2.1) hg2.2.1 hcs2 (by omega)
  obtain ⟨hst, hld⟩ := stpR_heap h hgr
  refine ⟨rfl, hst, ?_, hcs2, Os, hOl, ?_, ⟨C2, hC2, ?_⟩, hfam, hT⟩
  · unfold supF
    exact hld.trans (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _)
  · intro o
    rw [hOs, h.rowsLimit]
  · exact ARep.Same.trans' hC2s (ARep.Same.join' eqvV hC1s (ARep.Same.refl _))

/-- What `supplied_rules` gives, with its exact count of cells (rd-run-12): the world kept, at most
`9` new cells (`supplied_outcomes`; the values `Supplied` hold no table, so `add_elements` makes
none, `supKeyed_supplied`), and the outcomes of `SupRPost`. -/
def SupCPost (nodes : List ir.program.Node) (w : World) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (Φ : Frame) (l : Nat) (m : MemberDecl) (A : ARep)
    (el0 : eval.query.world.Elems) (E0 : Thunk → Prop)
    (r : eval.query.world.World × eval.heap.Heap × eval.query.table.Rep × eval.query.world.Elems) :
    Prop :=
  r.1 = W ∧ HeapExtends heap r.2.1 ∧ WfHeap nodes r.2.1 ∧
    r.2.1.cells.val.length ≤ heap.cells.val.length + 9 ∧ CellsSmall r.2.1 ∧
    ∃ Os : List Outcome, Os.length ≤ 2 ∧ (∀ o, o ∈ Os ↔ Supplied w.ctx w.rowLimit Φ l m.ty o) ∧
      (∃ C, RepRep nodes r.2.1 r.2.2.1 C ∧ ARep.Same C (ARep.join eqvV (supAdd A Os) topR)) ∧
      r.2.2.2.families = el0.families ∧
      ThunksOf nodes r.2.1 r.2.2.2.elems (fun t => E0 t ∨ SupEls Os t)

abbrev SupResult := eval.query.world.World × eval.heap.Heap × eval.query.table.Rep × eval.query.world.Elems

/-- All overwritten accumulators, including the last one before the Top join. -/
def SupTrace (W : eval.query.world.World) (h : eval.heap.Heap) (p : eval.outcome.Place)
    (rep : eval.query.table.Rep) (el : eval.query.world.Elems) (q : SupResult) : Prop :=
  ∃ outs h1 mid empty nodes Os A E C,
    eval.query.astep.supplied_outcomes W.ctx h p W.rows_limit = ok (outs,h1) ∧
    QuerySearch.OutcomeWork W.ctx h p W.rows_limit (outs,h1) ∧
    WfHeap nodes h ∧
    outs.val.length ≤ 2 ∧ List.Forall₂ (OutcomeRep nodes h1) outs.val Os ∧ supKeyed Os = 0 ∧
    HeapExtends h1 q.2.1 ∧
    eval.query.world.World.supplied_rules_loop h1 rep el outs 0#usize = ok (q.2.1,mid,q.2.2.2) ∧
    SupHistory outs (SupInv nodes h1 Os A el E) (h1,rep,el,0#usize) (q.2.1,mid,q.2.2.2) ∧
    eval.query.table.Parts.empty = ok empty ∧ RepRep nodes q.2.1 mid C ∧
    RepRep nodes q.2.1 (.Top empty) topR ∧ mid.join (.Top empty) = ok q.2.2.1

/-- **`World::supplied_rules` with its exact count of cells** (rd-run-12, for the ledger): at most
`9` cells, those of `supplied_outcomes`. -/
theorem supplied_rules_cells {w : World} {wid : Bool} {T : List Key} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place}
    (hca : Encode.CtxAgree W.ctx w.ctx.prog w.ctx.ann) (hH : WHeap nodes W.ctx heap w)
    (hδ : w.ctx.δ = δRust) (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    (hcs : CellsSmall heap) {p : eval.outcome.Place} {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hp : PlaceRep nodes heap p ⟨Φ, .given l fb⟩) (hb : Φ.instance.argument l = none)
    {D : Definition} {m : MemberDecl}
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    {rep : eval.query.table.Rep} {A : ARep} (hA : RepRep nodes heap rep A)
    {el : eval.query.world.Elems} {E0 : Thunk → Prop} (hE : ThunksOf nodes heap el.elems E0)
    (hroom : 3 * heap.cells.val.length + 2 ^ 34 ≤ Usize.max) :
    eval.query.world.World.supplied_rules W heap p rep el ⦃ q => SupTrace W heap p rep el q ∧ SupCPost nodes w W heap Φ l m A el E0 q ⦄ := by
  have hwe := hH.wfExprs
  have hN := hH.nodes
  subst hN
  unfold eval.query.world.World.supplied_rules
  step with with_call (QuerySearch.supplied_outcomes_spec (c := w.ctx) ⟨hca.prog, hH.wfProg, hδ, hca.tables⟩
    (Lemma.Machine.gvInternAt_of hwe) hw hcs hp (fun _ => ⟨D, m, hD, hm⟩) W.rows_limit
    (by omega)) as ⟨outs, heap1, create, work, hg1, hlen, hnb, hall⟩
  clear hnb
  obtain ⟨Os, hO, -, hOs⟩ := hall D m hb hD hm
  have hOl : Os.length ≤ 2 := by rw [← hO.length_eq]; exact hlen
  have hk0 := supKeyed_supplied hOs
  have hc1 := hg1.2.2.1
  have hcs1 := hg1.2.2.2 hcs
  step with with_call (supplied_rules_loop_spec hg1.2.1 hcs1 outs hO (repRep_mono hg1.1 hA) el
    (thunksOf_mono hg1.1 hE) (by omega)) as ⟨heap2, rep1, el1, loopCall, hist, hpost⟩
  obtain ⟨hg2, hsm2, ⟨C1, hC1, hC1s⟩, hfam, hT⟩ := hpost
  have hcs2 := hsm2 hcs1
  have hc2 := hg2.2.2.1
  step with with_call (parts_empty_spec W.ctx.program.exprs.nodes.val heap2) as ⟨p0, fresh, hp0⟩
  have hsz := repSize_le hC1
  step with with_call (rep_join_spec eqvV (eqvV_iff hg2.2.1) hC1 (b := .Top p0) (B := topR) hp0
    (by have : topR.size = 0 := rfl; omega)) as
    ⟨rep2, joined, C2, hC2, hC2s⟩
  have hc21 : heap2.cells.val.length ≤ heap.cells.val.length + 9 := by
    have : heap2.cells.val.length ≤ heap1.cells.val.length + 2 * supKeyed Os := hc2
    omega
  refine ⟨⟨outs,heap1,rep1,p0,_,Os,A,E0,C1,create,work,hw,hlen,hO,hk0,hg2.1,loopCall,hist,
    fresh,hC1,hp0,joined⟩,rfl, heapExtends_trans hg1.1 hg2.1, hg2.2.1, hc21, hcs2, Os, hOl, ?_, ⟨C2, hC2, ?_⟩,
    hfam, hT⟩
  · intro o
    rw [hOs, h.rowsLimit]
  · exact ARep.Same.trans' hC2s (ARep.Same.join' eqvV hC1s (ARep.Same.refl _))

/-! ## The model: `givenRep` and `suppliedEls` -/

/-- A rep that adds no instance and no other value, and is not a rigid value. -/
def NoIO (Y : ARep) : Prop := (∀ r, Y ≠ .single r) ∧ Y.parts.insts = [] ∧ Y.parts.other = []

/-- Joining `Top` forgets the lists: a rep that adds no instance and no other value adds nothing
under `Top`. -/
theorem join_topR_noIO (X : ARep) {Y : ARep} (h : NoIO Y) :
    ARep.Same (ARep.join eqvV (ARep.join eqvV X Y) topR) (ARep.join eqvV X topR) := by
  obtain ⟨hs, hi, ho⟩ := h
  cases Y with
  | single r => exact absurd rfl (hs r)
  | top q =>
    simp only [ARep.parts] at hi ho
    cases X <;>
      simp [ARep.join, topR, AParts.join, AParts.atTop, AParts.empty, ARep.Same, AParts.Same, hi, ho]
  | plain g q =>
    simp only [ARep.parts] at hi ho
    cases X with
    | single r =>
      simp only [ARep.join]
      split_ifs <;>
        simp [topR, AParts.join, AParts.atTop, AParts.empty, ARep.Same, AParts.Same, hi, ho]
    | _ =>
      simp [ARep.join, topR, AParts.join, AParts.atTop, AParts.empty, ARep.Same, AParts.Same, hi, ho]

/-- Outcomes that add no instance and no other value add nothing under `Top`. -/
theorem supAdd_topR {Os : List Outcome} (h : ∀ O ∈ Os, NoIO (ARep.ofOutcome O)) (A : ARep) :
    ARep.Same (ARep.join eqvV (supAdd A Os) topR) (ARep.join eqvV A topR) := by
  induction Os generalizing A with
  | nil => exact ARep.Same.refl _
  | cons O Os ih =>
    have he : supAdd A (O :: Os) = supAdd (ARep.join eqvV A (ARep.ofOutcome O)) Os := rfl
    rw [he]
    exact ARep.Same.trans' (ih (fun O' hO' => h O' (List.mem_cons_of_mem _ hO')) _)
      (join_topR_noIO A (h O List.mem_cons_self))

/-- A list is not rigid. -/
theorem not_rigid_list (ts : List Thunk) : ¬ (Value.list ts).Rigid := by
  intro hr
  cases hr with
  | scalar h => simp [view] at h

/-- The outcomes `Supplied` add no instance and no other value: a violation, or a list. -/
theorem noIO_supplied {c : Ctx} {N : Nat} {Φ : Frame} {l : Nat} {T : Ty} {o : Outcome}
    (h : Supplied c N Φ l T o) : NoIO (ARep.ofOutcome o) := by
  cases h with
  | shape =>
    simp only [Ctx.raise, ARep.ofOutcome]
    split <;> exact ⟨fun r h => (by cases h), rfl, rfl⟩
  | rows hT hN =>
    simp only [ARep.ofOutcome, not_rigid_list, ↓reduceIte]
    exact ⟨fun r h => (by cases h), rfl, rfl⟩

/-- **The rep of `supplied_rules` is `givenRep`**: at a `given` whose value may still change
(`OpenedAt`), the outcomes `Supplied` joined, then `Top`, are `Same` as `Top` joined. -/
theorem supplied_given_same {w : World} {π : Place} (hπ : OpenedAt w π) {c : Ctx} {N : Nat}
    {Φ : Frame} {l : Nat} {T : Ty} {Os : List Outcome} (hOs : ∀ o ∈ Os, Supplied c N Φ l T o)
    (A : ARep) : ARep.Same (ARep.join eqvV (supAdd A Os) topR) (givenRep w π A) := by
  simp only [givenRep, hπ, ↓reduceIte]
  exact supAdd_topR (fun O hO => noIO_supplied (hOs O hO)) A

theorem rowDef?_eq_some {T : Ty} {dd : Nat} : rowDef? T = some dd ↔ QuerySearch.RowsOf T dd := by
  unfold rowDef?
  split
  · rename_i hx
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact Classical.choose_spec hx
    · intro hR; exact QuerySearch.rowsOf_unique (Classical.choose_spec hx) hR
  · rename_i hx
    simp only [reduceCtorEq, false_iff]
    exact fun hR => hx ⟨dd, hR⟩

theorem rowDef?_eq_none {T : Ty} : rowDef? T = none ↔ ∀ dd, ¬ QuerySearch.RowsOf T dd := by
  unfold rowDef?
  split
  · rename_i hx
    simp only [reduceCtorEq, false_iff, not_forall, not_not]
    exact hx
  · rename_i hx
    simp only [true_iff]
    exact fun dd hR => hx ⟨dd, hR⟩

/-- **The elements of `supplied_rules` are `suppliedEls`**: at a `given` that no argument binds,
whose value may still change, the elements of the values of the outcomes `Supplied` at the row
limit of the world. -/
theorem supEls_iff {w : World} {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition}
    {m : MemberDecl} (hb : Φ.instance.argument l = none)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hU : w.Unsettled Φ l m.ty) {Os : List Outcome}
    (hOs : ∀ o, o ∈ Os ↔ Supplied w.ctx w.rowLimit Φ l m.ty o) (t : Thunk) :
    SupEls Os t ↔ t ∈ suppliedEls w ⟨Φ, .given l fb⟩ := by
  have hmo : memberOf? w Φ.instance l = some m := by simp [memberOf?, hD, hm]
  have hS : SupEls Os t ↔ ∃ dd, QuerySearch.RowsOf m.ty dd ∧
      Key.rows (Φ.keyOf l ++ [.position 0]) ≤ w.rowLimit ∧
      t = .ready (.inst (.mk dd (Φ.keyOf l ++ [.position 0]) [])) := by
    simp only [SupEls, hOs, QuerySearch.supplied_iff]
    constructor
    · rintro ⟨x, hx | ⟨dd, hR, hN, hx⟩, ht⟩
      · simp [Ctx.raise] at hx
      · simp only [QuerySearch.rowsValue, Outcome.val.injEq] at hx
        subst hx
        simp only [valEls, Value.asList?, Option.getD_some, List.mem_singleton] at ht
        exact ⟨dd, hR, hN, ht⟩
    · rintro ⟨dd, hR, hN, rfl⟩
      exact ⟨_, Or.inr ⟨dd, hR, hN, rfl⟩, by simp [valEls, Value.asList?]⟩
  rw [hS]
  simp only [suppliedEls, hmo, hb, hU, and_self, ↓reduceIte]
  rcases hrd : rowDef? m.ty with _ | dd0
  · have hno := rowDef?_eq_none.mp hrd
    simp only [List.not_mem_nil, iff_false, not_exists, not_and]
    exact fun dd hR => absurd hR (hno dd)
  · have hR0 := rowDef?_eq_some.mp hrd
    simp only
    split_ifs with hN
    · simp only [List.mem_singleton]
      constructor
      · rintro ⟨dd, hR, -, rfl⟩
        rw [QuerySearch.rowsOf_unique hR hR0]
      · rintro rfl; exact ⟨dd0, hR0, hN, rfl⟩
    · simp only [List.not_mem_nil, iff_false, not_exists, not_and]
      exact fun dd _ h => absurd h hN

end Lemma.Link.QueryWorld
