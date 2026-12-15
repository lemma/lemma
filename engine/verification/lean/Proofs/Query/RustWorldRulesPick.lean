module
public import Proofs.Query.RustWorldRulesElems
public import Proofs.Apply.Cells
public import Proofs.Steps.StepBinder

/-! Part C9b of goal 5: `element_rules` and `pick_rules` (`world.rs`) against `elementRep`,
`pickRep`, `elemReads` and `pickReads` (QueryRecordJoin.lean, QueryRecord.lean) at the map of the
records of the world (`recOf`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {nodes : List ir.program.Node} {w : World} {wid : Bool} {g : Nat → Nat}

/-! ## Small functions -/

theorem exprRep_binder_inv {i : Nat} {x : Expr} {u : Usize} (hx : ExprRep nodes i x)
    (hn : nodes[i]? = some (.Binder u)) : ∃ k, x = .binder k ∧ NatRep u k := by
  cases hx <;> simp_all

theorem exprRep_some_node {i : Nat} {x : Expr} (hx : ExprRep nodes i x) :
    ∃ n, nodes[i]? = some n := by
  cases hx <;> exact ⟨_, by assumption⟩

theorem exprRep_binder_node {i k : Nat} (hx : ExprRep nodes i (.binder k)) :
    ∃ u, nodes[i]? = some (.Binder u) ∧ NatRep u k := by
  cases hx
  exact ⟨_, ‹_›, ‹_›⟩

theorem node_index_usize (ctx : eval.context.Ctx) (place : eval.outcome.Place)
    {n : ir.program.Node} (h : ctx.program.exprs.nodes.val[place.expr.val]? = some n) :
    ctx.program.exprs.nodes.index_usize place.expr = ok n := by
  simp [alloc.vec.Vec.index_usize, h]

/-- **`is_element`**: whether the place is an element binder (`Place.IsElement`). -/
theorem is_element_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {p : eval.outcome.Place}
    {π : Place} (hN : ctx.program.exprs.nodes.val = nodes) (hw : WfHeap nodes heap)
    (hroom : heap.cells.val.length < Usize.max) (hp : PlaceRep nodes heap p π) :
    eval.query.astep.is_element ctx heap p ⦃ b => (b = true ↔ π.IsElement) ⦄ := by
  obtain ⟨hf, hx⟩ := hp
  obtain ⟨n, hn⟩ := exprRep_some_node hx
  unfold eval.query.astep.is_element
  rw [s1_node_index ctx p n (hN ▸ hn), bind_ok]
  have hnot : (∀ u, n ≠ .Binder u) → ¬ π.IsElement := by
    rintro hne ⟨k, hk, -⟩
    rw [hk] at hx
    obtain ⟨u, hu, -⟩ := exprRep_binder_node hx
    rw [hu] at hn
    cases hn
    exact hne u rfl
  cases n with
  | Binder u =>
    obtain ⟨k, hk, hku⟩ := exprRep_binder_inv hx hn
    step with Lemma.Link.Apply.frame_positions_spec hw hroom hf as ⟨pos, hpos⟩
    have hlen := hpos.length_eq
    by_cases hlt : u < alloc.vec.Vec.len pos
    · simp only [hlt, ↓reduceIte]
      have hlt' : u.val < pos.val.length := by simpa using hlt
      obtain ⟨v, hv⟩ : ∃ v, pos.val[u.val]? = some v :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hv, bind_ok, spec_ok]
      obtain ⟨n0, hn0, hvn⟩ : ∃ n0, π.frame.positions[u.val]? = some n0 ∧ NatRep v n0 := by
        obtain ⟨a, b, ha, hb, hab⟩ := forall₂_getElem?_both hpos (i := u.val) hlt'
        rw [hv] at ha; cases ha
        exact ⟨b, hb, hab⟩
      have hku' : u.val = k := hku.1
      simp only [Place.IsElement, hk, Expr.binder.injEq, exists_eq_left', ← hku', hn0,
        Option.some.injEq, decide_eq_true_eq]
      rw [← hvn.1]
      constructor
      · rintro rfl; rfl
      · intro h0; exact usize_ext (by simpa using h0)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : pos.val.length ≤ u.val := by simpa using hlt
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨k', hk', h0⟩
      rw [hk] at hk'
      cases hk'
      have := (List.getElem?_eq_some_iff.mp h0).1
      rw [← hku.1] at this
      omega
  | _ =>
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    exact hnot (fun u h => (nomatch h))

/-- **`pending_place`**: the place of a pending thunk, none for a ready one. -/
theorem pending_place_spec {heap : eval.heap.Heap} {t : Usize} {τ : Thunk}
    (ht : ThunkRep nodes heap t.val τ) :
    eval.query.world.pending_place heap t ⦃ o => (∀ v, τ = .ready v → o = none) ∧
      ∀ x Ψ, τ = .pending x Ψ → ∃ p, o = some p ∧ PlaceRep nodes heap p ⟨Ψ, x⟩ ⦄ := by
  unfold eval.query.world.pending_place
  cases ht with
  | ready hc hv =>
    rw [given_index_cell heap t _ hc, bind_ok, spec_ok]
    exact ⟨fun _ _ => rfl, fun _ _ h => (nomatch h)⟩
  | pending hc he hf =>
    rw [given_index_cell heap t _ hc, bind_ok, spec_ok]
    refine ⟨fun _ h => (nomatch h), fun x Ψ h => ?_⟩
    cases h
    exact ⟨_, rfl, hf, he⟩

/-- `joinForced` of accumulators of the same sets. -/
theorem joinForced_same (R : Place → ARec) :
    ∀ (ts : List Thunk) {A B : ARep}, ARep.Same A B →
      ARep.Same (joinForced R ts A) (joinForced R ts B)
  | [], _, _, h => h
  | t :: ts, _, _, h => by
    simp only [joinForced, List.foldl_cons]
    exact joinForced_same R ts (ARep.Same.join' eqvV h (ARep.Same.refl _))

theorem thunkRep_lt {heap : eval.heap.Heap} {i : Nat} {τ : Thunk} (h : ThunkRep nodes heap i τ) :
    i < heap.cells.val.length := by
  cases h with
  | ready hc _ => exact (List.getElem?_eq_some_iff.mp hc).1
  | pending hc _ _ => exact (List.getElem?_eq_some_iff.mp hc).1

theorem forall₂_thunk_lt {heap : eval.heap.Heap} : ∀ {xs : List Nat} {ts : List Thunk},
    List.Forall₂ (fun i t => ThunkRep nodes heap i t) xs ts → ∀ x ∈ xs, x < heap.cells.val.length
  | [], [], .nil => by simp
  | _ :: _, _ :: _, .cons h hs => by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact thunkRep_lt h
    · exact forall₂_thunk_lt hs y hy

/-- The elements of a record of the model are at most the cells. -/
theorem recordRep_elems_le {heap : eval.heap.Heap} {ps : List Place}
    {r : eval.query.table.Record} {a : ARec} (h : RecordRep nodes heap ps r a) :
    a.elems.length ≤ heap.cells.val.length := by
  obtain ⟨-, ⟨xs, hxs, hf⟩, -⟩ := h
  rw [← hf.length_eq]
  have hsub : xs.toFinset ⊆ Finset.range heap.cells.val.length := fun x hx =>
    Finset.mem_range.mpr (forall₂_thunk_lt hf x (List.mem_toFinset.mp hx))
  have hc := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hxs.2.1, Finset.card_range] at hc

/-! ## The joins -/

theorem eqvV_iff {heap : eval.heap.Heap} (hw : WfHeap nodes heap) :
    ∀ (i j : Usize) (x y : Value), ValueRep nodes heap i.val x → ValueRep nodes heap j.val y →
      (eqvV x y = true ↔ i = j) := by
  intro i j x y hx hy
  simp only [eqvV, decide_eq_true_eq]
  constructor
  · rintro rfl
    exact usize_ext (valueRep_inj hw _ _ _ hx hy)
  · rintro rfl
    exact valueRep_fun' _ _ _ hx hy

theorem topR_size : topR.size = 0 := rfl

/-- The rep `Top(Parts::empty())` stands for `topR`. -/
theorem top_empty_rep {heap : eval.heap.Heap} {p : eval.query.table.Parts}
    (hp : PartsRep nodes heap p AParts.empty) : RepRep nodes heap (.Top p) topR := hp

/-! ## What a rule function gives -/

/-- What a rule function of `compute` gives from the world `W0` of the places `ps0`, the rep
standing for `A0` and the reads holding the places of `S0`: a world that keeps it and the records of
its finished places (`StpR`) within the load `B`; on `Ok`, the rep standing for `F R` (up to
`ARep.Same`), the places `Fin R` finished and the reads holding those of `S0` and `Rd R`; on `Err`,
a place not finished of which `Er R` holds. `R` is the map of the records of the world after it
(`recOf`). -/
def RulePost (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (B : Nat)
    (F : (Place → ARec) → ARep) (Rd Fin : (Place → ARec) → List Place) (S0 : Place → Prop)
    (Er : (Place → ARec) → Place → Prop)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.table.Rep × eval.query.table.IdSet) : Prop :=
  ∃ ps', StpR nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧ load q.2.1 q.2.2.1 ps' ≤ B ∧
    (CellsSmall heap0 → CellsSmall q.2.2.1) ∧
    (q.1 = .Ok () →
      (∃ C, RepRep nodes q.2.2.1 q.2.2.2.1 C ∧ ARep.Same C (F (recOf nodes q.2.1 q.2.2.1 ps'))) ∧
      (∀ σ ∈ Fin (recOf nodes q.2.1 q.2.2.1 ps'), ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' σ a) ∧
      PlacesOf ps' q.2.2.2.2 (fun σ => S0 σ ∨ σ ∈ Rd (recOf nodes q.2.1 q.2.2.1 ps'))) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      Er (recOf nodes q.2.1 q.2.2.1 ps') σ)

theorem placesOf_iff {ps : List Place} {s : eval.query.table.IdSet} {S S' : Place → Prop}
    (h : PlacesOf ps s S) (he : ∀ σ, S σ ↔ S' σ) : PlacesOf ps s S' := by
  obtain ⟨xs, hs, hl, hS⟩ := h
  exact ⟨xs, hs, hl, fun σ => (he σ).symm.trans (hS σ)⟩

/-- The bound of a rule function that recalls a list and forces its elements: `recall`, then
`by_elements` over at most as many elements as cells. -/
def pickF (g : Nat → Nat) (n : Nat) : Nat := (byF g)^[recF g n] (recF g n)

theorem grows_pickF {g : Nat → Nat} (hg : Grows g) : Grows (pickF g) := by
  have hB := grows_byF hg
  have hR := grows_recF hg
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · unfold pickF
    exact (iterate_mono hB _ (hR.1 hab)).trans (iterate_le_iterate hB (hR.1 hab) _)
  · exact (hR.2 n).trans (le_iterate hB _ _)

/-- The list place of an element binder is that of an element. -/
theorem elemList_isElement {π lp : Place} (h : elemList? π = some lp) : π.IsElement := by
  obtain ⟨Φ, x⟩ := π
  cases x <;> simp only [elemList?, reduceCtorEq] at h
  rename_i k
  refine ⟨k, rfl, ?_⟩
  simp only [Frame.positions, List.getElem?_map]
  revert h
  split
  · rename_i hk; intro; simp [hk]
  · intro h; cases h

/-- The list place of an element binder bound to a pending thunk. -/
theorem elemList_of {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} (hpos : Φ.positions[k]? = some 0)
    (hb : Φ.binders[k]? = some (.pending l Ψ)) : elemList? ⟨Φ, .binder k⟩ = some ⟨Ψ, l⟩ := by
  simp only [Frame.positions, Frame.binders, List.getElem?_map] at hpos hb
  simp only [elemList?]
  cases e : Φ.bound[k]? with
  | none => rw [e] at hpos; cases hpos
  | some y =>
    rw [e] at hpos hb
    obtain ⟨⟨t, n⟩, x⟩ := y
    simp only [Option.map_some, Option.some.injEq] at hpos hb
    subst hpos hb
    rfl

/-- No list place for an element binder bound to a ready thunk. -/
theorem elemList_ready {Φ : Frame} {k : Nat} {v : Value}
    (hb : Φ.binders[k]? = some (.ready v)) : elemList? ⟨Φ, .binder k⟩ = none := by
  simp only [Frame.binders, List.getElem?_map] at hb
  simp only [elemList?]
  cases e : Φ.bound[k]? with
  | none => rfl
  | some y =>
    rw [e] at hb
    obtain ⟨⟨t, n⟩, x⟩ := y
    simp only [Option.map_some, Option.some.injEq] at hb
    subst hb
    rfl

/-- **`element_rules`** (`MayOut.unknown`, `element`; `MayRead'.element`): `elementRep`, the reads
`elemReads`, the list place and the places of its pending elements finished; on `Err`, the list
place or the place of one of its pending elements, not finished. -/
theorem element_rules_R (hR : RecallFSpec nodes w wid g) (hg : Grows g) (hwe : WfExprs nodes)
    {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hN : W.ctx.program.exprs.nodes.val = nodes) (hw : WfHeap nodes heap)
    (h : WorldRep nodes heap W w wid ps T) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) {rep : eval.query.table.Rep} {A : ARep}
    (hA : RepRep nodes heap rep A) {reads : eval.query.table.IdSet} {S : Place → Prop}
    (hS : PlacesOf ps reads S) (hroom : 6 * pickF g (load W heap ps) + 3 ≤ Usize.max) :
    eval.query.world.World.element_rules W heap p rep reads ⦃ RulePost nodes w wid T W heap ps
      (pickF g (load W heap ps)) (fun R => elementRep R π A) (fun R => elemReads R π)
      (fun R => (elemList? π).toList ++ elemReads R π) S
      (fun R σ => elemList? π = some σ ∨ σ ∈ elemReads R π) ⦄ := by
  have hE := grows_pickF hg
  have hB := grows_byF hg
  have hRf := grows_recF hg
  have hL0 : load W heap ps ≤ pickF g (load W heap ps) := hE.2 _
  have hc0 : heap.cells.val.length + ps.length ≤ load W heap ps := by unfold load; omega
  obtain ⟨Φ, x⟩ := π
  unfold eval.query.world.World.element_rules
  step with is_element_spec hN hw (by omega) hp as ⟨b, hb⟩
  by_cases hbt : b = true
  · have hel := hb.mp hbt
    simp only [hbt, ↓reduceIte]
    obtain ⟨k, hk, hpos⟩ := hel
    dsimp only at hk hpos
    subst hk
    step with parts_empty_spec nodes heap as ⟨pp, hpp⟩
    have hszA := repSize_le hA
    step with rep_join_spec eqvV (eqvV_iff hw) hA (top_empty_rep hpp)
      (by rw [topR_size]; omega) as ⟨rep1, C1, hC1, hC1s⟩
    obtain ⟨u, hu, hku⟩ := exprRep_binder_node hp.2
    rw [node_index_usize W.ctx p (hN ▸ hu), bind_ok]
    dsimp only
    have hkl : u.val < Φ.binders.length := by
      have := (List.getElem?_eq_some_iff.mp hpos).1
      simp only [Frame.positions, List.length_map] at this
      simp only [Frame.binders, List.length_map]
      rw [hku.1]; exact this
    obtain ⟨t, ht, τ, hτ, htτ⟩ := s1_frame_binder_some heap hw hp.1 u hkl
    rw [ht, bind_ok]
    dsimp only
    rw [hku.1] at hτ
    step with pending_place_spec htτ as ⟨o, ho1, ho2⟩
    cases τ with
    | ready v =>
      rw [ho1 v rfl]
      simp only [spec_ok]
      have hnone := elemList_ready hτ
      refine ⟨ps, StpR.refl hw h, hL0, id, fun _ => ⟨⟨C1, hC1, ?_⟩, ?_, ?_⟩, fun e he => (nomatch he)⟩
      · have hel' : (⟨Φ, .binder k⟩ : Place).IsElement := ⟨k, rfl, hpos⟩
        simp only [elementRep, hnone, hel', ↓reduceIte]
        exact hC1s
      · simp [hnone, elemReads]
      · exact placesOf_iff hS (fun σ => by simp [hnone, elemReads])
    | pending l Ψ =>
      obtain ⟨lp, rfl, hlp⟩ := ho2 l Ψ rfl
      dsimp only
      have hsome := elemList_of hpos hτ
      have hrr : recF g (load W heap ps) + 2 ≤ Usize.max := by
        have : recF g (load W heap ps) ≤ pickF g (load W heap ps) := le_iterate hB _ _
        omega
      step with hR W heap ps T lp ⟨Ψ, l⟩ hw h hlp hrr as
        ⟨r, W1, heap1, ps1, hS1, hmem1, hl1, hok1, herr1, hfo1, hcs1⟩
      have hl1E : recF g (load W heap ps) ≤ pickF g (load W heap ps) := le_iterate hB _ _
      cases r with
      | Err e =>
        obtain ⟨rfl, hu1⟩ := herr1 e rfl
        rw [branch_err', bind_ok]
        simp only [from_residual_err', bind_ok, spec_ok]
        refine ⟨ps1, hS1, hl1.trans hl1E, hcs1, fun h => (nomatch h), fun e' he' => ?_⟩
        injection he' with he'
        subst he'
        exact ⟨⟨Ψ, l⟩, heapExtends_place hS1.1.ext hlp, hu1, Or.inl hsome⟩
      | Ok val =>
        obtain ⟨a, hra, hFa⟩ := hok1 val rfl
        rw [branch_ok', bind_ok]
        dsimp only
        have hts := recordRep_elems hra
        have hlen := recordRep_elems_le hra
        have hcl1 : heap1.cells.val.length ≤ load W1 heap1 ps1 := by unfold load; omega
        have hbd : (byF g)^[a.elems.length] (load W1 heap1 ps1) ≤ pickF g (load W heap ps) :=
          (iterate_mono hB _ hl1).trans
            (iterate_le_iterate hB (show a.elems.length ≤ recF g (load W heap ps) by omega) _)
        refine spec_mono (by_elements_R hR hg hwe hS1.1.wf hS1.1.rep val hts
          (repRep_mono hS1.1.ext hC1) (placesOf_mono hS1.1.pre hS) (by omega)) ?_
        rintro ⟨r2, W2, heap2, rep2, reads2⟩ ⟨ps2, hS2, hl2, hcs2, hok2, herr2⟩
        dsimp only at hS2 hl2 hok2 herr2 ⊢
        have hnd1 := hS1.1.rep.table.2.1
        have hnd2 := hS2.1.rep.table.2.1
        obtain ⟨hF2, -⟩ := recOf_stable hS2.keepsR hS2.1.ext hS2.1.pre hnd1 hnd2 hFa
        have hRa : recOf nodes W2 heap2 ps2 ⟨Ψ, l⟩ = a := recOf_eq hnd2 hF2
        have hel' : (⟨Φ, .binder k⟩ : Place).IsElement := ⟨k, rfl, hpos⟩
        refine ⟨ps2, hS1.trans hS2, hl2.trans hbd, fun x => hcs2 (hcs1 x), fun hO => ?_,
          fun e he => ?_⟩
        · obtain ⟨⟨C, hC, hCs⟩, hfin, hrd⟩ := hok2 hO
          refine ⟨⟨C, hC, ?_⟩, ?_, ?_⟩
          · simp only [elementRep, hsome, hel', ↓reduceIte, hRa]
            exact ARep.Same.trans' hCs (joinForced_same _ _ hC1s)
          · intro σ hσ
            simp only [hsome, Option.toList_some, elemReads, hRa, List.mem_append,
              List.mem_singleton] at hσ
            rcases hσ with rfl | hσ
            · exact ⟨a, hF2⟩
            · exact hfin σ hσ
          · simpa only [elemReads, hsome, hRa] using hrd
        · obtain ⟨σ, hσ, hpe, hu⟩ := herr2 e he
          exact ⟨σ, hpe, hu, Or.inr (by simp only [elemReads, hsome, hRa]; exact hσ)⟩
  · have hbf : b = false := by simpa using hbt
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, spec_ok]
    have hnone : elemList? ⟨Φ, x⟩ = none := by
      cases e : elemList? ⟨Φ, x⟩ with
      | none => rfl
      | some lp => exact absurd (hb.mpr (elemList_isElement e)) hbt
    have hne : ¬ (⟨Φ, x⟩ : Place).IsElement := fun h' => hbt (hb.mpr h')
    refine ⟨ps, StpR.refl hw h, hL0, id, fun _ => ⟨⟨A, hA, ?_⟩, ?_, ?_⟩, fun e he => (nomatch he)⟩
    · simp only [elementRep, hnone, hne, ↓reduceIte]; exact ARep.Same.refl _
    · simp [hnone, elemReads]
    · exact placesOf_iff hS (fun σ => by simp [hnone, elemReads])

/-- The list an expression picks from (`picks_from`, `Expr.picksFrom?`). -/
def PicksRep (nodes : List ir.program.Node) (o : Option Usize) (y : Option Expr) : Prop :=
  (o = none ∧ y = none) ∨ ∃ u l, o = some u ∧ y = some l ∧ ExprRep nodes u.val l

/-- **`picks_from`** of the node of an expression. -/
theorem picks_from_spec {i : Nat} {x : Expr} (hx : ExprRep nodes i x) :
    ∃ n, nodes[i]? = some n ∧
      eval.query.world.picks_from n ⦃ o => PicksRep nodes o x.picksFrom? ⦄ := by
  cases hx <;> refine ⟨_, by assumption, ?_⟩ <;>
    simp [eval.query.world.picks_from, Expr.picksFrom?, PicksRep] <;> assumption

theorem isTop_iff (A : ARep) : A.isTop = true ↔ ∃ P, A = .top P := by
  cases A <;> simp [ARep.isTop]

/-- **`pick_rules`** (`MayOut.pick`, `pickFree`; `MayRead'.pick`): `pickRep`, the reads
`pickReads`, the list place and the places of the pending elements of a `Top` list finished; on
`Err`, the list place or the place of one of its pending elements, not finished. -/
theorem pick_rules_R (hR : RecallFSpec nodes w wid g) (hg : Grows g) (hwe : WfExprs nodes)
    {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hN : W.ctx.program.exprs.nodes.val = nodes) (hw : WfHeap nodes heap)
    (h : WorldRep nodes heap W w wid ps T) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) {rep : eval.query.table.Rep} {A : ARep}
    (hA : RepRep nodes heap rep A) {reads : eval.query.table.IdSet} {S : Place → Prop}
    (hS : PlacesOf ps reads S) (hroom : 6 * pickF g (load W heap ps) + 3 ≤ Usize.max) :
    eval.query.world.World.pick_rules W heap p rep reads ⦃ RulePost nodes w wid T W heap ps
      (pickF g (load W heap ps)) (fun R => pickRep R π A) (fun R => pickReads R π)
      (fun R => (π.expr.picksFrom?.map fun l => (⟨π.frame, l⟩ : Place)).toList ++ pickReads R π) S
      (fun R σ => (∃ l, π.expr.picksFrom? = some l ∧ σ = ⟨π.frame, l⟩) ∨ σ ∈ pickReads R π) ⦄ := by
  have hE := grows_pickF hg
  have hB := grows_byF hg
  have hL0 : load W heap ps ≤ pickF g (load W heap ps) := hE.2 _
  have hc0 : heap.cells.val.length + ps.length ≤ load W heap ps := by unfold load; omega
  have hl1E : recF g (load W heap ps) ≤ pickF g (load W heap ps) := le_iterate hB _ _
  obtain ⟨Φ, x⟩ := π
  obtain ⟨n, hn, hpk⟩ := picks_from_spec hp.2
  unfold eval.query.world.World.pick_rules
  rw [s1_node_index W.ctx p n (hN ▸ hn), bind_ok]
  step with hpk as ⟨o, ho⟩
  rcases ho with ⟨rfl, hnone⟩ | ⟨u, l, rfl, hsome, hl⟩
  · simp only [spec_ok]
    refine ⟨ps, StpR.refl hw h, hL0, id, fun _ => ⟨⟨A, hA, ?_⟩, ?_, ?_⟩, fun e he => (nomatch he)⟩
    · simp only [pickRep]; rw [hnone]; exact ARep.Same.refl _
    · simp [hnone, pickReads]
    · exact placesOf_iff hS (fun σ => by simp [hnone, pickReads])
  · dsimp only
    have hlp : PlaceRep nodes heap { p with expr := u } ⟨Φ, l⟩ := ⟨hp.1, hl⟩
    step with hR W heap ps T { p with expr := u } ⟨Φ, l⟩ hw h hlp (by omega) as
      ⟨r, W1, heap1, ps1, hS1, hmem1, hl1, hok1, herr1, hfo1, hcs1⟩
    cases r with
    | Err e =>
      obtain ⟨rfl, hu1⟩ := herr1 e rfl
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      refine ⟨ps1, hS1, hl1.trans hl1E, hcs1, fun h => (nomatch h), fun e' he' => ?_⟩
      injection he' with he'
      subst he'
      exact ⟨⟨Φ, l⟩, heapExtends_place hS1.1.ext hlp, hu1, Or.inl ⟨l, hsome, rfl⟩⟩
    | Ok val =>
      obtain ⟨a, hra, hFa⟩ := hok1 val rfl
      rw [branch_ok', bind_ok]
      dsimp only
      have hnd1 := hS1.1.rep.table.2.1
      have hRa1 : recOf nodes W1 heap1 ps1 ⟨Φ, l⟩ = a := recOf_eq hnd1 hFa
      step with rep_is_top_spec hra.1 as ⟨b, hb⟩
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        have htop : a.rep.isTop = true := (isTop_iff _).mpr (hb.mp hbt)
        have hcl1 : heap1.cells.val.length ≤ load W1 heap1 ps1 := by unfold load; omega
        step with parts_empty_spec nodes heap1 as ⟨pp, hpp⟩
        have hA1 := repRep_mono hS1.1.ext hA
        have hszA := repSize_le hA1
        step with rep_join_spec eqvV (eqvV_iff hS1.1.wf) hA1 (top_empty_rep hpp)
          (by rw [topR_size]; omega) as ⟨rep1, C1, hC1, hC1s⟩
        have hts := recordRep_elems hra
        have hlen := recordRep_elems_le hra
        have hbd : (byF g)^[a.elems.length] (load W1 heap1 ps1) ≤ pickF g (load W heap ps) :=
          (iterate_mono hB _ hl1).trans
            (iterate_le_iterate hB (show a.elems.length ≤ recF g (load W heap ps) by omega) _)
        refine spec_mono (by_elements_R hR hg hwe hS1.1.wf hS1.1.rep val hts hC1
          (placesOf_mono hS1.1.pre hS) (by omega)) ?_
        rintro ⟨r2, W2, heap2, rep2, reads2⟩ ⟨ps2, hS2, hl2, hcs2, hok2, herr2⟩
        dsimp only at hS2 hl2 hok2 herr2 ⊢
        have hnd2 := hS2.1.rep.table.2.1
        obtain ⟨hF2, -⟩ := recOf_stable hS2.keepsR hS2.1.ext hS2.1.pre hnd1 hnd2 hFa
        have hRa : recOf nodes W2 heap2 ps2 ⟨Φ, l⟩ = a := recOf_eq hnd2 hF2
        refine ⟨ps2, hS1.trans hS2, hl2.trans hbd, fun x => hcs2 (hcs1 x), fun hO => ?_,
          fun e he => ?_⟩
        · obtain ⟨⟨C, hC, hCs⟩, hfin, hrd⟩ := hok2 hO
          refine ⟨⟨C, hC, ?_⟩, ?_, ?_⟩
          · simp only [pickRep, hsome, hRa, htop, ↓reduceIte]
            exact ARep.Same.trans' hCs (joinForced_same _ _ hC1s)
          · intro σ hσ
            simp only [hsome, Option.map_some, Option.toList_some, pickReads, hRa, htop,
              ↓reduceIte, List.mem_append, List.mem_singleton] at hσ
            rcases hσ with rfl | hσ
            · exact ⟨a, hF2⟩
            · exact hfin σ hσ
          · simpa only [pickReads, hsome, hRa, htop, ↓reduceIte] using hrd
        · obtain ⟨σ, hσ, hpe, hu⟩ := herr2 e he
          exact ⟨σ, hpe, hu, Or.inr (by simp only [pickReads, hsome, hRa, htop, ↓reduceIte]; exact hσ)⟩
      · have hbf : b = false := by simpa using hbt
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, spec_ok]
        have hntop : a.rep.isTop = false := by
          cases e : a.rep.isTop
          · rfl
          · exact absurd (hb.mpr ((isTop_iff _).mp e)) hbt
        refine ⟨ps1, hS1, hl1.trans hl1E, hcs1, fun _ => ⟨⟨A, repRep_mono hS1.1.ext hA, ?_⟩, ?_, ?_⟩,
          fun e he => (nomatch he)⟩
        · simp only [pickRep, hsome, hRa1, hntop, Bool.false_eq_true, ↓reduceIte]
          exact ARep.Same.refl _
        · intro σ hσ
          simp only [hsome, Option.map_some, Option.toList_some, pickReads, hRa1, hntop,
            Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton,
            List.not_mem_nil, or_false] at hσ
          subst hσ
          exact ⟨a, hFa⟩
        · exact placesOf_iff (placesOf_mono hS1.1.pre hS) (fun σ => by
            simp [pickReads, hsome, hRa1, hntop])

end Lemma.Link.QueryWorld
