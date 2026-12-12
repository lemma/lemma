module
public import Proofs.Query.RustGraphKnownWalkEdge
public import Proofs.Query.RustGraphFinish
public import Proofs.Plan.MeasuresBuiltin
import all Aeneas.Data.List.List

/-! Part C6b of goal 5: the loops of `graph::site_walk`. The inner loop does every edge of `d` from
the node of `(d, rows)` (`inner_loop_spec`, measure: the edges left). The outer loop pops a node
of `(d, rows)` from the stack and does it (`outer_loop_spec`): the done `(d, rows)` grow by one
in the box of the definitions and the rows up to `rows_limit` (measure: the box less the done).
The steps are at most the edges of the done, so at most the edges of the box (`wsum`), the room
`WRoom` of the walk. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraphKnown

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.QueryTable
  Lemma.Link.QueryGraph

/-- The edges of a definition. -/
def deg (E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (d : Nat) : Nat :=
  ((E.val[d]?).map fun v => v.val.length).getD 0

/-- The `(d, rows)` of the walk. -/
def box (E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (Lr : Nat) :
    Finset (Nat × Nat) :=
  Finset.range E.val.length ×ˢ Finset.range (Lr + 1)

/-- The edges of the `(d, rows)` of `Q`. -/
def wsum (E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (Q : Finset (Nat × Nat)) :
    Nat :=
  ∑ p ∈ Q, deg E p.1

section Loops

variable {b0 : eval.query.graph.GraphBuilder} {A0 : Built} {fr root : Nat}
  {E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))} {lv : alloc.vec.Vec Bool} {Lr : Nat}
  {sel : Nat → Nat → Prop}

/-- **The inner loop**: every edge of `d` is done from the node of `(d, rows)`. -/
theorem inner_loop_spec (hs : WStart b0 A0 fr)
    (e : ir.program.Exprs) (v : alloc.vec.Vec ir.program.Definition)
    (v1 : alloc.vec.Vec ir.program.MeasureDecl) (rootU : Std.Usize)
    (a : ir.annotations.Annotations) (t : eval.context.Tables) (rq : eval.request.Request)
    (RL : Usize) (hRL : RL.val = Lr) (ends : eval.query.graph.Ends)
    (hW : EdgesWf E lv) (hAll : ∀ d l, isAll ends = true → sel d l)
    (hHF : ∀ (dU l : Usize), dU.val < E.val.length → isAll ends = false →
      eval.query.graph.has_fallback
        { program := { exprs := e, definitions := v, measures := v1, root := rootU },
          annotations := a, tables := t, request := rq } dU l ⦃ bb =>
        (bb = true ↔ sel dU.val l.val) ⦄)
    {T : Nat} (hroom : WRoom b0 A0 T) {P : Finset (Nat × Nat)} {d rows x : Usize}
    {vd : alloc.vec.Vec (eval.heap.Seg × Usize)} (hvd : E.val[d.val]? = some vd) {s0 : Nat}
    (hsT : s0 + vd.val.length ≤ T)
    (b : eval.query.graph.GraphBuilder) (ta tf : eval.table.KeyTable)
    (st : alloc.vec.Vec (Usize × Usize × Usize)) (j : Usize)
    (hI : ∃ R Es, WQ b0 A0 fr root E lv Lr sel P (some (d.val, rows.val)) b ta tf st.val R Es ∧
      Mk ta d.val rows.val x.val ∧ j.val ≤ vd.val.length ∧
      (∀ ed ∈ vd.val.take j.val, DoneE lv Lr sel ta tf b R d.val rows.val x.val ed) ∧
      Bnd b0 b ta tf (s0 + j.val)) :
    eval.query.graph.site_walk_loop0_loop0 e v v1 rootU a t rq b RL ends E lv ta tf st d rows x
      j ⦃ r => ∃ R Es,
      WQ b0 A0 fr root E lv Lr sel P (some (d.val, rows.val)) r.1 r.2.1 r.2.2.1 r.2.2.2.val R Es ∧
      Mk r.2.1 d.val rows.val x.val ∧
      (∀ ed ∈ vd.val, DoneE lv Lr sel r.2.1 r.2.2.1 r.1 R d.val rows.val x.val ed) ∧
      Bnd b0 r.1 r.2.1 r.2.2.1 (s0 + vd.val.length) ⦄ := by
  unfold eval.query.graph.site_walk_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.graph.GraphBuilder × eval.table.KeyTable ×
      eval.table.KeyTable × alloc.vec.Vec (Usize × Usize × Usize) × Usize =>
      vd.val.length - q.2.2.2.2.val)
    (inv := fun q => ∃ R Es,
      WQ b0 A0 fr root E lv Lr sel P (some (d.val, rows.val)) q.1 q.2.1 q.2.2.1 q.2.2.2.1.val R Es ∧
      Mk q.2.1 d.val rows.val x.val ∧ q.2.2.2.2.val ≤ vd.val.length ∧
      (∀ ed ∈ vd.val.take q.2.2.2.2.val, DoneE lv Lr sel q.2.1 q.2.2.1 q.1 R d.val rows.val x.val ed) ∧
      Bnd b0 q.1 q.2.1 q.2.2.1 (s0 + q.2.2.2.2.val))
  · rintro ⟨b, ta, tf, st, j⟩ ⟨R, Es, hq, hx, hj, hdone, hB⟩
    dsimp only at hq hx hj hdone hB ⊢
    unfold eval.query.graph.site_walk_loop0_loop0.body
    rw [vec_index_ok hvd, bind_ok]
    by_cases hjl : j.val < vd.val.length
    · have hjl' : j < alloc.vec.Vec.len vd := by
        have := alloc.vec.Vec.len_val vd; scalar_tac
      simp only [hjl', ↓reduceIte]
      obtain ⟨ed, hed⟩ : ∃ ed, vd.val[j.val]? = some ed := ⟨_, List.getElem?_eq_getElem hjl⟩
      rcases ed with ⟨seg, f⟩
      rw [vec_index_ok hed, bind_ok]
      have hmem : (seg, f) ∈ vd.val := List.mem_of_getElem? hed
      obtain ⟨hfl, -⟩ := hW.2 _ _ hvd _ hmem
      obtain ⟨bl, hbl⟩ : ∃ bl, lv.val[f.val]? = some bl :=
        ⟨_, List.getElem?_eq_getElem (by rw [hW.1]; exact hfl)⟩
      refine spec_bind (Pₘ := fun z => z = bl) (by rw [vec_index_ok hbl, spec_ok]) ?_
      intro z hz
      subst z
      refine spec_bind (edge_step_spec hs hq e v v1 rootU a t rq RL hRL ends hW hAll hHF hroom
        (by omega) hB hx hvd hmem hbl) ?_
      rintro ⟨b2, t1, t2, st1⟩ ⟨R', Es', hq', hX, hD, hB'⟩
      dsimp only at hq' hX hD hB' ⊢
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by
        have := alloc.vec.Vec.len_val vd; simp; scalar_tac)
      show (do let j1 ← j + 1#usize; ok (cont (b2, t1, t2, st1, j1))) ⦃ _ ⦄
      rw [hj1, bind_ok, spec_ok]
      dsimp only
      have hj1v' : j1.val = j.val + 1 := by simpa using hj1v
      refine ⟨⟨R', Es', hq', hX.emk _ _ _ hx, by omega, fun ed hed' => ?_, by
        rw [hj1v', ← Nat.add_assoc]; exact hB'⟩, by omega⟩
      rw [hj1v', List.take_add_one, hed] at hed'
      rcases List.mem_append.mp hed' with h1 | h1
      · exact doneE_mono hX (hdone ed h1)
      · simp only [Option.toList_some, List.mem_singleton] at h1
        rw [h1]; exact hD
    · have hjl' : ¬ j < alloc.vec.Vec.len vd := by
        have := alloc.vec.Vec.len_val vd; scalar_tac
      simp only [hjl', ↓reduceIte, spec_ok]
      have hje : j.val = vd.val.length := by omega
      rw [hje, List.take_length] at hdone
      rw [hje] at hB
      exact ⟨R, Es, hq, hx, hdone, hB⟩
  · exact hI

variable {P : Finset (Nat × Nat)} {b : eval.query.graph.GraphBuilder} {ta tf : eval.table.KeyTable}
  {R : List BRun} {Es : List Nat}

theorem stack_split3 {α : Type} {st : List α} (hn : 0 < st.length) :
    ∃ x, st[st.length - 1]? = some x ∧ st = st.take (st.length - 1) ++ [x] := by
  refine ⟨st[st.length - 1], List.getElem?_eq_getElem (by omega), ?_⟩
  have := List.take_append_drop (st.length - 1) st
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)] at this
  exact this.symm

/-- Popping the top of the stack makes it the one being done. -/
theorem wq_open {st : List (Usize × Usize × Usize)} {top : Usize × Usize × Usize}
    (hq : WQ b0 A0 fr root E lv Lr sel P none b ta tf (st ++ [top]) R Es) :
    WQ b0 A0 fr root E lv Lr sel P (some (key3 top)) b ta tf st R Es := by
  have hnd := hq.st_nd
  rw [List.map_append, List.nodup_append] at hnd
  refine ⟨hq.wc, fun e he => hq.st_mk e (List.mem_append_left _ he), hnd.1, fun e he =>
    hq.st_P e (List.mem_append_left _ he), fun e he h => ?_, fun d r x hx => ?_, hq.pmk, hq.pdone,
    fun c hc => ?_, fun c hc => ?_, ?_, ?_, hq.reach⟩
  · have := hnd.2.2 (key3 e) (List.mem_map_of_mem he) (key3 top) (by simp)
    exact this (Option.some.inj h)
  · rcases hq.cover d r x hx with h1 | ⟨e, he, hk⟩ | h1
    · exact Or.inl h1
    · rcases List.mem_append.mp he with he | he
      · exact Or.inr (Or.inl ⟨e, he, hk⟩)
      · rw [List.mem_singleton.mp he] at hk; exact Or.inr (Or.inr (by rw [hk]))
    · cases h1
  · cases hc; exact hq.st_P top (by simp)
  · cases hc; exact ⟨_, hq.st_mk top (by simp)⟩
  · have := hq.st_len; simp at this; omega
  · have := hq.count; simp at this ⊢; omega

/-- After its edges are done, the one being done is done. -/
theorem wq_close {st : List (Usize × Usize × Usize)} {c : Nat × Nat} {x : Nat}
    {vd : alloc.vec.Vec (eval.heap.Seg × Usize)} (hvd : E.val[c.1]? = some vd)
    (hq : WQ b0 A0 fr root E lv Lr sel P (some c) b ta tf st R Es) (hx : Mk ta c.1 c.2 x)
    (hD : ∀ ed ∈ vd.val, DoneE lv Lr sel ta tf b R c.1 c.2 x ed) :
    WQ b0 A0 fr root E lv Lr sel (insert c P) none b ta tf st R Es := by
  have hcP := hq.cur_P c rfl
  refine ⟨hq.wc, hq.st_mk, hq.st_nd, fun e he h => ?_, (fun _ _ h => by cases h),
    fun d r x hx' => ?_, fun p hp => ?_, fun p hp x' hx' v hv e he => ?_,
    (fun _ h => by cases h), (fun _ h => by cases h), hq.st_len, ?_, hq.reach⟩
  · rcases Finset.mem_insert.mp h with h | h
    · exact hq.st_cur e he (by rw [h])
    · exact hq.st_P e he h
  · rcases hq.cover d r x hx' with h1 | h1 | h1
    · exact Or.inl (Finset.mem_insert_of_mem h1)
    · exact Or.inr (Or.inl h1)
    · cases h1; exact Or.inl (Finset.mem_insert_self _ _)
  · rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨x, hx⟩
    · exact hq.pmk p hp
  · rcases Finset.mem_insert.mp hp with rfl | hp
    · have hxx : x' = x := by
        unfold Mk at hx hx'; rw [hx] at hx'; exact (Option.some.inj hx').symm
      rw [hv] at hvd
      cases hvd
      rw [hxx]
      exact hD e he
    · exact hq.pdone p hp x' hx' v hv e he
  · rw [hq.count, Finset.card_insert_of_notMem hcP]
    simp only [Option.isSome_none, Option.isSome_some, Bool.toNat_false, Bool.toNat_true]
    omega

/-- What the outer loop keeps. -/
def OInv (b0 : eval.query.graph.GraphBuilder) (A0 : Built) (fr root : Nat)
    (E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (lv : alloc.vec.Vec Bool) (Lr : Nat)
    (sel : Nat → Nat → Prop) (maxRows : Nat)
    (q : eval.query.graph.GraphBuilder × eval.table.KeyTable × eval.table.KeyTable ×
      alloc.vec.Vec (Usize × Usize × Usize)) : Prop :=
  ∃ P R Es s, WQ b0 A0 fr root E lv Lr sel P none q.1 q.2.1 q.2.2.1 q.2.2.2.val R Es ∧
    Bnd b0 q.1 q.2.1 q.2.2.1 s ∧ s ≤ wsum E P ∧ P ⊆ box E maxRows

/-- **The outer loop**: the stack is emptied, every node of `(d, rows)` met done. -/
theorem outer_loop_spec (hs : WStart b0 A0 fr)
    (e : ir.program.Exprs) (v : alloc.vec.Vec ir.program.Definition)
    (v1 : alloc.vec.Vec ir.program.MeasureDecl) (rootU : Std.Usize)
    (a : ir.annotations.Annotations) (t : eval.context.Tables) (rq : eval.request.Request)
    (RL : Usize) (hRL : RL.val = Lr) (ends : eval.query.graph.Ends)
    (hW : EdgesWf E lv) (hAll : ∀ d l, isAll ends = true → sel d l)
    (hHF : ∀ (dU l : Usize), dU.val < E.val.length → isAll ends = false →
      eval.query.graph.has_fallback
        { program := { exprs := e, definitions := v, measures := v1, root := rootU },
          annotations := a, tables := t, request := rq } dU l ⦃ bb =>
        (bb = true ↔ sel dU.val l.val) ⦄)
    {maxRows : Nat} (bound : ∀ {d r q}, WPath (Ed E lv) Lr root 0 q d r → r ≤ maxRows)
    (hroom : WRoom b0 A0 (wsum E (box E maxRows)))
    (b : eval.query.graph.GraphBuilder) (ta tf : eval.table.KeyTable)
    (st : alloc.vec.Vec (Usize × Usize × Usize))
    (hI : OInv b0 A0 fr root E lv Lr sel maxRows (b, ta, tf, st)) :
    eval.query.graph.site_walk_loop0 e v v1 rootU a t rq b RL ends E lv ta tf st ⦃ b' =>
      ∃ ta' tf' P R Es s, WQ b0 A0 fr root E lv Lr sel P none b' ta' tf' [] R Es ∧
        Bnd b0 b' ta' tf' s ∧ s ≤ wsum E (box E maxRows) ⦄ := by
  unfold eval.query.graph.site_walk_loop0
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.graph.GraphBuilder × eval.table.KeyTable ×
      eval.table.KeyTable × alloc.vec.Vec (Usize × Usize × Usize) =>
      (box E maxRows).card + q.2.2.2.val.length - q.2.1.entries.val.length)
    (inv := OInv b0 A0 fr root E lv Lr sel maxRows)
  · rintro ⟨b, ta, tf, st⟩ ⟨P, R, Es, s, hq, hB, hsP, hPb⟩
    dsimp only at hq hB hsP hPb ⊢
    unfold eval.query.graph.site_walk_loop0.body
    unfold alloc.vec.Vec.is_empty
    rw [bind_ok]
    by_cases hemp : st.length = 0
    · simp only [hemp, decide_true, ↓reduceIte, spec_ok]
      have hnil : st.val = [] := List.eq_nil_of_length_eq_zero hemp
      rw [hnil] at hq
      exact ⟨ta, tf, P, R, Es, s, hq, hB, le_trans hsP (Finset.sum_le_sum_of_subset hPb)⟩
    · simp only [hemp, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hn : 0 < st.val.length := by
        have : st.length = st.val.length := rfl
        omega
      obtain ⟨i, hi, hiv⟩ := usize_sub_ok (x := alloc.vec.Vec.len st) (y := 1#usize)
        (by simp; omega)
      rw [hi, bind_ok]
      have hiv' : i.val = st.val.length - 1 := by simpa using hiv
      obtain ⟨top, htop, hsplit⟩ := stack_split3 hn
      rw [← hiv'] at htop
      refine spec_bind (Pₘ := fun z => z = top) (by rw [vec_index_ok htop, spec_ok]) ?_
      intro z hz
      subst z
      rcases top with ⟨dU, rU, xU⟩
      obtain ⟨st1, hst1, hst1v⟩ := spec_imp_exists
        (alloc.vec.Vec.resize_spec (BuiltinClone (Usize × Usize × Usize)) st i (0#usize, 0#usize, 0#usize)
          (meas_builtin_clone _ _))
      have hst1v' : st1.val = st.val.take (st.val.length - 1) := by
        rw [hst1v, hiv']
        simp [List.resize, Nat.sub_eq_zero_of_le (show st.val.length - 1 ≤ st.val.length by omega)]
      rw [hsplit, ← hst1v'] at hq
      have hq1 := wq_open hq
      have hcnt := hq.count
      simp only [List.length_append, List.length_singleton] at hcnt
      have hx : Mk ta dU.val rU.val xU.val := hq.st_mk (dU, rU, xU) (by simp)
      obtain ⟨hdl, hrl, -⟩ := hq.wc.mkb _ _ _ hx
      obtain ⟨vd, hvd⟩ : ∃ vd, E.val[dU.val]? = some vd := ⟨_, List.getElem?_eq_getElem hdl⟩
      have hcP : (dU.val, rU.val) ∉ P := hq1.cur_P _ rfl
      have hcb : (dU.val, rU.val) ∈ box E maxRows := by
        obtain ⟨q, path⟩ := hq.reach _ _ _ hx
        have := bound path
        unfold box; simp only [Finset.mem_product, Finset.mem_range]; omega
      have hdeg : deg E dU.val = vd.val.length := by unfold deg; rw [hvd]; rfl
      have hsum : wsum E (insert (dU.val, rU.val) P) = wsum E P + vd.val.length := by
        unfold wsum; rw [Finset.sum_insert hcP, hdeg]; omega
      have hle : wsum E (insert (dU.val, rU.val) P) ≤ wsum E (box E maxRows) :=
        Finset.sum_le_sum_of_subset (Finset.insert_subset hcb hPb)
      have hcard : (insert (dU.val, rU.val) P).card ≤ (box E maxRows).card :=
        Finset.card_le_card (Finset.insert_subset hcb hPb)
      rw [Finset.card_insert_of_notMem hcP] at hcard
      refine spec_bind (Pₘ := fun z => z = st1) (by rw [hst1, spec_ok]) ?_
      intro z hz
      subst z
      refine spec_bind (inner_loop_spec hs e v v1 rootU a t rq RL hRL ends hW hAll hHF hroom
        (P := P) (x := xU) hvd (s0 := s) (by omega) b ta tf st1 0#usize
        ⟨R, Es, hq1, hx, by simp, by simp, by simpa using hB⟩) ?_
      rintro ⟨b2, t1, t2, st2⟩ ⟨R', Es', hq', hx', hD, hB'⟩
      dsimp only at hq' hx' hD hB' ⊢
      show ok (cont (b2, t1, t2, st2)) ⦃ _ ⦄
      rw [spec_ok]
      dsimp only
      have hq'' := wq_close hvd hq' hx' hD
      have hcnt' := hq''.count
      simp only [Option.isSome_none, Bool.toNat_false, Finset.card_insert_of_notMem hcP] at hcnt'
      refine ⟨⟨insert (dU.val, rU.val) P, R', Es', s + vd.val.length, hq'', hB', by omega,
        Finset.insert_subset hcb hPb⟩, ?_⟩
      have : st.val.length = st1.val.length + 1 := by rw [hst1v']; simp; omega
      simp only [Option.isSome_none, Bool.toNat_false] at hcnt
      omega
  · exact hI

end Loops

end Lemma.Link.QueryGraphKnown
