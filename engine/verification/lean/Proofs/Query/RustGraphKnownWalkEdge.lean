module
public import Proofs.Query.RustGraphKnownWalkStep
public import Proofs.Query.RustGraphKnownEdges

/-! Part C6b of goal 5: one edge of the inner loop of `graph::site_walk` (`edge_step_spec`). From
the node `x` of `(d, rows)`, the edge `(seg, f)` of `d` into a definition that leads to the units
is done (`DoneE`): a label gets its run to the end node when the ends take it (`fin_spec`) and,
while `rows < rows_limit`, its run to the node after it and the run of any position from there to
the node of `(f, rows + 1)`; an application gets its run to the node of `(f, rows)`. The sizes grow
by at most one step (`Bnd`): two nodes, three edges and parts, one entry of each table, and the end
node once (`ne`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraphKnown

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.QueryTable
  Lemma.Link.QueryGraph

/-- The sizes after `s` steps of the inner loop. -/
def Bnd (b0 b : eval.query.graph.GraphBuilder) (ta tf : eval.table.KeyTable) (s : Nat) : Prop :=
  b.nodes.val + ne b ≤ b0.nodes.val + ne b0 + 2 * s ∧
  b.keys.entries.val.length + ne b ≤ b0.keys.entries.val.length + ne b0 ∧
  b.edges.val.length ≤ b0.edges.val.length + 3 * s ∧ b.pats.val.length ≤ b0.pats.val.length + 3 * s ∧
  ta.entries.val.length ≤ 1 + s ∧ tf.entries.val.length ≤ s

/-- The room of the walk for `T` steps. -/
def WRoom (b0 : eval.query.graph.GraphBuilder) (A0 : Built) (T : Nat) : Prop :=
  b0.nodes.val + ne b0 + 2 * T + 2 ≤ Usize.max ∧
  b0.keys.entries.val.length + ne b0 + 2 ≤ Usize.max ∧
  b0.edges.val.length + 3 * T + 2 ≤ Usize.max ∧ b0.pats.val.length + 3 * T + 2 ≤ Usize.max ∧
  T + 3 ≤ Usize.max ∧ A0.ends.length + 3 ≤ Usize.max

/-- The edges of `site_edges` are into definitions and are no positions; `leads` has a value for
each definition. -/
def EdgesWf (E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (lv : alloc.vec.Vec Bool) :
    Prop :=
  lv.val.length = E.val.length ∧ ∀ (d : Nat) (v : alloc.vec.Vec (eval.heap.Seg × Usize)),
    E.val[d]? = some v → ∀ e ∈ v.val, e.2.val < E.val.length ∧ ∀ p, e.1 ≠ eval.heap.Seg.Position p

section Edge

variable {b0 : eval.query.graph.GraphBuilder} {A0 : Built} {fr root : Nat}
  {E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))} {lv : alloc.vec.Vec Bool} {Lr : Nat}
  {sel : Nat → Nat → Prop} {P : Finset (Nat × Nat)} {cur : Option (Nat × Nat)}
  {b : eval.query.graph.GraphBuilder} {ta tf : eval.table.KeyTable}
  {st : alloc.vec.Vec (Usize × Usize × Usize)} {R : List BRun} {Es : List Nat}

theorem es_len (h : WC b0 A0 fr root E lv Lr sel b ta tf R Es) : Es.length ≤ A0.ends.length + 1 := by
  rcases h.es with rfl | ⟨e, -, -, rfl⟩
  · omega
  · simp

theorem ne_le (b : eval.query.graph.GraphBuilder) : ne b ≤ 1 := by
  unfold ne; split <;> omega

/-- **One edge of the inner loop.** -/
theorem edge_step_spec (hs : WStart b0 A0 fr) (hq : WQ b0 A0 fr root E lv Lr sel P cur b ta tf st.val R Es)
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
    {T s : Nat} (hroom : WRoom b0 A0 T) (hsT : s + 1 ≤ T) (hB : Bnd b0 b ta tf s)
    {d rows x : Usize} (hx : Mk ta d.val rows.val x.val) {vd : alloc.vec.Vec (eval.heap.Seg × Usize)}
    (hvd : E.val[d.val]? = some vd) {seg : eval.heap.Seg} {f : Usize} (hmem : (seg, f) ∈ vd.val)
    {bl : Bool} (hbl : lv.val[f.val]? = some bl) :
    (if bl then
      match seg with
      | eval.heap.Seg.Label l =>
        do
        let b3 ←
          eval.query.graph.Ends.Insts.CoreCmpPartialEqEnds.eq ends
            eval.query.graph.Ends.All
        let b4 ←
          if b3
          then
            do
            let (e1, b5) ← eval.query.graph.GraphBuilder.end_node b
            let (_, b6) ←
              eval.query.graph.GraphBuilder.edge b5 x
                (eval.query.graph.SegPat.Label l) e1
            ok b6
          else
            do
            let b5 ←
              eval.query.graph.has_fallback
                {
                  program :=
                    { exprs := e, definitions := v, measures := v1, root := rootU },
                  annotations := a,
                  tables := t,
                  request := rq
                } d l
            if b5
            then
              let (e1, b6) ← eval.query.graph.GraphBuilder.end_node b
              let (_, b7) ←
                eval.query.graph.GraphBuilder.edge b6 x
                  (eval.query.graph.SegPat.Label l) e1
              ok b7
            else ok b
        if rows < RL
        then
          let o ← eval.table.KeyTable.get tf (x, l, 0#usize)
          let (b5, after2, a1) ←
            match o with
            | none =>
              do
              let (a2, b6) ← eval.query.graph.GraphBuilder.fresh b4
              let (_, after3) ←
                eval.table.KeyTable.insert tf (x, l, 0#usize) a2
              ok (b6, after3, a2)
            | some a2 => ok (b4, tf, a2)
          let (_, b6) ←
            eval.query.graph.GraphBuilder.edge b5 x
              (eval.query.graph.SegPat.Label l) a1
          let i1 ← rows + 1#usize
          let o1 ← eval.table.KeyTable.get ta (f, i1, 0#usize)
          let (b7, at2, stack2, y) ←
            match o1 with
            | none =>
              do
              let (y1, b8) ← eval.query.graph.GraphBuilder.fresh b6
              let (_, at3) ←
                eval.table.KeyTable.insert ta (f, i1, 0#usize) y1
              let stack3 ← alloc.vec.Vec.push st (f, i1, y1)
              ok (b8, at3, stack3, y1)
            | some y1 => ok (b6, ta, st, y1)
          let (_, b8) ←
            eval.query.graph.GraphBuilder.edge b7 a1
              eval.query.graph.SegPat.AnyPosition y
          ok (b8, at2, after2, stack2)
        else ok (b4, ta, tf, st)
      | eval.heap.Seg.Application «name» =>
        do
        let o ← eval.table.KeyTable.get ta (f, rows, 0#usize)
        let (b3, at2, stack2, y) ←
          match o with
          | none =>
            do
            let (y1, b4) ← eval.query.graph.GraphBuilder.fresh b
            let (_, at3) ←
              eval.table.KeyTable.insert ta (f, rows, 0#usize) y1
            let stack3 ← alloc.vec.Vec.push st (f, rows, y1)
            ok (b4, at3, stack3, y1)
          | some y1 => ok (b, ta, st, y1)
        let (_, b4) ←
          eval.query.graph.GraphBuilder.edge b3 x
            (eval.query.graph.SegPat.Application «name») y
        ok (b4, at2, tf, stack2)
      | eval.heap.Seg.Position _ => fail Error.panic
    else ok (b, ta, tf, st)) ⦃ q =>
      ∃ R' Es', WQ b0 A0 fr root E lv Lr sel P cur q.1 q.2.1 q.2.2.1 q.2.2.2.val R' Es' ∧
      Ext ta tf b R q.2.1 q.2.2.1 q.1 R' ∧
      DoneE lv Lr sel q.2.1 q.2.2.1 q.1 R' d.val rows.val x.val (seg, f) ∧
      Bnd b0 q.1 q.2.1 q.2.2.1 (s + 1) ⦄ := by
  obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6⟩ := hB
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := hroom
  have hEsl := es_len hq.wc
  have hne0 := ne_le b0
  obtain ⟨hfl, hnp⟩ := hW.2 _ _ hvd _ hmem
  obtain ⟨-, hrw, -, -⟩ := hq.wc.mkb _ _ _ hx
  cases bl with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    refine ⟨R, Es, hq, Ext.refl _ _ _ _, fun hl => absurd (hbl.symm.trans hl) (by simp),
      by omega, by omega, by omega, by omega, by omega, by omega⟩
  | true =>
    simp only [↓reduceIte]
    cases seg with
    | Position p => exact absurd rfl (hnp p)
    | Label l =>
      have hEd : Ed E lv d.val (.Label l) f.val := ⟨vd, f, hvd, hmem, rfl, hbl⟩
      refine spec_bind (Pₘ := fun z => z = isAll ends) (by rw [ends_eq_all, spec_ok]) ?_
      intro z hz
      subst z
      refine spec_bind (fin_spec hs hq hx hEd ends _ d (hAll _ _) (hHF d l (by
          have := (List.getElem?_eq_some_iff.mp hvd).1; omega)) (by omega) (by omega)
        (by omega) (by omega) (by omega)) ?_
      rintro b4 ⟨R4, Es4, hq4, hX4, hfin4, hn4, hk4, hp4, he4⟩
      have hEsl4 := es_len hq4.wc
      by_cases hrl : rows < RL
      · simp only [hrl, ↓reduceIte]
        have hrl' : rows.val < Lr := by rw [← hRL]; scalar_tac
        obtain ⟨o, ho, hov⟩ := spec_imp_exists (get_spec tf (x, l, 0#usize) hq4.wc.waf)
        rw [ho, bind_ok]
        have hx4 : Mk ta d.val rows.val x.val := hx
        refine spec_bind (after_node_spec hs hq4 ⟨_, _, hx4⟩ (by simpa using hov) (by omega)
          (by omega)) ?_
        rintro ⟨b5, t5, a1⟩ ⟨hq5, hNa, hX5, ha1, ha1s, hn5, hk5, he5, hp5, hl5⟩
        dsimp only at hq5 hNa hX5 ha1 ha1s hn5 hk5 he5 hp5 hl5 ⊢
        have hne5 : ne b5 = ne b4 := by unfold ne; rw [hk5]
        have P5 : b5.pats.val.length = b4.pats.val.length := by rw [hp5]
        have E5 : b5.edges.val.length = b4.edges.val.length := by rw [he5]
        obtain ⟨-, -, hxl5, hx05⟩ := hq5.wc.mkb _ _ _ hx4
        refine spec_bind (wq_edge hq5 (node_ok hs hq5.wc hxl5 hx05) ⟨ha1, ha1s⟩ (.Label l)
          (WRun.lab hx4 hEd hrl' hNa) (by rw [hp5]; omega) (by rw [he5]; omega)) ?_
        rintro ⟨c6, b6⟩ ⟨hq6, hX6, hn6, hk6, hp6, he6⟩
        dsimp only at hq6 hX6 hn6 hk6 hp6 he6 ⊢
        have hne6 : ne b6 = ne b5 := by unfold ne; rw [hk6]
        have N6 : b6.nodes.val = b5.nodes.val := by rw [hn6]
        obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := rows) (y := 1#usize) (by
          have : rows.val < RL.val := by scalar_tac
          have := RL.hBounds; simp; scalar_tac)
        refine spec_bind (Pₘ := fun z => z = i1) (by rw [hi1, spec_ok]) ?_
        intro z hz
        subst z
        have hi1v' : i1.val = rows.val + 1 := by simpa using hi1v
        refine spec_bind (get_spec ta (f, i1, 0#usize) hq6.wc.wat) ?_
        intro o1 ho1v
        have hreach6 : ∃ q, WPath (Ed E lv) Lr root 0 q f.val i1.val := by
          obtain ⟨q, hq'⟩ := hq.reach _ _ _ hx
          exact ⟨_, hi1v' ▸ wpath_row_snoc (j := 1) hq' hEd hrl' (le_refl 1)⟩
        refine spec_bind (at_node_spec hs hq6 hfl (by omega) (by simpa using ho1v) hreach6
          (by rw [hn6]; omega) (by omega)) ?_
        rintro ⟨b7, t7, st7, y⟩ ⟨hq7, hMy, hX7, hy, hys, hn7', hn7, hk7, he7, hp7, hl7⟩
        dsimp only at hq7 hMy hX7 hy hys hn7' hn7 hk7 he7 hp7 hl7 ⊢
        have hne7 : ne b7 = ne b6 := by unfold ne; rw [hk7]
        have P7 : b7.pats.val.length = b6.pats.val.length := by rw [hp7]
        have E7 : b7.edges.val.length = b6.edges.val.length := by rw [he7]
        have ha1' : a1.val < b7.nodes.val ∧ ¬ IsSuffix b7 a1.val := by
          refine ⟨by omega, fun h => ha1s ?_⟩
          exact (suffix_eq hq5.wc _).mpr ((suffix_eq hq7.wc _).mp h)
        rw [hi1v'] at hMy
        refine spec_bind (wq_edge hq7 ha1' ⟨hy, hys⟩ .AnyPosition
          (WRun.pos (hX7.emk _ _ _ (hX6.emk _ _ _ (hX5.emk _ _ _ hx4))) hEd hrl'
            (hX7.enk _ _ _ (hX6.enk _ _ _ hNa)) hMy) (by rw [hp7]; omega)
          (by rw [he7]; omega)) ?_
        rintro ⟨c8, b8⟩ ⟨hq8, hX8, hn8, hk8, hp8, he8⟩
        dsimp only at hq8 hX8 hn8 hk8 hp8 he8 ⊢
        show ok (b8, t7, t5, st7) ⦃ _ ⦄
        rw [spec_ok]
        have hne8 : ne b8 = ne b7 := by unfold ne; rw [hk8]
        have hX := hX4.trans (hX5.trans (hX6.trans (hX7.trans hX8)))
        refine ⟨_, _, hq8, hX, fun _ => ⟨(fun n hn => by cases hn), fun l' hl' => ?_⟩, ?_⟩
        · cases hl'
          refine ⟨fun hs' => ?_, fun _ => ⟨a1.val, y.val, ?_, ?_, ?_, ?_⟩⟩
          · obtain ⟨en, hen, hr⟩ := hfin4 hs'
            exact ⟨en, (hX5.trans (hX6.trans (hX7.trans hX8))).een _ hen,
              (hX5.trans (hX6.trans (hX7.trans hX8))).eruns _ hr⟩
          · exact hX8.enk _ _ _ (hX7.enk _ _ _ (hX6.enk _ _ _ hNa))
          · exact hX8.emk _ _ _ hMy
          · exact hX8.eruns _ (hX7.eruns _ (by simp [decodeSegPat]))
          · simp [decodeSegPat]
        · dsimp only [Bnd]
          refine ⟨by rw [hne8, hn8, hne7]; rw [hne6, hne5]; omega, by
            rw [hne8, hk8, hne7, hk7, hne6, hk6, hne5, hk5]; omega, by omega, by omega,
            by omega, by omega⟩
      · simp only [hrl, ↓reduceIte, spec_ok]
        have hrl' : ¬ rows.val < Lr := by rw [← hRL]; scalar_tac
        refine ⟨R4, Es4, hq4, hX4, fun _ => ⟨(fun n hn => by cases hn), fun l' hl' => ?_⟩,
          by omega, by omega, by omega, by omega, by omega, by omega⟩
        cases hl'
        exact ⟨hfin4, fun h => absurd h hrl'⟩
    | Application n =>
      have hEd : Ed E lv d.val (.Application n) f.val := ⟨vd, f, hvd, hmem, rfl, hbl⟩
      refine spec_bind (get_spec ta (f, rows, 0#usize) hq.wc.wat) ?_
      intro o hov
      have hreach : ∃ q, WPath (Ed E lv) Lr root 0 q f.val rows.val := by
        obtain ⟨q, hq'⟩ := hq.reach _ _ _ hx
        exact ⟨_, wpath_app_snoc hq' hEd⟩
      refine spec_bind (at_node_spec hs hq hfl hrw (by simpa using hov) hreach (by omega)
        (by omega)) ?_
      rintro ⟨b3, t3, st3, y⟩ ⟨hq3, hMy, hX3, hy, hys, -, hn3, hk3, he3, hp3, hl3⟩
      dsimp only at hq3 hMy hX3 hy hys hn3 hk3 he3 hp3 hl3 ⊢
      have hne3 : ne b3 = ne b := by unfold ne; rw [hk3]
      have E3 : b3.edges.val.length = b.edges.val.length := by rw [he3]
      have P3 : b3.pats.val.length = b.pats.val.length := by rw [hp3]
      obtain ⟨-, -, hxl3, hx03⟩ := hq3.wc.mkb _ _ _ (hX3.emk _ _ _ hx)
      refine spec_bind (wq_edge hq3 (node_ok hs hq3.wc hxl3 hx03) ⟨hy, hys⟩ (.Application n)
        (WRun.app (hX3.emk _ _ _ hx) hEd hMy) (by rw [hp3]; omega) (by rw [he3]; omega)) ?_
      rintro ⟨c4, b4⟩ ⟨hq4, hX4, hn4, hk4, hp4, he4⟩
      dsimp only at hq4 hX4 hn4 hk4 hp4 he4 ⊢
      show ok (b4, t3, tf, st3) ⦃ _ ⦄
      rw [spec_ok]
      have hne4 : ne b4 = ne b3 := by unfold ne; rw [hk4]
      refine ⟨_, _, hq4, hX3.trans hX4, fun _ => ⟨fun n' hn' => ?_, (fun l hl => by cases hl)⟩, ?_⟩
      · cases hn'
        exact ⟨y.val, hX4.emk _ _ _ hMy, by simp [decodeSegPat]⟩
      · dsimp only [Bnd]
        refine ⟨by rw [hne4, hn4, hne3]; omega, by rw [hne4, hk4, hne3, hk3]; omega, by omega,
          by omega, by omega, by omega⟩

end Edge

end Lemma.Link.QueryGraphKnown
