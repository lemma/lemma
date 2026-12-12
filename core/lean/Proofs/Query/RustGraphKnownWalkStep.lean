module
public import Proofs.Query.RustGraphKnownWalkInv

/-! Part C6b of goal 5: the parts of the body of the inner loop of `graph::site_walk`. What the
loops keep besides `WC` (`WQ`): the stack holds nodes of `(d, r)` of distinct `(d, r)`, none done
(`P`) and none the one being done (`cur`); every node of `(d, r)` is done, on the stack or being
done; a done `(d, r)` has every edge of `d` done (`DoneE`): its runs and the nodes they lead to.
The parts: the node of `(f, r')`, new and pushed when there was none (`at_node_spec`); the node
after a label (`after_node_spec`); the end node and the label to it when the ends take the label
(`fin_spec`); an edge of a run of the walk (`wq_edge`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraphKnown

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.QueryTable
  Lemma.Link.QueryGraph

/-- The ends take every label. -/
def isAll : eval.query.graph.Ends → Bool
  | .All => true
  | .Fallback => false

theorem ends_eq_all (ends : eval.query.graph.Ends) :
    eval.query.graph.Ends.Insts.CoreCmpPartialEqEnds.eq ends .All = ok (isAll ends) := by
  cases ends <;> simp [eval.query.graph.Ends.Insts.CoreCmpPartialEqEnds.eq, eval.query.graph.Ends.read_discriminant, isAll]

/-- The `(d, r)` of an entry of the stack. -/
def key3 (e : Usize × Usize × Usize) : Nat × Nat := (e.1.val, e.2.1.val)

/-- An edge `e` of `d` is done from the node `x` of `(d, r)`: when its definition leads to the
units, an application has its run to the node of `(f, r)`; a label has its run to the end node when
the ends take it, and while `r < Lr` its run to the node after it and from there the run of any
position to the node of `(f, r + 1)`. -/
def DoneE (lv : alloc.vec.Vec Bool) (Lr : Nat) (sel : Nat → Nat → Prop)
    (ta tf : eval.table.KeyTable) (b : eval.query.graph.GraphBuilder) (R : List BRun)
    (d r x : Nat) (e : eval.heap.Seg × Usize) : Prop :=
  lv.val[e.2.val]? = some true →
    (∀ n : Usize, e.1 = .Application n → ∃ y, Mk ta e.2.val r y ∧ (x, [.application n.val], y) ∈ R) ∧
    (∀ l : Usize, e.1 = .Label l → (sel d l.val → ∃ en, EN b en ∧ (x, [.label l.val], en) ∈ R) ∧
      (r < Lr → ∃ a y, Nk tf x l.val a ∧ Mk ta e.2.val (r + 1) y ∧ (x, [.label l.val], a) ∈ R ∧
        (a, [.anyPosition], y) ∈ R))

/-- The tables, the end node and the runs only grow. -/
structure Ext (ta tf : eval.table.KeyTable) (b : eval.query.graph.GraphBuilder) (R : List BRun)
    (ta' tf' : eval.table.KeyTable) (b' : eval.query.graph.GraphBuilder) (R' : List BRun) :
    Prop where
  emk : ∀ d r x, Mk ta d r x → Mk ta' d r x
  enk : ∀ x l a, Nk tf x l a → Nk tf' x l a
  een : ∀ e, EN b e → EN b' e
  eruns : ∀ q ∈ R, q ∈ R'

theorem Ext.refl (ta tf : eval.table.KeyTable) (b : eval.query.graph.GraphBuilder) (R : List BRun) :
    Ext ta tf b R ta tf b R :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h, fun _ h => h, fun _ h => h⟩

theorem Ext.trans {ta tf ta' tf' ta'' tf'' : eval.table.KeyTable}
    {b b' b'' : eval.query.graph.GraphBuilder} {R R' R'' : List BRun}
    (h1 : Ext ta tf b R ta' tf' b' R') (h2 : Ext ta' tf' b' R' ta'' tf'' b'' R'') :
    Ext ta tf b R ta'' tf'' b'' R'' :=
  ⟨fun _ _ _ h => h2.emk _ _ _ (h1.emk _ _ _ h), fun _ _ _ h => h2.enk _ _ _ (h1.enk _ _ _ h),
    fun _ h => h2.een _ (h1.een _ h), fun _ h => h2.eruns _ (h1.eruns _ h)⟩

theorem doneE_mono {lv : alloc.vec.Vec Bool} {Lr : Nat} {sel : Nat → Nat → Prop}
    {ta tf ta' tf' : eval.table.KeyTable} {b b' : eval.query.graph.GraphBuilder}
    {R R' : List BRun} (hx : Ext ta tf b R ta' tf' b' R') {d r x : Nat}
    {e : eval.heap.Seg × Usize} (h : DoneE lv Lr sel ta tf b R d r x e) :
    DoneE lv Lr sel ta' tf' b' R' d r x e := by
  intro hl
  obtain ⟨h1, h2⟩ := h hl
  refine ⟨fun n hn => ?_, fun l hl' => ⟨fun hs => ?_, fun hr => ?_⟩⟩
  · obtain ⟨y, hy, hq⟩ := h1 n hn
    exact ⟨y, hx.emk _ _ _ hy, hx.eruns _ hq⟩
  · obtain ⟨en, he, hq⟩ := (h2 l hl').1 hs
    exact ⟨en, hx.een _ he, hx.eruns _ hq⟩
  · obtain ⟨a, y, ha, hy, hq1, hq2⟩ := (h2 l hl').2 hr
    exact ⟨a, y, hx.enk _ _ _ ha, hx.emk _ _ _ hy, hx.eruns _ hq1, hx.eruns _ hq2⟩

section Q

variable (b0 : eval.query.graph.GraphBuilder) (A0 : Built) (fr root : Nat)
  (E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (lv : alloc.vec.Vec Bool) (Lr : Nat)
  (sel : Nat → Nat → Prop)

/-- What the loops keep besides `WC`: the stack, the done `(d, r)` and the one being done. -/
structure WQ (P : Finset (Nat × Nat)) (cur : Option (Nat × Nat))
    (b : eval.query.graph.GraphBuilder) (ta tf : eval.table.KeyTable)
    (st : List (Usize × Usize × Usize)) (R : List BRun) (Es : List Nat) : Prop where
  wc : WC b0 A0 fr root E lv Lr sel b ta tf R Es
  st_mk : ∀ e ∈ st, Mk ta e.1.val e.2.1.val e.2.2.val
  st_nd : (st.map key3).Nodup
  st_P : ∀ e ∈ st, key3 e ∉ P
  st_cur : ∀ e ∈ st, some (key3 e) ≠ cur
  cover : ∀ d r x, Mk ta d r x → (d, r) ∈ P ∨ (∃ e ∈ st, key3 e = (d, r)) ∨ some (d, r) = cur
  pmk : ∀ p ∈ P, ∃ x, Mk ta p.1 p.2 x
  pdone : ∀ p ∈ P, ∀ x, Mk ta p.1 p.2 x → ∀ v, E.val[p.1]? = some v → ∀ e ∈ v.val,
    DoneE lv Lr sel ta tf b R p.1 p.2 x e
  cur_P : ∀ c, cur = some c → c ∉ P
  cur_mk : ∀ c, cur = some c → ∃ x, Mk ta c.1 c.2 x
  st_len : st.length ≤ ta.entries.val.length
  count : ta.entries.val.length = P.card + st.length + cur.isSome.toNat
  reach : ∀ d r x, Mk ta d r x → ∃ q, WPath (Ed E lv) Lr root 0 q d r

end Q

section Parts

variable {b0 : eval.query.graph.GraphBuilder} {A0 : Built} {fr root : Nat}
  {E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))} {lv : alloc.vec.Vec Bool} {Lr : Nat}
  {sel : Nat → Nat → Prop} {P : Finset (Nat × Nat)} {cur : Option (Nat × Nat)}
  {b : eval.query.graph.GraphBuilder} {ta tf : eval.table.KeyTable}
  {st : List (Usize × Usize × Usize)} {R : List BRun} {Es : List Nat}

/-- `WQ` is kept by a step that keeps `WC`, adds no node of `(d, r)` and only grows. -/
theorem wq_ext (hq : WQ b0 A0 fr root E lv Lr sel P cur b ta tf st R Es)
    {b' : eval.query.graph.GraphBuilder} {ta' tf' : eval.table.KeyTable} {R' : List BRun}
    {Es' : List Nat} (hw : WC b0 A0 fr root E lv Lr sel b' ta' tf' R' Es')
    (hx : Ext ta tf b R ta' tf' b' R') (hback : ∀ d r x, Mk ta' d r x → Mk ta d r x)
    (hlen : ta'.entries.val.length = ta.entries.val.length) :
    WQ b0 A0 fr root E lv Lr sel P cur b' ta' tf' st R' Es' :=
  ⟨hw, fun e he => hx.emk _ _ _ (hq.st_mk e he), hq.st_nd, hq.st_P, hq.st_cur,
    fun d r x h => hq.cover d r x (hback d r x h),
    fun p hp => (hq.pmk p hp).imp fun x h => hx.emk _ _ _ h,
    fun p hp x hx' v hv e he => doneE_mono hx (hq.pdone p hp x (hback _ _ _ hx') v hv e he),
    hq.cur_P, fun c hc => (hq.cur_mk c hc).imp fun x h => hx.emk _ _ _ h,
    by have := hq.st_len; omega, by rw [hlen]; exact hq.count,
    fun d r x h => hq.reach d r x (hback d r x h)⟩

/-- **An edge of a run of the walk** keeps `WQ`. -/
theorem wq_edge (hq : WQ b0 A0 fr root E lv Lr sel P cur b ta tf st R Es) {x y : Usize}
    (hx : x.val < b.nodes.val ∧ ¬ IsSuffix b x.val) (hy : y.val < b.nodes.val ∧ ¬ IsSuffix b y.val)
    (p : eval.query.graph.SegPat)
    (hw : WRun (Ed E lv) Lr sel (Mk ta) (Nk tf) (EN b) (x.val, [decodeSegPat p], y.val))
    (hrp : b.pats.val.length + 2 ≤ Usize.max) (hre : b.edges.val.length + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.edge b x p y ⦃ r =>
      WQ b0 A0 fr root E lv Lr sel P cur r.2 ta tf st (R ++ [(x.val, [decodeSegPat p], y.val)]) Es ∧
      Ext ta tf b R ta tf r.2 (R ++ [(x.val, [decodeSegPat p], y.val)]) ∧
      r.2.nodes = b.nodes ∧ r.2.keys = b.keys ∧ r.2.pats.val.length ≤ b.pats.val.length + 1 ∧
      r.2.edges.val.length ≤ b.edges.val.length + 1 ⦄ := by
  refine spec_mono (wc_edge hq.wc hx hy p hw hrp hre) ?_
  rintro r ⟨hw', hn, hk, hp, he⟩
  have hEN : ∀ e, EN b e → EN r.2 e := fun e h => by unfold EN at h ⊢; rw [hk]; exact h
  have hX : Ext ta tf b R ta tf r.2 (R ++ [(x.val, [decodeSegPat p], y.val)]) :=
    ⟨fun _ _ _ h => h, fun _ _ _ h => h, hEN, fun q h => List.mem_append_left _ h⟩
  exact ⟨wq_ext hq hw' hX (fun _ _ _ h => h) rfl, hX, hn, hk, hp, he⟩

/-- Nothing is a value of the walk at the number of nodes or above. -/
theorem wc_above (h : WC b0 A0 fr root E lv Lr sel b ta tf R Es) {n : Nat}
    (hn : b.nodes.val ≤ n) :
    (∀ d r, ¬ Mk ta d r n) ∧ (∀ x l, ¬ Nk tf x l n) ∧ ¬ EN b n :=
  ⟨fun d r hm => by have := (h.mkb d r n hm).2.2.1; omega,
    fun x l hk => by have := (h.nk x l n hk).2.1; omega,
    fun he => by have := (en_ok h he).1; omega⟩

/-- **The node of `(f, i1)`**: the one there is, or a new one, pushed. -/
theorem at_node_spec {sv : alloc.vec.Vec (Usize × Usize × Usize)} (hs : WStart b0 A0 fr) (hq : WQ b0 A0 fr root E lv Lr sel P cur b ta tf sv.val R Es)
    {f i1 : Usize} (hf : f.val < E.val.length) (hr : i1.val ≤ Lr) {o1 : Option Usize}
    (ho : o1.map (·.val) = keyGet ta f.val i1.val 0)
    (hreach : ∃ q, WPath (Ed E lv) Lr root 0 q f.val i1.val)
    (hroom1 : b.nodes.val + 1 ≤ Usize.max) (hroom2 : ta.entries.val.length + 2 ≤ Usize.max) :
    (match o1 with
      | none => do
        let (y1, b8) ← eval.query.graph.GraphBuilder.fresh b
        let (_, at3) ← eval.table.KeyTable.insert ta (f, i1, 0#usize) y1
        let stack3 ← alloc.vec.Vec.push sv (f, i1, y1)
        ok (b8, at3, stack3, y1)
      | some y1 => ok (b, ta, sv, y1)) ⦃ r =>
      WQ b0 A0 fr root E lv Lr sel P cur r.1 r.2.1 tf r.2.2.1.val R Es ∧
      Mk r.2.1 f.val i1.val r.2.2.2.val ∧ Ext ta tf b R r.2.1 tf r.1 R ∧
      r.2.2.2.val < r.1.nodes.val ∧ ¬ IsSuffix r.1 r.2.2.2.val ∧ b.nodes.val ≤ r.1.nodes.val ∧
      r.1.nodes.val ≤ b.nodes.val + 1 ∧ r.1.keys = b.keys ∧ r.1.edges = b.edges ∧
      r.1.pats = b.pats ∧ r.2.1.entries.val.length ≤ ta.entries.val.length + 1 ⦄ := by
  cases o1 with
  | some y1 =>
    rw [spec_ok]
    dsimp only
    have hm : Mk ta f.val i1.val y1.val := by unfold Mk; rw [← ho]; rfl
    obtain ⟨-, -, hlt, h0⟩ := hq.wc.mkb _ _ _ hm
    obtain ⟨hn1, hn2⟩ := node_ok hs hq.wc hlt h0
    exact ⟨hq, hm, Ext.refl _ _ _ _, hn1, hn2, le_rfl, by omega, rfl, rfl, rfl, by omega⟩
  | none =>
    have hnone : keyGet ta f.val i1.val 0 = none := by rw [← ho]; rfl
    refine spec_bind (wc_fresh hq.wc hroom1) ?_
    rintro ⟨y1, b8⟩ ⟨hw8, hy1, hn8, hk8, hp8, he8⟩
    dsimp only at hw8 hy1 hn8 hk8 hp8 he8 ⊢
    obtain ⟨hm0, hn0, he0⟩ := wc_above hq.wc (n := y1.val) (by omega)
    have hEN8 : ∀ e, EN b8 e ↔ EN b e := fun e => by unfold EN; rw [hk8]
    refine spec_bind (wc_insert_at hw8 hf hr hnone (by have := hq.wc.n0; omega) (by omega) hm0
      hn0 (fun h => he0 ((hEN8 _).mp h)) hroom2) ?_
    rintro ⟨added, at3⟩ ⟨hw3, hl3, hM3⟩
    dsimp only at hw3 hl3 hM3 ⊢
    have hstl : sv.val.length < Usize.max := by have := hq.st_len; omega
    refine spec_bind (alloc.vec.Vec.push_spec sv (f, i1, y1) hstl) ?_
    intro st3 hst3
    rw [spec_ok]
    dsimp only
    have hnew : Mk at3 f.val i1.val y1.val := (hM3 _ _ _).mpr (Or.inr ⟨rfl, rfl, rfl⟩)
    have hup : ∀ d r x, Mk ta d r x → Mk at3 d r x := fun d r x h => (hM3 d r x).mpr (Or.inl h)
    have hX : Ext ta tf b R at3 tf b8 R :=
      ⟨hup, fun _ _ _ h => h, fun e h => (hEN8 e).mpr h, fun _ h => h⟩
    have hold : ∀ e ∈ sv.val, key3 e ≠ (f.val, i1.val) := by
      intro e he hk
      have := hq.st_mk e he
      unfold key3 at hk
      simp only [Prod.mk.injEq] at hk
      unfold Mk at this
      rw [hk.1, hk.2, hnone] at this
      cases this
    have hnP : (f.val, i1.val) ∉ P := fun hp => by
      obtain ⟨x, hx⟩ := hq.pmk _ hp
      unfold Mk at hx
      rw [hnone] at hx
      cases hx
    have hncur : some (f.val, i1.val) ≠ cur := fun hc => by
      obtain ⟨x, hx⟩ := hq.cur_mk _ hc.symm
      unfold Mk at hx
      rw [hnone] at hx
      cases hx
    refine ⟨⟨hw3, fun e he => ?_, ?_, fun e he => ?_, fun e he => ?_, fun d r x hx => ?_,
      fun p hp => (hq.pmk p hp).imp fun x h => hup _ _ _ h, fun p hp x hx v hv e he => ?_,
      hq.cur_P, fun c hc => (hq.cur_mk c hc).imp fun x h => hup _ _ _ h, ?_, ?_,
      fun d r x hx => ?_⟩,
      hnew, hX, by rw [hy1, hn8]; omega, ?_, by omega, by omega, hk8, he8, hp8, by omega⟩
    · rw [hst3] at he
      rcases List.mem_append.mp he with he | he
      · exact hup _ _ _ (hq.st_mk e he)
      · rw [List.mem_singleton.mp he]; exact hnew
    · rw [hst3, List.map_append, List.nodup_append]
      refine ⟨hq.st_nd, by simp, ?_⟩
      intro a ha c hc
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      rw [hc]
      exact hold e he
    · rw [hst3] at he
      rcases List.mem_append.mp he with he | he
      · exact hq.st_P e he
      · rw [List.mem_singleton.mp he]; exact hnP
    · rw [hst3] at he
      rcases List.mem_append.mp he with he | he
      · exact hq.st_cur e he
      · rw [List.mem_singleton.mp he]; exact hncur
    · rcases (hM3 d r x).mp hx with hx | ⟨rfl, rfl, rfl⟩
      · rcases hq.cover d r x hx with h1 | ⟨e, he, hk⟩ | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl ⟨e, by rw [hst3]; exact List.mem_append_left _ he, hk⟩)
        · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl ⟨(f, i1, y1), by rw [hst3]; simp, rfl⟩)
    · have hx' : Mk ta p.1 p.2 x := by
        rcases (hM3 _ _ _).mp hx with hx | ⟨h1, h2, -⟩
        · exact hx
        · exact absurd (by rw [← h1, ← h2] : p = (f.val, i1.val)) (fun h => hnP (h ▸ hp))
      exact doneE_mono hX (hq.pdone p hp x hx' v hv e he)
    · rw [hst3]; simp only [List.length_append, List.length_singleton]
      have := hq.st_len; omega
    · rw [hst3, hl3, hq.count]; simp only [List.length_append, List.length_singleton]; omega
    · rcases (hM3 d r x).mp hx with hx | ⟨rfl, rfl, -⟩
      · exact hq.reach d r x hx
      · exact hreach
    · exact (node_ok hs hw3 (by omega) (Or.inr (by have := hq.wc.n0; omega))).2

/-- **The node after the label `l` from `x`**: the one there is, or a new one. -/
theorem after_node_spec (hs : WStart b0 A0 fr) (hq : WQ b0 A0 fr root E lv Lr sel P cur b ta tf st R Es)
    {x l : Usize} (hx : ∃ d r, Mk ta d r x.val) {o : Option Usize}
    (ho : o.map (·.val) = keyGet tf x.val l.val 0)
    (hroom1 : b.nodes.val + 1 ≤ Usize.max) (hroom2 : tf.entries.val.length + 2 ≤ Usize.max) :
    (match o with
      | none => do
        let (a2, b6) ← eval.query.graph.GraphBuilder.fresh b
        let (_, after3) ← eval.table.KeyTable.insert tf (x, l, 0#usize) a2
        ok (b6, after3, a2)
      | some a2 => ok (b, tf, a2)) ⦃ r =>
      WQ b0 A0 fr root E lv Lr sel P cur r.1 ta r.2.1 st R Es ∧
      Nk r.2.1 x.val l.val r.2.2.val ∧ Ext ta tf b R ta r.2.1 r.1 R ∧
      r.2.2.val < r.1.nodes.val ∧ ¬ IsSuffix r.1 r.2.2.val ∧
      r.1.nodes.val ≤ b.nodes.val + 1 ∧ r.1.keys = b.keys ∧ r.1.edges = b.edges ∧
      r.1.pats = b.pats ∧ r.2.1.entries.val.length ≤ tf.entries.val.length + 1 ⦄ := by
  cases o with
  | some a2 =>
    rw [spec_ok]
    dsimp only
    have hn : Nk tf x.val l.val a2.val := by unfold Nk; rw [← ho]; rfl
    obtain ⟨h0, hlt, -⟩ := hq.wc.nk _ _ _ hn
    obtain ⟨hn1, hn2⟩ := node_ok hs hq.wc hlt (Or.inr h0)
    exact ⟨hq, hn, Ext.refl _ _ _ _, hn1, hn2, by omega, rfl, rfl, rfl, by omega⟩
  | none =>
    have hnone : keyGet tf x.val l.val 0 = none := by rw [← ho]; rfl
    refine spec_bind (wc_fresh hq.wc hroom1) ?_
    rintro ⟨a2, b6⟩ ⟨hw6, ha2, hn6, hk6, hp6, he6⟩
    dsimp only at hw6 ha2 hn6 hk6 hp6 he6 ⊢
    obtain ⟨hm0, hn0, he0⟩ := wc_above hq.wc (n := a2.val) (by omega)
    have hEN6 : ∀ e, EN b6 e ↔ EN b e := fun e => by unfold EN; rw [hk6]
    refine spec_bind (wc_insert_after hw6 hx hnone (by have := hq.wc.n0; omega) (by omega) hm0
      hn0 (fun h => he0 ((hEN6 _).mp h)) hroom2) ?_
    rintro ⟨added, t3⟩ ⟨hw3, hl3, hN3⟩
    dsimp only at hw3 hl3 hN3 ⊢
    show ok (b6, t3, a2) ⦃ _ ⦄
    rw [spec_ok]
    dsimp only
    have hX : Ext ta tf b R ta t3 b6 R :=
      ⟨fun _ _ _ h => h, fun x l a h => (hN3 x l a).mpr (Or.inl h), fun e h => (hEN6 e).mpr h,
        fun _ h => h⟩
    exact ⟨wq_ext hq hw3 hX (fun _ _ _ h => h) rfl, (hN3 _ _ _).mpr (Or.inr ⟨rfl, rfl, rfl⟩),
      hX, by omega, (node_ok hs hw3 (by omega) (Or.inr (by have := hq.wc.n0; omega))).2,
      by omega, hk6, he6, hp6, by omega⟩

/-- **The end node and the label to it.** -/
theorem end_edge_spec (hs : WStart b0 A0 fr) (hq : WQ b0 A0 fr root E lv Lr sel P cur b ta tf st R Es)
    {d r : Nat} {x l : Usize} {f : Nat} (hx : Mk ta d r x.val) (hEd : Ed E lv d (.Label l) f)
    (hsel : sel d l.val) (hroom1 : b.nodes.val + 1 ≤ Usize.max)
    (hroom2 : b.keys.entries.val.length + 2 ≤ Usize.max) (hroom3 : Es.length + 2 ≤ Usize.max)
    (hrp : b.pats.val.length + 2 ≤ Usize.max) (hre : b.edges.val.length + 2 ≤ Usize.max) :
    (do
      let (e1, b5) ← eval.query.graph.GraphBuilder.end_node b
      let (_, b6) ← eval.query.graph.GraphBuilder.edge b5 x (eval.query.graph.SegPat.Label l) e1
      ok b6) ⦃ b' => ∃ R' Es', WQ b0 A0 fr root E lv Lr sel P cur b' ta tf st R' Es' ∧
      Ext ta tf b R ta tf b' R' ∧ (∃ e, EN b' e ∧ (x.val, [.label l.val], e) ∈ R') ∧
      b'.nodes.val + ne b' = b.nodes.val + ne b ∧
      b'.keys.entries.val.length + ne b' = b.keys.entries.val.length + ne b ∧
      b'.pats.val.length ≤ b.pats.val.length + 1 ∧ b'.edges.val.length ≤ b.edges.val.length + 1 ⦄ := by
  refine spec_bind (wc_end hq.wc hroom1 hroom2 hroom3) ?_
  rintro ⟨e1, b5⟩ ⟨⟨Es', hw5⟩, hen, hEN, hn5, hk5, hp5, he5⟩
  dsimp only at hw5 hen hEN hn5 hk5 hp5 he5 ⊢
  have hX5 : Ext ta tf b R ta tf b5 R := ⟨fun _ _ _ h => h, fun _ _ _ h => h, hEN, fun _ h => h⟩
  have hq5 := wq_ext hq hw5 hX5 (fun _ _ _ h => h) rfl
  obtain ⟨-, -, hlt, h0⟩ := hw5.mkb _ _ _ hx
  show (do let (_, b6) ← b5.edge x (.Label l) e1; ok b6) ⦃ _ ⦄
  refine spec_bind (wq_edge hq5 (node_ok hs hw5 hlt h0) (en_ok hw5 hen) (.Label l)
    (WRun.fin hx hEd hsel hen) (by rw [hp5]; exact hrp) (by rw [he5]; exact hre)) ?_
  rintro ⟨c6, b6⟩ ⟨hq6, hX6, hn6, hk6, hp6, he6⟩
  dsimp only at hq6 hX6 hn6 hk6 hp6 he6 ⊢
  show ok b6 ⦃ _ ⦄
  rw [spec_ok]
  have hne : ne b6 = ne b5 := by unfold ne; rw [hk6]
  refine ⟨_, _, hq6, hX5.trans hX6, ⟨e1.val, hX6.een _ hen, by simp [decodeSegPat]⟩,
    by rw [hne, hn6]; exact hn5, by rw [hne, hk6]; exact hk5, by rw [← hp5]; exact hp6,
    by rw [← he5]; exact he6⟩

/-- **The label to the end node when the ends take it**: every label with `Ends::All`, the labels
with a fallback otherwise (`has_fallback`). -/
theorem fin_spec (hs : WStart b0 A0 fr) (hq : WQ b0 A0 fr root E lv Lr sel P cur b ta tf st R Es)
    {d r : Nat} {x l : Usize} {f : Nat} (hx : Mk ta d r x.val) (hEd : Ed E lv d (.Label l) f)
    (ends : eval.query.graph.Ends) (c : eval.context.Ctx) (dU : Usize)
    (hAll : isAll ends = true → sel d l.val)
    (hHF : isAll ends = false → eval.query.graph.has_fallback c dU l ⦃ bb =>
      (bb = true ↔ sel d l.val) ⦄)
    (hroom1 : b.nodes.val + 1 ≤ Usize.max)
    (hroom2 : b.keys.entries.val.length + 2 ≤ Usize.max) (hroom3 : Es.length + 2 ≤ Usize.max)
    (hrp : b.pats.val.length + 2 ≤ Usize.max) (hre : b.edges.val.length + 2 ≤ Usize.max) :
    (if isAll ends then do
        let (e1, b5) ← eval.query.graph.GraphBuilder.end_node b
        let (_, b6) ← eval.query.graph.GraphBuilder.edge b5 x (eval.query.graph.SegPat.Label l) e1
        ok b6
      else do
        let b5 ← eval.query.graph.has_fallback c dU l
        if b5 then do
          let (e1, b6) ← eval.query.graph.GraphBuilder.end_node b
          let (_, b7) ← eval.query.graph.GraphBuilder.edge b6 x (eval.query.graph.SegPat.Label l) e1
          ok b7
        else ok b) ⦃ b' => ∃ R' Es', WQ b0 A0 fr root E lv Lr sel P cur b' ta tf st R' Es' ∧
      Ext ta tf b R ta tf b' R' ∧ (sel d l.val → ∃ e, EN b' e ∧ (x.val, [.label l.val], e) ∈ R') ∧
      b'.nodes.val + ne b' = b.nodes.val + ne b ∧
      b'.keys.entries.val.length + ne b' = b.keys.entries.val.length + ne b ∧
      b'.pats.val.length ≤ b.pats.val.length + 1 ∧ b'.edges.val.length ≤ b.edges.val.length + 1 ⦄ := by
  have hEE := fun hsel => end_edge_spec hs hq hx hEd hsel hroom1 hroom2 hroom3 hrp hre
  cases hA : isAll ends with
  | true =>
    simp only [↓reduceIte]
    refine spec_mono (hEE (hAll hA)) ?_
    rintro b' ⟨R', Es', h1, h2, h3, h4⟩
    exact ⟨R', Es', h1, h2, fun _ => h3, h4⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine spec_bind (hHF hA) ?_
    intro bb hbb
    cases bb with
    | true =>
      simp only [↓reduceIte]
      refine spec_mono (hEE (hbb.mp rfl)) ?_
      rintro b' ⟨R', Es', h1, h2, h3, h4⟩
      exact ⟨R', Es', h1, h2, fun _ => h3, h4⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨R, Es, hq, Ext.refl _ _ _ _, fun h => absurd (hbb.mpr h) (by simp), trivial, trivial,
        by omega, by omega⟩

end Parts

end Lemma.Link.QueryGraphKnown
