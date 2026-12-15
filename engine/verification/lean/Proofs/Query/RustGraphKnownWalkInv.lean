module
public import Proofs.Machine.Inserts
public import Proofs.Query.RustGraphKnownWalkSem
public import Proofs.Query.RustGraphClosedCommon

/-! Part C6b of goal 5: what the loops of `graph::site_walk` keep (`WC`), and the steps of their
body, each keeping it: an edge that is a run of the walk (`wc_edge`), a new node of `(d, r)`
(`wc_fresh_at`), a new node after a label (`wc_fresh_after`), and the end node (`wc_end`). The
nodes of `(d, r)` are those of the table `at` (`Mk`), the nodes after a label those of `after`
(`Nk`), and the end node that of the key `(NODE_END, 0, 0)` of the builder (`EN`). The builder
stands for what it stood for at the start (`A0`) with the runs `R` of the walk, which are all runs
of the walk (`WRun`); its keys are kept but the one of the end node; the nodes of the walk are new
(at least `b0.nodes`) but the node `fr` of the root, and they are apart. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraphKnown

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.QueryTable
  Lemma.Link.QueryGraph

/-- The edges of the walk: an edge of `d` with the part `s` into `f`, and `f` leads to the units. -/
def Ed (E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (lv : alloc.vec.Vec Bool)
    (d : Nat) (s : eval.heap.Seg) (f : Nat) : Prop :=
  ∃ v fu, E.val[d]? = some v ∧ (s, fu) ∈ v.val ∧ fu.val = f ∧ lv.val[f]? = some true

/-- The node of `(d, r)`. -/
def Mk (t : eval.table.KeyTable) (d r x : Nat) : Prop := keyGet t d r 0 = some x

/-- The node after the label `l` from the node `x`. -/
def Nk (t : eval.table.KeyTable) (x l a : Nat) : Prop := keyGet t x l 0 = some a

/-- The end node. -/
def EN (b : eval.query.graph.GraphBuilder) (e : Nat) : Prop := keyGet b.keys 1 0 0 = some e

theorem wrun_mono {Ed : Nat → eval.heap.Seg → Nat → Prop} {Lr : Nat} {sel : Nat → Nat → Prop}
    {Mk Mk' Nk Nk' : Nat → Nat → Nat → Prop} {en en' : Nat → Prop}
    (hm : ∀ d r x, Mk d r x → Mk' d r x) (hn : ∀ x l a, Nk x l a → Nk' x l a)
    (he : ∀ e, en e → en' e) {q : BRun} (h : WRun Ed Lr sel Mk Nk en q) :
    WRun Ed Lr sel Mk' Nk' en' q := by
  cases h with
  | app hx h1 hy => exact .app (hm _ _ _ hx) h1 (hm _ _ _ hy)
  | fin hx h1 hs he' => exact .fin (hm _ _ _ hx) h1 hs (he _ he')
  | lab hx h1 hr ha => exact .lab (hm _ _ _ hx) h1 hr (hn _ _ _ ha)
  | pos hx h1 hr ha hy => exact .pos (hm _ _ _ hx) h1 hr (hn _ _ _ ha) (hm _ _ _ hy)

section Inv

variable (b0 : eval.query.graph.GraphBuilder) (A0 : Built) (fr root : Nat)
  (E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (lv : alloc.vec.Vec Bool) (Lr : Nat)
  (sel : Nat → Nat → Prop)

/-- What the loops of the walk keep. -/
structure WC (b : eval.query.graph.GraphBuilder) (ta tf : eval.table.KeyTable) (R : List BRun)
    (Es : List Nat) : Prop where
  rep : BuilderRep b ⟨A0.runs ++ R, Es⟩
  es : Es = A0.ends ∨ ∃ e, EN b e ∧ e ∉ A0.ends ∧ Es = A0.ends ++ [e]
  esm : ∀ n, n ∈ Es ↔ n ∈ A0.ends ∨ EN b n
  keys : ∀ a c d, ¬ (a = 1 ∧ c = 0 ∧ d = 0) → keyGet b.keys a c d = keyGet b0.keys a c d
  en0 : ∀ e, EN b0 e → EN b e
  enl : ∀ e, EN b e → EN b0 e ∨ b0.nodes.val ≤ e
  n0 : b0.nodes.val ≤ b.nodes.val
  wat : WfKeyTable ta
  waf : WfKeyTable tf
  history : ∃ t, eval.table.KeyTable.new = ok t ∧ Machine.Inserts t ta ∧ Machine.Inserts t tf
  root : Mk ta root 0 fr
  mkb : ∀ d r x, Mk ta d r x → d < E.val.length ∧ r ≤ Lr ∧ x < b.nodes.val ∧
    (x = fr ∨ b0.nodes.val ≤ x)
  mk_inj : ∀ d r d' r' x, Mk ta d r x → Mk ta d' r' x → d = d' ∧ r = r'
  nk : ∀ x l a, Nk tf x l a → b0.nodes.val ≤ a ∧ a < b.nodes.val ∧ ∃ d r, Mk ta d r x
  nk_inj : ∀ x l x' l' a, Nk tf x l a → Nk tf x' l' a → x = x' ∧ l = l'
  nk_mk : ∀ x l a d r, Nk tf x l a → ¬ Mk ta d r a
  en_mk : ∀ e d r, EN b e → ¬ Mk ta d r e
  en_nk : ∀ e x l, EN b e → ¬ Nk tf x l e
  sound : ∀ q ∈ R, WRun (Ed E lv) Lr sel (Mk ta) (Nk tf) (EN b) q

/-- What the start of the walk needs of the builder: the node of the root is a node and no end,
and an end node is an end and not the node of the root. -/
structure WStart : Prop where
  rep : BuilderRep b0 A0
  fr_lt : fr < b0.nodes.val
  fr_suf : ¬ IsSuffix b0 fr
  fr_end : fr ∉ A0.ends
  en : ∀ e, EN b0 e → e ∈ A0.ends ∧ e ≠ fr

end Inv

section Steps

variable {b0 : eval.query.graph.GraphBuilder} {A0 : Built} {fr root : Nat}
  {E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))} {lv : alloc.vec.Vec Bool} {Lr : Nat}
  {sel : Nat → Nat → Prop}
  {b : eval.query.graph.GraphBuilder} {ta tf : eval.table.KeyTable} {R : List BRun}
  {Es : List Nat}

theorem suffix_eq (h : WC b0 A0 fr root E lv Lr sel b ta tf R Es) (n : Nat) :
    IsSuffix b n ↔ IsSuffix b0 n := by
  unfold IsSuffix
  constructor
  · rintro ⟨a, c, h1⟩; exact ⟨a, c, by rw [← h.keys 0 a c (by omega)]; exact h1⟩
  · rintro ⟨a, c, h1⟩; exact ⟨a, c, by rw [h.keys 0 a c (by omega)]; exact h1⟩

/-- A node of the walk is a node and of no suffix. -/
theorem node_ok (hs : WStart b0 A0 fr) (h : WC b0 A0 fr root E lv Lr sel b ta tf R Es)
    {n : Nat} (hn : n < b.nodes.val) (h0 : n = fr ∨ b0.nodes.val ≤ n) :
    n < b.nodes.val ∧ ¬ IsSuffix b n := by
  refine ⟨hn, fun hsuf => ?_⟩
  obtain ⟨a, c, hk⟩ := (suffix_eq h n).mp hsuf
  rcases h0 with rfl | h0
  · exact hs.fr_suf ⟨a, c, hk⟩
  · exact absurd (hs.rep.keys_lt 0 a c n hk) (by omega)

/-- The end node is a node and of no suffix. -/
theorem en_ok (h : WC b0 A0 fr root E lv Lr sel b ta tf R Es) {e : Nat} (he : EN b e) :
    e < b.nodes.val ∧ ¬ IsSuffix b e :=
  ⟨h.rep.keys_lt 1 0 0 e he, h.rep.keys_apart 1 0 0 e he (by omega)⟩

/-- **An edge that is a run of the walk** keeps `WC`, with the run added. -/
theorem wc_edge (h : WC b0 A0 fr root E lv Lr sel b ta tf R Es) {x y : Usize}
    (hx : x.val < b.nodes.val ∧ ¬ IsSuffix b x.val) (hy : y.val < b.nodes.val ∧ ¬ IsSuffix b y.val)
    (p : eval.query.graph.SegPat)
    (hw : WRun (Ed E lv) Lr sel (Mk ta) (Nk tf) (EN b) (x.val, [decodeSegPat p], y.val))
    (hrp : b.pats.val.length + 2 ≤ Usize.max) (hre : b.edges.val.length + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.edge b x p y ⦃ r =>
      WC b0 A0 fr root E lv Lr sel r.2 ta tf (R ++ [(x.val, [decodeSegPat p], y.val)]) Es ∧
      r.2.nodes = b.nodes ∧ r.2.keys = b.keys ∧ r.2.pats.val.length ≤ b.pats.val.length + 1 ∧
      r.2.edges.val.length ≤ b.edges.val.length + 1 ⦄ := by
  obtain ⟨r, hr, hrep, hn, hk, -⟩ := spec_imp_exists (edge_spec h.rep hx.1 hx.2 hy.1 hy.2 p hrp hre)
  obtain ⟨r', hr', -, -, -, -, hpl, -, hel, -⟩ :=
    spec_imp_exists (edge_raw_spec (builderRep_tables h.rep) hx.1 hy.1 p hrp hre)
  rw [hr] at hr'
  have hrr : r = r' := by simpa using hr'
  subst hrr
  rw [hr, spec_ok]
  have hEN : EN r.2 = EN b := by funext e; unfold EN; rw [hk]
  refine ⟨⟨by simpa [List.append_assoc] using hrep, by rw [hEN]; exact h.es,
    by rw [hEN]; exact h.esm, fun a c d hn' => by rw [hk]; exact h.keys a c d hn',
    fun e he => by rw [hEN]; exact h.en0 e he, by rw [hEN]; exact h.enl, by rw [hn]; exact h.n0,
    h.wat, h.waf, h.history, h.root, by rw [hn]; exact h.mkb, h.mk_inj, by rw [hn]; exact h.nk, h.nk_inj,
    h.nk_mk, by rw [hEN]; exact h.en_mk, by rw [hEN]; exact h.en_nk, ?_⟩, hn, hk, hpl, hel⟩
  rw [hEN]
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact h.sound q hq
  · rw [List.mem_singleton.mp hq]; exact hw

/-- **A new node** keeps `WC`; it is the number of nodes before. -/
theorem wc_fresh (h : WC b0 A0 fr root E lv Lr sel b ta tf R Es)
    (hroom : b.nodes.val + 1 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.fresh b ⦃ r =>
      WC b0 A0 fr root E lv Lr sel r.2 ta tf R Es ∧ r.1.val = b.nodes.val ∧
      r.2.nodes.val = b.nodes.val + 1 ∧ r.2.keys = b.keys ∧ r.2.pats = b.pats ∧
      r.2.edges = b.edges ⦄ := by
  obtain ⟨r, hr, hrep, h1, -, -, -, -⟩ := spec_imp_exists (fresh_rep_spec h.rep hroom)
  obtain ⟨r', hr', -, h2, hk, hp, -, he, -, -⟩ := spec_imp_exists (fresh_spec b hroom)
  rw [hr] at hr'
  have hrr : r = r' := by simpa using hr'
  subst hrr
  rw [hr, spec_ok]
  have hEN : EN r.2 = EN b := by funext e; unfold EN; rw [hk]
  refine ⟨⟨hrep, by rw [hEN]; exact h.es, by rw [hEN]; exact h.esm,
    fun a c d hn' => by rw [hk]; exact h.keys a c d hn', fun e he => by rw [hEN]; exact h.en0 e he,
    by rw [hEN]; exact h.enl, by have := h.n0; omega, h.wat, h.waf, h.history, h.root, fun d r' x hx => ?_,
    h.mk_inj, fun x l a ha => ?_, h.nk_inj, h.nk_mk, by rw [hEN]; exact h.en_mk,
    by rw [hEN]; exact h.en_nk, by rw [hEN]; exact h.sound⟩, by rw [h1], h2, hk, hp, he⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h.mkb d r' x hx
    exact ⟨a1, a2, by omega, a4⟩
  · obtain ⟨a1, a2, a3⟩ := h.nk x l a ha
    exact ⟨a1, by omega, a3⟩

/-- The value of a key after an insert of a key without value. -/
theorem get_ins {t : eval.table.KeyTable} {key : Usize × Usize × Usize} {y : Usize}
    {p : Bool × eval.table.KeyTable} (hi : Inserted t key y p)
    (hnone : keyGet t key.1.val key.2.1.val key.2.2.val = none) (a c d x : Nat) :
    keyGet p.2 a c d = some x ↔ keyGet t a c d = some x ∨
      (a = key.1.val ∧ c = key.2.1.val ∧ d = key.2.2.val ∧ x = y.val) := by
  rw [keyGet_inserted hi a c d]
  cases hk : keyGet t a c d with
  | some v =>
    simp only [Option.some_or, Option.some.injEq]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨rfl, rfl, rfl, -⟩)
      · exact h
      · rw [hk] at hnone; cases hnone
  | none =>
    simp only [Option.none_or, reduceCtorEq, false_or]
    split_ifs with hc
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨hc.1.symm, hc.2.1.symm, hc.2.2.symm, rfl⟩
      · rintro ⟨-, -, -, rfl⟩; rfl
    · simp only [false_iff]
      rintro ⟨rfl, rfl, rfl, -⟩
      exact hc ⟨rfl, rfl, rfl⟩

/-- An insert of a key without value adds one entry. -/
theorem ins_len {t : eval.table.KeyTable} {key : Usize × Usize × Usize} {y : Usize}
    {p : Bool × eval.table.KeyTable} (hi : Inserted t key y p)
    (hnone : keyGet t key.1.val key.2.1.val key.2.2.val = none) :
    p.2.entries.val.length = t.entries.val.length + 1 := by
  rcases p with ⟨added, t'⟩
  rcases hi with ⟨-, -, he⟩ | ⟨-, hex, -⟩
  · rw [he]; simp
  · exact absurd hnone (keyGet_some_of_entry hex)

/-- **The node of a new `(f, r')`** keeps `WC`. -/
theorem wc_insert_at (h : WC b0 A0 fr root E lv Lr sel b ta tf R Es) {f r' y : Usize}
    (hf : f.val < E.val.length) (hr : r'.val ≤ Lr) (hnone : keyGet ta f.val r'.val 0 = none)
    (hy0 : b0.nodes.val ≤ y.val) (hy1 : y.val < b.nodes.val) (hm : ∀ d r, ¬ Mk ta d r y.val)
    (hn : ∀ x l, ¬ Nk tf x l y.val) (he : ¬ EN b y.val)
    (hroom : ta.entries.val.length + 2 ≤ Usize.max) :
    eval.table.KeyTable.insert ta (f, r', 0#usize) y ⦃ p =>
      WC b0 A0 fr root E lv Lr sel b p.2 tf R Es ∧
      p.2.entries.val.length = ta.entries.val.length + 1 ∧
      ∀ d r x, Mk p.2 d r x ↔ Mk ta d r x ∨ (d = f.val ∧ r = r'.val ∧ x = y.val) ⦄ := by
  obtain ⟨p, call, hi, hw⟩ := spec_imp_exists (insert_spec ta (f, r', 0#usize) y h.wat (fun _ => hroom))
  rw [call, spec_ok]
  obtain ⟨t, new, first, second⟩ := h.history
  have hg := get_ins hi (by simpa using hnone)
  have hM : ∀ d r x, Mk p.2 d r x ↔ Mk ta d r x ∨ (d = f.val ∧ r = r'.val ∧ x = y.val) := by
    intro d r x
    unfold Mk
    rw [hg]
    simp
  have hup : ∀ d r x, Mk ta d r x → Mk p.2 d r x := fun d r x hx => (hM d r x).mpr (Or.inl hx)
  refine ⟨⟨h.rep, h.es, h.esm, h.keys, h.en0, h.enl, h.n0, hw, h.waf,
    ⟨t, new, first.step call, second⟩, hup _ _ _ h.root,
    fun d r x hx => ?_, fun d r d' r' x h1 h2 => ?_, fun x l a ha => ?_, h.nk_inj,
    fun x l a d r ha hx => ?_, fun e d r he' hx => ?_, h.en_nk,
    fun q hq => wrun_mono hup (fun _ _ _ hh => hh) (fun _ hh => hh) (h.sound q hq)⟩,
    ins_len hi (by simpa using hnone), hM⟩
  · rcases (hM d r x).mp hx with hx | ⟨rfl, rfl, rfl⟩
    · exact h.mkb d r x hx
    · exact ⟨hf, hr, hy1, Or.inr hy0⟩
  · rcases (hM d r x).mp h1 with h1 | ⟨e1, e2, e3⟩ <;>
      rcases (hM d' r' x).mp h2 with h2 | ⟨e4, e5, e6⟩
    · exact h.mk_inj _ _ _ _ _ h1 h2
    · exact absurd (e6 ▸ h1) (hm _ _)
    · exact absurd (e3 ▸ h2) (hm _ _)
    · exact ⟨e1.trans e4.symm, e2.trans e5.symm⟩
  · obtain ⟨a1, a2, d, r, hx⟩ := h.nk x l a ha
    exact ⟨a1, a2, d, r, hup _ _ _ hx⟩
  · rcases (hM d r a).mp hx with hx | ⟨rfl, rfl, rfl⟩
    · exact h.nk_mk x l a d r ha hx
    · exact hn x l ha
  · rcases (hM d r e).mp hx with hx | ⟨rfl, rfl, rfl⟩
    · exact h.en_mk e d r he' hx
    · exact he he'

/-- **The node after a new label** keeps `WC`. -/
theorem wc_insert_after (h : WC b0 A0 fr root E lv Lr sel b ta tf R Es) {x l y : Usize}
    (hx : ∃ d r, Mk ta d r x.val) (hnone : keyGet tf x.val l.val 0 = none)
    (hy0 : b0.nodes.val ≤ y.val) (hy1 : y.val < b.nodes.val) (hm : ∀ d r, ¬ Mk ta d r y.val)
    (hn : ∀ x l, ¬ Nk tf x l y.val) (he : ¬ EN b y.val)
    (hroom : tf.entries.val.length + 2 ≤ Usize.max) :
    eval.table.KeyTable.insert tf (x, l, 0#usize) y ⦃ p =>
      WC b0 A0 fr root E lv Lr sel b ta p.2 R Es ∧
      p.2.entries.val.length = tf.entries.val.length + 1 ∧
      ∀ x' l' a, Nk p.2 x' l' a ↔ Nk tf x' l' a ∨ (x' = x.val ∧ l' = l.val ∧ a = y.val) ⦄ := by
  obtain ⟨p, call, hi, hw⟩ := spec_imp_exists (insert_spec tf (x, l, 0#usize) y h.waf (fun _ => hroom))
  rw [call, spec_ok]
  obtain ⟨t, new, first, second⟩ := h.history
  have hg := get_ins hi (by simpa using hnone)
  have hN : ∀ x' l' a, Nk p.2 x' l' a ↔ Nk tf x' l' a ∨ (x' = x.val ∧ l' = l.val ∧ a = y.val) := by
    intro x' l' a
    unfold Nk
    rw [hg]
    simp
  have hup : ∀ x l a, Nk tf x l a → Nk p.2 x l a := fun x l a ha => (hN x l a).mpr (Or.inl ha)
  refine ⟨⟨h.rep, h.es, h.esm, h.keys, h.en0, h.enl, h.n0, h.wat, hw,
    ⟨t, new, first, second.step call⟩, h.root, h.mkb, h.mk_inj,
    fun x' l' a ha => ?_, fun x1 l1 x2 l2 a h1 h2 => ?_, fun x' l' a d r ha hx' => ?_, h.en_mk,
    fun e x' l' he' ha => ?_,
    fun q hq => wrun_mono (fun _ _ _ hh => hh) hup (fun _ hh => hh) (h.sound q hq)⟩,
    ins_len hi (by simpa using hnone), hN⟩
  · rcases (hN x' l' a).mp ha with ha | ⟨rfl, rfl, rfl⟩
    · exact h.nk x' l' a ha
    · exact ⟨hy0, hy1, hx⟩
  · rcases (hN x1 l1 a).mp h1 with h1 | ⟨e1, e2, e3⟩ <;>
      rcases (hN x2 l2 a).mp h2 with h2 | ⟨e4, e5, e6⟩
    · exact h.nk_inj _ _ _ _ _ h1 h2
    · exact absurd (e6 ▸ h1) (hn _ _)
    · exact absurd (e3 ▸ h2) (hn _ _)
    · exact ⟨e1.trans e4.symm, e2.trans e5.symm⟩
  · rcases (hN x' l' a).mp ha with ha | ⟨rfl, rfl, rfl⟩
    · exact h.nk_mk x' l' a d r ha hx'
    · exact hm d r hx'
  · rcases (hN x' l' e).mp ha with ha | ⟨rfl, rfl, rfl⟩
    · exact h.en_nk e x' l' he' ha
    · exact he he'

/-- **The end node** keeps `WC`; a new one is the number of nodes before (`ne`). -/
theorem wc_end (h : WC b0 A0 fr root E lv Lr sel b ta tf R Es)
    (hroom1 : b.nodes.val + 1 ≤ Usize.max) (hroom2 : b.keys.entries.val.length + 2 ≤ Usize.max)
    (hroom3 : Es.length + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.end_node b ⦃ r =>
      (∃ Es', WC b0 A0 fr root E lv Lr sel r.2 ta tf R Es') ∧ EN r.2 r.1.val ∧
      (∀ e, EN b e → EN r.2 e) ∧
      r.2.nodes.val + ne r.2 = b.nodes.val + ne b ∧
      r.2.keys.entries.val.length + ne r.2 = b.keys.entries.val.length + ne b ∧
      r.2.pats = b.pats ∧ r.2.edges = b.edges ⦄ := by
  have hspec := end_node_spec h.rep hroom1 hroom2 hroom3
  have hwh := end_node_which h.rep hroom1 hroom2 hroom3
  obtain ⟨r, hr, hrep, hlt, -, hkn, hko, -, hn1, hn2, hkl, hp, he⟩ := spec_imp_exists hspec
  rw [hr, spec_ok] at hwh
  obtain ⟨hold, hnew⟩ := hwh
  rw [hr, spec_ok]
  have hENr : ∀ e', EN r.2 e' ↔ e' = r.1.val := by
    intro e'; unfold EN; rw [hkn]; simp [eq_comm]
  have hENb : ∀ e', EN b e' → e' = r.1.val := fun e' he' => (hold e' he').symm
  have hEN0 : ∀ e', EN b e' → EN r.2 e' := fun e' he' => (hENr e').mpr (hENb e' he')
  have hkeys : ∀ a c d, ¬ (a = 1 ∧ c = 0 ∧ d = 0) → keyGet r.2.keys a c d = keyGet b0.keys a c d :=
    fun a c d hn' => by
      rw [hko a c d (by rintro ⟨rfl, rfl, rfl⟩; exact hn' ⟨rfl, rfl, rfl⟩)]; exact h.keys a c d hn'
  -- the nodes and keys: kept when there was an end node, one more otherwise
  have hcnt : r.2.nodes.val + ne r.2 = b.nodes.val + ne b ∧
      r.2.keys.entries.val.length + ne r.2 = b.keys.entries.val.length + ne b := by
    have hr2 : ne r.2 = 0 := by unfold ne; rw [hkn]; simp
    rw [hr2]
    obtain ⟨n, b1, b3, hpr, hend, hn3, hk3⟩ := end_node_parts h.rep hroom1 hroom2 hroom3
    rw [hend] at hr
    have hrr : r = (n, b3) := by simpa using hr.symm
    subst hrr
    have hraw := node_raw_spec b (1#usize, 0#usize, 0#usize) h.rep.keys hroom1 hroom2
    rw [hpr, spec_ok] at hraw
    dsimp only
    rw [hn3, hk3]
    cases hb : keyGet b.keys 1 0 0 with
    | some m =>
      have hne : ne b = 0 := by unfold ne; rw [hb]; simp
      obtain ⟨-, hb1⟩ := hraw.1 m (by simpa using hb)
      simp only at hb1
      rw [hne, hb1]
      exact ⟨by omega, by omega⟩
    | none =>
      have hne : ne b = 1 := by unfold ne; rw [hb]; simp
      obtain ⟨-, hn1', -, -, -, -, -, -, hkl1, -⟩ := hraw.2 (by simpa using hb)
      simp only at hn1' hkl1
      rw [hne]
      exact ⟨by omega, by omega⟩
  refine ⟨⟨_, ⟨hrep, ?_, ?_, hkeys, fun e' he' => hEN0 e' (h.en0 e' he'), fun e' he' => ?_,
    by have := h.n0; omega, h.wat, h.waf, h.history, h.root, fun d r' x hx => ?_, h.mk_inj,
    fun x l a ha => ?_, h.nk_inj, h.nk_mk, fun e' d r' he' hx => ?_, fun e' x l he' ha => ?_,
    fun q hq => wrun_mono (fun _ _ _ hh => hh) (fun _ _ _ hh => hh) hEN0 (h.sound q hq)⟩⟩,
    (hENr _).mpr rfl, hEN0, hcnt.1, hcnt.2, hp, he⟩
  · -- the ends
    cases hb : keyGet b.keys 1 0 0 with
    | some m =>
      have hm : r.1.val = m := hold m hb
      have hmE : r.1.val ∈ Es := (h.esm _).mpr (Or.inr (by rw [hm]; exact hb))
      simp only [hmE, ↓reduceIte]
      rcases h.es with h1 | ⟨e, he1, he2, he3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨e, hEN0 e he1, he2, he3⟩
    | none =>
      have hnn : r.1.val = b.nodes.val := hnew hb
      have hEs : Es = A0.ends := by
        rcases h.es with h1 | ⟨e, he1, -, -⟩
        · exact h1
        · unfold EN at he1; rw [hb] at he1; cases he1
      have hnot : r.1.val ∉ Es := fun hin => by
        have := h.rep.ends_lt _ hin; omega
      simp only [hnot, ↓reduceIte]
      exact Or.inr ⟨r.1.val, (hENr _).mpr rfl, by rw [← hEs]; exact hnot, by rw [hEs]⟩
  · intro n
    have hmid : n ∈ (if r.1.val ∈ Es then Es else Es ++ [r.1.val]) ↔ n ∈ Es ∨ n = r.1.val := by
      split_ifs with hin
      · exact ⟨Or.inl, fun h' => h'.elim id (fun hh => hh ▸ hin)⟩
      · simp
    rw [hmid, h.esm, hENr]
    constructor
    · rintro ((h1 | h1) | h1)
      · exact Or.inl h1
      · exact Or.inr (hENb n h1)
      · exact Or.inr h1
    · rintro (h1 | h1)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h1
  · rw [hENr] at he'
    cases hb : keyGet b.keys 1 0 0 with
    | some m =>
      have hm : r.1.val = m := hold m hb
      exact h.enl e' (by unfold EN; rw [hb, he', hm])
    | none =>
      have hnn : r.1.val = b.nodes.val := hnew hb
      exact Or.inr (by have := h.n0; omega)
  · obtain ⟨a1, a2, a3, a4⟩ := h.mkb d r' x hx
    exact ⟨a1, a2, by omega, a4⟩
  · obtain ⟨a1, a2, a3⟩ := h.nk x l a ha
    exact ⟨a1, by omega, a3⟩
  · rw [hENr] at he'
    cases hb : keyGet b.keys 1 0 0 with
    | some m =>
      exact h.en_mk e' d r' (by unfold EN; rw [hb, he', hold m hb]) hx
    | none =>
      have := (h.mkb d r' e' hx).2.2.1
      have hnn : r.1.val = b.nodes.val := hnew hb
      omega
  · rw [hENr] at he'
    cases hb : keyGet b.keys 1 0 0 with
    | some m =>
      exact h.en_nk e' x l (by unfold EN; rw [hb, he', hold m hb]) ha
    | none =>
      have := (h.nk x l e' ha).2.1
      have hnn : r.1.val = b.nodes.val := hnew hb
      omega

end Steps

end Lemma.Link.QueryGraphKnown
