module
public import Proofs.Query.RustGraphKnownWalkLoop

/-! Part C6b of goal 5: **`graph::site_walk`** (`site_walk_spec`). With no units, or when the root
does not lead to them, the builder is kept. Otherwise the walk from the node `fr` of `(root, 0)`
gives the builder the runs `R` that are exactly the runs of the walk (`WRun`) with the tables of
the walk, its nodes apart (`WApart`) and every node met with its successors (`WClosed`), so by
`walk_from` the keys spelled from `fr` by these runs are those of `WSem` (`WalkOut`). The edges and
the leads are those that `site_edges` and `leads_to_units` return (named here, stated by their own
specs at the call). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraphKnown

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.QueryTable
  Lemma.Link.QueryGraph

section Post

variable {b0 : eval.query.graph.GraphBuilder} {A0 : Built} {fr root : Nat}
  {E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))} {lv : alloc.vec.Vec Bool} {Lr : Nat}
  {sel : Nat → Nat → Prop} {P : Finset (Nat × Nat)} {b : eval.query.graph.GraphBuilder}
  {ta tf : eval.table.KeyTable} {R : List BRun} {Es : List Nat}

theorem mk_fun' {t : eval.table.KeyTable} {d r x x' : Nat} (h : Mk t d r x) (h' : Mk t d r x') :
    x = x' := by
  unfold Mk at h h'; rw [h] at h'; exact Option.some.inj h'

theorem nk_fun' {t : eval.table.KeyTable} {x l a a' : Nat} (h : Nk t x l a) (h' : Nk t x l a') :
    a = a' := by
  unfold Nk at h h'; rw [h] at h'; exact Option.some.inj h'

theorem en_fun' {b : eval.query.graph.GraphBuilder} {e e' : Nat} (h : EN b e) (h' : EN b e') :
    e = e' := by
  unfold EN at h h'; rw [h] at h'; exact Option.some.inj h'

/-- **What the empty stack gives**: the runs are exactly those of the walk, the nodes are apart
and every node met has its successors. -/
theorem walk_post (hs : WStart b0 A0 fr) (hq : WQ b0 A0 fr root E lv Lr sel P none b ta tf [] R Es) :
    (∀ q, q ∈ R ↔ WRun (Ed E lv) Lr sel (Mk ta) (Nk tf) (EN b) q) ∧
    WApart (Mk ta) (Nk tf) (EN b) Es ∧ WClosed (Ed E lv) Lr sel (Mk ta) (Nk tf) (EN b) := by
  have hdone : ∀ d r x, Mk ta d r x → ∀ v, E.val[d]? = some v → ∀ e ∈ v.val,
      DoneE lv Lr sel ta tf b R d r x e := by
    intro d r x hx v hv e he
    rcases hq.cover d r x hx with h1 | ⟨e', he', -⟩ | h1
    · exact hq.pdone (d, r) h1 x hx v hv e he
    · cases he'
    · cases h1
  have hD : ∀ d r x s f, Mk ta d r x → Ed E lv d s f → ∃ fu : Usize, fu.val = f ∧
      DoneE lv Lr sel ta tf b R d r x (s, fu) ∧ lv.val[fu.val]? = some true := by
    rintro d r x s f hx ⟨v, fu, hv, hm, rfl, hl⟩
    exact ⟨fu, rfl, hdone d r x hx v hv _ hm, hl⟩
  have hC : WClosed (Ed E lv) Lr sel (Mk ta) (Nk tf) (EN b) := by
    refine ⟨fun d r x n f hx he => ?_, fun d r x l f hx he hr => ?_, fun d r x l f hx he hs' => ?_⟩
    · obtain ⟨fu, rfl, hd, hl⟩ := hD _ _ _ _ _ hx he
      obtain ⟨y, hy, -⟩ := (hd hl).1 n rfl
      exact ⟨y, hy⟩
    · obtain ⟨fu, rfl, hd, hl⟩ := hD _ _ _ _ _ hx he
      obtain ⟨a, y, ha, hy, -⟩ := ((hd hl).2 l rfl).2 hr
      exact ⟨⟨a, ha⟩, y, hy⟩
    · obtain ⟨fu, rfl, hd, hl⟩ := hD _ _ _ _ _ hx he
      obtain ⟨en, hen, -⟩ := ((hd hl).2 l rfl).1 hs'
      exact ⟨en, hen⟩
  refine ⟨fun q => ⟨hq.wc.sound q, fun hw => ?_⟩, ?_, hC⟩
  · cases hw with
    | app hx he hy =>
      obtain ⟨fu, rfl, hd, hl⟩ := hD _ _ _ _ _ hx he
      obtain ⟨y', hy', hr⟩ := (hd hl).1 _ rfl
      rwa [mk_fun' hy hy']
    | fin hx he hs' hen =>
      obtain ⟨fu, rfl, hd, hl⟩ := hD _ _ _ _ _ hx he
      obtain ⟨en, hen', hr⟩ := ((hd hl).2 _ rfl).1 hs'
      rwa [en_fun' hen hen']
    | lab hx he hr ha =>
      obtain ⟨fu, rfl, hd, hl⟩ := hD _ _ _ _ _ hx he
      obtain ⟨a', y', ha', -, hr1, -⟩ := ((hd hl).2 _ rfl).2 hr
      rwa [nk_fun' ha ha']
    | pos hx he hr ha hy =>
      obtain ⟨fu, rfl, hd, hl⟩ := hD _ _ _ _ _ hx he
      obtain ⟨a', y', ha', hy', -, hr2⟩ := ((hd hl).2 _ rfl).2 hr
      rwa [nk_fun' ha ha', mk_fun' hy hy']
  · have hw := hq.wc
    refine ⟨fun d r x x' h h' => mk_fun' h h', hw.mk_inj, fun x l a a' h h' => nk_fun' h h',
      hw.nk_inj, hw.nk_mk, hw.en_mk, hw.en_nk, fun e he => (hw.esm e).mpr (Or.inr he),
      fun d r x hx hin => ?_, fun x l a ha hin => ?_⟩
    · rcases (hw.esm x).mp hin with h1 | h1
      · rcases (hw.mkb d r x hx).2.2.2 with rfl | h2
        · exact hs.fr_end h1
        · have := hs.rep.ends_lt x h1; omega
      · exact hw.en_mk x d r h1 hx
    · rcases (hw.esm a).mp hin with h1 | h1
      · have := hs.rep.ends_lt a h1
        have := (hw.nk x l a ha).1
        omega
      · exact hw.en_nk a x l h1 ha

end Post

/-- What the walk gives: the runs `R` added to what the builder stood for, exactly the runs of the
walk of the tables `ta` and `tf`, its nodes apart and closed, kept by `WC`. -/
def WalkOut (b0 : eval.query.graph.GraphBuilder) (A0 : Built) (fr root : Nat)
    (E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (lv : alloc.vec.Vec Bool) (Lr maxRows : Nat)
    (sel : Nat → Nat → Prop) (b : eval.query.graph.GraphBuilder) : Prop :=
  ∃ ta tf R Es s, WC b0 A0 fr root E lv Lr sel b ta tf R Es ∧
    (∀ q, q ∈ R ↔ WRun (Ed E lv) Lr sel (Mk ta) (Nk tf) (EN b) q) ∧
    WApart (Mk ta) (Nk tf) (EN b) Es ∧ WClosed (Ed E lv) Lr sel (Mk ta) (Nk tf) (EN b) ∧
    Bnd b0 b ta tf s ∧ s ≤ wsum E (box E maxRows) ∧
    ∀ d r x, Mk ta d r x → ∃ q, WPath (Ed E lv) Lr root 0 q d r

/-- **`site_walk`.** -/
theorem site_walk_spec (ctx : eval.context.Ctx) (b : eval.query.graph.GraphBuilder) (A0 : Built)
    (fr : Usize) (units : Slice (Usize × Usize × Usize)) (RL : Usize)
    (ends : eval.query.graph.Ends)
    {E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))} {lv : alloc.vec.Vec Bool}
    {sel : Nat → Nat → Prop}
    (hE : eval.query.graph.site_edges ctx = ok E)
    (hL : eval.query.graph.leads_to_units (alloc.vec.Vec.deref E) units = ok lv)
    (hW : EdgesWf E lv) (hrl : ctx.program.root.val < E.val.length)
    (hs : WStart b A0 fr.val) (hAll : ∀ d l, isAll ends = true → sel d l)
    (hHF : ∀ (dU l : Usize), dU.val < E.val.length → isAll ends = false →
      eval.query.graph.has_fallback ctx dU l ⦃ bb => (bb = true ↔ sel dU.val l.val) ⦄)
    {maxRows : Nat}
    (bound : units.val ≠ [] → lv.val[ctx.program.root.val]? = some true →
      ∀ {d r q}, WPath (Ed E lv) RL.val ctx.program.root.val 0 q d r → r ≤ maxRows)
    (hroom : units.val ≠ [] → lv.val[ctx.program.root.val]? = some true →
      WRoom b A0 (wsum E (box E maxRows))) :
    eval.query.graph.site_walk ctx b fr units RL ends ⦃ b' =>
      (b' = b ∧ (units.val = [] ∨ lv.val[ctx.program.root.val]? = some false)) ∨
      (units.val ≠ [] ∧ lv.val[ctx.program.root.val]? = some true ∧
        WalkOut b A0 fr.val ctx.program.root.val E lv RL.val maxRows sel b') ⦄ := by
  unfold eval.query.graph.site_walk
  have hemp : core.slice.Slice.is_empty units = ok (decide (units.val = [])) := by
    unfold core.slice.Slice.is_empty
    simp [List.length_eq_zero_iff]
  rw [hemp, bind_ok]
  by_cases hu : units.val = []
  · simp only [hu, decide_true, ↓reduceIte]
    rw [spec_ok]
    exact Or.inl ⟨rfl, Or.inl trivial⟩
  simp only [hu, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [hE, bind_ok]
  refine spec_bind (Pₘ := fun z => z = lv) (by rw [hL, spec_ok]) ?_
  intro z hz
  subst z
  obtain ⟨bl, hbl⟩ : ∃ bl, lv.val[ctx.program.root.val]? = some bl :=
    ⟨_, List.getElem?_eq_getElem (by rw [hW.1]; exact hrl)⟩
  rw [vec_index_ok hbl, bind_ok]
  cases bl with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [spec_ok]
    exact Or.inl ⟨rfl, Or.inr hbl⟩
  | true =>
    have hroom := hroom hu hbl
    simp only [↓reduceIte]
    obtain ⟨t0, ht0, he0, hw0⟩ := spec_imp_exists new_spec
    rw [ht0, bind_ok]
    have hnil : ∀ a c d, keyGet t0 a c d = none := fun a c d => by simp [keyGet, he0]
    obtain ⟨p1, hp1, hi1, hw1⟩ := spec_imp_exists (insert_spec t0
      (ctx.program.root, 0#usize, 0#usize) fr hw0 (fun _ => by rw [he0]; have := hroom.2.2.2.2.1; simp; omega))
    rw [hp1, bind_ok]
    have hM : ∀ d r x, Mk p1.2 d r x ↔ d = ctx.program.root.val ∧ r = 0 ∧ x = fr.val := by
      intro d r x
      unfold Mk
      rw [get_ins hi1 (by simp [hnil])]
      simp [hnil]
    have hl1 : p1.2.entries.val.length = 1 := by
      have := ins_len hi1 (by simp [hnil]); rw [he0] at this; simpa using this
    obtain ⟨stk, hstk, hstkv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec
      (alloc.vec.Vec.new (Usize × Usize × Usize)) (ctx.program.root, 0#usize, fr) (by
        show ([] : List (Usize × Usize × Usize)).length < Usize.max
        have := hroom.2.2.2.2.1; simp; omega))
    refine spec_bind (Pₘ := fun z => z = stk) (by rw [hstk, spec_ok]) ?_
    intro z hz
    subst z
    have hstk' : stk.val = [(ctx.program.root, 0#usize, fr)] := by rw [hstkv]; rfl
    have hNk : ∀ x l a, ¬ Nk t0 x l a := fun x l a h => by unfold Nk at h; rw [hnil] at h; cases h
    have hEN : ∀ e, EN b e → e ∈ A0.ends := fun e he => (hs.en e he).1
    have hwc : WC b A0 fr.val ctx.program.root.val E lv RL.val sel b p1.2 t0 [] A0.ends := by
      refine ⟨by simpa using hs.rep, Or.inl rfl, fun n => ⟨Or.inl, fun h => h.elim id (hEN n)⟩,
        fun _ _ _ _ => rfl, fun _ h => h, fun _ h => Or.inl h, le_rfl, hw1, hw0,
        ⟨t0, ht0, .step .refl hp1, .refl⟩,
        (hM _ _ _).mpr ⟨rfl, rfl, rfl⟩, fun d r x hx => ?_, fun d r d' r' x h1 h2 => ?_,
        fun x l a h => absurd h (hNk x l a), fun x l x' l' a h => absurd h (hNk x l a),
        fun x l a d r h => absurd h (hNk x l a), fun e d r he hx => ?_,
        fun e x l _ h => absurd h (hNk x l e), fun q hq => by cases hq⟩
      · obtain ⟨rfl, rfl, rfl⟩ := (hM d r x).mp hx
        exact ⟨hrl, Nat.zero_le _, hs.fr_lt, Or.inl rfl⟩
      · obtain ⟨rfl, rfl, -⟩ := (hM _ _ _).mp h1
        obtain ⟨rfl, rfl, -⟩ := (hM _ _ _).mp h2
        exact ⟨rfl, rfl⟩
      · obtain ⟨-, -, rfl⟩ := (hM _ _ _).mp hx
        exact (hs.en _ he).2 rfl
    have hq0 : WQ b A0 fr.val ctx.program.root.val E lv RL.val sel ∅ none b p1.2 t0 stk.val [] A0.ends := by
      rw [hstk']
      refine ⟨hwc, fun e he => ?_, by simp, (fun _ _ h => by simp at h), (fun _ _ h => by cases h),
        fun d r x hx => ?_, (fun p hp => by simp at hp), (fun p hp => by simp at hp),
        (fun _ h => by cases h), (fun _ h => by cases h), by rw [hl1]; simp, by rw [hl1]; simp,
        fun d r x hx => ?_⟩
      · simp only [List.mem_singleton] at he
        rw [he]; exact (hM _ _ _).mpr ⟨rfl, rfl, rfl⟩
      · obtain ⟨rfl, rfl, rfl⟩ := (hM d r x).mp hx
        exact Or.inr (Or.inl ⟨_, List.mem_singleton_self _, rfl⟩)
      · obtain ⟨rfl, rfl, -⟩ := (hM d r x).mp hx
        exact ⟨[], .nil _ _⟩
    refine spec_mono (outer_loop_spec hs ctx.program.exprs ctx.program.definitions
      ctx.program.measures ctx.program.root ctx.annotations ctx.tables ctx.request RL rfl ends hW hAll
      (fun dU l h1 h2 => hHF dU l h1 h2) (bound hu hbl) hroom b p1.2 t0 stk
      ⟨∅, [], A0.ends, 0, hq0, ⟨by simp, by simp, by simp, by simp, by rw [hl1], by rw [he0]; rfl⟩,
        by simp [wsum], by simp⟩) ?_
    rintro b' ⟨ta', tf', P, R, Es, s', hq, hB, hsT⟩
    obtain ⟨h1, h2, h3⟩ := walk_post hs hq
    exact Or.inr ⟨hu, hbl, ta', tf', R, Es, s', hq.wc, h1, h2, h3, hB, hsT, hq.reach⟩

end Lemma.Link.QueryGraphKnown
