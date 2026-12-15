module

public import Proofs.Query.RustSearchOk

/-! Part C7a of goal 5 (run 6): the done leaves of the tree of `search` with fixed entries, for
`elementwise` (C7b: `fixed = [ρ ↦ val v]`), `end` and `map` (no fixed entries), and any rule of a
place, `Searched` or not.

The tree is `SKF c R ps m π F = kindOf c R ps m (stepRes c π) F`: the memo of a node is `F` followed
by the witnesses taken. With `F = []` it is `SK` of `RustSearchLeaves.lean`.

- `leaf_done_soundF`: a done leaf is a step over a memo that extends `F`, whose outcomes at the
  places read that `F` has not are witnesses of places of `ps`.
- `leaf_walkF`, `leaf_done_completeF`: a step over such a memo is a done leaf, when every node has a
  step (`SearchTotal`) and no leaf misses a place. The witness condition is asked only at the places
  of `ps` (a place read that is not in `ps` would be a miss leaf).
- `no_missF`, `missed_iffF`: the miss leaves.
- `WitOutF`, `WitReadF` (with `witOutF_nil`, `witReadF_nil`: with no fixed entries they are `WitOut`,
  `WitRead`), `leaves_witOutF`, `leaves_witReadF`.
- `SearchOkF`, `searchOkF_of_post`, `search_okF_spec`: `search` with fixed entries, as `SearchOk`,
  `searchOk_of_post`, `search_ok_spec`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Classical

theorem ofEntries_append_none {a b : List Entry} {ρ : Place} {x : Outcome}
    (ha : Memo.ofEntries a ρ = none) (h : Memo.ofEntries (a ++ b) ρ = some x) :
    Memo.ofEntries b ρ = some x := by
  unfold Memo.ofEntries at ha h ⊢
  rw [Option.map_eq_none_iff] at ha
  rw [List.find?_append, ha] at h
  simpa using h

theorem extOf_prefix {F : List Entry} {fs : List LFrame} {M : Memo}
    (h : ExtOf (nodeEntries F fs) M) : ExtOf F M :=
  fun x v hv => h x v (ofEntries_append_some hv)

theorem node_none_fixed {F : List Entry} {fs : List LFrame} {ρ : Place}
    (h : Memo.ofEntries (nodeEntries F fs) ρ = none) : Memo.ofEntries F ρ = none := by
  cases hF : Memo.ofEntries F ρ with
  | none => rfl
  | some v =>
    have : Memo.ofEntries (F ++ fs.filterMap chosenE) ρ = some v := ofEntries_append_some hF
    rw [show nodeEntries F fs = F ++ fs.filterMap chosenE from rfl, this] at h
    cases h

section LeavesF

variable {c : Ctx} {R : Place → ARec} {ps : List Place} {m : Mode} {π : Place} {F : List Entry}

/-- The tree of `search` at `π` with the fixed entries `F`. -/
noncomputable abbrev SKF (c : Ctx) (R : Place → ARec) (ps : List Place) (m : Mode) (π : Place)
    (F : List Entry) : List LFrame → TNode Place Outcome Lbl :=
  kindOf c R ps m (stepRes c π) F

theorem skf_nil : SKF c R ps m π [] = SK c R ps m π := rfl

/-- **A done leaf is a step over a memo that extends the fixed entries** and holds, at the places
read that they have not, witnesses of places of `ps`; every place read is in the memo. -/
theorem leaf_done_soundF {gs : List LFrame} (hr : Reach (SKF c R ps m π F) gs) {rs : List Place}
    {o : Outcome} (hk : SKF c R ps m π F gs = .leaf (.done rs o)) :
    ∃ M, ExtOf F M ∧ (∀ ρ ∈ rs, Memo.ofEntries F ρ = none → ρ ∈ ps ∧
        ∀ x, M ρ = some x → x ∈ witnesses c ρ (R ρ).rep m) ∧
      (∀ ρ ∈ rs, M ρ ≠ none) ∧ Step c M π rs o ∧ o.DimBounded := by
  obtain ⟨M', hext, hs, hdim, hfm⟩ := stepRes_done (kindOf_done hk)
  have hall := firstMissing_none_iff.mp hfm
  have hfr := reachFrom_frames hr
  refine ⟨Memo.ofEntries (nodeEntries F gs), fun x v hv => ofEntries_append_some hv, ?_, hall, ?_,
    hdim⟩
  · intro ρ hρ hF
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (hall ρ hρ)
    have hx' : Memo.ofEntries (F ++ gs.filterMap chosenE) ρ = some x := hx
    refine ⟨?_, fun y hy => ?_⟩
    · obtain ⟨f, hf, hfp, -⟩ := ofEntries_chosen (ofEntries_append_none hF hx')
      exact hfp ▸ (hfr f hf).1
    · have hy' : Memo.ofEntries (F ++ gs.filterMap chosenE) ρ = some y := hy
      obtain ⟨g, hg, hgp, hgy⟩ := ofEntries_chosen (ofEntries_append_none hF hy')
      rw [← hgp, ← (hfr g hg).2.1]
      exact List.mem_of_getElem? hgy
  · refine Step.congr hs fun r hr => ?_
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hall r hr)
    rw [hv, hext r v hv]

/-- The walk of the completeness with fixed entries: from a node whose memo `M` extends. The
witness condition is asked only at the places of `ps` that `F` has not. -/
theorem leaf_walkF (hTot : SearchTotal c π (SKF c R ps m π F) F)
    (hnm : ∀ fs q, Reach (SKF c R ps m π F) fs → SKF c R ps m π F fs ≠ .leaf (.miss q))
    {M : Memo} {rs : List Place} {o : Outcome}
    (hW : ∀ ρ ∈ rs, ρ ∈ ps → Memo.ofEntries F ρ = none → ∀ x, M ρ = some x →
      x ∈ witnesses c ρ (R ρ).rep m)
    (hs : Step c M π rs o) :
    ∀ (n : Nat) (fs : List LFrame), Reach (SKF c R ps m π F) fs →
      ExtOf (nodeEntries F fs) M →
      rs.countP (fun r => (Memo.ofEntries (nodeEntries F fs) r).isNone) ≤ n →
      ∃ gs, Reach (SKF c R ps m π F) gs ∧ SKF c R ps m π F gs = .leaf (.done rs o) := by
  intro n
  induction n with
  | zero =>
    intro fs hr hext hn
    have hfm : firstMissing (Memo.ofEntries (nodeEntries F fs)) rs = none := by
      refine firstMissing_none_iff.mpr fun r hr' hnone => ?_
      have : 0 < rs.countP (fun r => (Memo.ofEntries (nodeEntries F fs) r).isNone) :=
        List.countP_pos_iff.mpr ⟨r, hr', by simp [hnone]⟩
      omega
    have hd := (stepRes_of hext hs (hTot fs hr)).1 hfm
    exact ⟨fs, hr, by simp only [SKF, kindOf, hd]⟩
  | succ n ih =>
    intro fs hr hext hn
    set E := Memo.ofEntries (nodeEntries F fs) with hE
    obtain ⟨hd, hneed⟩ := stepRes_of hext hs (hTot fs hr)
    cases hfm : firstMissing E rs with
    | none => exact ⟨fs, hr, by simp only [SKF, kindOf, hd hfm]⟩
    | some q =>
      have hq := hneed q hfm
      obtain ⟨hqrs, hEq⟩ := firstMissing_some hfm
      by_cases hqps : q ∈ ps
      · obtain ⟨x, hx⟩ := hs.defd q hqrs
        have hxw := hW q hqrs hqps (node_none_fixed hEq) x hx
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hxw
        have hne : witnesses c q (R q).rep m ≠ [] := List.ne_nil_of_mem hxw
        have hK : SKF c R ps m π F fs = .branch q (witnesses c q (R q).rep m) := by
          simp only [SKF, kindOf, hq, hqps, hne, ↓reduceIte]
        have hil : i < (witnesses c q (R q).rep m).length := by
          by_contra hc
          rw [List.getElem?_eq_none (by omega)] at hi
          cases hi
        have hr' := reach_snoc hr hK hil
        have hes := nodeEntries_snoc F fs (q := q) hi
        refine ih _ hr' ?_ ?_
        · intro r v hv
          rw [hes] at hv
          rcases Memo.ofEntries_snoc hv with hv | ⟨rfl, rfl⟩
          · exact hext r v hv
          · exact hx
        · have hlt : rs.countP (fun r => (Memo.ofEntries (nodeEntries F (fs ++
              [⟨q, witnesses c q (R q).rep m, i⟩])) r).isNone) <
              rs.countP (fun r => (E r).isNone) := by
            refine countP_lt (fun r _ h => ?_) ⟨q, hqrs, by simp [hEq], ?_⟩
            · rw [hes] at h
              simp only [Option.isNone_iff_eq_none] at h ⊢
              by_contra hc
              obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hc
              have := ofEntries_le_append (nodeEntries F fs) [⟨q, x, []⟩] r v hv
              rw [h] at this
              cases this
            · rw [hes]
              have := ofEntries_snoc_new (l := nodeEntries F fs) (e := ⟨q, x, []⟩) hEq
              simp only at this
              simp [this]
          omega
      · have hK : SKF c R ps m π F fs = .leaf (.miss q) := by
          simp only [SKF, kindOf, hq, hqps, ↓reduceIte]
        exact absurd hK (hnm fs q hr)

/-- **A step over a memo that extends the fixed entries, with witnesses at the other places of
`ps` it reads, is a done leaf**, when every node has a step and no leaf misses a place. -/
theorem leaf_done_completeF (hTot : SearchTotal c π (SKF c R ps m π F) F)
    (hnm : ∀ fs q, Reach (SKF c R ps m π F) fs → SKF c R ps m π F fs ≠ .leaf (.miss q))
    {M : Memo} {rs : List Place} {o : Outcome} (hF : ExtOf F M)
    (hW : ∀ ρ ∈ rs, ρ ∈ ps → Memo.ofEntries F ρ = none → ∀ x, M ρ = some x →
      x ∈ witnesses c ρ (R ρ).rep m)
    (hs : Step c M π rs o) :
    ∃ gs, Reach (SKF c R ps m π F) gs ∧ SKF c R ps m π F gs = .leaf (.done rs o) :=
  leaf_walkF hTot hnm hW hs _ [] (.nil _)
    (fun x v hv => hF x v (by simpa [nodeEntries] using hv)) le_rfl

/-- **No leaf misses a place** when every step over an extension of the fixed entries reads, besides
their places, only places of `ps`, and every node has a step. -/
theorem no_missF (hTot : SearchTotal c π (SKF c R ps m π F) F)
    (hreads : ∀ M rs o, ExtOf F M → Step c M π rs o → ∀ ρ ∈ rs, Memo.ofEntries F ρ = none →
      ρ ∈ ps) :
    ∀ fs q, Reach (SKF c R ps m π F) fs → SKF c R ps m π F fs ≠ .leaf (.miss q) := by
  intro fs q hr hk
  obtain ⟨hS, hq⟩ := kindOf_miss hk
  obtain ⟨M', rs, o, hext, hs, hfm⟩ := stepRes_need hS (hTot fs hr)
  obtain ⟨hqrs, hnone⟩ := firstMissing_some hfm
  exact hq (hreads M' rs o (extOf_prefix hext) hs q hqrs (node_none_fixed hnone))

/-- **A miss leaf** with fixed entries is a node whose step needs a place without a set. -/
theorem missed_iffF {K : List LFrame → TNode Place Outcome Lbl} (hK : K = SKF c R ps m π F)
    (q : Place) :
    Missed K (fun gs => Reach K gs ∧ (K gs).IsLeaf) q ↔
      ∃ gs, Reach K gs ∧ stepRes c π (nodeEntries F gs) = .need q ∧ q ∉ ps := by
  subst hK
  constructor
  · rintro ⟨gs, ⟨hr, -⟩, hk⟩
    exact ⟨gs, hr, kindOf_miss hk⟩
  · rintro ⟨gs, hr, hS, hq⟩
    have hk : SKF c R ps m π F gs = .leaf (.miss q) := by
      simp only [SKF, kindOf, hS, hq, ↓reduceIte]
    exact ⟨gs, ⟨hr, by rw [hk]; trivial⟩, hk⟩

end LeavesF

/-! ## In the world, with fixed entries -/

/-- The outcomes of the complete branches of a search at `π` with the fixed entries `F`: a step over
a memo that extends `F` and holds witnesses of the records `R` at the other places it reads, those
records exact, within the depth limit, at a place that is not the unknown element of a list. -/
def WitOutF (w : World) (R : Place → ARec) (m : Mode) (F : List Entry) (π : Place)
    (o : Outcome) : Prop :=
  ¬ π.IsElement ∧ ∃ M rs, ExtOf F M ∧
    (∀ ρ ∈ rs, Memo.ofEntries F ρ = none → ∀ x, M ρ = some x → x ∈ witnesses w.ctx ρ (R ρ).rep m) ∧
    (∀ ρ ∈ rs, Memo.ofEntries F ρ = none → ARec.Rep w ρ (R ρ)) ∧
    Step w.ctx M π rs o ∧ o.DepthLE w.depthLimit

/-- Their reads. -/
def WitReadF (w : World) (R : Place → ARec) (m : Mode) (F : List Entry) (π ρ : Place) : Prop :=
  ¬ π.IsElement ∧ ∃ M rs o, ExtOf F M ∧
    (∀ ρ ∈ rs, Memo.ofEntries F ρ = none → ∀ x, M ρ = some x → x ∈ witnesses w.ctx ρ (R ρ).rep m) ∧
    (∀ ρ ∈ rs, Memo.ofEntries F ρ = none → ARec.Rep w ρ (R ρ)) ∧
    Step w.ctx M π rs o ∧ o.DepthLE w.depthLimit ∧ ρ ∈ rs

theorem ofEntries_nil (ρ : Place) : Memo.ofEntries [] ρ = none := by simp [Memo.ofEntries]

/-- With no fixed entries, `WitOutF` is `WitOut`. -/
theorem witOutF_nil {w : World} {R : Place → ARec} {m : Mode} {π : Place} (o : Outcome) :
    WitOutF w R m [] π o ↔ WitOut w R m π o := by
  constructor
  · rintro ⟨he, M, rs, -, hW, hA, hs, hd⟩
    exact ⟨he, M, rs, fun ρ hρ x hx => hW ρ hρ (ofEntries_nil ρ) x hx,
      fun ρ hρ => hA ρ hρ (ofEntries_nil ρ), hs, hd⟩
  · rintro ⟨he, M, rs, hW, hA, hs, hd⟩
    exact ⟨he, M, rs, fun x v hv => (by rw [ofEntries_nil] at hv; cases hv),
      fun ρ hρ _ x hx => hW ρ hρ x hx, fun ρ hρ _ => hA ρ hρ, hs, hd⟩

/-- With no fixed entries, `WitReadF` is `WitRead`. -/
theorem witReadF_nil {w : World} {R : Place → ARec} {m : Mode} {π : Place} (ρ : Place) :
    WitReadF w R m [] π ρ ↔ WitRead w R m π ρ := by
  constructor
  · rintro ⟨he, M, rs, o, -, hW, hA, hs, hd, hρ⟩
    exact ⟨he, M, rs, o, fun ρ hρ x hx => hW ρ hρ (ofEntries_nil ρ) x hx,
      fun ρ hρ => hA ρ hρ (ofEntries_nil ρ), hs, hd, hρ⟩
  · rintro ⟨he, M, rs, o, hW, hA, hs, hd, hρ⟩
    exact ⟨he, M, rs, o, fun x v hv => (by rw [ofEntries_nil] at hv; cases hv),
      fun ρ hρ _ x hx => hW ρ hρ x hx, fun ρ hρ _ => hA ρ hρ, hs, hd, hρ⟩

section WorldF

variable {w : World} {R : Place → ARec} {ps : List Place} {m : Mode} {π : Place} {F : List Entry}

/-- **The done outcomes of the reachable leaves are `WitOutF`.** -/
theorem leaves_witOutF (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hel : ¬ π.IsElement)
    (hTot : SearchTotal w.ctx π (SKF w.ctx R ps m π F) F)
    (hnm : ∀ fs q, Reach (SKF w.ctx R ps m π F) fs → SKF w.ctx R ps m π F fs ≠ .leaf (.miss q))
    (o : Outcome) :
    DoneOut (SKF w.ctx R ps m π F) w.depthLimit
        (fun gs => Reach (SKF w.ctx R ps m π F) gs ∧ (SKF w.ctx R ps m π F gs).IsLeaf) o ↔
      WitOutF w R m F π o := by
  constructor
  · rintro ⟨gs, rs, ⟨hr, -⟩, hk, hd⟩
    obtain ⟨M, hF, hW, -, hs, -⟩ := leaf_done_soundF hr hk
    exact ⟨hel, M, rs, hF, fun ρ hρ hn => (hW ρ hρ hn).2,
      fun ρ hρ hn => hA ρ (hW ρ hρ hn).1, hs, hd⟩
  · rintro ⟨-, M, rs, hF, hW, -, hs, hd⟩
    obtain ⟨gs, hr, hk⟩ := leaf_done_completeF hTot hnm hF (fun ρ hρ _ hn => hW ρ hρ hn) hs
    exact ⟨gs, rs, ⟨hr, by rw [hk]; trivial⟩, hk, hd⟩

/-- **Their reads are `WitReadF`.** -/
theorem leaves_witReadF (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hel : ¬ π.IsElement)
    (hTot : SearchTotal w.ctx π (SKF w.ctx R ps m π F) F)
    (hnm : ∀ fs q, Reach (SKF w.ctx R ps m π F) fs → SKF w.ctx R ps m π F fs ≠ .leaf (.miss q))
    (ρ : Place) :
    DoneRead (SKF w.ctx R ps m π F) w.depthLimit
        (fun gs => Reach (SKF w.ctx R ps m π F) gs ∧ (SKF w.ctx R ps m π F gs).IsLeaf) ρ ↔
      WitReadF w R m F π ρ := by
  constructor
  · rintro ⟨gs, rs, o, ⟨hr, -⟩, hk, hd, hρ⟩
    obtain ⟨M, hF, hW, -, hs, -⟩ := leaf_done_soundF hr hk
    exact ⟨hel, M, rs, o, hF, fun ρ hρ hn => (hW ρ hρ hn).2,
      fun ρ hρ hn => hA ρ (hW ρ hρ hn).1, hs, hd, hρ⟩
  · rintro ⟨-, M, rs, o, hF, hW, -, hs, hd, hρ⟩
    obtain ⟨gs, hr, hk⟩ := leaf_done_completeF hTot hnm hF (fun ρ hρ _ hn => hW ρ hρ hn) hs
    exact ⟨gs, rs, o, ⟨hr, by rw [hk]; trivial⟩, hk, hd, hρ⟩

end WorldF

/-! ## `search` with fixed entries -/

/-- What a `search` with the fixed entries `F` gives in the mode `m`: `SearchOk` with `WitOutF`,
`WitReadF`. -/
def SearchOkF (nodes : List ir.program.Node) (w : World) (R : Place → ARec) (m : Mode)
    (F : List Entry) (π : Place) (heap heap' : eval.heap.Heap)
    (depths' : eval.query.table.DepthTable) (g : eval.query.astep.Gathered) : Prop :=
  HeapExtends heap heap' ∧ WfHeap nodes heap' ∧ CellsSmall heap' ∧ DepthRep nodes heap' depths' ∧
    ∃ sv rs, GatheredRep nodes heap' g sv rs g.any ∧ Exact (Clo (WitOutF w R m F π)) sv ∧
      (∀ ρ, ρ ∈ rs ↔ WitReadF w R m F π ρ) ∧ (g.any = true ↔ ∃ o, WitOutF w R m F π o) ∧
      sv.size + 2 ≤ Usize.max

/-- With no fixed entries, `SearchOkF` is `SearchOk`. -/
theorem searchOkF_nil {nodes : List ir.program.Node} {w : World} {R : Place → ARec} {m : Mode}
    {π : Place} {heap heap' : eval.heap.Heap} {depths' : eval.query.table.DepthTable}
    {g : eval.query.astep.Gathered} :
    SearchOkF nodes w R m [] π heap heap' depths' g ↔ SearchOk nodes w R m π heap heap' depths' g := by
  have ho : ∀ o, WitOutF w R m [] π o ↔ WitOut w R m π o := witOutF_nil
  have hr : ∀ ρ, WitReadF w R m [] π ρ ↔ WitRead w R m π ρ := witReadF_nil
  simp only [SearchOkF, SearchOk, ho, hr, show WitOutF w R m [] π = WitOut w R m π from
    funext fun o => propext (ho o)]

/-- The tree of a loop of `search` at `π` is `SKF` of its fixed entries. -/
theorem loopKF_eq {L : LoopEnv} {π : Place} (hS : L.S = stepRes L.c π) :
    L.K = SKF L.c L.R L.ps L.m π L.fixedL := by
  simp only [LoopEnv.K, SKF, hS]

/-- **The `Ok` of `search` with fixed entries is `SearchOkF`.** -/
theorem searchOkF_of_post {L : LoopEnv} {w : World} {π : Place}
    {more : alloc.vec.Vec eval.outcome.Place}
    (hc : L.c = w.ctx) (hS : L.S = stepRes L.c π) (hlim : L.lim = w.depthLimit)
    (hA : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ)) (hel : ¬ π.IsElement)
    (hTot : SearchTotal L.c π L.K L.fixedL) (hroom : L.T + 2 ≤ Usize.max)
    {g : eval.query.astep.Gathered} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {more' : alloc.vec.Vec eval.outcome.Place}
    (h : SearchPost L more (.Ok g, heap, depths, more')) :
    SearchOkF L.nodes w L.R L.m L.fixedL π L.heap0 heap depths g := by
  obtain ⟨hx, hw, hcs, hD, -, -, hnm, a, rs, any, hg, hex, hrd, hany, hsz, -⟩ := h
  have hK := loopKF_eq hS
  rw [hK, hc] at hTot hnm hex hrd hany
  rw [hlim] at hex hrd hany
  have hnm' := no_miss_of_missed hnm
  have hany' : g.any = any := hg.2.2
  subst hany'
  refine ⟨hx, hw, hcs, hD, a, rs, hg, ?_, ?_, ?_, by omega⟩
  · exact exact_congr (clo_congr (leaves_witOutF hA hel hTot hnm')) hex
  · intro ρ
    rw [hrd ρ]
    exact leaves_witReadF hA hel hTot hnm' ρ
  · rw [hany]
    exact exists_congr (leaves_witOutF hA hel hTot hnm')

/-- **`search` with fixed entries gives `Ok` and `SearchOkF`** when every step over an extension of
the fixed entries reads, besides their places, only places with a set. -/
theorem search_okF_spec {L : LoopEnv} {Lim : Nat} {look : eval.query.astep.Look}
    {place : eval.outcome.Place} {mode : eval.query.astep.Mode} {w : World} {π : Place}
    (H : LoopHyp L Lim look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request place
      mode look.reps look.limit)
    (depths : eval.query.table.DepthTable) (fixed : Slice eval.outcome.Entry)
    (more : alloc.vec.Vec eval.outcome.Place)
    (hfR : fixed.val = L.fixedR) (hw : WfHeap L.nodes L.heap0) (hcs : CellsSmall L.heap0)
    (hD : DepthRep L.nodes L.heap0 depths)
    (hfx : List.Forall₂ (EntryRep L.nodes L.heap0) L.fixedR L.fixedL)
    (hnd : (L.fixedL.map (·.place)).Nodup)
    (hmore : more.val.length + L.T ≤ Usize.max)
    (hc : L.c = w.ctx) (hS : L.S = stepRes L.c π) (hlim : L.lim = w.depthLimit)
    (hA : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ)) (hel : ¬ π.IsElement)
    (hTot : SearchTotal L.c π L.K L.fixedL)
    (hreads : ∀ M rs o, ExtOf L.fixedL M → Step L.c M π rs o → ∀ ρ ∈ rs,
      Memo.ofEntries L.fixedL ρ = none → ρ ∈ L.ps) :
    eval.query.astep.search L.heap0 depths look place mode fixed more ⦃ r =>
      ∃ g, r.1 = .Ok g ∧ SearchOkF L.nodes w L.R L.m L.fixedL π L.heap0 r.2.1 r.2.2.1 g ⦄ := by
  refine spec_mono (search_spec H depths fixed more hfR hw hcs hD hfx hnd hmore) ?_
  rintro ⟨res, heap, depths', more'⟩ hpost
  have hK := loopKF_eq hS
  have hroom : L.T + 2 ≤ Usize.max := by have := H.room.rep; omega
  cases res with
  | Ok g => exact ⟨g, rfl, searchOkF_of_post hc hS hlim hA hel hTot hroom hpost⟩
  | Err q =>
    exfalso
    obtain ⟨-, -, -, -, -, π', ms, tl, -, -, hmiss, -⟩ := hpost
    obtain ⟨gs, ⟨hr, -⟩, hk⟩ := (hmiss π').mp List.mem_cons_self
    rw [hK] at hr hk hTot
    exact no_missF hTot hreads gs π' hr hk

end Lemma.Link.QuerySearch
