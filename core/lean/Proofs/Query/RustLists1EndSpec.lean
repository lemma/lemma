module

public import Proofs.Query.RustLists1EndSets
public import Proofs.Query.RustSearchOk

/-! Part C7b of goal 5 (proof plan 2.5), run 4, item 2: **`end_spec`**, the whole `end` of
`astep/lists.rs` (`first` and `last`).

The list place not given is the error. Else the search in the mode `Pass` (`search_spec`): its
error is the error (`SearchPost`); on `Ok` the loop over the lists of the rep of the list place
(`end_loop_spec`), whose error is the place of a pending end element that is not given. When no
place is missing: over a list place that is not `Top` the rep is exact for the closure of the
outcomes of the abstract step and the reads are its reads (`end_exact`, `end_reads`); over a `Top`
list place the rep is exact for the closure of its outcomes with a `present` source and the list
alone is read (`end_top_exact`, `end_top_reads`; the other outcomes are `PickOut`, `end_top_pick`).

`first` and `last` are not `Searched`: the premises of the search are those of `search_spec`
(`LoopHyp`) and `SearchTotal`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Link.QueryWorld (branch_ok' branch_err' from_residual_err')

theorem repLists_listLike {w : World} {ρ : Place} {a : ARec} (hA : ARec.Rep w ρ a) :
    ∀ v ∈ repLists a.rep, v.IsListLike := by
  intro v hv
  rcases hr : a.rep with p | r | ⟨f, p⟩
  · rw [hr] at hv; simp [repLists] at hv
  · rw [hr] at hv; simp [repLists] at hv
  · rw [hr] at hv
    exact hA.listsLike v (by rw [hr]; exact hv)

theorem repLists_top {w : World} {ρ : Place} {a : ARec} (hA : ARec.Rep w ρ a)
    (hm : MayBePresent w ρ) : repLists a.rep = [] := by
  obtain ⟨p, hp⟩ := hA.top.mpr hm
  rw [hp]
  rfl

/-- The flag `first` of `end`: the node of the place is `First`. -/
theorem end_first_node {nodes : List ir.program.Node} {i : Nat} {first : Bool} {l : Expr}
    (h : ExprRep nodes i (endX first l)) :
    ∃ a : Usize, nodes[i]? = some (if first then .First a else .Last a) := by
  cases first
  · change ExprRep nodes i (.last l) at h
    cases h with
    | last h _ => exact ⟨_, h⟩
  · change ExprRep nodes i (.first l) at h
    cases h with
    | first h _ => exact ⟨_, h⟩

/-- What `end` gives when no place is missing. -/
abbrev EndOk (nodes : List ir.program.Node) (w : World) (Φ : Ir.Frame)
    (l : Expr) (first : Bool) (bound : Nat) (heap' : eval.heap.Heap)
    (res : eval.query.astep.AResult) : Prop :=
  ∃ sv rds, RepRep nodes heap' res.rep sv ∧
    List.Forall₂ (PlaceRep nodes heap') res.reads.val rds ∧ rds.Nodup ∧ sv.size ≤ bound ∧
    (¬ MayBePresent w ⟨Φ, l⟩ → Exact (Clo (StepOut w ⟨Φ, endX first l⟩)) sv ∧
      ∀ ρ, ρ ∈ rds ↔ ∃ M rs o, AStep w M ⟨Φ, endX first l⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ∧
    (MayBePresent w ⟨Φ, l⟩ →
      Exact (Clo (fun o => StepOut w ⟨Φ, endX first l⟩ o ∧ o.HasPresent)) sv ∧
      ∀ ρ, ρ ∈ rds ↔ ρ = ⟨Φ, l⟩)

/-- **`end`** of `astep/lists.rs`. `vs` are the lists of the rep of the list place. -/
theorem end_spec {L : LoopEnv} {Lim : Nat} {look : eval.query.astep.Look}
    {place : eval.outcome.Place} {w : World} {Φ : Ir.Frame} {l : Expr} {first : Bool} {lI : Usize}
    (H : LoopHyp L Lim look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request place
      .Pass look.reps look.limit)
    (depths : eval.query.table.DepthTable) (more : alloc.vec.Vec eval.outcome.Place)
    (hfR0 : L.fixedR = []) (hfx : L.fixedL = [])
    (hw : WfHeap L.nodes L.heap0) (hcs : CellsSmall L.heap0)
    (hD : DepthRep L.nodes L.heap0 depths) (hmore : more.val.length + L.T ≤ Usize.max)
    (hc : L.c = w.ctx) (hS : L.S = stepRes L.c ⟨Φ, endX first l⟩) (hlim : L.lim = w.depthLimit)
    (hA : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ))
    (hTot : SearchTotal L.c ⟨Φ, endX first l⟩ L.K [])
    (hΦ : FrameRep L.nodes L.heap0 place.frame.val Φ)
    (hop : ExprRep L.nodes place.expr.val (endX first l)) (hl : ExprRep L.nodes lI.val l)
    (hsz : ∀ ρ ∈ L.ps, (L.R ρ).rep.size + 2 ≤ Usize.max)
    (hroomH : L.heap0.cells.val.length + L.T * (L.Cost + 5) +
      2 * (repLists (L.R ⟨Φ, l⟩).rep).length + 2 < Usize.max)
    (hroomA : L.T + ESz L.R first (repLists (L.R ⟨Φ, l⟩).rep) (repLists (L.R ⟨Φ, l⟩).rep).length
      + 2 ≤ Usize.max)
    (hroomR : L.T * L.Cr + 2 * (repLists (L.R ⟨Φ, l⟩).rep).length + 4 ≤ Usize.max) :
    eval.query.astep.lists.end look.ctx L.heap0 depths look place lI more ⦃ r =>
      HeapExtends L.heap0 r.2.1 ∧ WfHeap L.nodes r.2.1 ∧ CellsSmall r.2.1 ∧
      DepthRep L.nodes r.2.1 r.2.2.1 ∧
      r.2.1.cells.val.length ≤ L.heap0.cells.val.length + L.T * (L.Cost + 5) +
        2 * (repLists (L.R ⟨Φ, l⟩).rep).length ∧
      (∀ q, r.1 = .Err q →
        (q = { place with expr := lI } ∧ (⟨Φ, l⟩ : Place) ∉ L.ps ∧ r.2 = (L.heap0, depths, more)) ∨
        SearchPost L more (.Err q, r.2.1, r.2.2.1, r.2.2.2) ∨
        (r.2.2.2 = more ∧ ∃ j ρ, EPend first (repLists (L.R ⟨Φ, l⟩).rep) j ρ ∧ ρ ∉ L.ps ∧
          PlaceRep L.nodes r.2.1 q ρ ∧
          ∀ j' ρ', j' < j → EPend first (repLists (L.R ⟨Φ, l⟩).rep) j' ρ' → ρ' ∈ L.ps)) ∧
      (∀ res, r.1 = .Ok res → r.2.2.2 = more ∧ (⟨Φ, l⟩ : Place) ∈ L.ps ∧
        (∀ j ρ, EPend first (repLists (L.R ⟨Φ, l⟩).rep) j ρ → ρ ∈ L.ps) ∧
        EndOk L.nodes w Φ l first
          (L.T + ESz L.R first (repLists (L.R ⟨Φ, l⟩).rep) (repLists (L.R ⟨Φ, l⟩).rep).length)
          r.2.1 res) ⦄ := by
  classical
  set vs := repLists (L.R ⟨Φ, l⟩).rep with hvs
  set π : Place := ⟨Φ, endX first l⟩ with hπ
  have hnodes := H.nodes
  have hn : WfExprs L.nodes := H.wfe
  have hrr : ReadRepsRep L.nodes L.heap0 look.reps L.ps L.R := H.repsRep
  have hm : L.m = .pass := H.modeEq
  have hrho : PlaceRep L.nodes L.heap0 { place with expr := lI } ⟨Φ, l⟩ := ⟨hΦ, hl⟩
  unfold eval.query.astep.lists.end
  obtain ⟨r0, hr0, herr0, hok0⟩ := spec_imp_exists (rep_of_spec hn hw hrr hrho)
  rw [hr0, bind_ok]
  cases r0 with
  | Err q =>
    obtain ⟨rfl, hq⟩ := (herr0 q).mp rfl
    simp only [branch_err', bind_ok, from_residual_err', spec_ok]
    exact ⟨heapExtends_refl _, hw, hcs, hD, by omega, fun q' hq' => by
      cases hq'
      exact Or.inl ⟨rfl, hq, by simp⟩, fun res hres => by cases hres⟩
  | Ok val =>
    obtain ⟨hρl, hval⟩ := hok0 val rfl
    have hAl := hA _ hρl
    simp only [branch_ok', bind_ok]
    obtain ⟨a, hnode⟩ := end_first_node hop
    rw [← hnodes] at hnode
    rw [vec_index_ok _ _ _ hnode, bind_ok]
    refine spec_bind (Pₘ := fun b => b = first) (by cases first <;> exact (spec_ok _).mpr rfl) ?_
    intro b hb
    rw [hb]
    obtain ⟨lists, hls, hlv⟩ := spec_imp_exists (lists_of_spec (nodes := L.nodes) hval)
    rw [hls, bind_ok]
    simp only [lift, bind_ok]
    have hfx' : List.Forall₂ (EntryRep L.nodes L.heap0) L.fixedR L.fixedL := by
      rw [hfR0, hfx]; exact .nil
    have hnd : (L.fixedL.map (·.place)).Nodup := by rw [hfx]; exact List.nodup_nil
    refine spec_bind (search_spec H depths _ more (by rw [hfR0]; rfl) hw hcs hD hfx' hnd hmore) ?_
    rintro ⟨res, heap1, depths1, more1⟩ hpost
    cases res with
    | Err q =>
      have hpost' := hpost
      obtain ⟨hx1, hw1, hcs1, hD1, hl1, -⟩ := hpost
      simp only [Std.uncurry_apply_pair, branch_err', bind_ok, from_residual_err', spec_ok]
      exact ⟨hx1, hw1, hcs1, hD1, by omega, fun q' hq' => by
        cases hq'
        exact Or.inr (Or.inl hpost'), fun res hres => by cases hres⟩
    | Ok g =>
      obtain ⟨hx1, hw1, hcs1, hD1, hl1, rfl, hnm, a, rs, any, hg, hex, hrd, hany, hasz, hrsl⟩ := hpost
      simp only [Std.uncurry_apply_pair, branch_ok', bind_ok]
      have hK := loopK_eq hS hfx
      have hTot' := hTot
      rw [hK, hc] at hTot'
      rw [hK, hc] at hnm hex hrd
      rw [hlim] at hex hrd
      have hnm' := no_miss_of_missed hnm
      have hel : ¬ (π : Place).IsElement := end_notElement
      rw [hm] at hTot' hnm' hex hrd
      have hexW : Exact (Clo (WitOut w L.R .pass π)) a :=
        exact_congr (clo_congr (leaves_witOut hA hel hTot' hnm')) hex
      have hrdW : ∀ ρ, ρ ∈ rs ↔ WitRead w L.R .pass π ρ := fun ρ => by
        rw [hrd ρ]; exact leaves_witRead hA hel hTot' hnm' ρ
      have hrr1 := readRepsRep_mono hx1 hrr
      have hrho1 : PlaceRep L.nodes heap1 { frame := place.frame, expr := lI } ⟨Φ, l⟩ :=
        placeRep_mono (nodesMono_refl _) hx1 hrho
      have hlv1 : List.Forall₂ (fun (i : Usize) x => ValueRep L.nodes heap1 i.val x) lists.val vs :=
        hlv.imp fun _ _ h => heapExtends_value hx1 h
      refine spec_bind (end_loop_spec (w := w) (S := WitOut w L.R .pass π) hn hw1 hrr1 hA hsz hrho1
        first hlv1 (repLists_listLike hAl) hg hexW (by omega) (by omega) (by omega)) ?_
      rintro ⟨heap2, g2, need⟩ ⟨hG, herr, hok⟩
      dsimp only at hG herr hok
      have hD2 := depthRep_extend hG.1 hD1
      have hx2 := heapExtends_trans hx1 hG.1
      have hcs2 := hG.2.2.2 hcs1
      have hl2 : heap2.cells.val.length ≤ L.heap0.cells.val.length + L.T * (L.Cost + 5) +
          2 * vs.length := by have := hG.2.2.1; omega
      cases need with
      | some q =>
        simp only [Std.uncurry_apply_pair, spec_ok]
        obtain ⟨j, ρ, hp, hng, hq, hearl⟩ := herr q rfl
        exact ⟨hx2, hG.2.1, hcs2, hD2, hl2, fun q' hq' => by
          cases hq'
          exact Or.inr (Or.inr ⟨trivial, j, ρ, hp, hng, hq, hearl⟩), fun res hres => by cases hres⟩
      | none =>
        obtain ⟨hpg, C', any', hg2, hC', hC's⟩ := hok rfl
        simp only [Std.uncurry_apply_pair]
        refine spec_bind (gathered_into_result_spec g2) ?_
        rintro res ⟨hr1, hr2⟩
        rw [spec_ok]
        refine ⟨hx2, hG.2.1, hcs2, hD2, hl2, fun q hq => by simp at hq, fun res' hres' => ?_⟩
        simp only [core.result.Result.Ok.injEq] at hres'
        subst hres'
        dsimp only
        have hEP : ∀ j ρ, EPend first vs j ρ → ρ ∈ L.ps := hpg
        refine ⟨rfl, hρl, hEP, C', readsAdd rs (EReadsL ⟨Φ, l⟩ L.R first vs vs.length),
          by rw [hr1]; exact hg2.1, by rw [hr2]; exact hg2.2.1.1, hg2.2.1.2.1, by omega, ?_, ?_⟩
        · intro hnt
          have hE : EndRecs w L.R first vs := fun v e Ψ hv ht => by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
            exact hA _ (hEP j _ ⟨_, e, Ψ, List.getElem?_eq_getElem hj, ht, rfl⟩)
          have h1 : Exact (Clo (Union (Union (fun _ => False) (WitOut w L.R .pass ⟨Φ, endX first l⟩))
              (EHead w first vs vs.length))) C' := by
            refine exact_congr (clo_congr fun o => ?_) hC'
            simp [RecordJoin.Union, hπ]
          have h2 := end_exact (first := first) (T := fun _ => False) hAl hnt h1
          refine ⟨exact_congr (clo_congr fun o => ?_) h2, fun ρ => ?_⟩
          · simp [RecordJoin.Union]
          · rw [mem_readsAdd, hrdW ρ]
            exact end_reads hAl hnt hE ρ
        · intro hmp
          have hvs : vs = [] := repLists_top hAl hmp
          have hC2 : Exact (Clo (Union (fun _ => False)
              (WitOut w L.R .pass ⟨Φ, endX first l⟩))) C' := by
            refine exact_congr (clo_congr fun o => ?_) hC'
            simp [RecordJoin.Union, hvs, EHead, hπ]
          refine ⟨exact_congr (clo_congr fun o => ?_) (end_top_exact (first := first) hAl hmp hC2), fun ρ => ?_⟩
          · simp [RecordJoin.Union]
          · rw [mem_readsAdd, hrdW ρ, end_top_reads hAl hmp ρ]
            simp [hvs, EReadsL]

end Lemma.Link.QueryLists
