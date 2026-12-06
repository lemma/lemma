module

public import Proofs.Query.RustSearchLeaves
public import Proofs.Query.RustSearchMakers

/-! Part C7a of goal 5 (items 4b, 4c): `search` in the mode `values` of a folded maker is `Ok` and
gives what `strict_fold` needs of it (`SearchOk`, the premise `hs` of `strict_fold_spec`).

- `step_reads_fold`: a step of a folded maker reads its operands.
- `searchOk_of_post`: the `Ok` of `search` (`SearchPost`) over the tree `SK` is `SearchOk`: the
  done leaves are `WitOut`, their reads `WitRead` (`leaves_witOut`, `leaves_witRead`).
- `search_values_ok`: when every step of the rule reads only places of `ps` (`no_miss`), `search`
  gives `Ok`, and `SearchOk`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Classical

/-- **The reads of a folded maker** are its operands. -/
theorem step_reads_fold {c : Ctx} {π : Place} {πs : List Place} (hf : foldOperands c π = some πs)
    {M : Memo} {rs : List Place} {o : Outcome} (hs : Step c M π rs o) : rs = πs := by
  cases hs with
  | prim => simp_all [foldOperands]
  | violate => simp_all [foldOperands]
  | range => simp_all [foldOperands]
  | member => simp_all [foldOperands]
  | lower => simp_all [foldOperands]
  | upper => simp_all [foldOperands]
  | sizeOf hΦ hD he =>
    simp only [foldOperands, hD, Option.bind_some, he, Option.map_some, Option.some.injEq] at hf
    exact hf
  | _ => simp [foldOperands] at hf

/-- The tree of a loop of `search` at `π` with no fixed entries is `SK`. -/
theorem loopK_eq {L : LoopEnv} {π : Place} (hS : L.S = stepRes L.c π) (hfx : L.fixedL = []) :
    L.K = SK L.c L.R L.ps L.m π := by
  simp only [LoopEnv.K, SK, hS, hfx]

/-- **The `Ok` of `search` is `SearchOk`.** -/
theorem searchOk_of_post {L : LoopEnv} {w : World} {π : Place} {more : alloc.vec.Vec eval.outcome.Place}
    (hc : L.c = w.ctx) (hS : L.S = stepRes L.c π) (hfx : L.fixedL = []) (hlim : L.lim = w.depthLimit)
    (hA : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ)) (hel : ¬ π.IsElement)
    (hTot : SearchTotal L.c π L.K []) (hroom : L.T + 2 ≤ Usize.max)
    {g : eval.query.astep.Gathered} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {more' : alloc.vec.Vec eval.outcome.Place}
    (h : SearchPost L more (.Ok g, heap, depths, more')) :
    SearchOk L.nodes w L.R L.m π L.heap0 heap depths g := by
  obtain ⟨hx, hw, hcs, hD, -, -, hnm, a, rs, any, hg, hex, hrd, hany, hsz, -⟩ := h
  have hK := loopK_eq hS hfx
  rw [hK, hc] at hTot hnm hex hrd hany
  rw [hlim] at hex hrd hany
  have hnm' := no_miss_of_missed hnm
  have hany' : g.any = any := hg.2.2
  subst hany'
  refine ⟨hx, hw, hcs, hD, a, rs, hg, ?_, ?_, ?_, by omega⟩
  · exact exact_congr (clo_congr (leaves_witOut hA hel hTot hnm')) hex
  · intro ρ
    rw [hrd ρ]
    exact leaves_witRead hA hel hTot hnm' ρ
  · rw [hany]
    exact exists_congr (leaves_witOut hA hel hTot hnm')

/-- **`search` gives `Ok` and `SearchOk`** when every step of the rule reads only places with a set
(for a folded maker: `step_reads_fold`). -/
theorem search_ok_spec {L : LoopEnv} {Lim : Nat} {look : eval.query.astep.Look}
    {place : eval.outcome.Place} {mode : eval.query.astep.Mode} {w : World} {π : Place}
    (H : LoopHyp L Lim look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request place
      mode look.reps look.limit)
    (depths : eval.query.table.DepthTable) (fixed : Slice eval.outcome.Entry)
    (more : alloc.vec.Vec eval.outcome.Place)
    (hfR : fixed.val = L.fixedR) (hfR0 : L.fixedR = []) (hfx : L.fixedL = [])
    (hw : WfHeap L.nodes L.heap0) (hcs : CellsSmall L.heap0)
    (hD : DepthRep L.nodes L.heap0 depths) (hmore : more.val.length + L.T ≤ Usize.max)
    (hc : L.c = w.ctx) (hS : L.S = stepRes L.c π) (hlim : L.lim = w.depthLimit)
    (hA : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ)) (hel : ¬ π.IsElement)
    (hTot : SearchTotal L.c π L.K [])
    (hreads : ∀ M rs o, Step L.c M π rs o → ∀ ρ ∈ rs, ρ ∈ L.ps) :
    eval.query.astep.search L.heap0 depths look place mode fixed more ⦃ r =>
      ∃ g, r.1 = .Ok g ∧ SearchOk L.nodes w L.R L.m π L.heap0 r.2.1 r.2.2.1 g ⦄ := by
  have hfx' : List.Forall₂ (EntryRep L.nodes L.heap0) L.fixedR L.fixedL := by
    rw [hfR0, hfx]; exact .nil
  have hnd : (L.fixedL.map (·.place)).Nodup := by rw [hfx]; exact List.nodup_nil
  refine spec_mono (search_spec H depths fixed more hfR hw hcs hD hfx' hnd hmore) ?_
  rintro ⟨res, heap, depths', more'⟩ hpost
  have hK := loopK_eq hS hfx
  have hroom : L.T + 2 ≤ Usize.max := by have := H.room.rep; omega
  cases res with
  | Ok g => exact ⟨g, rfl, searchOk_of_post hc hS hfx hlim hA hel hTot hroom hpost⟩
  | Err q =>
    exfalso
    obtain ⟨-, -, -, -, -, π', ms, tl, -, -, hmiss, -⟩ := hpost
    obtain ⟨gs, ⟨hr, -⟩, hk⟩ := (hmiss π').mp List.mem_cons_self
    rw [hK] at hr hk hTot
    exact no_miss hTot hreads gs π' hr hk

end Lemma.Link.QuerySearch
