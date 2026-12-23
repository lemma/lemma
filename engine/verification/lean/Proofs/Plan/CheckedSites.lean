module
public import Proofs.Plan.SiteCounts
public import Proofs.Plan.SiteLayout
public import Proofs.Plan.CheckedEdges
public import Proofs.Plan.RoomStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Ir.Execution Lemma.Proofs

namespace Lemma.Link.PlanRoom
open RoomUnit HeapSpec eval.query.graph plan.premises

abbrev SiteEdgeData := eval.heap.Seg × Usize

private theorem blanks_equal {r : EdgeTable} (empty : ∀ v ∈ r.val, v.val = []) :
    r.val = List.replicate r.val.length (alloc.vec.Vec.new SiteEdgeData) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_replicate]
  apply alloc.vec.Vec.ext
  exact (empty _ (List.getElem_mem hi))

private theorem counted_sites (ctx : eval.context.Ctx) (edges : EdgeTable)
    (run : site_edges ctx = ok edges) (size : edges.val.length = ctx.program.definitions.val.length) :
    let n := alloc.vec.Vec.len ctx.program.definitions
    ∃ zero cs blank,
      eval.storage.clear_slots (alloc.vec.Vec.new Usize) n = ok zero ∧
      site_counts ctx zero = ok cs ∧
      CountsRows cs edges ∧
      plan.scope.successor_rows_loop (directTables (T := SiteEdgeData)) cs.deref
        (alloc.vec.Vec.new _) () 0#usize = ok (.Ok blank,()) ∧
      fill_site_edges ctx blank = ok edges := by
  let n := alloc.vec.Vec.len ctx.program.definitions
  obtain ⟨zero,init,_,zeroed⟩ := spec_imp_exists (clear_slots n)
  obtain ⟨blank,built,length,empty⟩ := spec_imp_exists (site_edges_loop0_spec n
    (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) (by simp))
  simp only [site_edges] at run
  rw [built,bind_ok] at run
  have matchZero : CountsRows zero blank := by
    have rows := blanks_equal empty
    rw [length] at rows
    simp [CountsRows,zeroed,rows,alloc.vec.Vec.new]
  obtain ⟨cs,count,matched⟩ := site_counts_exact ctx matchZero run
  obtain ⟨_,reserve,output,rfl,len,clear⟩ := spec_imp_exists
    (ac_rows (T := SiteEdgeData) cs.deref (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) (by simp))
  refine ⟨zero,cs,output,init,count,matched,reserve,?_⟩
  suffices output = blank by rw [this]; exact run
  apply alloc.vec.Vec.ext
  have sz := congrArg List.length (show (cs.val.map fun n => n.val) = _ from matched)
  simp only [List.length_map] at sz
  rw [deref_val,sz] at len
  rw [blanks_equal clear,blanks_equal empty,len,length,size,alloc.vec.Vec.len_val]

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event} {header word entry edge : Usize}

private theorem reserve_edges (physical : FreshHost SiteEdgeData host m live edge)
    (width : m.bits = Usize.numBits) (size : edge.val ≤ 3 * (Usize.numBits / 8))
    (here : live state prior) (passed : Passed m prior)
    (cs : SiteCounts) (rows : List Nat) (same : cs.val.map (fun k => k.val) = rows)
    (bound : rows.sum ≤ 2 * nodeLimit) (blank : EdgeTable)
    (reserved : plan.scope.successor_rows_loop (directTables (T := SiteEdgeData)) cs.deref
        (alloc.vec.Vec.new _) () 0#usize = ok (.Ok blank,())) :
    Supplied m live (prior ++ rows.flatMap (fun n => freshEvents n edge.val))
      (plan.scope.successor_rows (TableBuffer.Blanket _ host) cs.deref (alloc.vec.Vec.new _) state)
      blank := by
  let count := fun i : Nat => rows[i]?.getD 0
  have length : cs.val.length = rows.length := by rw [← same,List.length_map]
  have values : (List.range rows.length).map count = rows := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [count,List.getElem?_eq_getElem hj]
  have exactRow : ∀ i, i < rows.length →
      ∃ k, cs.deref.val[i]? = some k ∧ k.val = count i := by
    intro i hi
    have valid : i < cs.val.length := by omega
    refine ⟨cs.val[i],by rw [deref_val,List.getElem?_eq_getElem valid],?_⟩
    simp [count,← same,List.getElem?_eq_getElem valid]
  have layout : ∀ i, i < rows.length → count i * edge.val < 2 ^ (Usize.numBits - 1) := by
    intro i hi
    apply site_row_layout _ size
    simpa [count,List.getElem?_eq_getElem hi] using
      le_trans (List.le_sum_of_mem (List.getElem_mem hi)) bound
  have supplied := successor_rows_suffix physical width here passed rows.length count layout
    cs.deref (by rw [deref_val,length]) exactRow (alloc.vec.Vec.new _) 0#usize (List.range rows.length)
    (by simp) reserved
  rw [← values,List.flatMap_map]
  exact supplied

/-- The list checker and query traversal reserve the same ordered rows.
    The list checker reuses the counts as its queue. -/
theorem checked_site_rows {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (physical : CountingHost host m live word entry)
    (headers : FreshHost (alloc.vec.Vec SiteEdgeData) host m live header)
    (edgesHost : FreshHost SiteEdgeData host m live edge)
    (hs : header.val ≤ 24) (es : edge.val ≤ 3 * (Usize.numBits / 8))
    (here : live state prior) (passed : Passed m prior)
    (prog : ProgramRep ctx.program P) (fit : P.Fits) (ann : Annotations.Fits P A)
    (shape : Shaped P A) (tables : TablesRep ctx.program ctx.annotations ctx.tables)
    (agree : AppAgree ctx P A) {edges : EdgeTable} (graph : site_edges ctx = ok edges) :
    edges.val.length = ctx.program.definitions.val.length ∧
    ∃ cs, Supplied m live (prior ++ (freshEvents edges.val.length word.val ++
      tableEvents (edges.val.map fun row => row.val.length) id header.val edge.val))
      (try_site_rows host ctx state) (edges,cs) := by
  have sizes := ann.2.1
  have apps := app_entries_le_spotNodes prog shape tables.2.2.2.2.1
  have members := memBefore_le_spotNodes P A
  have limit := nodeLimit_room.1
  obtain ⟨out,hout,len,_,_,_,bound⟩ := spec_imp_exists (site_edges_spec ctx P A tables prog
    agree (by omega))
  cases ok_injective (hout.symm.trans graph)
  have length := len.trans prog.1.length_eq.symm
  obtain ⟨zero,cs,blank,init,count,rel,rows,filled⟩ := counted_sites ctx edges graph length
  refine ⟨length,cs,?_⟩
  let n := alloc.vec.Vec.len ctx.program.definitions
  have width := physical.width
  change eval.storage.clear_slots (alloc.vec.Vec.new Usize) n = ok zero at init
  have small := physical.small
  have room : edgeCount edges.val ≤ 2 * nodeLimit := by omega
  simp only [try_site_rows]
  simp only [← show n = alloc.vec.Vec.len ctx.program.definitions from rfl]
  rw [tableEvents,List.length_map,length,← List.append_assoc prior]
  apply (supply_row physical.words here passed width n
    (definition_layout prog fit (by omega))).continueWith
  · intro s1 made alive good
    simp only [made,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,init,count]
    rw [← List.append_assoc]
    apply (supply_row headers alive good width n (definition_layout prog fit hs)).continueWith
    · intro s2 outer live2 pass2
      simp only [outer,bind_ok,uncurry]
      obtain ⟨next,status⟩ := reserve_edges edgesHost width es live2 pass2 cs _ rel room blank rows
      refine ⟨next,?_⟩
      rcases status with ⟨reserved,active,paid⟩ | ⟨denied,stop⟩
      · exact .inl ⟨by simp [reserved,filled],active,paid⟩
      · refine .inr ⟨?_,stop⟩
        simp [denied,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    · intro s2 denied
      simp [denied,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  · intro s1 denied
    simp [denied,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

/-- Reserve and fill in the same order as the direct graph, then reset
the count vector for the queue. A denied request ends the history there. -/
theorem checked_sites_of {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (physical : CountingHost host m live word entry)
    (headers : FreshHost (alloc.vec.Vec SiteEdgeData) host m live header)
    (edgesHost : FreshHost SiteEdgeData host m live edge)
    (flags : FreshHost Bool host m live 1#usize)
    (hs : header.val ≤ 24) (es : edge.val ≤ 3 * (Usize.numBits / 8))
    (here : live state prior) (passed : Passed m prior)
    (prog : ProgramRep ctx.program P) (fit : P.Fits) (ann : Annotations.Fits P A)
    (agree : AppAgree ctx P A)
    (shape : Shaped P A) (tables : TablesRep ctx.program ctx.annotations ctx.tables)
    {edges : EdgeTable} {sites : alloc.vec.Vec Bool}
    (graph : site_edges ctx = ok edges) (marks : site_definitions ctx edges.deref = ok sites) :
    Supplied m live (prior ++ siteEvents (edges.val.map fun row => row.val.length)
      word.val header.val edge.val) (try_sites host ctx state) (edges,sites) := by
  obtain ⟨length,cs,built⟩ := checked_site_rows physical headers edgesHost hs es here passed
    prog fit ann shape tables agree graph
  obtain ⟨queue,clear,eqQueue⟩ := spec_imp_exists
    (alloc.vec.Vec.resize_spec core.clone.CloneUsize cs 0#usize 0#usize (by rfl))
  have empty : queue = alloc.vec.Vec.new Usize := by
    apply alloc.vec.Vec.ext
    apply List.eq_nil_of_length_eq_zero
    simp [eqQueue,List.resize_length]
  unfold site_definitions at marks
  unfold try_sites
  rw [siteEvents,List.length_map,← List.append_assoc]
  apply built.continueWith
  · intro mid rows active pass
    simp only [rows,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      plan.scope.reset,clear,empty]
    obtain ⟨last,status⟩ := supply_row flags active pass physical.width
      (alloc.vec.Vec.len ctx.program.definitions) (definition_layout prog fit (by scalar_tac))
    simp only [length,alloc.vec.Vec.len_val,alloc.vec.Vec.length] at status ⊢
    refine ⟨last,?_⟩
    rcases status with ⟨allocated,live4,pass4⟩ | ⟨refused,denied⟩
    · exact .inl ⟨by simp [allocated,marks],live4,pass4⟩
    · refine .inr ⟨?_,denied⟩
      simp [refused,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  · intro mid denied
    simp [denied,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

theorem checked_sites {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (physical : CountingHost host m live word entry)
    (headers : FreshHost (alloc.vec.Vec SiteEdgeData) host m live header)
    (edgesHost : FreshHost SiteEdgeData host m live edge)
    (flags : FreshHost Bool host m live 1#usize)
    (hs : header.val ≤ 24) (es : edge.val ≤ 3 * (Usize.numBits / 8))
    (here : live state prior) (passed : Passed m prior)
    (input : PlanInputs ctx.program ctx.annotations P A)
    (shape : Shaped P A) (tables : TablesRep ctx.program ctx.annotations ctx.tables)
    {edges : EdgeTable} {sites : alloc.vec.Vec Bool}
    (graph : site_edges ctx = ok edges) (marks : site_definitions ctx edges.deref = ok sites) :
    Supplied m live (prior ++ siteEvents (edges.val.map fun row => row.val.length)
      word.val header.val edge.val) (try_sites host ctx state) (edges,sites) := by
  exact checked_sites_of physical headers edgesHost flags hs es here passed
    input.1 input.2.2.2.2.1 input.2.2.2.2.2.1 (appAgree_of ctx input.1 input.2.1.1 tables)
    shape tables graph marks

end Lemma.Link.PlanRoom
