module
public import Proofs.Plan.CheckedSites
public import Proofs.Query.GlobalWalk
public import Proofs.Sites.U15AppEntries

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.graph RoomUnit
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry header edge : Usize}

structure SiteHost (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (word entry header edge : Usize) : Prop where
  counting : CountingHost host m live word entry
  headers : FreshHost (alloc.vec.Vec SiteEdgeData) host m live header
  rows : FreshHost SiteEdgeData host m live edge
  flags : FreshHost Bool host m live 1#usize
  headerBytes : header.val ≤ 24
  edgeBytes : edge.val ≤ 3 * (Usize.numBits / 8)

/-- The graph and zeroed flags have the same storage charge as list
    admission. Unit discovery uses these flags to mark target definitions. -/
theorem SiteHost.unit_sites (b : SiteHost host m live word entry header edge)
    (here : live state prior) (paid : Passed m prior)
    {ctx : context.Ctx} {P : Program} {A : Annotations} (env : VEnv ctx P A)
    (ann : Annotations.Fits P A) (shape : Shaped P A)
    {edges : EdgeTable} {targets : alloc.vec.Vec Bool}
    (graph : site_edges ctx = ok edges)
    (zero : alloc.vec.from_elem core.clone.CloneBool false ctx.program.definitions.len = ok targets) :
    ∃ writes, Addressable m.bits writes ∧ PlanRoom.Supplied m live (prior ++ writes)
      (UnitSites.Blanket.unit_sites host state ctx) (edges,targets) := by
  have fit := site_edges_layout env.prog env.rep ann shape env.tables env.app b.counting.small
    b.headerBytes b.edgeBytes
  rw [graph,spec_ok] at fit
  refine ⟨siteEvents (edges.val.map fun row => row.val.length) word.val header.val edge.val,?_,?_⟩
  · rwa [b.counting.width]
  obtain ⟨length,cs,built⟩ := checked_site_rows b.counting b.headers b.rows b.headerBytes b.edgeBytes
    here paid env.prog env.rep ann shape env.tables env.app graph
  let n := ctx.program.definitions.len
  have same := alloc.vec.from_elem_spec core.clone.CloneBool false n (by rfl)
  rw [zero,spec_ok] at same
  obtain ⟨flags,fill,hf⟩ := spec_imp_exists (mark_empty n (alloc.vec.Vec.new Bool)
    (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new]))
  have eq : flags = targets := by apply alloc.vec.Vec.ext; exact hf.trans same.1.symm
  subst flags
  unfold UnitSites.Blanket.unit_sites
  rw [siteEvents,List.length_map,← List.append_assoc]
  apply built.continueWith
  · intro mid rows active pass
    simp only [rows,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨last,status⟩ := supply_row b.flags active pass b.counting.width n
      (definition_layout env.prog env.rep (by scalar_tac))
    simp only [n,length,alloc.vec.Vec.len_val,alloc.vec.Vec.length] at status ⊢
    refine ⟨last,?_⟩
    rcases status with ⟨allocated,live4,pass4⟩ | ⟨refused,denied⟩
    · refine .inl ⟨?_,live4,pass4⟩
      simp only [allocated,uncurry,bind_ok]
      have filled : UnitSites.Blanket.unit_sites_loop n (alloc.vec.Vec.new Bool) = ok targets := fill
      rw [filled,bind_ok]
    · refine .inr ⟨?_,denied⟩
      simp [refused,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  · intro mid denied
    simp [denied,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end Lemma.Ir.Execution
