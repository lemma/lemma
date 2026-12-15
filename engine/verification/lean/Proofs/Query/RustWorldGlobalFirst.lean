module
public import Proofs.Query.RustWorldGlobalOf
public import Proofs.Query.RustCloseGlobalDone

/-! The premise `EdgesFirst` of C10a's `global_done` for the edges of the global reads of the Rust
(`World::global_reads`, `global_reads_spec`).

The post of `global_reads_spec` (and of `GlobalReadsOfSpec`, `globals_hit`, and every entry of the
memo `GlobalsMemo`) has `EdgesFirstMet w T' Es` for the edges `Es` and the roots met `T'` after the
call. It is C10a's `EdgesFirst` (the same proposition, `edgesFirst_of_met`). Proof in the walk:
`canonical_child` gives the edge `(segs[..pb], segs[pb..cb], class_root(segs[..cb]))`; `ChildOut`
has the third the first root met of the class of the child's innermost root, so the first of `T`
with its key (`firstMet_met`); and the child is one part below its parent, so a root of the path of
the edge after `pb` is the parent's (`child_root`), at most its innermost root `pb`, unless it is the
end `cb` (`childOut_edge`, carried by `EdgeKeyOk w T heap` in `GInv`, `TourInv`, `globals_exact`,
then `edgesFirstMet_of_rep`; both facts only grow with `T`). -/

@[expose] public section

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir Lemma.Ir.Demand

/-- **The edges of the global reads go to first roots**: `EdgesFirstMet` of the post of
`global_reads_spec` is C10a's `EdgesFirst`. -/
theorem edgesFirst_of_met {w : World} {T : List Key} {Es : List (Key × Key × Key)}
    (h : EdgesFirstMet w T Es) : QueryClose.EdgesFirst w T Es := h

end Lemma.Link.QueryWorld
