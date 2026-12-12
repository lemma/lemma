module
public import Proofs.Query.RoomCountCntReadBounds
public import Proofs.Query.RoomCountCloseMeets
public import Proofs.Query.RustWorldRulesKey

/-! Read indices for closure edges and aggregation of their occurrence charges. -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical
open Aeneas Aeneas.Std Lemma.Link.HeapSpec
open Lemma.Ir Lemma.Ir.Closure Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryClose

/-- An edge of a read is determined by the source node and the read. The innermost root fixes
the label; the canonical read and the entry index fix the target. -/
theorem routeEdge_unique {nodes : List ir.program.Node} {w : World} {T : List Key}
    {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {ps : List Place}
    {M : eval.query.machine.Machine} {a : AClosed}
    (hM : MachRep vals heap ps M a) (hw : WfHeap nodes heap) (hnd : ps.Nodup)
    (hB : NodeBases a) (hE : EntryBase a)
    {n : Nat} {ρ π π' : Place} {e e' : Nat × Key × Nat}
    (h : Done w T ρ π) (h' : Done w T ρ π')
    (hr : RouteEdge a n ρ π e) (hr' : RouteEdge a n ρ π' e') : e = e' := by
  cases done_unique h h'
  obtain ⟨len, t, -, hl, rfl, ht, he⟩ := hr
  obtain ⟨len', t', -, hl', rfl, ht', he'⟩ := hr'
  cases innermost_unique hl hl'
  obtain ⟨hi, hne, hb⟩ := hE t π ht he
  obtain ⟨hi', hne', hb'⟩ := hE t' π ht' he'
  have hbEq : a.base t = a.base t' := by
    rw [hb, hb', innermost_unique hi hi']
  have ht0 : t ≠ 0 := fun h => hne (by rw [h, hB.1]; rfl)
  have ht0' : t' ≠ 0 := fun h => hne' (by rw [h, hB.1]; rfl)
  rw [node_eq hM hw hnd ht ht' hbEq (he.trans he'.symm) (by simp [ht0, ht0'])]

/-- A synthetic size reads on its own path, so none of its reads can create a route edge from
the node at its innermost root. -/
theorem no_routeEdge_of_size_read {w : World} {a : AClosed}
    {n : Nat} {σ ρ τ : Place} {e : Nat × Key × Nat}
    (hs : σ.expr.IsSizeOf) (hi : Innermost (Place.path σ) (a.base n).length)
    (hr : MayReadOwn w σ ρ) (hedge : RouteEdge a n ρ τ e) : False := by
  obtain ⟨Φ, x⟩ := σ
  obtain ⟨m, u, rfl⟩ : ∃ m u, x = .sizeOf m u := by
    cases x <;> first | exact ⟨_, _, rfl⟩ | cases hs
  obtain ⟨Ψ, m', u', D, row, he, -, -, rfl⟩ := sizeOf_reads hr
  have hΦ := congrArg Place.frame he
  change Φ = Ψ at hΦ
  subst Ψ
  obtain ⟨len, -, hlt, hroot, -⟩ := hedge
  exact (Nat.ne_of_lt hlt) (innermost_unique hi hroot)

/-- Once the ordinary occurrence charges are known, a weight that vanishes at synthetic sizes
gives both sums needed for the edge bound. -/
theorem edge_read_sums {c : Ctx} {A : Annotations} {L : Limits} {D : Finset Place}
    {es : List Entry} {e : Entry} {ch : Key → Key} {rec : Place → ARec → Prop}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hch : ClassChoice (c.widening A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a)
    (hD : ∀ π ∈ D, π ∈ KCanon .query (c.widening A L) ch e.place rec)
    (nR : Place → Nat) (hs : ∀ π ∈ D, π.expr.IsSizeOf → nR π = 0)
    (hnode : ∀ (d : Nat) (E : Definition), c.prog.definitions[d]? = some E →
      ∀ ro ∈ E.rootsOf A d,
      ∀ x ∈ (rootNodes (gMemo (c.widening A L) A) (instS (c.widening A L) A D d)
          (c.prog.framesOf A L.rows d) ro).zip (rootOccs c.prog A L.rows d ro),
        (x.1.2.2.2.2.toList.map fun Φ =>
          ∑ π ∈ D.filter (fun π => liftP π = ⟨Φ, x.1.1⟩), nR π).sum ≤
            Cm * x.2.rr c.prog A L.rows) :
    (∑ π ∈ D, nR π) ≤ SumRR c.prog A L.rows ∧
      (∑ π ∈ D.filter (fun π => ¬ Innermost (Place.path π) 0), nR π) ≤
        Cm * rrSum c.prog A L.rows := by
  have hcover := (lift_widening hS hT he hch hrep D hD).2.2.2
  have hsum := sum_le_occs c.prog A L.rows (gMemo (c.widening A L) A)
    (instS (c.widening A L) A D) D nR (fun o => Cm * o.rr c.prog A L.rows) (fun π hπ hn => by
      obtain ⟨d, DD, j, t, ru, hdefn, hj, htab, hru, hEq⟩ :=
        mem_sizeOfPlaces.mp ((hcover π hπ).resolve_left hn)
      have hx : π.expr = .sizeOf t.measure ru.name := congrArg Place.expr hEq
      exact hs π hπ (by rw [hx]; trivial)) hnode
  rw [List.sum_map_mul_left, ← rrSum] at hsum
  exact ⟨hsum.trans (Nat.le_add_right _ _),
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hsum⟩


/-- The read-index room for a met place. Synthetic sizes have no route edges. -/
noncomputable def edgeReadCount (nodes : List ir.program.Node) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (σ : Place) : Nat :=
  if σ.expr.IsSizeOf then 0 else (Lemma.Link.QueryWorld.recOf nodes W heap ps σ).reads.length

/-- Turn the read, class and entry provenance into the indexed origin used by the edge count.
The read witness refers to the very record read by the visit, preserved in the finished world. -/
theorem edge_origin_of_records {nodes : List ir.program.Node} {w : World} {T : List Key}
    {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {ps : List Place}
    {M : eval.query.machine.Machine} {a : AClosed} {W : eval.query.world.World} {wid : Bool}
    (hM : MachRep vals heap ps M a) (hw : WfHeap nodes heap)
    (hW : WorldRep nodes heap W w wid ps T) (hB : NodeBases a) (hE : EntryBase a)
    (Cls : Finset (Nat × Key × Nat)) (e0 : Nat × Key × Nat)
    (hO : ∀ e ∈ a.edges,
      (∃ n σ b ρ τ, n < a.nodes ∧ σ ∈ a.places n ∧
        Innermost (Place.path σ) (a.base n).length ∧ FinRec nodes W heap ps σ b ∧
        ρ ∈ b.reads ∧ Done w T ρ τ ∧ RouteEdge a n ρ τ e) ∨ e ∈ Cls ∨ e = e0) :
    ∃ Er, EdgeOrigin a (edgeReadCount nodes W heap ps) Er Cls e0 := by
  let R (n : Nat) (σ : Place) (i : Nat) (e : Nat × Key × Nat) : Prop :=
    ∃ ρ τ, (Lemma.Link.QueryWorld.recOf nodes W heap ps σ).reads[i]? = some ρ ∧
    Done w T ρ τ ∧ RouteEdge a n ρ τ e
  -- The value outside the route relation is immaterial to EdgeOrigin.
  let Er := fun n σ i => if h : ∃ e, R n σ i e then h.choose else e0
  refine ⟨Er, fun e he => ?_⟩
  rcases hO e he with ⟨n, σ, b, ρ, τ, hn, hσ, hi, hb, hr, hd, heR⟩ | heC | he0
  · have hs : ¬ σ.expr.IsSizeOf := fun hs =>
      no_routeEdge_of_size_read hs hi ((finRec_exact hW hb).readsOwn ρ hr) heR
    obtain ⟨i, hi, hρ⟩ := List.getElem_of_mem hr
    have hc := recOf_eq hW.table.2.1 hb
    have hget : (Lemma.Link.QueryWorld.recOf nodes W heap ps σ).reads[i]? = some ρ := by
      rw [hc]
      exact List.getElem?_eq_some_iff.mpr ⟨hi, hρ⟩
    have hrel : R n σ i e := ⟨ρ, τ, hget, hd, heR⟩
    have hex : ∃ e, R n σ i e := ⟨e, hrel⟩
    refine Or.inl ⟨n, σ, i, hn, hσ, by simpa [edgeReadCount, hs, hc] using hi, ?_⟩
    simp only [Er, dite_eq_left hex]
    obtain ⟨ρ', τ', hρ', hd', heR'⟩ := hex.choose_spec
    have hsame : ρ = ρ' := Option.some.inj (hget.symm.trans hρ')
    cases hsame
    exact routeEdge_unique hM hw hW.table.2.1 hB hE hd hd' heR heR'
  · exact Or.inr (Or.inl heC)
  · exact Or.inr (Or.inr he0)

end Lemma.Link.RoomCount.CntS
