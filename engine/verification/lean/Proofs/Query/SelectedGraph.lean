module
public import Proofs.Query.SelectedClosure
public import Proofs.Query.Contract
public import Proofs.Query.PathRounds
public import Proofs.Query.NeededGraph
public import Proofs.Query.NeededSited
public import Proofs.QueryFiniteNeeded

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryContract

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec

theorem selected_paths_iff (keep : Key → Prop) {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hin : QueryInputs ctx heap1 c memo es place π) {heap : eval.heap.Heap}
    {ps : List Place}
    {visited : Place → Prop} (pending : ∀ {ρ}, visited ρ → Pending (c.widening c.ann) π ρ)
    {cl : eval.query.machine.Closed} (hcl : ClosedOver c ctx.request.values.val heap ps .Pending visited cl)
    {selected : eval.query.machine.Closed}
    (subset : ∀ g ∈ selected.givens.val, g ∈ cl.givens.val)
    (retained : ∀ g ∈ cl.givens.val, ∀ path, PathRep heap g.instance.val path →
      (g ∈ selected.givens.val ↔ keep (path ++ [.label g.label.val]))) :
    ∀ k, (∃ Φ l, visited ⟨Φ,.given l none⟩ ∧
          Φ.instance.argument l = none ∧ Key.Matches (Φ.keyOf l) k ∧ c.req k = none ∧
          c.RowsSited k ∧ keep (Φ.keyOf l)) ↔
      ∃ g ∈ selected.givens.val, g.fallback = false ∧ g.supplied = none ∧
        ∃ κ, PathRep heap g.instance.val κ ∧ Key.Matches (κ ++ [.label g.label.val]) k := by
  obtain ⟨_, xs, -, -, hcl, hgs, hall⟩ := hcl
  have hT := hin.total
  have hS : Setup c c.ann := hin.setup
  obtain ⟨e, he, hep⟩ := hin.entry
  subst hep
  intro k
  constructor
  · rintro ⟨Φ, l, hp, harg, hm, hreq, -, keepPath⟩
    obtain ⟨g, hg, hgp⟩ := hall Φ l none hp harg
    obtain ⟨-, Φ', l', fb', hps, -, hpath, -, hlab, hfb, hsup, -⟩ := hgs g hg
    rw [hgp] at hps
    simp only [Option.some.injEq, Place.mk.injEq, Expr.given.injEq] at hps
    obtain ⟨rfl, rfl, rfl⟩ := hps
    have selected := (retained g hg _ hpath).mpr (by rw [hlab]; exact keepPath)
    refine ⟨g, selected, by simp [hfb], ?_, Φ.instance.path, hpath, by rw [hlab]; exact hm⟩
    cases hsv : g.supplied with
    | none => rfl
    | some v =>
      exfalso
      rw [hsv] at hsup
      obtain ⟨rv, hrv, -⟩ := hsup
      have hne : c.req (Φ.keyOf l) ≠ none := by rw [hrv]; simp
      rw [Key.eq_of_matches (QuerySimGiven.no_zero_of_req hS.intake hne) hm] at hreq
      exact hne hreq
  · rintro ⟨g, hg, hfb, hsup, κ, hκ, hm⟩
    obtain ⟨hxs, Φ, l, fb, hps, harg, hpath, -, hlab, hfb', hsup', -⟩ := hgs g (subset g hg)
    have hκe : κ = Φ.instance.path := given_pathRep_functional hκ hpath
    subst hκe
    have hfb0 : fb = none := by
      cases fb with
      | none => rfl
      | some _ => simp [hfb] at hfb'
    subst hfb0
    have visit := (hcl _).mp ⟨_, hxs, hps⟩
    have hp := pending visit
    have keepPath := (retained g (subset g hg) _ hpath).mp hg
    rw [hlab] at hm keepPath
    rw [hsup] at hsup'
    refine ⟨Φ, l, visit, harg, hm, ?_, NeededSited.reached_rowsSited hS hT he
      (Lemma.Ir.Pending.reaches hp) l hm,keepPath⟩
    by_cases hz : Segment.position 0 ∈ Φ.instance.path
    · exact QueryFinitePattern.finP_unsupplied hS.intake
        (QueryFiniteNeeded.finN_reaches hT he
          (Lemma.Ir.Pending.reaches hp)).instance'.holds hz hm
    · rw [Key.eq_of_matches (Frame.keyOf_no_zero hz) hm]
      exact hsup'
/-- The actual trie builder preserves any selection of pending paths.
The path belongs to the original closure even if several places share it. -/
theorem selected_graph_spec (keep : Key → Prop) {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hin : QueryInputs ctx heap1 c memo es place π) {heap : eval.heap.Heap}
    {ps : List Place} (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    {visited : Place → Prop} (pending : ∀ {ρ}, visited ρ → Pending (c.widening c.ann) π ρ)
    {cl : eval.query.machine.Closed} (hcl : ClosedOver c ctx.request.values.val heap ps .Pending visited cl)
    {selected : eval.query.machine.Closed} (kind : selected.closure = .Pending)
    (subset : ∀ g ∈ selected.givens.val, g ∈ cl.givens.val)
    (retained : ∀ g ∈ cl.givens.val, ∀ path, PathRep heap g.instance.val path →
      (g ∈ selected.givens.val ↔ keep (path ++ [.label g.label.val]))) :
    eval.query.graph.needed_graph heap selected ⦃ r => match r with
      | .Ok g => ∀ k, (∃ Φ l, visited ⟨Φ,.given l none⟩ ∧
          Φ.instance.argument l = none ∧ Key.Matches (Φ.keyOf l) k ∧ c.req k = none ∧
          c.RowsSited k ∧ keep (Φ.keyOf l)) ↔ (decodeGraph g).Spells k
      | .Err s => s = .Index ∧ heapRoom < max heap.cells.val.length selected.givens.val.length ⦄ := by
  refine spec_mono (QueryGraph.needed_graph_trie hwf selected kind (fun g hg => ?_)) ?_
  · obtain ⟨_, _, -, -, _, hgs, _⟩ := hcl
    obtain ⟨-, Φ, l, fb, -, -, hp, -⟩ := hgs g (subset g hg)
    exact ⟨_, hp⟩
  intro r hr
  cases r with
  | Err s => exact hr
  | Ok kg =>
    intro k
    rw [hr k]
    exact selected_paths_iff keep hin pending hcl subset retained k

/-- **`needed_graph`** of the closure `Pending` from the place of an entry spells `Needed`. -/
theorem needed_graph_spec {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hin : QueryInputs ctx heap1 c memo es place π) {heap : eval.heap.Heap}
    {ps : List Place} (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    {cl : eval.query.machine.Closed} (hcl : ClosedRep c ctx.request.values.val heap ps .Pending π cl) :
    eval.query.graph.needed_graph heap cl ⦃ r => match r with
      | .Ok g => ∀ k, Needed c c.ann π k ↔ (decodeGraph g).Spells k
      | .Err s => s = .Index ∧ heapRoom < max heap.cells.val.length cl.givens.val.length ⦄ := by
  simpa only [Needed,SourceDemand,and_true] using
    selected_graph_spec (fun _ => True) hin hwf (visited := Pending (c.widening c.ann) π) (fun h => h) hcl (selected := cl) hcl.1
      (fun _ h => h) (fun _ h _ _ => iff_of_true h trivial)

/-- One trie of the original path patterns suffices for all decisions. -/
theorem conditional_graph_spec (guards : Set Place) {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hin : QueryInputs ctx heap1 c memo es place π) {heap : eval.heap.Heap}
    {ps : List Place} (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    {cl : eval.query.machine.Closed} (hcl : ClosedRep c ctx.request.values.val heap ps .Pending π cl)
    {selected : eval.query.machine.Closed} (kind : selected.closure = .Pending)
    (subset : ∀ g ∈ selected.givens.val, g ∈ cl.givens.val)
    (retained : ∀ g ∈ cl.givens.val, ∀ path, PathRep heap g.instance.val path →
      (g ∈ selected.givens.val ↔ PatternNeeded c c.ann π guards (path ++ [.label g.label.val]))) :
    eval.query.graph.needed_graph heap selected ⦃ r => match r with
      | .Ok g => ∀ k, RegionNeeded c c.ann π guards k ↔ (decodeGraph g).Spells k
      | .Err s => s = .Index ∧ heapRoom < max heap.cells.val.length selected.givens.val.length ⦄ :=
  selected_graph_spec (PatternNeeded c c.ann π guards) hin hwf (visited := Pending (c.widening c.ann) π) (fun h => h) hcl kind subset retained

/-- The selected graph spells the paths retained by bounded exclusion rounds. -/
theorem path_graph_spec [DecidableEq Place] (guards : List Place)
    (facts : PatternWitness.Facts) {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hin : QueryInputs ctx heap1 c memo es place π) {heap : eval.heap.Heap}
    (correct : facts.Correct c c.ann es (π :: guards))
    {ps : List Place} (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    {cl : eval.query.machine.Closed} (hcl : ClosedRep c ctx.request.values.val heap ps .Pending π cl)
    {selected : eval.query.machine.Closed} (kind : selected.closure = .Pending)
    (subset : ∀ g ∈ selected.givens.val, g ∈ cl.givens.val)
    (retained : ∀ g ∈ cl.givens.val, ∀ path, PathRep heap g.instance.val path →
      (g ∈ selected.givens.val ↔ facts.retain c.prog (es.map Entry.place) guards π
        (path ++ [.label g.label.val]) = true)) :
    eval.query.graph.needed_graph heap selected ⦃ r => match r with
      | .Ok g => ∀ k, PathDemand c c.ann π {g | g ∈ guards} k ↔ (decodeGraph g).Spells k
      | .Err s => s = .Index ∧ heapRoom < max heap.cells.val.length selected.givens.val.length ⦄ :=
  selected_graph_spec (PathActive c c.ann π {g | g ∈ guards}) hin hwf (visited := Pending (c.widening c.ann) π) (fun h => h) hcl kind subset
    (fun g hg path rep => (retained g hg path rep).trans (correct.retain hin.total hin.entry))

theorem viable_graph_spec {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hin : QueryInputs ctx heap1 c memo es place π) {heap : eval.heap.Heap}
    {ps : List Place} (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    {cl : eval.query.machine.Closed} (hcl : ClosedOver c ctx.request.values.val heap ps .Pending (CloseLoop.Visited c π) cl) :
    eval.query.graph.needed_graph heap cl ⦃ r => match r with
      | .Ok g => ∀ k, WideDemand c c.ann π k ↔ (decodeGraph g).Spells k
      | .Err s => s = .Index ∧ heapRoom < max heap.cells.val.length cl.givens.val.length ⦄ := by
  simpa only [CloseLoop.selected_visited,and_true] using
    selected_graph_spec (fun _ => True) hin hwf CloseLoop.visited_pending hcl (selected := cl) hcl.1
      (fun _ h => h) (fun _ h _ _ => iff_of_true h trivial)

end Lemma.Link.QueryContract
