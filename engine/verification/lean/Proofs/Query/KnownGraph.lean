module
public import Proofs.Query.KnownSem
public import Proofs.Query.WorldRep
public import Proofs.Query.NeededGraph
public import Proofs.Query.KnownEntries
public import Proofs.Query.SiteWalkLang
public import Proofs.Query.GraphGivensLoop

/-! `reach_graph` and `known_graph` of `engine/src/core/eval/query/graph.rs` on a closure whose
`given`s stand for places of the world (`GivenRep`): the reach graph spells what some `given` of the
closure consults (`ReachOf`, `ConsK`), and the known graph what some `given` consults that has a
fallback (`KnownOf`, `ConsKF`) and every key of the reach that the request supplies, or they stop
for the indices. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraph
open plan.occurrences.Direct.Insts QueryTable

open Lemma.Ir Lemma.Ir.Closure Lemma.Link Lemma.Link.HeapSpec

/-- What some `given` of `gs` consults, at its place in `ps`. -/
def ReachOf (c : Ctx) (A : Annotations) (ps : List Place)
    (gs : List eval.query.machine.GivenAt) (k : Key) : Prop :=
  ∃ g ∈ gs, ∃ Φ l fb, ps[g.place.val]? = some ⟨Φ, .given l fb⟩ ∧
    Φ.instance.argument l = none ∧ ConsK c A Φ l k

/-- What some `given` of `gs` consults that has a fallback, at its place in `ps`. -/
def KnownOf (c : Ctx) (A : Annotations) (ps : List Place)
    (gs : List eval.query.machine.GivenAt) (k : Key) : Prop :=
  ∃ g ∈ gs, ∃ Φ l fb, ps[g.place.val]? = some ⟨Φ, .given l fb⟩ ∧
    Φ.instance.argument l = none ∧ ConsKF c A Φ l k

/-- What some `given` of `gs` consults that has a fallback but for the site walk: its own key when
the member of its site has a fallback, and the row keys with a fallback of the value supplied at its
key. -/
def KnownRows (c : Ctx) (ps : List Place) (gs : List eval.query.machine.GivenAt) (k : Key) :
    Prop :=
  ∃ g ∈ gs, ∃ Φ l fb, ps[g.place.val]? = some ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧
    ((Key.Matches (Φ.keyOf l) k ∧
        ∃ d, c.evidence.site (Key.one Φ.instance.path) = some d ∧ HasFallback c.prog d l) ∨
      (∃ D m rv, c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
        c.req (Φ.keyOf l) = some rv ∧ Shape c Φ.instance.definition l m.ty rv ∧
        ReqVal.RowKey rv k ∧ c.evidence.KeyOfFallback c.prog k))

/-- What some `given` of `gs` consults but for the site walk: its own key and the row keys of the
value supplied at its key. -/
def ReachRows (c : Ctx) (ps : List Place) (gs : List eval.query.machine.GivenAt) (k : Key) :
    Prop :=
  ∃ g ∈ gs, ∃ Φ l fb, ps[g.place.val]? = some ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧
    (Key.Matches (Φ.keyOf l) k ∨
      ∃ D m rv, c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
        c.req (Φ.keyOf l) = some rv ∧ Shape c Φ.instance.definition l m.ty rv ∧
        ReqVal.RowKey rv k)

/-- The targets of the site walk of the `given`s `gs`: the definitions of the units that an amount
of the shape of the member of an open `given` may name. -/
def Targets (c : Ctx) (A : Annotations) (ps : List Place) (gs : List eval.query.machine.GivenAt)
    (dd : Nat) : Prop :=
  ∃ g ∈ gs, ∃ Φ l fb, ps[g.place.val]? = some ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧
    (c.widening A).Supplies Φ l ∧ Gate c Φ.instance.definition l ∧
    OpenUnits c Φ.instance.definition l dd

/-- The targets of the open `given`s that stand for places of the world. -/
theorem targets_iff {c : Ctx} {vals : List eval.request.ReqVal} {heap : eval.heap.Heap}
    {ps : List Place} {G : List eval.query.machine.GivenAt}
    (hG : ∀ g ∈ G, GivenRep c vals heap ps (c.widening c.ann) g) (dd : Nat) :
    Targets c c.ann ps G dd ↔ UnitsOf c G dd := by
  constructor
  · rintro ⟨g, hg, Φ, l, fb, hp, -, hsup, hgt, hou⟩
    obtain ⟨Φ', l', fb', hp', -, -, hd, hl, -, -, hopen⟩ := hG g hg
    rw [hp] at hp'
    simp only [Option.some.injEq, Place.mk.injEq, Expr.given.injEq] at hp'
    obtain ⟨rfl, rfl, rfl⟩ := hp'
    exact ⟨g, hg, hopen.mpr hsup, by rw [hd, hl]; exact ⟨hgt, hou⟩⟩
  · rintro ⟨g, hg, hopen, hgt, hou⟩
    obtain ⟨Φ, l, fb, hp, harg, -, hd, hl, -, -, hop⟩ := hG g hg
    rw [hd, hl] at hgt hou
    exact ⟨g, hg, Φ, l, fb, hp, harg, hop.mp hopen, hgt, hou⟩

theorem reachRows_iff {c : Ctx} {ps : List Place} {G : List eval.query.machine.GivenAt} (k : Key) :
    ReachRows c ps G k ↔ ∃ g ∈ G, GivenRows c ps .All g k := by
  unfold ReachRows GivenRows OwnAt SuppRowAt Chosen
  constructor
  · rintro ⟨g, hg, Φ, l, fb, hp, ha, h | h⟩
    · exact ⟨g, hg, Φ, l, fb, hp, ha, Or.inl ⟨h, Or.inl rfl⟩⟩
    · exact ⟨g, hg, Φ, l, fb, hp, ha, Or.inr ⟨h, Or.inl rfl⟩⟩
  · rintro ⟨g, hg, Φ, l, fb, hp, ha, ⟨h, -⟩ | ⟨h, -⟩⟩
    · exact ⟨g, hg, Φ, l, fb, hp, ha, Or.inl h⟩
    · exact ⟨g, hg, Φ, l, fb, hp, ha, Or.inr h⟩

theorem knownRows_iff {c : Ctx} {ps : List Place} {G : List eval.query.machine.GivenAt} (k : Key) :
    KnownRows c ps G k ↔ ∃ g ∈ G, GivenRows c ps .Fallback g k := by
  unfold KnownRows GivenRows OwnAt SuppRowAt Chosen
  simp only [reduceCtorEq, false_or]
  constructor
  · rintro ⟨g, hg, Φ, l, fb, hp, ha, h | ⟨D, m, rv, h1, h2, h3, h4, h5, h6⟩⟩
    · exact ⟨g, hg, Φ, l, fb, hp, ha, Or.inl h⟩
    · exact ⟨g, hg, Φ, l, fb, hp, ha, Or.inr ⟨⟨D, m, rv, h1, h2, h3, h4, h5⟩, h6⟩⟩
  · rintro ⟨g, hg, Φ, l, fb, hp, ha, h | ⟨⟨D, m, rv, h1, h2, h3, h4, h5⟩, h6⟩⟩
    · exact ⟨g, hg, Φ, l, fb, hp, ha, Or.inl h⟩
    · exact ⟨g, hg, Φ, l, fb, hp, ha, Or.inr ⟨D, m, rv, h1, h2, h3, h4, h5, h6⟩⟩

/-- The site walk to the targets spells what the walk of some open `given` spells. -/
theorem walkSpells_targets {c : Ctx} {A : Annotations} {ps : List Place}
    {gs : List eval.query.machine.GivenAt} {sel : Nat → Nat → Prop} {k : Key} :
    WalkSpells c (Targets c A ps gs) sel k ↔
      ∃ g ∈ gs, ∃ Φ l fb, ps[g.place.val]? = some ⟨Φ, .given l fb⟩ ∧
        Φ.instance.argument l = none ∧ (c.widening A).Supplies Φ l ∧
        Gate c Φ.instance.definition l ∧ WalkSpells c (OpenUnits c Φ.instance.definition l) sel k := by
  rw [walkSpells_iff]
  constructor
  · rintro ⟨p, dd, q, l', j, rest, d, hp, ⟨g, hg, Φ, l, fb, hpg, hb, hs, hgt, hU⟩, hpe, hk, hq, hsl⟩
    exact ⟨g, hg, Φ, l, fb, hpg, hb, hs, hgt,
      (walkSpells_iff sel k).mpr ⟨p, dd, q, l', j, rest, d, hp, hU, hpe, hk, hq, hsl⟩⟩
  · rintro ⟨g, hg, Φ, l, fb, hpg, hb, hs, hgt, hw⟩
    obtain ⟨p, dd, q, l', j, rest, d, hp, hU, hpe, hk, hq, hsl⟩ := (walkSpells_iff sel k).mp hw
    exact ⟨p, dd, q, l', j, rest, d, hp, ⟨g, hg, Φ, l, fb, hpg, hb, hs, hgt, hU⟩, hpe, hk, hq, hsl⟩

theorem knownOf_split {c : Ctx} {A : Annotations} {ps : List Place}
    {gs : List eval.query.machine.GivenAt} {k : Key} :
    KnownOf c A ps gs k ↔
      KnownRows c ps gs k ∨ WalkSpells c (Targets c A ps gs) (HasFallback c.prog) k := by
  rw [walkSpells_targets]
  constructor
  · rintro ⟨g, hg, Φ, l, fb, hp, hb, h | h | ⟨hs, hgt, hw⟩⟩
    · exact Or.inl ⟨g, hg, Φ, l, fb, hp, hb, Or.inl h⟩
    · exact Or.inl ⟨g, hg, Φ, l, fb, hp, hb, Or.inr h⟩
    · exact Or.inr ⟨g, hg, Φ, l, fb, hp, hb, hs, hgt, hw⟩
  · rintro (⟨g, hg, Φ, l, fb, hp, hb, h | h⟩ | ⟨g, hg, Φ, l, fb, hp, hb, hs, hgt, hw⟩)
    · exact ⟨g, hg, Φ, l, fb, hp, hb, Or.inl h⟩
    · exact ⟨g, hg, Φ, l, fb, hp, hb, Or.inr (Or.inl h)⟩
    · exact ⟨g, hg, Φ, l, fb, hp, hb, Or.inr (Or.inr ⟨hs, hgt, hw⟩)⟩

theorem reachOf_split {c : Ctx} {A : Annotations} {ps : List Place}
    {gs : List eval.query.machine.GivenAt} {k : Key} :
    ReachOf c A ps gs k ↔
      ReachRows c ps gs k ∨ WalkSpells c (Targets c A ps gs) (fun _ _ => True) k := by
  rw [walkSpells_targets]
  constructor
  · rintro ⟨g, hg, Φ, l, fb, hp, hb, h | h | ⟨hs, hgt, hw⟩⟩
    · exact Or.inl ⟨g, hg, Φ, l, fb, hp, hb, Or.inl h⟩
    · exact Or.inl ⟨g, hg, Φ, l, fb, hp, hb, Or.inr h⟩
    · exact Or.inr ⟨g, hg, Φ, l, fb, hp, hb, hs, hgt, hw⟩
  · rintro (⟨g, hg, Φ, l, fb, hp, hb, h | h⟩ | ⟨g, hg, Φ, l, fb, hp, hb, hs, hgt, hw⟩)
    · exact ⟨g, hg, Φ, l, fb, hp, hb, Or.inl h⟩
    · exact ⟨g, hg, Φ, l, fb, hp, hb, Or.inr (Or.inl h)⟩
    · exact ⟨g, hg, Φ, l, fb, hp, hb, Or.inr (Or.inr ⟨hs, hgt, hw⟩)⟩

/-! ## The parts -/

/-- A stop of the known graph for the indices: more than a 64th of them are asked for by the site walk
on a trie of the heap and of the `given`s met, by a value of the request, and by the units that an
amount of the shape of a member may name. -/
def GraphStop (c : Ctx) (ctx : eval.context.Ctx) (cells givens : Nat) (s : eval.storage.Stop) : Prop :=
  s = .Index ∧ ∀ t, (∀ k rv, c.req k = some rv → rv.cost ≤ t) →
    stepRoom < walkSize ctx cells (2 * givens + 2 * cells) + t +
      c.prog.unitWork c.ann

theorem walkSize_le {ctx : eval.context.Ctx} {cells a b : Nat} (h : a ≤ b) :
    walkSize ctx cells a ≤ walkSize ctx cells b := by
  unfold walkSize; omega


/-- What `Consulted::new` gives: no member marked, no path seen, no target. -/
def MetStart (c : Ctx) (met : eval.query.graph.Consulted) : Prop :=
  WfKeyTable met.members ∧ met.members.entries.val = [] ∧ PathsSpec.IxMap met.paths [] ∧
    met.targets.val = List.replicate c.prog.definitions.length false

/-- **`Consulted::new`**. -/
theorem consulted_new_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hctx : CtxRep ctx heap c) :
    eval.query.graph.Consulted.new ctx ⦃ met => MetStart c met ⦄ := by
  unfold eval.query.graph.Consulted.new eval.query.graph.Consulted.try_new
  obtain ⟨kt, hkt, hkte, hktw⟩ := spec_imp_exists TableSpec.new_spec
  obtain ⟨pi, hpi, hpir⟩ := spec_imp_exists PathsSpec.ix_new_map
  obtain ⟨v,hv,hvv⟩ := spec_imp_exists (unmarked_spec (alloc.vec.Vec.len ctx.program.definitions))
  simp only [Lemma_irEvalTableIndexBuffer.index,hkt,hpi,Lemma_irPlanPremisesTableBuffer.fresh,
    hv,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied,spec_ok]
  refine ⟨hktw, hkte, hpir, ?_⟩
  show v.val = _
  rw [hvv, alloc.vec.Vec.len_val]
  simp only [alloc.vec.Vec.length]
  rw [hctx.1.1.length_eq]

/-- The state of the loop over the `given`s from a new builder and `Consulted::new`. -/
theorem rowsInv_start {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hW : WorldRep nodes c (wide c) W heap ps)
    (ends : eval.query.graph.Ends) {b : eval.query.graph.GraphBuilder} (hb : TrieRep heap b [] 0)
    {met : eval.query.graph.Consulted} (hmet : MetStart c met) :
    RowsInv nodes c ps ends heap W [] (fun _ => False) 0 W b met := by
  refine ⟨⟨W.paths, rfl, hW⟩, ⟨[], [], 0, hmet.2.2.1, by simp, ?_, hb, by simp, ?_⟩,
    ⟨hmet.1, by rw [hmet.2.1]; simp, by rw [hmet.2.1]; simp⟩, ?_⟩
  · rintro k ⟨p, hp, -⟩
    simp at hp
  · intro k
    simp [EndLang]
  · refine ⟨by rw [hmet.2.2.2]; simp, fun d bb hd => ?_⟩
    rw [hmet.2.2.2] at hd
    have : bb = false := by
      rw [List.getElem?_replicate] at hd
      split_ifs at hd; simp_all
    subst this
    simp [UnitsOf]

/-- **`known_entries`**: the keys that the request supplies and the graph spells join the builder.
-/
theorem known_entries_spec {nodes : List ir.program.Node} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {c : Ctx} (hw : WfHeap nodes heap) (hctx : CtxRep ctx heap c)
    (hI : c.Intake) {b : eval.query.graph.GraphBuilder} {m : List (Usize × Usize)}
    {cnt : Nat} (hb : TrieRep heap b m cnt)
    (hroom : heap.cells.val.length ≤ heapRoom ∧
      cnt + heap.cells.val.length ≤ Usize.max / 2)
    {kg : eval.query.graph.KeyGraph} (hkg : GraphWf kg) (hkn : kg.nodes.val + 2 ≤ Usize.max) :
    directKnownEntries ctx heap b kg ⦃ b' =>
      ∃ m' cnt', TrieRep heap b' m' cnt' ∧ cnt' ≤ cnt + heap.cells.val.length ∧
        ∀ k, EndLang heap b' m' k ↔ EndLang heap b m k ∨ (c.req k ≠ none ∧ (decodeGraph kg).Spells k) ⦄ := by
  have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
  refine known_entries_lang hw hctx.2.2.1 (fun κ hκ => ⟨QuerySimGiven.no_zero_of_req hI hκ, ?_⟩) hkg hb
    ⟨hkn, by omega⟩
  obtain ⟨p, l, -, -, -, rfl, -⟩ := hI.legal κ hκ
  simp

/-- A trie keeps one node per held path, the root and a terminal.
After the walk, pruning can only reduce each output vector. -/
def reachLimit (ctx : eval.context.Ctx) (cells givens : Nat) : Nat :=
  2 * cells + 2 * givens + 2 +
    3 * (ctx.tables.members.entries.val.length + ctx.tables.application_of.entries.val.length) *
      (ctx.program.definitions.val.length + 1)

/-- **`reach_graph`** of a closure `Reaches` whose `given`s stand for places of the world spells
what some `given` consults, or stops for the indices; the world gets path facts only. -/
theorem reach_graph_lang {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hW : WorldRep nodes c (wide c) W heap ps)
    (hkind : W.kind = .Widening) (hwf : WfHeap nodes heap) (hS : Setup c c.ann)
    (hrep : c.Fits) (hδ : c.δ = δRust)
    {cl : eval.query.machine.Closed} (hk : cl.closure = .Reaches)
    (hgs : ∀ g ∈ cl.givens.val,
      GivenRep c W.ctx.request.values.val heap ps (c.widening c.ann) g) :
    eval.query.graph.reach_graph W heap cl ⦃ r =>
      (match r.1 with
        | .Ok kg => GraphWf kg ∧ heap.cells.val.length ≤ heapRoom ∧
            cl.givens.val.length ≤ heapRoom ∧ kg.nodes.val + 2 ≤ Usize.max ∧
            max kg.nodes.val kg.edges.val.length ≤
              reachLimit W.ctx heap.cells.val.length cl.givens.val.length ∧
            ∀ k, (decodeGraph kg).Spells k ↔ ReachOf c c.ann ps cl.givens.val k
        | .Err s => GraphStop c W.ctx heap.cells.val.length cl.givens.val.length s) ∧
      ∃ p1, r.2 = { W with paths := p1 } ∧ WorldRep nodes c (wide c) { W with paths := p1 } heap ps ⦄ := by
  have hctx : CtxRep W.ctx heap c := hW.ctx
  have hwc := hW.wfCtx
  unfold eval.query.graph.reach_graph eval.query.graph.try_reach_graph
  simp only [Std.bind_assoc]
  rw [hk]
  refine spec_bind (core.cmp.PartialEq.ne.trait_default.spec _ _ _ ?_) ?_
  · show eval.query.machine.Closure.Insts.CoreCmpPartialEqClosure.eq .Reaches .Reaches ⦃ _ ⦄
    simp [eval.query.machine.Closure.Insts.CoreCmpPartialEqClosure.eq]
  intro bb hbb
  have hbb' : bb = false := by simpa using hbb
  subst hbb'
  simp only [massert, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, bind_ok]
  refine spec_bind (Machine.room_spec _) ?_
  rintro (u | s) hr
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Std.bind_assoc]
    refine spec_bind (Machine.room_spec _) ?_
    rintro (u2 | s2) hr2
    · simp only
      rw [alloc.vec.Vec.len_val] at hr hr2
      simp only [alloc.vec.Vec.length] at hr hr2
      obtain ⟨b, hb, ht, hn, hl, hix, hp, he, hends⟩ := spec_imp_exists graphBuilder_new_spec
      have init := direct_copy_result (call := eval.query.graph.GraphBuilder.try_new QueryTable.directIds ()) hb
      simp only [QueryTable.directIds] at init
      simp only [init,bind_ok,uncurry]
      have h0 := trie_new (heap := heap) ht hn hl hix he hp hends
      obtain ⟨met, hmet1, hmet⟩ := spec_imp_exists (consulted_new_spec hctx)
      have start := direct_copy_result (call := eval.query.graph.Consulted.try_new
        Lemma_irEvalTableIndexBuffer (Lemma_irPlanPremisesTableBuffer _) W.ctx ()) hmet1
      simp only [start,bind_ok,uncurry,Std.bind_assoc]
      refine spec_bind (givens_rows_spec hkind hwf hS hrep hδ hr cl hr2 hgs .All
        (rowsInv_start hW .All h0 hmet)) ?_
      rintro ⟨r2, W1, b', met', ⟨⟩⟩ hrows
      unfold RowsOut at hrows
      simp only at hrows
      cases r2 with
      | Err s2 =>
        obtain ⟨hs2, p1, hW1e, hW1⟩ := hrows
        subst hW1e
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact ⟨⟨hs2.1, fun t ht => by have := hs2.2 t ht; omega⟩, hW1⟩
      | Ok u2 =>
      obtain ⟨⟨p1, hW1e, hW1⟩, ⟨ms, m, cnt, hixm, hms, -, hb', hcnt, hlang⟩, -, hT⟩ := hrows
      subst hW1e
      simp only [bind_ok,Std.bind_assoc]
      have hmsl : ms.length ≤ heap.cells.val.length := held_room hixm.nodup hms
      rw [← funext fun dd => propext (targets_iff hgs dd)] at hT
      refine spec_bind (try_site_walk_lang hwf hctx hwc hS hb' hT .All ⟨hr, by omega⟩) ?_
      rintro ⟨r3, b2, ⟨⟩⟩ hsw
      simp only [uncurry]
      cases r3 with
      | Err s3 =>
        simp only at hsw
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact ⟨⟨hsw.1, fun t _ => by
          have h1 := hsw.2
          have h2 := walkSize_le (ctx := W.ctx) (cells := heap.cells.val.length) (a := cnt)
            (b := 2 * cl.givens.val.length + 2 * heap.cells.val.length) (by omega)
          omega⟩, hW1⟩
      | Ok u3 =>
        simp only at hsw
        obtain ⟨⟨size,-⟩, hgt, hn2, hsz2, hends2, hsp2⟩ := hsw
        simp only [bind_ok]
        obtain ⟨kg,finish,kn,ke,_,_,hwfg,hsp⟩ := spec_imp_exists (finish_counts hgt hn2 hends2)
        have done := direct_copy_result (call := eval.query.graph.GraphBuilder.try_finish
          Lemma_irEvalQueryGraphPruneBuffer b2 ()) finish
        simp only [done,uncurry,bind_ok,spec_ok]
        have nn := hb'.nodes_le
        have ne := hb'.edges_le
        have np := hb'.pats_le
        have ml := hb'.length_le
        have last : (if b'.last.isSome then 1 else 0) ≤ 1 := by split <;> omega
        refine ⟨⟨hwfg, hr, hr2, by omega, ?_, fun k => ?_⟩, p1, rfl, hW1⟩
        · unfold reachLimit
          omega
        rw [hsp k, hsp2 k, hlang k, reachOf_split, reachRows_iff]
        simp [endsSel]
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨⟨hr2.1, fun t _ => by
        have := hr2.2; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
        unfold walkSize; omega⟩, W.paths, rfl, hW⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨⟨hr.1, fun t _ => by
        have := hr.2; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
        unfold walkSize; omega⟩, W.paths, rfl, hW⟩

/-- **`known_graph`** of a closure `Reaches` whose `given`s stand for places of the world spells
what some `given` consults that has a fallback and every key of the reach that the request
supplies, or stops for the indices; the world gets path facts only. -/
theorem known_graph_lang {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hW : WorldRep nodes c (wide c) W heap ps)
    (hkind : W.kind = .Widening) (hwf : WfHeap nodes heap) (hS : Setup c c.ann)
    (hrep : c.Fits) (hδ : c.δ = δRust)
    {cl : eval.query.machine.Closed} (hk : cl.closure = .Reaches)
    (hgs : ∀ g ∈ cl.givens.val,
      GivenRep c W.ctx.request.values.val heap ps (c.widening c.ann) g) :
    eval.query.graph.known_graph W heap cl ⦃ r => (match r.1 with
      | .Ok kg => GraphWf kg ∧ ∀ k, (decodeGraph kg).Spells k ↔
          KnownOf c c.ann ps cl.givens.val k ∨
            (c.req k ≠ none ∧ ReachOf c c.ann ps cl.givens.val k)
      | .Err s => GraphStop c W.ctx heap.cells.val.length cl.givens.val.length s) ∧
      ∃ p1, r.2 = { W with paths := p1 } ∧ WorldRep nodes c (wide c) { W with paths := p1 } heap ps ⦄ := by
  have hctx : CtxRep W.ctx heap c := hW.ctx
  have hwc := hW.wfCtx
  unfold eval.query.graph.known_graph eval.query.graph.try_known_graph
  simp only [Std.bind_assoc]
  obtain ⟨⟨r,W1⟩,reach,hr,p1,hW1e,hW1⟩ := spec_imp_exists
    (reach_graph_lang hW hkind hwf hS hrep hδ hk hgs)
  unfold eval.query.graph.reach_graph at reach
  obtain ⟨⟨a,t,⟨⟩⟩,reached,same⟩ := (bind_eq_ok ..).mp reach
  simp only [uncurry,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨eq1,eq2⟩ := same; subst a; subst t
  simp only [reached,bind_ok]
  simp only at hW1e
  subst hW1e
  simp only [uncurry]
  cases r with
  | Err s =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hr, hW1⟩
  | Ok kg =>
  obtain ⟨hkgwf, hrh, hrg, hkn, _, hreach⟩ := hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  · obtain ⟨b, hb, ht, hn, hl, hix, hp, he, hends⟩ := spec_imp_exists graphBuilder_new_spec
    have init := direct_copy_result (call := eval.query.graph.GraphBuilder.try_new QueryTable.directIds ()) hb
    simp only [QueryTable.directIds] at init
    simp only [init,bind_ok,uncurry]
    have h0 := trie_new (heap := heap) ht hn hl hix he hp hends
    obtain ⟨met, hmet1, hmet⟩ := spec_imp_exists (consulted_new_spec hctx)
    have start := direct_copy_result (call := eval.query.graph.Consulted.try_new
      Lemma_irEvalTableIndexBuffer (Lemma_irPlanPremisesTableBuffer _) W.ctx ()) hmet1
    simp only [start,bind_ok,uncurry,Std.bind_assoc]
    have hkind1 : ({ W with paths := p1 } : eval.query.world.World).kind = .Widening := hkind
    refine spec_bind (givens_rows_spec hkind1 hwf hS hrep hδ hrh cl hrg hgs .Fallback
      (rowsInv_start hW1 .Fallback h0 hmet)) ?_
    rintro ⟨r2, W2, b', met', ⟨⟩⟩ hrows
    unfold RowsOut at hrows
    simp only at hrows
    cases r2 with
    | Err s2 =>
      obtain ⟨hs2, p2, hW2e, hW2⟩ := hrows
      subst hW2e
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨⟨hs2.1, fun t ht => by have := hs2.2 t ht; omega⟩, hW2⟩
    | Ok u2 =>
    obtain ⟨⟨p2, hW2e, hW2⟩, ⟨ms, m, cnt, hixm, hms, -, hb', hcnt, hlang⟩, -, hT⟩ := hrows
    subst hW2e
    have hmsl : ms.length ≤ heap.cells.val.length := held_room hixm.nodup hms
    simp only [bind_ok]
    rw [← funext fun dd => propext (targets_iff hgs dd)] at hT
    obtain ⟨b2,insert,m2,cnt2,hb2,hcnt2,hlang2⟩ := spec_imp_exists
      (known_entries_spec hwf hctx hS.intake hb' ⟨hrh, by omega⟩ hkgwf hkn)
    have ready := direct_unit_result (call := eval.query.graph.try_known_entries
      Lemma_irEvalQueryGraphEdgeBuffer Lemma_irEvalPathsPathBuffer
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanTypingSlot _) W.ctx heap b' kg ()) insert
    simp only [ready,uncurry,bind_ok,Std.bind_assoc]
    refine spec_bind (try_site_walk_lang hwf hctx hwc hS hb2 hT .Fallback ⟨hrh, by omega⟩) ?_
    rintro ⟨r3, b3, ⟨⟩⟩ hsw
    cases r3 with
    | Err s3 =>
      simp only at hsw
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨⟨hsw.1, fun t _ => by
          have h1 := hsw.2
          have h2 := walkSize_le (ctx := W.ctx) (cells := heap.cells.val.length) (a := cnt2)
            (b := 2 * cl.givens.val.length + 2 * heap.cells.val.length)
            (by omega)
          omega⟩, hW2⟩
    | Ok u3 =>
      simp only at hsw
      obtain ⟨-, hgt, hn2, -, hends2, hsp2⟩ := hsw
      simp only [bind_ok]
      obtain ⟨kg',finish,-, wf, hsp⟩ := spec_imp_exists (finish_spec hgt hn2 hends2)
      have done := direct_copy_result (call := eval.query.graph.GraphBuilder.try_finish
        Lemma_irEvalQueryGraphPruneBuffer b3 ()) finish
      simp only [done,uncurry,bind_ok,spec_ok]
      refine ⟨⟨wf, fun k => ?_⟩, p2, rfl, hW2⟩
      rw [hsp k, hsp2 k, hlang2 k, hlang k, hreach k, knownOf_split, knownRows_iff]
      simp only [endsSel, or_false]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      · rintro ((h | h) | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)

end Lemma.Link.QueryGraph
