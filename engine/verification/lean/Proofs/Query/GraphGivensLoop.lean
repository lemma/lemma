module
public import Proofs.Query.GraphGivens
public import Proofs.Query.NeededGraph
public import Proofs.Query.SizeHnf
public import Proofs.Query.GraphTrie
public import Proofs.Query.KnownEntries
public import Proofs.Query.SiteWalkLang
public import Proofs.Sites.U15AppEntries
public import Proofs.CommonRust

/-! The loop over the `given`s met of `reach_graph` and `known_graph` of
`engine/src/core/eval/query/graph.rs` (`givens_rows`): for every `given`, its own key (with
`Ends::Fallback` only when its member has a fallback) and the row keys of the value that the request
supplies at its key (with `Ends::Fallback` only those whose member has a fallback), each a chain of
the builder, and the targets of the site walk of the open ones (`given_rows`, `consults_rows`,
`supplied_rows`, `chain_keys`, `open_units`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraph

open Classical

open Lemma.Ir Lemma.Ir.Closure Lemma.Link Lemma.Link.HeapSpec Lemma.Link.TableSpec
  Lemma.Link.QueryHnf Lemma.Link.PathsSpec Lemma.Link.QueryWorld

/-- `PlaceTable::place`: the place of an id. -/
theorem place_of_table {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {t : eval.query.table.PlaceTable} {ps : List Place}
    (h : PlaceTableRep nodes heap t ps) {id : Usize} {π : Place}
    (hπ : ps[id.val]? = some π) :
    eval.query.table.PlaceTable.place t id ⦃ p => PlaceRep nodes heap p π ⦄ := by
  unfold eval.query.table.PlaceTable.place
  obtain ⟨p, hp, hpr⟩ := Lemma.Link.forall₂_getElem?' h.1 hπ
  rw [vec_index_ok hp, spec_ok]
  exact hpr

/-! ## Keys without the position `0` -/

/-- A key with no position `0` matches only itself. -/
theorem matches_iff_eq {κ k : Key} (hz : Segment.position 0 ∉ κ) : Key.Matches κ k ↔ k = κ := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | @cons s t k' q' hs _ ih =>
      simp only [List.mem_cons, not_or] at hz
      rw [ih hz.2]
      congr 1
      rcases s with l | n | j
      · simp only [Segment.Matches] at hs; exact hs.symm
      · simp only [Segment.Matches] at hs; exact hs.symm
      · rcases j with _ | j
        · exact absurd rfl hz.1
        · simp only [Segment.Matches] at hs; exact hs.symm
  · rintro rfl
    exact Lemma.Ir.QueryFinitePattern.finP_matches_self hz

/-- The keys that a chain of keys adds with the ends `ends`: all, or those of a member with a
fallback. -/
def Chosen (c : Ctx) (ends : eval.query.graph.Ends) (κ : Key) : Prop :=
  ends = .All ∨ c.evidence.KeyOfFallback c.prog κ

/-! ## `chain_keys` -/

/-- The keys of a slice of paths: a path of the heap, of a key without the position `0` that is
not empty. -/
def KeysRep (heap : eval.heap.Heap) (keys : List Usize) (K : List Key) : Prop :=
  List.Forall₂ (fun (id : Usize) κ => PathRep heap id.val κ ∧ Segment.position 0 ∉ κ ∧ κ ≠ [])
    keys K

open plan.occurrences.Direct.Insts

theorem fallback_direct {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {paths dst : eval.paths.Paths} {key : Usize} {fb : Bool}
    (call : eval.query.graph.key_of_fallback ctx heap paths key = ok (fb,dst)) :
    eval.query.graph.try_key_of_fallback Lemma_irEvalPathsPathBuffer ctx heap paths key () =
      ok (.Ok fb,dst,()) := by
  unfold eval.query.graph.key_of_fallback at call
  obtain ⟨⟨r,p,⟨⟩⟩,run,eq⟩ := (bind_eq_ok ..).mp call
  cases r <;> simp [uncurry,plan.types.copied] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact run

theorem chain_direct {heap : eval.heap.Heap} {b dst : eval.query.graph.GraphBuilder} {key : Usize}
    (call : b.chain heap key = ok dst) :
    b.try_chain Lemma_irEvalQueryGraphEdgeBuffer Lemma_irEvalPathsPathBuffer heap key () =
      ok (.Ok (),dst,()) := by
  exact direct_unit_result (call := b.try_chain Lemma_irEvalQueryGraphEdgeBuffer
    Lemma_irEvalPathsPathBuffer heap key ()) call

theorem chain_keys_loop_spec {nodes : List ir.program.Node} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {c : Ctx} (E : PathsSpec.PEnv nodes ctx heap c)
    (keys : Slice Usize) {K : List Key} (hK : KeysRep heap keys.val K)
    (ends : eval.query.graph.Ends) (b0 : eval.query.graph.GraphBuilder)
    (m0 : List (Usize × Usize)) (cnt0 : Nat)
    (hroom : heap.cells.val.length + cnt0 + keys.val.length + 4 ≤ Usize.max)
    (paths : eval.paths.Paths) (b : eval.query.graph.GraphBuilder) (j : Usize)
    {ps : List Usize} (I : PathsSpec.PathsInv ctx heap c paths ps)
    {m : List (Usize × Usize)} {cnt : Nat} (hb : TrieRep heap b m cnt)
    (hj : j.val ≤ keys.val.length) (hcnt : cnt ≤ cnt0 + j.val)
    (hL : ∀ k, EndLang heap b m k ↔
      EndLang heap b0 m0 k ∨ ∃ κ ∈ K.take j.val, k = κ ∧ Chosen c ends κ) :
    eval.query.graph.try_chain_keys_loop Lemma_irEvalQueryGraphEdgeBuffer Lemma_irEvalPathsPathBuffer
      ctx.program ctx.annotations ctx.tables ctx.request heap
      paths b keys ends () j ⦃ r => r.1 = .Ok () ∧
        ∃ m' cnt', TrieRep heap r.2.2.1 m' cnt' ∧ cnt' ≤ cnt0 + keys.val.length ∧
          (∀ k, EndLang heap r.2.2.1 m' k ↔
            EndLang heap b0 m0 k ∨ ∃ κ ∈ K, k = κ ∧ Chosen c ends κ) ∧
          ∃ ps', PathsSpec.PathsInv ctx heap c r.2.1 ps' ∧ ps ⊆ ps' ⦄ := by
  have hKl : K.length = keys.val.length := hK.length_eq.symm
  unfold eval.query.graph.try_chain_keys_loop eval.query.graph.try_chain_keys_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : eval.paths.Paths × eval.query.graph.GraphBuilder × Unit × Usize) =>
      keys.val.length - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ keys.val.length ∧
      (∃ ps', PathsSpec.PathsInv ctx heap c q.1 ps' ∧ ps ⊆ ps') ∧
      ∃ m cnt, TrieRep heap q.2.1 m cnt ∧ cnt ≤ cnt0 + q.2.2.2.val ∧
        ∀ k, EndLang heap q.2.1 m k ↔
          EndLang heap b0 m0 k ∨ ∃ κ ∈ K.take q.2.2.2.val, k = κ ∧ Chosen c ends κ)
  · rintro ⟨p1, b1, ⟨⟩, k⟩ ⟨hk, ⟨ps1, I1, hs1⟩, m1, cnt1, hb1, hc1, hL1⟩
    dsimp only at hk hb1 hc1 hL1 ⊢
    by_cases hkn : k.val < keys.val.length
    · have hkn' : k < Slice.len keys := (Lemma.Link.slice_len_lt keys k).mpr hkn
      simp only [hkn', ↓reduceIte]
      obtain ⟨κ, hκ⟩ : ∃ κ, K[k.val]? = some κ :=
        ⟨_, List.getElem?_eq_getElem (by rw [hKl]; exact hkn)⟩
      obtain ⟨id, hid, hrep, hz, hne⟩ : ∃ id, keys.val[k.val]? = some id ∧
          PathRep heap id.val κ ∧ Segment.position 0 ∉ κ ∧ κ ≠ [] := by
        obtain ⟨id, hid, h⟩ := Lemma.Link.forall₂_getElem?' hK hκ
        exact ⟨id, hid, h⟩
      have htake : K.take (k.val + 1) = K.take k.val ++ [κ] := by
        rw [List.take_add_one, hκ]; rfl
      have hidx : Slice.index_usize keys k = ok id := by
        rw [Slice.index_usize]
        simp [hid]
      simp only [hidx,bind_ok,eval.query.graph.try_chain_key,ends_eq_all']
      have hroom1 : heap.cells.val.length + cnt1 + 4 ≤ Usize.max := by omega
      obtain ⟨k1, hk1e, hk1⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
      replace hk1 : k1.val = k.val + 1 := by rw [hk1]; simp
      -- the language with the key `κ` added, or not
      have hadd : ∀ (L : Key → Prop), (∀ x, L x ↔ (EndLang heap b0 m0 x ∨
          ∃ κ' ∈ K.take k.val, x = κ' ∧ Chosen c ends κ') ∨ x = κ) → Chosen c ends κ →
          ∀ x, L x ↔ EndLang heap b0 m0 x ∨ ∃ κ' ∈ K.take k1.val, x = κ' ∧ Chosen c ends κ' := by
        intro L hL hc x
        rw [hL x, hk1, htake]
        constructor
        · rintro ((h | ⟨κ', hκ', hx, hc'⟩) | hx)
          · exact Or.inl h
          · exact Or.inr ⟨κ', List.mem_append_left _ hκ', hx, hc'⟩
          · exact Or.inr ⟨κ, List.mem_append_right _ (List.mem_singleton_self _), hx, hc⟩
        · rintro (h | ⟨κ', hκ', hx, hc'⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_append.mp hκ' with hκ' | hκ'
            · exact Or.inl (Or.inr ⟨κ', hκ', hx, hc'⟩)
            · rw [List.mem_singleton.mp hκ'] at hx
              exact Or.inr hx
      have hskip : ¬ Chosen c ends κ →
          ∀ x, EndLang heap b1 m1 x ↔ EndLang heap b0 m0 x ∨
            ∃ κ' ∈ K.take k1.val, x = κ' ∧ Chosen c ends κ' := by
        intro hnc x
        rw [hL1 x, hk1, htake]
        constructor
        · rintro (h | ⟨κ', hκ', hx, hc'⟩)
          · exact Or.inl h
          · exact Or.inr ⟨κ', List.mem_append_left _ hκ', hx, hc'⟩
        · rintro (h | ⟨κ', hκ', hx, hc'⟩)
          · exact Or.inl h
          · rcases List.mem_append.mp hκ' with hκ' | hκ'
            · exact Or.inr ⟨κ', hκ', hx, hc'⟩
            · rw [List.mem_singleton.mp hκ'] at hc'
              exact absurd hc' hnc
      have hchain : Chosen c ends κ → ∃ b2, b1.chain heap id = ok b2 ∧ ∃ m2,
          TrieRep heap b2 m2 (cnt1 + 1) ∧ ∀ x, EndLang heap b2 m2 x ↔ EndLang heap b0 m0 x ∨
            ∃ κ' ∈ K.take k1.val, x = κ' ∧ Chosen c ends κ' := by
        intro hc
        obtain ⟨b2, hb2e, m2, -, hb2, hL2⟩ :=
          spec_imp_exists (chain_spec E.hw hb1 id hrep hne hroom1)
        refine ⟨b2, hb2e, m2, hb2, hadd _ (fun x => ?_) hc⟩
        rw [hL2 x, hL1 x, matches_iff_eq hz]
      cases hall : isAllE ends with
      | true =>
        have hends : ends = .All := by cases ends <;> simp_all [isAllE]
        obtain ⟨b2, hb2e, m2, hb2, hL2⟩ := hchain (Or.inl hends)
        simp only [↓reduceIte, chain_direct hb2e, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry, hk1e, spec_ok]
        exact ⟨⟨by omega, ⟨ps1, I1, hs1⟩, m2, cnt1 + 1, hb2, by omega, hL2⟩, by omega⟩
      | false =>
        have hends : ends ≠ .All := by cases ends <;> simp_all [isAllE]
        obtain ⟨⟨fb, p2⟩, hfe, hfb, ps2, I2, hs2⟩ :=
          spec_imp_exists (key_of_fallback_spec E I1 id hrep hz)
        have hfe' : eval.query.graph.key_of_fallback
            { program := ctx.program, annotations := ctx.annotations, tables := ctx.tables,
              request := ctx.request } heap p1 id = ok (fb, p2) := hfe
        have hchosen : Chosen c ends κ ↔ fb = true := by
          rw [hfb]; unfold Chosen; simp [hends]
        cases fb with
        | true =>
          obtain ⟨b2, hb2e, m2, hb2, hL2⟩ := hchain (hchosen.mpr rfl)
          simp only [Bool.false_eq_true, ↓reduceIte, fallback_direct hfe', chain_direct hb2e, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry, hk1e,
            spec_ok]
          exact ⟨⟨by omega, ⟨ps2, I2, fun x hx => hs2 (hs1 hx)⟩, m2, cnt1 + 1, hb2, by omega, hL2⟩,
            by omega⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, fallback_direct hfe', core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry, hk1e, spec_ok]
          exact ⟨⟨by omega, ⟨ps2, I2, fun x hx => hs2 (hs1 hx)⟩, m1, cnt1, hb1, by omega,
            hskip (fun h => by simpa using hchosen.mp h)⟩, by omega⟩
    · have hkn' : ¬ k < Slice.len keys := fun h => hkn ((Lemma.Link.slice_len_lt keys k).mp h)
      simp only [hkn', ↓reduceIte, spec_ok]
      have hke : k.val = keys.val.length := by omega
      rw [hke, ← hKl, List.take_length] at hL1
      rw [hke] at hc1
      exact ⟨trivial, m1, cnt1, hb1, hc1, hL1, ps1, I1, hs1⟩
  · exact ⟨hj, ⟨ps, I, fun _ h => h⟩, m, cnt, hb, hcnt, hL⟩

/-- **`chain_keys`**: each key of `keys` as a chain, with `Ends::Fallback` only those of a member
with a fallback; the facts of the paths grow. -/
theorem chain_keys_spec {nodes : List ir.program.Node} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {c : Ctx} (E : PathsSpec.PEnv nodes ctx heap c)
    {paths : eval.paths.Paths} {ps : List Usize} (I : PathsSpec.PathsInv ctx heap c paths ps)
    {b : eval.query.graph.GraphBuilder} {m : List (Usize × Usize)} {cnt : Nat}
    (hb : TrieRep heap b m cnt) (keys : Slice Usize) {K : List Key} (hK : KeysRep heap keys.val K)
    (ends : eval.query.graph.Ends)
    (hroom : heap.cells.val.length + cnt + keys.val.length + 4 ≤ Usize.max) :
    eval.query.graph.try_chain_keys Lemma_irEvalQueryGraphEdgeBuffer Lemma_irEvalPathsPathBuffer
      ctx heap paths b keys ends () ⦃ r => r.1 = .Ok () ∧
      ∃ m' cnt', TrieRep heap r.2.2.1 m' cnt' ∧ cnt' ≤ cnt + keys.val.length ∧
        (∀ k, EndLang heap r.2.2.1 m' k ↔ EndLang heap b m k ∨ ∃ κ ∈ K, k = κ ∧ Chosen c ends κ) ∧
        ∃ ps', PathsSpec.PathsInv ctx heap c r.2.1 ps' ∧ ps ⊆ ps' ⦄ := by
  exact chain_keys_loop_spec E keys hK ends b m cnt hroom paths b 0#usize I hb
    (by simp) (by simp) (fun k => by simp)

/-- A stop of the graphs for the indices: more than a 64th of them are asked for by a value of the
request and the units that an amount of the shape of a member may name. -/
def RowsStop (c : Ctx) (s : eval.storage.Stop) : Prop :=
  s = .Index ∧ ∀ t, (∀ k rv, c.req k = some rv → rv.cost ≤ t) →
    stepRoom < t + c.prog.unitWork c.ann

theorem RowsStop.of_value {c : Ctx} {s : eval.storage.Stop} {k : Key} {rv : ReqVal}
    (hk : c.req k = some rv) (h : s = .Index ∧ stepRoom < rv.cost) : RowsStop c s :=
  ⟨h.1, fun t ht => by have := ht k rv hk; omega⟩

/-- A result that holds what `P` says, or is a stop of the graphs. -/
def RowsOr {α : Type} (c : Ctx) (P : α → Prop) : core.result.Result α eval.storage.Stop → Prop
  | .Ok x => P x
  | .Err s => RowsStop c s

/-- `graph::nameable_units` with the room it asks for when it stops. -/
theorem nameable_units_rows {ctx : eval.context.Ctx} {c : Ctx} (V : RoomUnit.VEnv ctx c.prog c.ann)
    (d l : Usize) {Q : alloc.vec.Vec (Usize × Usize × Usize) → Prop}
    (h : eval.query.graph.try_nameable_units Lemma_irEvalQueryGraphUnitBuffer
      (Lemma_irPlanPremisesTableBuffer _) ctx d l () ⦃ r => IndexOr Q r.1 ⦄) :
    eval.query.graph.try_nameable_units Lemma_irEvalQueryGraphUnitBuffer
      (Lemma_irPlanPremisesTableBuffer _) ctx d l () ⦃ r => RowsOr c Q r.1 ⦄ := by
  obtain ⟨⟨r,⟨⟩⟩, hr, hq⟩ := spec_imp_exists h
  have hs := (Size.nameable_units_size V d l).out (show
    eval.query.graph.nameable_units ctx d l = ok r by
      simp only [eval.query.graph.nameable_units,hr,bind_ok,uncurry])
  dsimp only at hq
  rw [hr, spec_ok]
  cases r with
  | Ok v => exact hq
  | Err s => exact ⟨hq, fun t _ => by
      have : stepRoom < c.prog.unitWork c.ann := hs.1
      omega⟩

/-! ## `open_units` -/

/-- The targets of the site walk of the member `l` of `d`: the definitions of the units that an
amount of its shape may name, when one exists. -/
def UnitTargets (c : Ctx) (d l : Nat) (dd : Nat) : Prop :=
  Gate c d l ∧ OpenUnits c d l dd

/-- The units that `nameable_units` gives mark the targets of the member. -/
theorem unitDef_iff {c : Ctx} {d l : Nat} {units : List (Usize × Usize × Usize)}
    (hu : units.map RoomUnit.vals3 =
      if QueryWorld.NUGate c.prog c.ann d l then Hnf.nameableUnits c.prog c.ann d l else [])
    (dd : Nat) : QueryWorld.UnitDef units dd ↔ UnitTargets c d l dd := by
  unfold QueryWorld.UnitDef UnitTargets
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxm : RoomUnit.vals3 x ∈ units.map RoomUnit.vals3 := List.mem_map_of_mem hx
    rw [hu] at hxm
    split_ifs at hxm with hg
    · exact ⟨QueryWorld.gate_of_units c d l hg (List.ne_nil_of_mem hxm),
        (QueryWorld.openUnits_iff c d l _).mpr ⟨_, hxm, rfl⟩⟩
    · simp at hxm
  · rintro ⟨hgt, hou⟩
    obtain ⟨y, hy, rfl⟩ := (QueryWorld.openUnits_iff c d l dd).mp hou
    have hg := QueryWorld.nugate_of_gate c d l hgt
    simp only [hg, ↓reduceIte] at hu
    rw [← hu] at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨x, hx, rfl⟩

/-- **`open_units`**: the member of the `given` marked, and the first time the targets of its site
walk too, or a stop for the indices; the targets of a member marked before are among those
marked. -/
theorem open_units_spec {ctx : eval.context.Ctx} {c : Ctx} (V : RoomUnit.VEnv ctx c.prog c.ann)
    (g : eval.query.machine.GivenAt)
    (hm : ∃ D m, c.prog.definitions[g.definition.val]? = some D ∧ D.member g.label.val = some m)
    (met : eval.query.graph.Consulted) (hw : WfKeyTable met.members)
    (hroom : met.members.entries.val.length + 2 ≤ Usize.max) {T : Nat → Prop}
    (hT : TargetsRep c met.targets T)
    (hmk : ∀ e ∈ met.members.entries.val, e.key = (g.definition, g.label, 0#usize) →
      ∀ dd, UnitTargets c g.definition.val g.label.val dd → T dd) :
    eval.query.graph.try_open_units Lemma_irEvalTableIndexBuffer Lemma_irEvalQueryGraphUnitBuffer
      (Lemma_irPlanPremisesTableBuffer _) ctx g met () ⦃ r =>
      r.2.1.paths = met.paths ∧ WfKeyTable r.2.1.members ∧
      (∀ e ∈ r.2.1.members.entries.val, e ∈ met.members.entries.val ∨
        e.key = (g.definition, g.label, 0#usize)) ∧
      (∀ e ∈ met.members.entries.val, e ∈ r.2.1.members.entries.val) ∧
      (∃ e ∈ r.2.1.members.entries.val, e.key = (g.definition, g.label, 0#usize)) ∧
      r.2.1.members.entries.val.length ≤ met.members.entries.val.length + 1 ∧
      RowsOr c (fun _ => TargetsRep c r.2.1.targets
        (fun dd => T dd ∨ UnitTargets c g.definition.val g.label.val dd)) r.1 ⦄ := by
  simp only [eval.query.graph.try_open_units,Lemma_irEvalTableIndexBuffer.remember,Std.bind_assoc]
  refine spec_bind (insert_spec met.members (g.definition, g.label, 0#usize) 0#usize hw
    (fun _ => hroom)) ?_
  rintro ⟨added, kt⟩ ⟨hins, hwkt⟩
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rcases hins with ⟨rfl, -, he⟩ | ⟨rfl, ⟨e, he, hek⟩, rfl⟩
  · simp only [↓reduceIte]
    have hfacts : (∀ e ∈ kt.entries.val, e ∈ met.members.entries.val ∨
          e.key = (g.definition, g.label, 0#usize)) ∧
        (∀ e ∈ met.members.entries.val, e ∈ kt.entries.val) ∧
        (∃ e ∈ kt.entries.val, e.key = (g.definition, g.label, 0#usize)) ∧
        kt.entries.val.length ≤ met.members.entries.val.length + 1 := by
      rw [he]
      refine ⟨fun x hx => ?_, fun x hx => List.mem_append_left _ hx,
        ⟨{ key := (g.definition, g.label, 0#usize), value := 0#usize }, by simp, rfl⟩, by simp⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl hx
      · rw [List.mem_singleton.mp hx]
        exact Or.inr rfl
    refine spec_bind (nameable_units_rows V _ _ (QueryWorld.try_nameable_units_spec V g.definition g.label hm)) ?_
    rintro ⟨(u | s),⟨⟩⟩ hu <;> dsimp only at hu ⊢
    · simp only [uncurry,bind_ok]
      simp only [RowsOr] at hu
      have hU : ∀ x ∈ (alloc.vec.Vec.deref u).val, x.1.val < met.targets.val.length := by
        rw [Lemma.Proofs.deref_val, hT.1]
        exact QueryWorld.units_def_lt hu
      simp only [alloc.vec.Vec.deref_mut, lift, bind_ok]
      refine spec_bind (QueryWorld.mark_units_spec met.targets.slice (alloc.vec.Vec.deref u) T hU
        hT.2) ?_
      rintro v ⟨hvl, hv⟩
      rw [spec_ok]
      refine ⟨rfl, hwkt, hfacts.1, hfacts.2.1, hfacts.2.2.1, hfacts.2.2.2, ?_⟩
      show TargetsRep c { slice := v } _
      refine ⟨hvl.trans hT.1, fun d bb hd => ?_⟩
      rw [hv d bb (show v.val[d]? = some bb from hd), Lemma.Proofs.deref_val, unitDef_iff hu]
    · simp only [uncurry,bind_ok, Lemma.Link.WorldId.from_err]
      rw [spec_ok]
      exact ⟨rfl, hwkt, hfacts.1, hfacts.2.1, hfacts.2.2.1, hfacts.2.2.2, hu⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [spec_ok]
    refine ⟨rfl, hwkt, fun x hx => Or.inl hx, fun x hx => hx, ⟨e, he, hek⟩, Nat.le_succ _, ?_⟩
    show TargetsRep c met.targets _
    refine ⟨hT.1, fun d bb hd => ?_⟩
    rw [hT.2 d bb hd]
    exact ⟨Or.inl, fun h => h.elim id (hmk e he hek d)⟩

/-! ## `supplied_rows` -/

/-- A cell is the path of one key at most. -/
theorem pathRep_fun {heap : eval.heap.Heap} {i : Nat} {k k' : Key} (h : PathRep heap i k)
    (h' : PathRep heap i k') : k = k' := by
  induction h generalizing k' with
  | nil h0 =>
    cases h' with
    | nil _ => rfl
    | push h1 _ _ => rw [h0] at h1; cases h1
  | push h1 _ hs ih =>
    cases h' with
    | nil h0 => rw [h1] at h0; cases h0
    | push h1' hp' hs' =>
      rw [h1] at h1'
      simp only [Option.some.injEq, eval.heap.Cell.PathPush.injEq] at h1'
      obtain ⟨rfl, rfl⟩ := h1'
      rw [ih hp', Lemma.Link.given_segRep_functional hs hs']

/-- The keys of the paths of a list, each a row key of a value that has the shape of a member. -/
theorem keysRep_of {heap : eval.heap.Heap} {P : Key → Prop} (out : List Usize)
    (h : ∀ id ∈ out, ∃ k, PathRep heap id.val k ∧ P k)
    (hP : ∀ k, P k → Segment.position 0 ∉ k ∧ k ≠ []) :
    ∃ K, KeysRep heap out K ∧ ∀ κ ∈ K, P κ := by
  induction out with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons id out ih =>
    obtain ⟨k, hk, hPk⟩ := h id (by simp)
    obtain ⟨K, hK, hKP⟩ := ih fun x hx => h x (by simp [hx])
    exact ⟨k :: K, .cons ⟨hk, hP k hPk⟩ hK, fun κ hκ => by
      rcases List.mem_cons.mp hκ with rfl | hκ
      · exact hPk
      · exact hKP κ hκ⟩

/-- A row key of the value that the request supplies at the key of the member `l` of the instance
of `Φ`, when the value has the shape of the member. -/
def SuppRowAt (c : Ctx) (Φ : Frame) (l : Nat) (k : Key) : Prop :=
  ∃ D m rv, c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
    c.req (Φ.keyOf l) = some rv ∧ Shape c Φ.instance.definition l m.ty rv ∧ ReqVal.RowKey rv k

/-- What `supplied_rows` gives the builder and the paths seen: the row keys of the value that it
did not see, with `Ends::Fallback` those of a member with a fallback. -/
def SuppliedOut (c : Ctx) (heap : eval.heap.Heap) (ends : eval.query.graph.Ends) (Φ : Frame)
    (l : Nat) (b : eval.query.graph.GraphBuilder) (m : List (Usize × Usize)) (cnt : Nat)
    (ms : List (Usize × Usize)) (r : core.result.Result Unit eval.storage.Stop)
    (b' : eval.query.graph.GraphBuilder) (seen' : eval.paths.PathIndex) : Prop :=
  match r with
  | .Ok _ => ∃ m' cnt' ms', TrieRep heap b' m' cnt' ∧ IxMap seen' (ms ++ ms') ∧
      (∀ q ∈ ms', ∃ κ, PathRep heap q.1.val κ) ∧ cnt' ≤ cnt + ms'.length ∧
      (∀ k, EndLang heap b m k → EndLang heap b' m' k) ∧
      (∀ k, EndLang heap b' m' k → EndLang heap b m k ∨ (SuppRowAt c Φ l k ∧ Chosen c ends k)) ∧
      (∀ k, SuppRowAt c Φ l k → Chosen c ends k → ¬ SeenRow heap (ms.map (·.1)) k →
        EndLang heap b' m' k) ∧
      (∀ k, SeenRow heap ((ms ++ ms').map (·.1)) k →
        SeenRow heap (ms.map (·.1)) k ∨ SuppRowAt c Φ l k)
  | .Err s => RowsStop c s

/-- **`supplied_rows`**: the row keys of the value that the request supplies at the key of a
`given` met that it did not see, each a chain when the value has the shape of the member, or a stop
for the indices; the world gets path facts only. -/
theorem try_supplied_rows_spec {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hW : WorldRep nodes c (wide c) W heap ps)
    (hwf : WfHeap nodes heap) (hS : Setup c c.ann)
    (hrep : c.Fits) (hδ : c.δ = δRust) (hcells : heap.cells.val.length ≤ heapRoom)
    (g : eval.query.machine.GivenAt) {Φ : Frame} {fb : Option Expr}
    (hp : ps[g.place.val]? = some ⟨Φ, .given g.label.val fb⟩) {D : Definition} {mm : MemberDecl}
    (hD : c.prog.definitions[Φ.instance.definition]? = some D)
    (hm : D.member g.label.val = some mm) (rv : Usize) {RV : ReqVal}
    (supplied : g.supplied = some rv) (hreq : c.req (Φ.keyOf g.label.val) = some RV)
    (hRV : ReqValRep W.ctx.request.values.val heap rv.val RV)
    {b : eval.query.graph.GraphBuilder} {m : List (Usize × Usize)} {cnt : Nat}
    (hb : TrieRep heap b m cnt) (hcnt : cnt ≤ Usize.max / 2) (seen : eval.paths.PathIndex)
    {ms : List (Usize × Usize)} (hs : IxMap seen ms) (hms : ∀ q ∈ ms, ∃ κ, PathRep heap q.1.val κ)
    (ends : eval.query.graph.Ends) :
    eval.query.graph.try_supplied_rows Lemma_irEvalQueryGraphEdgeBuffer Lemma_irEvalPathsPathBuffer
      Machine.knownSlot Lemma_irEvalContextSearchBuffer Lemma_irEvalContextDimensionBuffer W heap
      b g seen ends () ⦃ r =>
      (∃ p1, r.2.1 = { W with paths := p1 } ∧ WorldRep nodes c (wide c) { W with paths := p1 } heap ps) ∧
      SuppliedOut c heap ends Φ g.label.val b m cnt ms r.1 r.2.2.1 r.2.2.2.1 ⦄ := by
  have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
  have hctx := worldRep_ctx hW
  have hin := StepInput.of_fits hrep
  have hnamed : RV.Named := (hrep.2.2.2 _ _ hreq).2
  simp only [eval.query.graph.try_supplied_rows,supplied]
  refine spec_bind (place_of_table hW.table hp) ?_
  rintro pl ⟨hfr, -⟩
  rw [← hW.nodesEq] at hfr
  refine spec_bind (world_shape_spec hW hwf hS hin hδ (by omega) hfr hD hm hRV hnamed) ?_
  rintro ⟨r, W1, ⟨⟩⟩ ⟨hr, p1, hW1e, hW1⟩
  simp only at hW1e
  subst hW1e
  simp only [uncurry]
  cases r with
  | Err s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
    exact ⟨⟨p1, rfl, hW1⟩, .of_value hreq hr⟩
  | Ok sh =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hsupp : ∀ k, SuppRowAt c Φ g.label.val k ↔
        Shape c Φ.instance.definition g.label.val mm.ty RV ∧ ReqVal.RowKey RV k := by
      intro k
      constructor
      · rintro ⟨D', m', rv', hD', hm', hrq, hsh, hk⟩
        rw [hD] at hD'
        obtain rfl := Option.some.inj hD'
        rw [hm] at hm'
        obtain rfl := Option.some.inj hm'
        rw [hreq] at hrq
        obtain rfl := Option.some.inj hrq
        exact ⟨hsh, hk⟩
      · rintro ⟨hsh, hk⟩
        exact ⟨D, mm, RV, hD, hm, hreq, hsh, hk⟩
    cases sh with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      have hno : ¬ Shape c Φ.instance.definition g.label.val mm.ty RV := fun h =>
        Bool.false_ne_true (hr.mpr h)
      refine ⟨⟨p1, rfl, hW1⟩, m, cnt, [], hb, by simpa using hs, by simp, by simp,
        fun k h => h, fun k h => Or.inl h, fun k hk => absurd ((hsupp k).mp hk).1 hno,
        fun k h => Or.inl (by simpa using h)⟩
    | true =>
      have hsh : Shape c Φ.instance.definition g.label.val mm.ty RV := hr.mp rfl
      simp only [ite_true]
      have hctx1 : CtxRep W.ctx heap c := hctx
      refine spec_bind (row_keys_spec hwf W.ctx hW.wfCtx.2.2.2.1.1 hs hms hRV hcells) ?_
      rintro ⟨r1, seen1, ⟨⟩⟩ hout
      simp only [uncurry]
      unfold RowKeysOut at hout
      cases r1 with
      | Err s =>
        simp only [bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
        exact ⟨⟨p1, rfl, hW1⟩, .of_value hreq ⟨hout.1, by have := hout.2; omega⟩⟩
      | Ok out =>
        simp only [bind_ok]
        obtain ⟨ms', hix, hms', hlen, hsound, hcomp, hheld⟩ := hout
        have hnd := hix.nodup
        have hroomms : (ms ++ ms').length ≤ heap.cells.val.length :=
          held_room hnd (fun q hq => by
            rcases List.mem_append.mp hq with hq | hq
            · exact hms q hq
            · exact hms' q hq)
        obtain ⟨K, hK, hKr⟩ := keysRep_of (heap := heap)
          (P := fun k => ReqVal.RowKey RV k) out.val hsound (fun k hk =>
            ⟨no_zero_rowKey hsh hk, by
              obtain ⟨f, -, hpre⟩ := rowKey_iff.mp hk
              exact hpre.ne_nil⟩)
        have E := pEnv_of hwf hctx hW.wfCtx hS
        obtain ⟨pps, I⟩ := worldRep_pathsInv hW1
        have hK' : KeysRep heap (alloc.vec.Vec.deref out).val K := by rw [Lemma.Proofs.deref_val]; exact hK
        have hlenK : (alloc.vec.Vec.deref out).val.length ≤ ms'.length := by
          rw [Lemma.Proofs.deref_val]; exact hlen
        simp only [List.length_append] at hroomms
        refine spec_bind (chain_keys_spec E I hb (alloc.vec.Vec.deref out) hK' ends
          (by omega)) ?_
        rintro ⟨r2, p2, b2, ⟨⟩⟩ ⟨eq, m2, cnt2, hb2, hc2, hL2, ps2, I2, -⟩
        change r2 = .Ok () at eq
        subst r2
        simp only [uncurry,bind_ok,spec_ok]
        refine ⟨⟨p2, rfl, worldRep_paths hW1 ⟨ps2, I2⟩⟩, m2, cnt2, ms', hb2, hix, hms',
          by omega, fun k h => (hL2 k).mpr (Or.inl h), fun k h => ?_, fun k hk hc hns => ?_,
          fun k hk => ?_⟩
        · rcases (hL2 k).mp h with h | ⟨κ, hκ, hkκ, hc⟩
          · exact Or.inl h
          · subst hkκ
            exact Or.inr ⟨(hsupp k).mpr ⟨hsh, hKr k hκ⟩, hc⟩
        · rcases hcomp k ((hsupp k).mp hk).2 with hseen | ⟨id, hid, hpk⟩
          · exact absurd hseen hns
          · refine (hL2 k).mpr (Or.inr ⟨k, ?_, rfl, hc⟩)
            obtain ⟨κ, hκ, hrel⟩ := Lemma.Link.QuerySearch.forall₂_mem_left hK hid
            rw [pathRep_fun hpk hrel.1]
            exact hκ
        · obtain ⟨p, hp, κ, hr, hpre⟩ := hk
          simp only [List.map_append, List.mem_append] at hp
          rcases hp with hp | hp
          · exact Or.inl ⟨p, hp, κ, hr, hpre⟩
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
            rcases hheld x hx κ hr k hpre with hseen | ⟨id, hid, hpk⟩
            · exact Or.inl hseen
            · obtain ⟨k', hk', hrk⟩ := hsound id hid
              rw [pathRep_fun hpk hk'] at *
              exact Or.inr ((hsupp k').mpr ⟨hsh, hrk⟩)

/-! ## The `given`s met so far -/

/-- The own key of the `given` of the member `l` of the instance of `Φ`, with `Ends::Fallback`
only when the member of its site has a fallback. -/
def OwnAt (c : Ctx) (ends : eval.query.graph.Ends) (Φ : Frame) (l : Nat) (k : Key) : Prop :=
  Key.Matches (Φ.keyOf l) k ∧
    (ends = .All ∨ ∃ d, c.evidence.site (Key.one Φ.instance.path) = some d ∧ HasFallback c.prog d l)

/-- What a `given` met consults but for the site walk, with the ends `ends`. -/
def GivenRows (c : Ctx) (ps : List Place) (ends : eval.query.graph.Ends)
    (g : eval.query.machine.GivenAt) (k : Key) : Prop :=
  ∃ Φ l fb, ps[g.place.val]? = some ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧
    (OwnAt c ends Φ l k ∨ (SuppRowAt c Φ l k ∧ Chosen c ends k))

/-- A row key of the value that the request supplies at the key of a `given` met. -/
def SuppRow (c : Ctx) (ps : List Place) (g : eval.query.machine.GivenAt) (k : Key) : Prop :=
  ∃ Φ l fb, ps[g.place.val]? = some ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧
    SuppRowAt c Φ l k

/-- The targets of the site walks of the open `given`s of `G`. -/
def UnitsOf (c : Ctx) (G : List eval.query.machine.GivenAt) (dd : Nat) : Prop :=
  ∃ g ∈ G, g.«open» = true ∧ UnitTargets c g.definition.val g.label.val dd

/-- **The state of the loop over the `given`s** after those of `G`, with the keys `X` of the next
one: the world `W0` with other path facts; the builder spells what the `given`s of `G` consult but
for the site walk, and `X`; the paths seen are paths of the heap whose rows are row keys of a
`given` of `G`; the members marked are of open `given`s of `G`; and the targets are those of the
open `given`s of `G`. -/
structure RowsInv (nodes : List ir.program.Node) (c : Ctx) (ps : List Place)
    (ends : eval.query.graph.Ends) (heap : eval.heap.Heap) (W0 : eval.query.world.World)
    (G : List eval.query.machine.GivenAt) (X : Key → Prop) (extra : Nat)
    (W : eval.query.world.World) (b : eval.query.graph.GraphBuilder)
    (met : eval.query.graph.Consulted) : Prop where
  world : ∃ p, W = { W0 with paths := p } ∧ WorldRep nodes c (wide c) W heap ps
  trie : ∃ ms m cnt, IxMap met.paths ms ∧ (∀ q ∈ ms, ∃ κ, PathRep heap q.1.val κ) ∧
    (∀ k, SeenRow heap (ms.map (·.1)) k → ∃ g ∈ G, SuppRow c ps g k) ∧
    TrieRep heap b m cnt ∧ cnt ≤ 2 * G.length + extra + ms.length ∧
    ∀ k, EndLang heap b m k ↔ (∃ g ∈ G, GivenRows c ps ends g k) ∨ X k
  members : WfKeyTable met.members ∧ met.members.entries.val.length ≤ G.length ∧
    ∀ e ∈ met.members.entries.val, ∃ g ∈ G, g.«open» = true ∧
      e.key = (g.definition, g.label, 0#usize)
  targets : TargetsRep c met.targets (UnitsOf c G)

/-! ## One more `given` -/

theorem given_inj {ps : List Place} {i : Nat} {Φ Φ' : Frame} {l l' : Nat} {fb fb' : Option Expr}
    (h : ps[i]? = some ⟨Φ, .given l fb⟩) (h' : ps[i]? = some ⟨Φ', .given l' fb'⟩) :
    Φ' = Φ ∧ l' = l ∧ fb' = fb := by
  rw [h] at h'
  simp only [Option.some.injEq, Place.mk.injEq, Expr.given.injEq] at h'
  exact ⟨h'.1.symm, h'.2.1.symm, h'.2.2.symm⟩

theorem givenRows_at {c : Ctx} {ps : List Place} {ends : eval.query.graph.Ends}
    {g : eval.query.machine.GivenAt} {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hp : ps[g.place.val]? = some ⟨Φ, .given l fb⟩) (harg : Φ.instance.argument l = none)
    (k : Key) :
    GivenRows c ps ends g k ↔ OwnAt c ends Φ l k ∨ (SuppRowAt c Φ l k ∧ Chosen c ends k) := by
  constructor
  · rintro ⟨Φ', l', fb', hp', -, h⟩
    obtain ⟨rfl, rfl, rfl⟩ := given_inj hp hp'
    exact h
  · intro h
    exact ⟨Φ, l, fb, hp, harg, h⟩

/-- The own key of a `given` at its place. -/
def OwnOf (c : Ctx) (ps : List Place) (ends : eval.query.graph.Ends)
    (g : eval.query.machine.GivenAt) (k : Key) : Prop :=
  ∃ Φ l fb, ps[g.place.val]? = some ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧
    OwnAt c ends Φ l k

theorem ownOf_at {c : Ctx} {ps : List Place} {ends : eval.query.graph.Ends}
    {g : eval.query.machine.GivenAt} {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hp : ps[g.place.val]? = some ⟨Φ, .given l fb⟩) (harg : Φ.instance.argument l = none)
    (k : Key) : OwnOf c ps ends g k ↔ OwnAt c ends Φ l k := by
  constructor
  · rintro ⟨Φ', l', fb', hp', -, h⟩
    obtain ⟨rfl, rfl, rfl⟩ := given_inj hp hp'
    exact h
  · intro h
    exact ⟨Φ, l, fb, hp, harg, h⟩

/-- No row keys: the builder and the paths seen are kept. -/
theorem suppliedOut_none {c : Ctx} {heap : eval.heap.Heap} {ends : eval.query.graph.Ends}
    {Φ : Frame} {l : Nat} {b : eval.query.graph.GraphBuilder} {m : List (Usize × Usize)}
    {cnt : Nat} {ms : List (Usize × Usize)} {seen : eval.paths.PathIndex}
    (hb : TrieRep heap b m cnt) (hs : IxMap seen ms) (hno : ∀ k, ¬ SuppRowAt c Φ l k) :
    SuppliedOut c heap ends Φ l b m cnt ms (.Ok ()) b seen :=
  ⟨m, cnt, [], hb, by simpa using hs, by simp, by simp, fun _ h => h, fun _ h => Or.inl h,
    fun k hk => absurd hk (hno k), fun _ h => Or.inl (by simpa using h)⟩

/-- **The builder and the paths seen after one more `given`**, from its own key (in `X`) and what
`supplied_rows` gave. -/
theorem trie_step {c : Ctx} {ps : List Place} {ends : eval.query.graph.Ends}
    {heap : eval.heap.Heap} {G : List eval.query.machine.GivenAt}
    {g : eval.query.machine.GivenAt} {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hp : ps[g.place.val]? = some ⟨Φ, .given l fb⟩) (harg : Φ.instance.argument l = none)
    {b : eval.query.graph.GraphBuilder} {m : List (Usize × Usize)} {cnt : Nat}
    {ms : List (Usize × Usize)} (hms : ∀ q ∈ ms, ∃ κ, PathRep heap q.1.val κ)
    (hseen : ∀ k, SeenRow heap (ms.map (·.1)) k → ∃ g' ∈ G, SuppRow c ps g' k)
    (hcnt : cnt ≤ 2 * G.length + 1 + ms.length)
    (hL : ∀ k, EndLang heap b m k ↔ (∃ g' ∈ G, GivenRows c ps ends g' k) ∨ OwnOf c ps ends g k)
    {b' : eval.query.graph.GraphBuilder} {seen' : eval.paths.PathIndex}
    (hout : SuppliedOut c heap ends Φ l b m cnt ms (.Ok ()) b' seen') :
    ∃ ms m cnt, IxMap seen' ms ∧ (∀ q ∈ ms, ∃ κ, PathRep heap q.1.val κ) ∧
      (∀ k, SeenRow heap (ms.map (·.1)) k → ∃ g' ∈ G ++ [g], SuppRow c ps g' k) ∧
      TrieRep heap b' m cnt ∧ cnt ≤ 2 * (G ++ [g]).length + 0 + ms.length ∧
      ∀ k, EndLang heap b' m k ↔ (∃ g' ∈ G ++ [g], GivenRows c ps ends g' k) ∨ False := by
  obtain ⟨m', cnt', ms', hb', hix', hms', hc', hkeep, hback, hnew, hseen'⟩ := hout
  refine ⟨ms ++ ms', m', cnt', hix', fun q hq => ?_, fun k hk => ?_, hb', ?_, fun k => ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact hms q hq
    · exact hms' q hq
  · rcases hseen' k hk with h | h
    · obtain ⟨g', hg', h'⟩ := hseen k h
      exact ⟨g', List.mem_append_left _ hg', h'⟩
    · exact ⟨g, by simp, Φ, l, fb, hp, harg, h⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · simp only [or_false, List.mem_append, List.mem_singleton]
    constructor
    · intro h
      rcases hback k h with h | ⟨hs, hc⟩
      · rcases (hL k).mp h with ⟨g', hg', h'⟩ | h
        · exact ⟨g', Or.inl hg', h'⟩
        · exact ⟨g, Or.inr rfl, (givenRows_at hp harg k).mpr (Or.inl ((ownOf_at hp harg k).mp h))⟩
      · exact ⟨g, Or.inr rfl, (givenRows_at hp harg k).mpr (Or.inr ⟨hs, hc⟩)⟩
    · rintro ⟨g', hg' | rfl, h⟩
      · exact hkeep k ((hL k).mpr (Or.inl ⟨g', hg', h⟩))
      · rcases (givenRows_at hp harg k).mp h with h | ⟨hs, hc⟩
        · exact hkeep k ((hL k).mpr (Or.inr ((ownOf_at hp harg k).mpr h)))
        · by_cases hsn : SeenRow heap (ms.map (·.1)) k
          · obtain ⟨g'', hg'', Φ'', l'', fb'', hp'', harg'', hs''⟩ := hseen k hsn
            exact hkeep k ((hL k).mpr (Or.inl ⟨g'', hg'', Φ'', l'', fb'', hp'', harg'',
              Or.inr ⟨hs'', hc⟩⟩))
          · exact hnew k hs hc hsn

/-- **The members marked and the targets after one more `given`** that marks nothing. -/
theorem marks_keep {c : Ctx} {G : List eval.query.machine.GivenAt}
    {g : eval.query.machine.GivenAt} {met : eval.query.graph.Consulted}
    (hmem : WfKeyTable met.members ∧ met.members.entries.val.length ≤ G.length ∧
      ∀ e ∈ met.members.entries.val, ∃ g' ∈ G, g'.«open» = true ∧
        e.key = (g'.definition, g'.label, 0#usize))
    (ht : TargetsRep c met.targets (UnitsOf c G))
    (hno : g.«open» = true → ∀ dd, ¬ UnitTargets c g.definition.val g.label.val dd) :
    (WfKeyTable met.members ∧ met.members.entries.val.length ≤ (G ++ [g]).length ∧
      ∀ e ∈ met.members.entries.val, ∃ g' ∈ G ++ [g], g'.«open» = true ∧
        e.key = (g'.definition, g'.label, 0#usize)) ∧
    TargetsRep c met.targets (UnitsOf c (G ++ [g])) := by
  refine ⟨⟨hmem.1, by simp; omega, fun e he => ?_⟩, ht.1, fun d bb hd => ?_⟩
  · obtain ⟨g', hg', h⟩ := hmem.2.2 e he
    exact ⟨g', List.mem_append_left _ hg', h⟩
  · rw [ht.2 d bb hd]
    unfold UnitsOf
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨g', hg', h⟩
      exact ⟨g', Or.inl hg', h⟩
    · rintro ⟨g', hg' | rfl, ho, h⟩
      · exact ⟨g', hg', ho, h⟩
      · exact absurd h (hno ho d)

/-- **The members marked and the targets after one more open `given`** that `open_units`
marked. -/
theorem marks_open {c : Ctx} {G : List eval.query.machine.GivenAt}
    {g : eval.query.machine.GivenAt} (hopen : g.«open» = true)
    {met met' : eval.query.graph.Consulted}
    (hmem : met.members.entries.val.length ≤ G.length ∧
      ∀ e ∈ met.members.entries.val, ∃ g' ∈ G, g'.«open» = true ∧
        e.key = (g'.definition, g'.label, 0#usize))
    (hw : WfKeyTable met'.members)
    (hsub : ∀ e ∈ met'.members.entries.val, e ∈ met.members.entries.val ∨
      e.key = (g.definition, g.label, 0#usize))
    (hlen : met'.members.entries.val.length ≤ met.members.entries.val.length + 1)
    (ht : TargetsRep c met'.targets
      (fun dd => UnitsOf c G dd ∨ UnitTargets c g.definition.val g.label.val dd)) :
    (WfKeyTable met'.members ∧ met'.members.entries.val.length ≤ (G ++ [g]).length ∧
      ∀ e ∈ met'.members.entries.val, ∃ g' ∈ G ++ [g], g'.«open» = true ∧
        e.key = (g'.definition, g'.label, 0#usize)) ∧
    TargetsRep c met'.targets (UnitsOf c (G ++ [g])) := by
  refine ⟨⟨hw, by simp; omega, fun e he => ?_⟩, ht.1, fun d bb hd => ?_⟩
  · rcases hsub e he with he | he
    · obtain ⟨g', hg', h⟩ := hmem.2 e he
      exact ⟨g', List.mem_append_left _ hg', h⟩
    · exact ⟨g, by simp, hopen, he⟩
  · rw [ht.2 d bb hd]
    unfold UnitsOf
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨g', hg', h⟩ | h)
      · exact ⟨g', Or.inl hg', h⟩
      · exact ⟨g, Or.inr rfl, hopen, h⟩
    · rintro ⟨g', hg' | rfl, ho, h⟩
      · exact Or.inl ⟨g', hg', ho, h⟩
      · exact Or.inr h

/-- A member marked before has its targets among those marked. -/
theorem marked_units {c : Ctx} {G : List eval.query.machine.GivenAt}
    {g : eval.query.machine.GivenAt} {met : eval.query.graph.Consulted}
    (hmem : ∀ e ∈ met.members.entries.val, ∃ g' ∈ G, g'.«open» = true ∧
        e.key = (g'.definition, g'.label, 0#usize)) :
    ∀ e ∈ met.members.entries.val, e.key = (g.definition, g.label, 0#usize) →
      ∀ dd, UnitTargets c g.definition.val g.label.val dd → UnitsOf c G dd := by
  intro e he hk dd h
  obtain ⟨g', hg', ho, hk'⟩ := hmem e he
  rw [hk] at hk'
  simp only [Prod.mk.injEq] at hk'
  obtain ⟨hd, hl, -⟩ := hk'
  exact ⟨g', hg', ho, by rw [← hd, ← hl]; exact h⟩

/-! ## `consults_rows` -/

/-- What `consults_rows` and `given_rows` give: the state after one more `given`, or a stop for the
indices with the world `W0` with other path facts. -/
def RowsOut (nodes : List ir.program.Node) (c : Ctx) (ps : List Place)
    (ends : eval.query.graph.Ends) (heap : eval.heap.Heap) (W0 : eval.query.world.World)
    (G : List eval.query.machine.GivenAt)
    (r : core.result.Result Unit eval.storage.Stop × eval.query.world.World ×
      eval.query.graph.GraphBuilder × eval.query.graph.Consulted) : Prop :=
  match r.1 with
  | .Ok _ => RowsInv nodes c ps ends heap W0 G (fun _ => False) 0 r.2.1 r.2.2.1 r.2.2.2
  | .Err s => RowsStop c s ∧ ∃ p, r.2.1 = { W0 with paths := p } ∧ WorldRep nodes c (wide c) r.2.1 heap ps

theorem kind_eq' (a b : eval.query.world.Kind) :
    eval.query.world.Kind.Insts.CoreCmpPartialEqKind.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [eval.query.world.Kind.Insts.CoreCmpPartialEqKind.eq, eval.query.world.Kind.read_discriminant]

/-- **`consults_rows`**: from the state with the own key of a `given` that stands for a place of the
world, the row keys of the value that the request supplies at its key and the targets of its site
walk when it is open, or a stop for the indices. -/
theorem consults_rows_spec {nodes : List ir.program.Node} {c : Ctx} {W0 : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hkind : W0.kind = .Widening)
    (hwf : WfHeap nodes heap) (hS : Setup c c.ann) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hcells : heap.cells.val.length ≤ heapRoom) {G : List eval.query.machine.GivenAt}
    (hGl : G.length + 1 ≤ heapRoom) (g : eval.query.machine.GivenAt)
    (hg : GivenRep c W0.ctx.request.values.val heap ps (c.widening c.ann) g)
    (ends : eval.query.graph.Ends) {W : eval.query.world.World}
    {b : eval.query.graph.GraphBuilder} {met : eval.query.graph.Consulted}
    (I : RowsInv nodes c ps ends heap W0 G (OwnOf c ps ends g) 1 W b met) :
    eval.query.graph.try_consults_rows Lemma_irEvalQueryGraphEdgeBuffer Lemma_irEvalPathsPathBuffer
      Machine.knownSlot Lemma_irEvalContextSearchBuffer Lemma_irEvalContextDimensionBuffer
      Lemma_irEvalQueryGraphUnitBuffer (Lemma_irPlanPremisesTableBuffer _) W heap b g met ends () ⦃ r =>
      RowsOut nodes c ps ends heap W0 (G ++ [g]) (r.1,r.2.1,r.2.2.1,r.2.2.2.1) ⦄ := by
  have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
  obtain ⟨p, rfl, hW⟩ := I.world
  obtain ⟨ms, m, cnt, hix, hms, hseen, hb, hcnt, hL⟩ := I.trie
  have hmk := I.members
  have hT := I.targets
  have hk : ({ W0 with paths := p } : eval.query.world.World).kind = .Widening := hkind
  obtain ⟨Φ, l, fb, hp, harg, -, hd, hl, -, hsup, hopen⟩ := hg
  subst hl
  have hctx := worldRep_ctx hW
  have hmsl : ms.length ≤ heap.cells.val.length := held_room hix.nodup hms
  have hnone : (∀ k, ¬ SuppRowAt c Φ g.label.val k) → (∀ dd, g.«open» = true →
      ¬ UnitTargets c g.definition.val g.label.val dd) →
      RowsInv nodes c ps ends heap W0 (G ++ [g]) (fun _ => False) 0 { W0 with paths := p } b met :=
    fun hno hnu => ⟨⟨p, rfl, hW⟩, trie_step hp harg hms hseen hcnt hL (suppliedOut_none hb hix hno),
      (marks_keep hmk hT fun ho dd => hnu dd ho).1, (marks_keep hmk hT fun ho dd => hnu dd ho).2⟩
  unfold eval.query.graph.try_consults_rows
  refine spec_bind (core.cmp.PartialEq.ne.trait_default.spec _ _ _ ?_) ?_
  · show eval.query.world.Kind.Insts.CoreCmpPartialEqKind.eq W0.kind .Widening ⦃ _ ⦄
    rw [hkind, kind_eq', spec_ok]
    simp
  intro bb hbb
  have hbb' : bb = false := by rw [hkind] at hbb; simpa using hbb
  subst hbb'
  simp only [massert, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, bind_ok]
  refine spec_bind (given_member hctx.1 hW.wfCtx.2.2.2.2 g.definition g.label) ?_
  intro o ho
  rw [hd] at ho
  -- the member of the `given`
  obtain ⟨D, mm, hD, hm, x, rfl⟩ | ⟨hnm, rfl⟩ : (∃ D mm, c.prog.definitions[Φ.instance.definition]? =
      some D ∧ D.member g.label.val = some mm ∧ ∃ x, o = some x) ∨
      ((∀ D, c.prog.definitions[Φ.instance.definition]? = some D → D.member g.label.val = none) ∧
        o = none) := by
    cases hDe : c.prog.definitions[Φ.instance.definition]? with
    | none => rw [hDe] at ho; exact Or.inr ⟨fun D h => (by cases h), ho⟩
    | some D =>
      rw [hDe] at ho
      dsimp only at ho
      cases hme : D.member g.label.val with
      | none =>
        rw [hme] at ho
        exact Or.inr ⟨fun D' h => (by obtain rfl := Option.some.inj h; exact hme), ho⟩
      | some mm =>
        rw [hme] at ho
        obtain ⟨x, hx, -⟩ := ho
        exact Or.inl ⟨D, mm, rfl, hme, x, hx⟩
  swap
  · -- no member: nothing more
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, spec_ok]
    show RowsInv _ _ _ _ _ _ _ _ _ _ _ _
    refine hnone (fun k hk => ?_) (fun dd _ hu => ?_)
    · obtain ⟨D, m', rv, hD', hm', -⟩ := hk
      rw [hnm D hD'] at hm'; cases hm'
    · obtain ⟨⟨D, m', dim, hD', hm', -⟩, -⟩ := hu
      rw [hd] at hD'; rw [hnm D hD'] at hm'; cases hm'
  simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  have V := RoomUnit.vEnv_of_rep hctx hW.wfCtx hrep hS.planned.hshaped
  have hmD : ∃ D m, c.prog.definitions[g.definition.val]? = some D ∧
      D.member g.label.val = some m := ⟨D, mm, by rw [hd]; exact hD, hm⟩
  have hroomk : met.members.entries.val.length + 2 ≤ Usize.max := by
    have := hmk.2.1; omega
  cases hsv : g.supplied with
  | none =>
    rw [hsv] at hsup
    have hno : ∀ k, ¬ SuppRowAt c Φ g.label.val k := fun k ⟨_, _, _, _, _, hrq, _⟩ => by
      rw [hsup] at hrq; cases hrq
    simp only [eval.query.graph.try_supplied_rows,hsv,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    rcases (Bool.eq_false_or_eq_true g.«open»).symm with hgo | hgo
    · simp only [hgo, Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact hnone hno (fun dd h => by rw [hgo] at h; cases h)
    · simp only [hgo, ↓reduceIte]
      refine spec_bind (open_units_spec V g hmD met hmk.1 hroomk hT (marked_units hmk.2.2)) ?_
      rintro ⟨r1, met1, ⟨⟩⟩ ⟨hpaths, hw1, hsub, -, -, hlen, hr⟩
      have hmo := marks_open (c := c) hgo ⟨hmk.2.1, hmk.2.2⟩ hw1 hsub hlen
      cases r1 with
      | Ok u =>
        simp only [uncurry, bind_ok, spec_ok]
        show RowsInv _ _ _ _ _ _ _ _ _ _ _ _
        refine ⟨⟨p, rfl, hW⟩, ?_, (hmo hr).1, (hmo hr).2⟩
        rw [hpaths]
        exact trie_step hp harg hms hseen hcnt hL (suppliedOut_none hb hix hno)
      | Err s =>
        simp only [uncurry, bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
        exact ⟨hr, p, rfl, hW⟩
  | some rv =>
    rw [hsv] at hsup
    obtain ⟨RV, hreq, hRV⟩ := hsup
    refine spec_bind (try_supplied_rows_spec hW hwf hS hrep hδ hcells g hp hD hm rv hsv hreq hRV hb
      (by omega) met.paths hix hms ends) ?_
    rintro ⟨r, W1, b3, pi, ⟨⟩⟩ ⟨⟨p1, hW1e, hW1⟩, hout⟩
    simp only at hW1e hout
    subst hW1e
    simp only [uncurry]
    cases r with
    | Err s =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
      exact ⟨hout, p1, rfl, hW1⟩
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have hts := trie_step hp harg hms hseen hcnt hL hout
      rcases (Bool.eq_false_or_eq_true g.«open»).symm with hgo | hgo
      · simp only [hgo, Bool.false_eq_true, ↓reduceIte, spec_ok]
        show RowsInv _ _ _ _ _ _ _ _ _ _ _ _
        have hmk' := marks_keep (g := g) hmk hT (fun h => by rw [hgo] at h; cases h)
        exact ⟨⟨p1, rfl, hW1⟩, hts, hmk'.1, hmk'.2⟩
      · simp only [hgo, ↓reduceIte]
        refine spec_bind (open_units_spec V g hmD { met with paths := pi } hmk.1 hroomk hT
          (marked_units hmk.2.2)) ?_
        rintro ⟨r1, met1, ⟨⟩⟩ ⟨hpaths, hw1, hsub, -, -, hlen, hr⟩
        have hmo := marks_open (c := c) (met := met) hgo ⟨hmk.2.1, hmk.2.2⟩ hw1 hsub hlen
        cases r1 with
        | Ok u =>
          simp only [uncurry, bind_ok, spec_ok]
          show RowsInv _ _ _ _ _ _ _ _ _ _ _ _
          refine ⟨⟨p1, rfl, hW1⟩, ?_, (hmo hr).1, (hmo hr).2⟩
          rw [hpaths]
          exact hts
        | Err s =>
          simp only [uncurry, bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
          exact ⟨hr, p1, rfl, hW1⟩

/-! ## `given_rows` and the loop -/

/-- **`given_rows`**: from the state after the `given`s of `G`, the state after one more that stands
for a place of the world, or a stop for the indices. -/
theorem given_rows_spec {nodes : List ir.program.Node} {c : Ctx} {W0 : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hkind : W0.kind = .Widening)
    (hwf : WfHeap nodes heap) (hS : Setup c c.ann) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hcells : heap.cells.val.length ≤ heapRoom) {G : List eval.query.machine.GivenAt}
    (hGl : G.length + 1 ≤ heapRoom) (g : eval.query.machine.GivenAt)
    (hg : GivenRep c W0.ctx.request.values.val heap ps (c.widening c.ann) g)
    (ends : eval.query.graph.Ends) {W : eval.query.world.World}
    {b : eval.query.graph.GraphBuilder} {met : eval.query.graph.Consulted}
    (I : RowsInv nodes c ps ends heap W0 G (fun _ => False) 0 W b met) :
    eval.query.graph.try_given_rows Lemma_irEvalQueryGraphEdgeBuffer Lemma_irEvalPathsPathBuffer
      Machine.knownSlot Lemma_irEvalContextSearchBuffer Lemma_irEvalContextDimensionBuffer
      Lemma_irEvalQueryGraphUnitBuffer (Lemma_irPlanPremisesTableBuffer _) W heap b g met ends () ⦃ r =>
      RowsOut nodes c ps ends heap W0 (G ++ [g]) (r.1,r.2.1,r.2.2.1,r.2.2.2.1) ⦄ := by
  have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
  obtain ⟨p, rfl, hW⟩ := I.world
  obtain ⟨ms, m, cnt, hix, hms, hseen, hb, hcnt, hL⟩ := I.trie
  have hk : ({ W0 with paths := p } : eval.query.world.World).kind = .Widening := hkind
  obtain ⟨Φ, l, fb, hp, harg, hpath, hd, hl, hrest⟩ := hg
  have hmsl : ms.length ≤ heap.cells.val.length := held_room hix.nodup hms
  unfold eval.query.graph.try_given_rows
  refine spec_bind (own_end_spec hW hwf hS g hpath ends) ?_
  rintro ⟨r, W1, ⟨⟩⟩ ⟨⟨b1,eq,hb1⟩, p1, hW1e, hW1⟩
  change r = .Ok b1 at eq
  subst r
  simp only at hW1e
  subst hW1e
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  have hown : ∀ k, OwnOf c ps ends g k ↔ b1 = true ∧
      Key.Matches (Φ.instance.path ++ [Segment.label g.label.val]) k := by
    intro k
    rw [ownOf_at hp harg k, hb1]
    unfold OwnAt Frame.keyOf
    rw [hl]
    exact and_comm
  have hg' : GivenRep c W0.ctx.request.values.val heap ps (c.widening c.ann) g :=
    ⟨Φ, l, fb, hp, harg, hpath, hd, hl, hrest⟩
  have hI : ∀ b2 m2 cnt2, TrieRep heap b2 m2 cnt2 → cnt2 ≤ 2 * G.length + 1 + ms.length →
      (∀ k, EndLang heap b2 m2 k ↔ (∃ g' ∈ G, GivenRows c ps ends g' k) ∨
        OwnOf c ps ends g k) →
      eval.query.graph.try_consults_rows Lemma_irEvalQueryGraphEdgeBuffer Lemma_irEvalPathsPathBuffer
      Machine.knownSlot Lemma_irEvalContextSearchBuffer Lemma_irEvalContextDimensionBuffer
      Lemma_irEvalQueryGraphUnitBuffer (Lemma_irPlanPremisesTableBuffer _) { W0 with paths := p1 } heap b2 g met ends () ⦃ r =>
        RowsOut nodes c ps ends heap W0 (G ++ [g]) (r.1,r.2.1,r.2.2.1,r.2.2.2.1) ⦄ :=
    fun b2 m2 cnt2 hb2 hc2 hL2 => consults_rows_spec hkind hwf hS hrep hδ hcells hGl g hg' ends
      ⟨⟨p1, rfl, hW1⟩, ⟨ms, m2, cnt2, hix, hms, hseen, hb2, hc2, hL2⟩, I.members, I.targets⟩
  cases b1 with
  | true =>
    simp only [↓reduceIte]
    obtain ⟨b2,step,m2,_,hb2,hL2⟩ := spec_imp_exists (end_given_spec hwf hb g hpath (by omega))
    have run := direct_unit_result
      (call := eval.query.graph.GraphBuilder.try_chain_part directEdges
        Lemma_irEvalPathsPathBuffer b heap g.instance (.Label g.label) ()) step
    simp only [run,uncurry,bind_ok]
    refine hI b2 m2 (cnt + 1) hb2 (by omega) fun k => ?_
    rw [hL2 k, hL k, hown k]
    simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine hI b m cnt hb (by omega) fun k => ?_
    rw [hL k, hown k]
    simp

/-- **`givens_rows`**: from the state of no `given`, the state after all `given`s of the closure
that stand for places of the world, or a stop for the indices. -/
theorem givens_rows_spec {nodes : List ir.program.Node} {c : Ctx} {W0 : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hkind : W0.kind = .Widening)
    (hwf : WfHeap nodes heap) (hS : Setup c c.ann) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hcells : heap.cells.val.length ≤ heapRoom) (closed : eval.query.machine.Closed)
    (hgl : closed.givens.val.length ≤ heapRoom)
    (hgs : ∀ g ∈ closed.givens.val,
      GivenRep c W0.ctx.request.values.val heap ps (c.widening c.ann) g)
    (ends : eval.query.graph.Ends) {W : eval.query.world.World}
    {b : eval.query.graph.GraphBuilder} {met : eval.query.graph.Consulted}
    (I : RowsInv nodes c ps ends heap W0 [] (fun _ => False) 0 W b met) :
    eval.query.graph.try_givens_rows Lemma_irEvalQueryGraphEdgeBuffer Lemma_irEvalPathsPathBuffer
      Machine.knownSlot Lemma_irEvalContextSearchBuffer Lemma_irEvalContextDimensionBuffer
      Lemma_irEvalQueryGraphUnitBuffer (Lemma_irPlanPremisesTableBuffer _) W heap b closed met ends () ⦃ r =>
      RowsOut nodes c ps ends heap W0 closed.givens.val (r.1,r.2.1,r.2.2.1,r.2.2.2.1) ⦄ := by
  unfold eval.query.graph.try_givens_rows eval.query.graph.try_givens_rows_loop
    eval.query.graph.try_givens_rows_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.world.World × eval.query.graph.GraphBuilder ×
      eval.query.graph.Consulted × Unit × Usize) => closed.givens.val.length - q.2.2.2.2.val)
    (inv := fun q => q.2.2.2.2.val ≤ closed.givens.val.length ∧
      RowsInv nodes c ps ends heap W0 (closed.givens.val.take q.2.2.2.2.val) (fun _ => False) 0
        q.1 q.2.1 q.2.2.1)
  · rintro ⟨W1, b1, met1, ⟨⟩, i⟩ ⟨hi, I1⟩
    dsimp only at hi I1 ⊢
    by_cases hin : i.val < closed.givens.val.length
    · have hin' : i < alloc.vec.Vec.len closed.givens := by
        simpa using hin
      simp only [hin', ↓reduceIte]
      have hgi : closed.givens.val[i.val]? = some closed.givens.val[i.val] :=
        List.getElem?_eq_getElem hin
      rw [vec_index_ok hgi, bind_ok]
      have htake : closed.givens.val.take (i.val + 1) =
          closed.givens.val.take i.val ++ [closed.givens.val[i.val]] := by
        rw [List.take_add_one, hgi]; rfl
      refine spec_bind (given_rows_spec hkind hwf hS hrep hδ hcells
        (by simp; omega) _ (hgs _ (List.getElem_mem hin)) ends I1) ?_
      rintro ⟨r, W2, b2, met2, ⟨⟩⟩ hr
      unfold RowsOut at hr
      simp only at hr
      simp only [uncurry]
      cases r with
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨i2, hi2e, hi2⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
        simp only [hi2e, bind_ok, spec_ok]
        replace hi2 : i2.val = i.val + 1 := by rw [hi2]; simp
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hi2, htake]
        exact hr
      | Err s =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
        exact hr
    · have hin' : ¬ i < alloc.vec.Vec.len closed.givens := by
        simpa using hin
      simp only [hin', ↓reduceIte, spec_ok]
      have hie : i.val = closed.givens.val.length := by omega
      rw [hie, List.take_length] at I1
      exact I1
  · exact ⟨by simp, by simpa using I⟩

end Lemma.Link.QueryGraph
