module
public import Proofs.Query.GraphRowKeys
public import Proofs.Query.KnownSem
public import Proofs.Query.SiteWalk
public import Proofs.Query.WorldRep
public import Proofs.Query.RustWorldGlobalUnits
public import Proofs.Query.RustWorldGlobalLeads
public import Proofs.Steps.GivenCtxAgree
public import Proofs.Machine.KnownValue
public import Proofs.Machine.TreeRoom

/-! What `engine/src/core/eval/query/graph.rs` reads of a `given` met for the reach and the known
keys: whether a key or the own key of a `given` is of a member with a fallback (`key_of_fallback`,
`own_fallback`), whether the value that the request supplies has the shape of the member
(`World::shape`), and the row keys and the units that `consults_rows` adds. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraph

open Lemma.Ir Lemma.Ir.Closure Lemma.Link Lemma.Link.HeapSpec

/-! ## The context and the world -/

/-- The context of a world that stands for `c` is what the lookups of the paths need. -/
theorem ctxAgree_of {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hctx : CtxRep ctx heap c) (hwc : WfCtx ctx heap) (hS : Setup c c.ann) :
    Encode.CtxAgree ctx c.prog c.ann :=
  ⟨hctx.1, hwc.2.2.2.2, hS.planned.hshaped, hS.planned.hscope.1, Encode.partsBelow_of_wf hwc.1.1⟩

/-- What the functions of the facts of paths read, of a world that stands for `c`. -/
theorem pEnv_of {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} (hw : WfHeap nodes heap) (hctx : CtxRep ctx heap c) (hwc : WfCtx ctx heap)
    (hS : Setup c c.ann) : PathsSpec.PEnv nodes ctx heap c :=
  ⟨hw, ctxAgree_of hctx hwc hS, hctx.2.2.1⟩

/-- The world with other facts of paths that keep the invariant of the facts. -/
theorem worldRep_paths {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hW : WorldRep nodes c (wide c) W heap ps)
    {p1 : eval.paths.Paths}
    (h : ∃ pps, PathsSpec.PathsInv W.ctx heap c p1 pps) :
    WorldRep nodes c (wide c) { W with paths := p1 } heap ps := by
  refine { hW with paths := ?_ }
  show ∃ pps, PathsSpec.PathsInv W.ctx heap (wide c).ctx p1 pps
  exact h

/-- The facts of the paths of a world that stands for `c`, in the world of the requests that widen
the request. -/
theorem worldRep_pathsInv {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hW : WorldRep nodes c (wide c) W heap ps) :
    ∃ pps, PathsSpec.PathsInv W.ctx heap c W.paths pps := by
  have h := hW.paths
  exact h

theorem worldRep_ctx {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hW : WorldRep nodes c (wide c) W heap ps) :
    CtxRep W.ctx heap c := by
  have h := hW.ctx
  exact h

/-! ## Members with a fallback -/

/-- A key that does not end in a label is of no member with a fallback. -/
theorem not_keyOfFallback {c : Ctx} {q : Key} {g : Segment} (hg : ∀ l, g ≠ .label l) :
    ¬ c.evidence.KeyOfFallback c.prog (q ++ [g]) := by
  rintro ⟨p, l, d, D, m, e, hk', -⟩
  obtain ⟨-, h2⟩ := List.append_inj' hk' rfl
  simp only [List.cons.injEq, and_true] at h2
  exact hg l h2

/-- The site of a key without the position `0` from the facts of its path. -/
theorem site_of_facts {c : Ctx} {heap : eval.heap.Heap} {f : eval.paths.PathFacts} {k : Key}
    (hf : PathsSpec.FactsRep c heap f k) :
    match f.site with
    | none => ∀ d, c.evidence.site (Key.one k) ≠ some d
    | some d => c.evidence.site (Key.one k) = some d.val := by
  have hs := hf.site
  cases h : f.site with
  | none =>
    rw [h] at hs
    intro d hd
    exact hs d ((PathsSpec.site_eq_run c _ d).mp hd)
  | some d =>
    rw [h] at hs
    exact (PathsSpec.site_eq_run c _ d.val).mpr hs

/-- **`key_of_fallback`** of a key without the position `0`: whether it is of a member with a
fallback (`Evidence.KeyOfFallback`); the facts of the paths grow. -/
theorem key_of_fallback_spec {nodes : List ir.program.Node} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {c : Ctx} (E : PathsSpec.PEnv nodes ctx heap c)
    {paths : eval.paths.Paths} {ps : List Usize} (I : PathsSpec.PathsInv ctx heap c paths ps)
    (key : Usize) {κ : Key} (hk : PathRep heap key.val κ) (hz : Segment.position 0 ∉ κ) :
    eval.query.graph.key_of_fallback ctx heap paths key ⦃ r =>
      (r.1 = true ↔ c.evidence.KeyOfFallback c.prog κ) ∧
        ∃ ps', PathsSpec.PathsInv ctx heap c r.2 ps' ∧ ps ⊆ ps' ⦄ := by
  unfold eval.query.graph.key_of_fallback eval.query.graph.try_key_of_fallback
  have hsame : ∃ ps', PathsSpec.PathsInv ctx heap c paths ps' ∧ ps ⊆ ps' :=
    ⟨ps, I, fun _ h => h⟩
  generalize hkv : key.val = kv at hk
  cases hk with
  | nil h0 =>
    rw [← hkv] at h0
    simp only [vec_index_ok h0,bind_ok,uncurry,plan.types.copied,spec_ok]
    refine ⟨?_, hsame⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨p, l, d, D, m, e, hk', -⟩
    simp at hk'
  | @push _ before s κ' g h1 hp hs =>
    rw [← hkv] at h1
    simp only [vec_index_ok h1,bind_ok]
    cases s with
    | Label l =>
      cases g with
      | label l' =>
        have hl : l.val = l' := hs.1
        subst hl
        have hz' : Segment.position 0 ∉ κ' := fun h => hz (List.mem_append_left _ h)
        obtain ⟨⟨pf, paths1⟩,atCall,hf,ps',hI',hsub,-⟩ :=
          spec_imp_exists (PathsSpec.at_spec E I before κ' hp)
        unfold eval.paths.Paths.at at atCall
        obtain ⟨⟨z,ps1,⟨⟩⟩,call,eq⟩ := (bind_eq_ok ..).mp atCall
        cases z <;> simp [uncurry] at eq
        obtain ⟨eq1,eq2⟩ := eq
        subst ps1
        rename_i val
        subst val
        simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
        have hsite := site_of_facts hf
        rw [Key.one_of_not_mem hz'] at hsite
        rw [keyOfFallback_snoc]
        cases hpf : pf.site with
        | none =>
          rw [hpf] at hsite
          simp only [spec_ok,uncurry,bind_ok,plan.types.copied]
          refine ⟨?_, ps', hI', hsub⟩
          simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
          intro d hd
          exact absurd hd (hsite d)
        | some d =>
          rw [hpf] at hsite
          simp only
          obtain ⟨b,run,hb⟩ := spec_imp_exists (has_fallback_spec E.agree.prog E.agree.tables d l)
          simp only [run,uncurry,plan.types.copied,bind_ok,spec_ok]
          refine ⟨?_, ps', hI', hsub⟩
          rw [hb]
          constructor
          · intro h
            exact ⟨d.val, hsite, h⟩
          · rintro ⟨d', hd', h⟩
            rw [hsite] at hd'
            obtain rfl := Option.some.inj hd'
            exact h
      | application n => exact hs.elim
      | position j => exact hs.elim
    | Application u =>
      simp only [uncurry,bind_ok,plan.types.copied,spec_ok]
      refine ⟨?_, hsame⟩
      simp only [Bool.false_eq_true, false_iff]
      cases g with
      | application n => exact not_keyOfFallback (by intro l h; cases h)
      | label l => exact hs.elim
      | position j => exact hs.elim
    | Position u =>
      simp only [uncurry,bind_ok,plan.types.copied,spec_ok]
      refine ⟨?_, hsame⟩
      simp only [Bool.false_eq_true, false_iff]
      cases g with
      | position j => exact not_keyOfFallback (by intro l h; cases h)
      | label l => exact hs.elim
      | application n => exact hs.elim

/-- **`World::facts`**: the facts of a path; the world gets path facts only. -/
theorem world_facts_spec {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hW : WorldRep nodes c (wide c) W heap ps)
    (hwf : WfHeap nodes heap) (hS : Setup c c.ann)
    (path : Usize) {k : Key} (hk : PathRep heap path.val k) :
    eval.query.world.World.facts W heap path ⦃ r => PathsSpec.FactsRep c heap r.1 k ∧
      ∃ p1, r.2 = { W with paths := p1 } ∧ WorldRep nodes c (wide c) { W with paths := p1 } heap ps ⦄ := by
  have E := pEnv_of hwf (worldRep_ctx hW) hW.wfCtx hS
  obtain ⟨pps, I⟩ := worldRep_pathsInv hW
  unfold eval.query.world.World.facts
  refine spec_bind (PathsSpec.at_spec E I path k hk) ?_
  rintro ⟨pf, p1⟩ ⟨hf, ps', hI', -, -⟩
  show (ok (pf, { W with paths := p1 }) : Result _) ⦃ _ ⦄
  rw [spec_ok]
  exact ⟨hf, p1, rfl, worldRep_paths hW ⟨ps', hI'⟩⟩

open plan.occurrences.Direct.Insts

/-- **`own_end`**: whether the own key of a `given` at the instance of a path ends a chain: with
`Ends::All` always, with `Ends::Fallback` when the member of the site of the path has a fallback; the
world gets path facts only. -/
theorem own_end_spec {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hW : WorldRep nodes c (wide c) W heap ps)
    (hwf : WfHeap nodes heap) (hS : Setup c c.ann)
    (g : eval.query.machine.GivenAt) {k : Key} (hk : PathRep heap g.«instance».val k)
    (ends : eval.query.graph.Ends) :
    eval.query.graph.try_own_end Lemma_irEvalPathsPathBuffer W heap g ends () ⦃ r =>
      (∃ yes, r.1 = .Ok yes ∧ (yes = true ↔ ends = .All ∨ ∃ d, c.evidence.site (Key.one k) = some d ∧
        HasFallback c.prog d g.label.val)) ∧
      ∃ p1, r.2.1 = { W with paths := p1 } ∧ WorldRep nodes c (wide c) { W with paths := p1 } heap ps ⦄ := by
  have E := pEnv_of hwf (worldRep_ctx hW) hW.wfCtx hS
  obtain ⟨pps,I⟩ := worldRep_pathsInv hW
  unfold eval.query.graph.try_own_end
  refine spec_bind (PathsSpec.read_path_spec PathsSpec.directPaths heap.cells.property
    (state := ()) trivial E I g.instance k hk) ?_
  rintro ⟨r,p1,⟨⟩⟩ hr
  cases r
  case Err => exact False.elim hr
  case Ok pf =>
  obtain ⟨hf,_,I1,_,_⟩ := hr.2.2
  have hW1 := worldRep_paths hW ⟨_,I1⟩
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  have hsite := site_of_facts hf
  have hend : ∀ fb : Bool, (fb = true ↔ ∃ d, c.evidence.site (Key.one k) = some d ∧
      HasFallback c.prog d g.label.val) →
      (do
        let b ← eval.query.graph.Ends.Insts.CoreCmpPartialEqEnds.eq ends eval.query.graph.Ends.All
        if b = true then ok ((.Ok true : core.result.Result Bool eval.storage.Stop), ({ W with paths := p1 } : eval.query.world.World), ())
        else ok (core.result.Result.Ok fb, ({ W with paths := p1 } : eval.query.world.World), ())) ⦃ r =>
      (∃ yes, r.1 = .Ok yes ∧ (yes = true ↔ ends = .All ∨ ∃ d, c.evidence.site (Key.one k) = some d ∧
        HasFallback c.prog d g.label.val)) ∧
      ∃ p2, r.2.1 = { W with paths := p2 } ∧ WorldRep nodes c (wide c) { W with paths := p2 } heap ps ⦄ := by
    intro fb hfbe
    rw [ends_eq_all', bind_ok]
    cases ends with
    | All =>
      simp only [isAllE, ↓reduceIte, spec_ok, true_or, iff_true]
      exact ⟨⟨true,rfl,rfl⟩, p1, rfl, hW1⟩
    | Fallback =>
      simp only [isAllE, Bool.false_eq_true, ↓reduceIte, spec_ok, reduceCtorEq, false_or]
      exact ⟨⟨fb,rfl,hfbe⟩, p1, rfl, hW1⟩
  cases hpf : pf.site with
  | none =>
    rw [hpf] at hsite
    simp only [bind_ok]
    refine hend false ?_
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro d hd
    exact absurd hd (hsite d)
  | some d =>
    rw [hpf] at hsite
    obtain ⟨x, hx, hxb⟩ := spec_imp_exists (has_fallback_spec E.agree.prog E.agree.tables d g.label)
    simp only [hx, bind_ok]
    refine hend x ?_
    rw [hxb]
    constructor
    · intro h
      exact ⟨d.val, hsite, h⟩
    · rintro ⟨d', hd', h⟩
      rw [hsite] at hd'
      obtain rfl := Option.some.inj hd'
      exact h

/-! ## The shape of a supplied value -/

open Lemma.Link.PathsSpec (PEnv PathsInv)

/-- **`World::known_paths`**: every path that the value names and only those, each with its facts,
or a stop for the indices; the world gets path facts only. -/
theorem known_paths_direct {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {pps : List Usize} (E : PEnv nodes W.ctx heap c)
    (I : PathsInv W.ctx heap c W.paths pps)
    (hcells : heap.cells.val.length < Usize.max) {rv : Usize} {RV : ReqVal}
    (hRV : ReqValRep W.ctx.request.values.val heap rv.val RV) :
    eval.query.world.World.known_paths Lemma_irEvalPathsPathBuffer Machine.knownSlot
      Machine.amountDirect Lemma_irEvalContextSearchBuffer W heap rv () ⦃ r =>
      (match r.1 with
        | .Ok kn => Machine.KnownNamed c heap kn RV ∧
            (∀ kp ∈ kn.paths.val, ∃ k ∈ RV.pathsRead, PathRep heap kp.path.val k ∧
              ClassRep c heap kp.class k) ∧ ReqStepRoom RV
        | .Err s => s = .Index ∧ stepRoom < RV.cost ∧
            W.ctx.request.tree_room rv = ok (.Err s)) ∧
      ∃ p1, r.2.1 = { W with paths := p1 } ∧ ∃ pps, PathsInv W.ctx heap c p1 pps ⦄ := by
  unfold eval.query.world.World.known_paths
  obtain ⟨⟨decision, ⟨⟩⟩,run,hr⟩ := spec_imp_exists (Machine.tree_walk_spec hRV)
  rw [run,bind_ok]
  cases decision
  all_goals simp only [uncurry]
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      Lemma.Link.WorldId.from_err, spec_ok]
    refine ⟨⟨hr.1, hr.2, ?_⟩, W.paths, rfl, pps, I⟩
    unfold eval.request.Request.tree_room
    rw [run, bind_ok]
    rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨kn0, hnew, B0⟩ := Machine.KnownBase.new (c := c) (heap := heap)
  rw [hnew, bind_ok]
  unfold eval.paths.Paths.know_value
  obtain ⟨am, ys, hame, ham, hys⟩ := Machine.try_amounts_ok hRV hr
  simp only [hame, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_bind (Machine.try_know_amounts_spec Machine.plainKnown (state := ()) trivial
    E I B0 hcells hcells am ys ham) ?_
  rintro ⟨r, p, kn1, ⟨⟩⟩ post
  cases r with
  | Err => exact False.elim post
  | Ok =>
    obtain ⟨ps', hI', -, hkn⟩ := post.2.2
    simp only [uncurry, bind_ok, spec_ok]
    obtain ⟨qk, B1, -, hin, hof⟩ := hkn.base hcells B0
    have hids := Machine.amountIds_flat ham
    have paths : ys.flatMap amountPaths = RV.pathsRead := by
      rw [← Machine.factorsRead_paths, ← hys, List.map_flatMap]
      simp only [Machine.amountFactors_paths]
    rw [paths] at hids
    refine ⟨⟨B1.named fun k hk => ?_, fun kp hmem => ?_, hr⟩, p, rfl, ps', hI'⟩
    · obtain ⟨q, hq, hp⟩ := Lemma.Ir.FFold.forall₂_right_mem hids hk
      exact ⟨q, hin q hq, hp⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
      have hlt : i < qk.length := by
        rw [← B1.len]; exact (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨hpath, -, -, key, f, hkey, hf, hc, -⟩ :=
        B1.ent i _ kp (List.getElem?_eq_getElem hlt) hi
      have hq : qk[i] ∈ am.val.flatMap (Machine.amountIds W.ctx.request.values.val) := by
        rcases hof _ (List.getElem_mem hlt) with h | h
        · cases h
        · exact h
      obtain ⟨k, hk, hp⟩ := Lemma.Link.QuerySearch.forall₂_mem_left hids hq
      obtain rfl := Lists.pathFun hkey _ hp
      exact ⟨key, hk, by rw [hpath]; exact hkey, by rw [hc]; exact hf.cls⟩

/-- **`World::known_paths`**: the paths that a value names that the request makes, each with its
facts, or it stops for the indices when the value has no room to be walked; the world gets path
facts only. -/
theorem known_paths_spec {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hW : WorldRep nodes c (wide c) W heap ps)
    (hwf : WfHeap nodes heap) (hS : Setup c c.ann)
    (hcells : heap.cells.val.length < Usize.max) {rv : Usize} {RV : ReqVal}
    (hRV : ReqValRep W.ctx.request.values.val heap rv.val RV) :
    eval.query.world.World.known_paths Lemma_irEvalPathsPathBuffer Machine.knownSlot
      Machine.amountDirect Lemma_irEvalContextSearchBuffer W heap rv () ⦃ r =>
      (match r.1 with
        | .Ok kn => Machine.KnownNamed c heap kn RV
        | .Err s => s = .Index ∧ stepRoom < RV.cost) ∧
      ∃ p1, r.2.1 = { W with paths := p1 } ∧ WorldRep nodes c (wide c) { W with paths := p1 } heap ps ⦄ := by
  have E := pEnv_of hwf (worldRep_ctx hW) hW.wfCtx hS
  obtain ⟨pps, I⟩ := worldRep_pathsInv hW
  refine spec_mono (known_paths_direct E I hcells hRV) ?_
  rintro ⟨r, W1, ⟨⟩⟩ ⟨hr, p1, eq, hp⟩
  refine ⟨?_, p1, eq, worldRep_paths hW hp⟩
  cases r with
  | Ok => exact hr.1
  | Err => exact ⟨hr.1, hr.2.1⟩

/-- What a rule of the machine reads of the context (`StepEnvCore`), with the empty memo, of a
world that stands for `c`. -/
theorem stepEnvCore_world {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hW : WorldRep nodes c (wide c) W heap ps)
    (hS : Setup c c.ann) (hin : StepInput c) (hδ : c.δ = δRust) :
    ∃ memo, StepEnvCore W.ctx heap c memo [] := by
  obtain ⟨memo, -, hm0, hmi⟩ := spec_imp_exists MemoSpec.new_spec
  exact ⟨memo, worldRep_ctx hW, hW.wfCtx, hin, hδ, hS,
    ⟨by rw [hm0]; exact .nil, hmi⟩, by simp [MemoOk]⟩

/-- **`World::try_shape`**: whether the value that the request supplies has the shape of the member
`l` of the instance of a frame (`Shape`), or it stops for the indices when the value has no room to
be walked; the world gets path facts only. -/
theorem world_shape_spec {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hW : WorldRep nodes c (wide c) W heap ps)
    (hwf : WfHeap nodes heap) (hS : Setup c c.ann)
    (hin : StepInput c) (hδ : c.δ = δRust) (hcells : heap.cells.val.length < Usize.max)
    {frame l rv : Usize} {Φ : Frame} {D : Definition} {m : MemberDecl}
    (hf : FrameRep W.ctx.program.exprs.nodes.val heap frame.val Φ)
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l.val = some m)
    {RV : ReqVal} (hRV : ReqValRep W.ctx.request.values.val heap rv.val RV) (hnamed : RV.Named) :
    eval.query.world.World.try_shape Lemma_irEvalPathsPathBuffer Machine.knownSlot
      Machine.amountDirect Lemma_irEvalContextSearchBuffer Lemma_irEvalContextDimensionBuffer
      W heap frame l rv () ⦃ r =>
      (match r.1 with
        | .Ok b => (b = true ↔ Shape c Φ.instance.definition l.val m.ty RV)
        | .Err s => s = .Index ∧ stepRoom < RV.cost) ∧
      ∃ p1, r.2.1 = { W with paths := p1 } ∧ WorldRep nodes c (wide c) { W with paths := p1 } heap ps ⦄ := by
  obtain ⟨memo, hE⟩ := stepEnvCore_world hW hS hin hδ
  unfold eval.query.world.World.try_shape
  refine spec_bind (known_paths_spec hW hwf hS hcells hRV) ?_
  rintro ⟨r, W1, ⟨⟩⟩ ⟨hr, p1, hW1e, hW1⟩
  simp only at hW1e
  subst hW1e
  simp only [uncurry]
  cases r with
  | Err s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
    exact ⟨hr, p1, rfl, hW1⟩
  | Ok kn =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨src,raw,b,hbe,atValue,_,_,inspect,hiff⟩ := Machine.shape_of_member_checked hE hf rfl hD hm hRV hnamed
      (hr.rep (nodes := W.ctx.program.exprs.nodes.val) (M := Memo.ofEntries []) (F := False) id)
    simp only [hbe,vec_index_ok atValue,inspect.direct,bind_ok,uncurry,spec_ok]
    exact ⟨hiff, p1, rfl, hW1⟩

end Lemma.Link.QueryGraph
