module

public import Proofs.Query.RustSearchTotalWit
public import Proofs.Query.MetMemo
public import Proofs.QueryRankWorldPathInv
public import Proofs.Machine.NamedProof
public import Proofs.Machine.StepCost
public import Proofs.Machine.TypedFacts
public import Proofs.StepRefinesAll
public import Proofs.Steps.CursorFinal
public import Proofs.CommonRust

/-! **`paths::follow_alone`**: following the paths that a supplied value names, without an answer.
Every place on a path that is followed is an application or a `given` that the request gives rows
(`MetPlace`), whose rule gives one outcome from every memo, reading nothing. So the entries met are
what every answer has at their places, and what is known of the paths is what the rule of the
`given` needs in a memo that has them (`KnownRep`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Follow

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.Lists Lemma.Machine
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.QueryDepthW.TS

variable {w : Late.World} {A : Annotations}

/-! ## The paths that a value names -/

theorem amount_names {rv : ReqVal} {k : Key} (h : k ∈ amountPaths rv) :
    ∃ f, rv.Names f ∧ f.1 = k := by
  cases rv <;> simp only [amountPaths, List.not_mem_nil] at h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
  exact ⟨f, .amount hf, rfl⟩

theorem item_names {rv : ReqVal} {k : Key} (h : k ∈ itemPaths rv) :
    ∃ f, rv.Names f ∧ f.1 = k := by
  unfold itemPaths at h
  split at h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨f, hf, he⟩ := amount_names h
      exact ⟨f, .rangeLo hf, he⟩
    · obtain ⟨f, hf, he⟩ := amount_names h
      exact ⟨f, .rangeHi hf, he⟩
  · exact amount_names h

/-- A path that reading a value reads is that of a unit that the value names. -/
theorem read_names {rv : ReqVal} {k : Key} (h : k ∈ rv.pathsRead) : ∃ f, rv.Names f ∧ f.1 = k := by
  unfold ReqVal.pathsRead at h
  split at h
  · obtain ⟨x, hx, hk⟩ := List.mem_flatMap.mp h
    obtain ⟨f, hf, he⟩ := item_names hk
    exact ⟨f, .item hx hf, he⟩
  · exact item_names h

/-! ## The places on a path that the request makes -/

theorem MetPlace.walk {c : Ctx} {ρ : Place} (h : MetPlace c ρ) : WalkPlace c ρ := by
  rcases h with h | ⟨l, fb, he, hb, hr, D, m, hD, hm, hme, hT⟩
  · exact .inl h
  · exact .inr ⟨l, fb, he, hb, .inl hr, D, m, hD, hm, hme, fun _ => hT⟩

/-- The reads of an instance at a path have a value in its memo. -/
theorem instanceAt_vals {c : Ctx} {M : Memo} {K : Key} {I : Instance} {rs : List Place}
    (h : InstanceAt c M K I rs) : ∀ r ∈ rs, ∃ v, M r = some (.val v) := by
  induction h with
  | root => simp
  | app _ _ hm _ _ ih =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ih r hr
    · rw [List.mem_singleton.mp hr]; exact ⟨_, hm⟩
  | row _ _ _ hm _ hf _ _ ih =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact ih r hr
      · rw [List.mem_singleton.mp hr]; exact ⟨_, hm⟩
    · cases hf with
      | ready => cases hr
      | pending h => rw [List.mem_singleton.mp hr]; exact ⟨_, h⟩

/-- **The places read to find the instance at a path that the request makes to a site** are an
application or a list of rows that the request gives. -/
theorem instanceAt_met (H : RHyp w A) {M : Memo} {K : Key} {I : Instance} {rs : List Place}
    (h : InstanceAt w.ctx M K I rs) : RKMemo w A M rs → w.ctx.PathMade K →
      ∀ d, w.ctx.evidence.site K = some d → ∀ r ∈ rs, MetPlace w.ctx r := by
  induction h with
  | root => intro _ _ _ _ r hr; cases hr
  | @app q p i j n l e rs hi he hm hp hq ih =>
    intro hM hmade d hs
    subst hq
    obtain ⟨d0, l', args, hs0, hap⟩ := FramesSitedProof.site_app_inv (Ctx.sitesRight w.ctx) hs
    have hmade' : w.ctx.PathMade p := fun q' l2 j2 rest e2 =>
      hmade q' l2 j2 (rest ++ [.application n]) (by rw [e2]; simp)
    have hMi := RKP.memo_sub hM fun x hx => List.mem_append_left _ hx
    obtain ⟨-, hdi, -, -⟩ := RKP.instanceAt_good H hi hMi hmade' d0 hs0
    rw [← hdi, he] at hap
    simp only [Option.some.injEq, Prod.mk.injEq] at hap
    obtain ⟨rfl, rfl⟩ := hap
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ih hMi hmade' d0 hs0 r hr
    · rw [List.mem_singleton.mp hr]; exact .inl ⟨_, _, _, rfl⟩
  | @row q p i r l k D m ts t rs rt hi hD hmm hm ht hf hp hq ih =>
    intro hM hmade d hs
    subst hq
    obtain ⟨d0, D', m', hs0, hD', hm', hg, hty⟩ := Site.inv_row ((Ctx.sitesRight w.ctx _ _).mp hs)
    have hmade' : w.ctx.PathMade p := fun q' l2 j2 rest e2 =>
      hmade q' l2 j2 (rest ++ [.label l, .position (k + 1)]) (by rw [e2]; simp)
    have hMi : RKMemo w A M rs :=
      RKP.memo_sub hM fun x hx => List.mem_append_left _ (List.mem_append_left _ hx)
    have hs0' := (Ctx.sitesRight w.ctx _ _).mpr hs0
    obtain ⟨-, hdi, hseal, -⟩ := RKP.instanceAt_good H hi hMi hmade' d0 hs0'
    rw [← hdi, hD] at hD'
    cases hD'
    rw [hmm] at hm'
    cases hm'
    obtain ⟨n, hn, -⟩ := hmade p l (k + 1) [] (by simp)
    have hip : i.path = p := InstanceAt.path_eq hi
    have harg : i.argument l = none := by
      obtain ⟨p', l', d'', D'', m'', hk, -, -, -, -, -, hns⟩ :=
        H.setup.intake.1 (p ++ [.label l]) (by rw [hn]; simp)
      obtain ⟨rfl, hl'⟩ := List.append_inj' hk (by simp)
      simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl'
      subst hl'
      cases ha : i.argument l with
      | none => rfl
      | some t' => exact (hns (hseal _ t' ha)).elim
    obtain ⟨fb, hfb⟩ := RKP.member_given H.toHyp hD hmm hg
    have hn' : w.ctx.req ((i.frame l).keyOf l) = some (.rows n) := by
      show w.ctx.req (i.path ++ [.label l]) = _
      rw [hip]
      exact hn
    obtain ⟨hmo, -⟩ := hM _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_singleton_self _))) _ hm
    have hel : ElemFrom w ⟨i.frame l, m.expr⟩ t :=
      ElemFrom.list hmo (rfl : (Value.list ts).asList? = some ts) (List.mem_of_getElem? ht)
    rw [hfb] at hel
    obtain ⟨x, rfl, -⟩ := RKP.given_elem (Φ := i.frame l) hD hmm harg (.inl ⟨n, hn'⟩) hty hel
    cases hf
    intro x' hx'
    rcases List.mem_append.mp hx' with hx' | hx'
    · rcases List.mem_append.mp hx' with hx' | hx'
      · exact ih hMi hmade' d0 hs0' x' hx'
      · rw [List.mem_singleton.mp hx']
        exact .inr ⟨l, fb, hfb, harg, ⟨n, hn'⟩, D, m, hD, hmm, hfb, d, hty⟩
    · cases hx'

/-- The rule of an operator with a body reads its list. -/
theorem step_body_reads {c : Ctx} {M : Memo} {Φ : Frame} {e : Expr} {o : Outcome}
    (h : Step c M ⟨Φ, e⟩ [] o) : e.bodyOp? = none := by
  generalize hr : ([] : List Place) = rs at h
  cases h <;> first | rfl | cases hr

/-- The rule of a place that takes something through the value of an operand reads the operand. -/
theorem step_through_reads {c : Ctx} {M : Memo} {Φ : Frame} {e : Expr} {o : Outcome}
    (h : Step c M ⟨Φ, e⟩ [] o) : e.through? = none := by
  generalize hr : ([] : List Place) = rs at h
  cases h <;> first | rfl | cases hr

/-- The outcome of `StepFree` is an outcome of the place in the world. -/
theorem stepFree_mayOut {ρ : Place} {o : Outcome} (h : StepFree w.ctx ρ o) : Late.MayOut w ρ o :=
  Late.MayOut.step (M := fun _ => none) (Late.AStep.step (h.2.2 _) h.1
    (fun l b hb => by rw [step_body_reads (h.2.2 fun _ => none)] at hb; cases hb)
    (fun x hx => by rw [step_through_reads (h.2.2 fun _ => none)] at hx; cases hx)) (by simp)

/-- In a memo that the extension of entries met is, what the reads of an instance at a path have are
outcomes of the world. -/
theorem extend_out {es : List Entry} (hes : ∀ e ∈ es, Met w.ctx e) {K : Key}
    {I : Instance} {rs : List Place}
    (h : InstanceAt w.ctx (extend w.ctx (Memo.ofEntries es)) K I rs) :
    ∀ r ∈ rs, ∀ o, extend w.ctx (Memo.ofEntries es) r = some o → Late.MayOut w r o := by
  intro r hr o ho
  obtain ⟨v, hv⟩ := instanceAt_vals h r hr
  rcases extend_cases w.ctx _ ho with h' | ⟨-, rfl⟩
  · obtain ⟨e, he, rfl, rfl⟩ := Lemma.Link.Lists.kd_ofEntries_exists h'
    exact stepFree_mayOut (hes e he).2
  · rcases fill_cases w.ctx r with hf | hf
    · exact stepFree_mayOut hf
    · rw [hv, hf] at ho
      cases ho

/-- The memo of `extend_out`, as the ranks take it. -/
theorem extend_valid (F : FamWorld w A) (hc : ¬ w.cut) {es : List Entry} (hes : ∀ e ∈ es, Met w.ctx e) {K : Key}
    {I : Instance} {rs : List Place}
    (h : InstanceAt w.ctx (extend w.ctx (Memo.ofEntries es)) K I rs) :
    RKMemo w A (extend w.ctx (Memo.ofEntries es)) rs := fun r hr o ho =>
  have hv := extend_out hes h r hr o ho
  ⟨hv.sound F.sound, mayOutR (F.rhyp hc) (hv.sound F.sound)⟩

/-- The places read to find an instance are in frames that the rules make from the root. -/
theorem instanceAt_rooted (F : FamWorld w A) {M : Memo} {K : Key} {I : Instance} {rs : List Place}
    (h : InstanceAt w.ctx M K I rs) (hM : ∀ r ∈ rs, ∀ o, M r = some o → Late.MayOut w r o)
    (hg : ∀ r ∈ rs, Late.GoodP w A r) : ∀ r ∈ rs, Late.Rooted w A r := fun r hr _ H =>
  (FrameHold.instanceAt_sit (FrameHold.sound_restrict fun r hr hF o ho =>
    Late.Hold.hold_mayOut H F.ranked (hM r hr o ho) (hg r hr) hF) H.root
    (h.congr (FrameHold.eqOn_restrict_sub fun _ h => h))).2 r hr

/-! ## The entries met -/

/-- A path that the request makes to a site. -/
def MadeSite (c : Ctx) (K : Key) : Prop := c.PathMade K ∧ ∃ d, Site c.prog c.evidence K d

/-- The path that is followed for a path that the value names is made to a site. -/
theorem followed_made {c : Ctx} {heap : eval.heap.Heap} {d l : Nat} {T : Ty} {RV : ReqVal}
    (hsh : Shape c d l T RV) {k : Key}
    (hk : k ∈ RV.pathsRead) {kp : eval.given.KnownPath} (hp : PathRep heap kp.path.val k)
    (hc : ClassRep c heap kp.class k) {t : Usize} (ht : Machine.followedOf kp = some t) :
    ∃ K, PathRep heap t.val K ∧ MadeSite c K := by
  obtain ⟨f, hf, rfl⟩ := read_names hk
  obtain ⟨⟨dd, e, hs, -⟩, -⟩ := RKP.shape_names hsh hf
  unfold Machine.followedOf at ht
  cases hcl : kp.class with
  | Made =>
    rw [hcl] at ht hc
    cases ht
    exact ⟨_, hp, hc, dd, (c.sitesRight _ _).mp hs⟩
  | Pending b lb =>
    rw [hcl] at ht hc
    cases ht
    obtain ⟨q', l', j, rest, h1, -, h3, h4, -⟩ := hc
    obtain ⟨d', hd'⟩ := RKP.site_row_prefix ((c.sitesRight _ _).mp hs) q' l' j rest h3
    obtain ⟨d0, -, -, h0, -⟩ :=
      FramesSitedProof.site_row_inv c.sitesRight ((c.sitesRight _ _).mpr hd')
    exact ⟨q', h1, h4, d0, (c.sitesRight _ _).mp h0⟩
  | Wrong =>
    rw [hcl] at ht
    cases ht

/-- What following paths starts from: the context of a world of a plan and a heap for it. -/
structure Env (w : Late.World) (A : Annotations) (ctx : eval.context.Ctx) (heap : eval.heap.Heap) :
    Prop where
  fam : FamWorld w A
  ann : w.ctx.ann = A
  rep : w.ctx.Fits
  delta : w.ctx.δ = δRust
  ctxRep : CtxRep ctx heap w.ctx
  wf : WfCtx ctx heap
  small : CellsSmall heap

theorem Env.mono {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap} (E : Env w A ctx heap)
    (he : HeapExtends heap heap') (hw : WfHeap ctx.program.exprs.nodes.val heap')
    (hs : CellsSmall heap') : Env w A ctx heap' :=
  ⟨E.fam, E.ann, E.rep, E.delta, ctxRep_mono he E.wf E.ctxRep, wfCtx_mono he hw E.wf, hs⟩

theorem MetMemo.memoOk {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {es : List Entry} (h : MetMemo w A nodes heap memo es) :
    MemoOk w.ctx es :=
  ⟨h.nodup, fun e he => ⟨fun _ _ _ _ => ⟨fun _ => none, [], (h.met e he).2.2.2 _⟩,
    fun _ _ _ _ _ => ⟨fun _ => none, [], (h.met e he).2.2.2 _⟩⟩⟩

theorem Env.core {ctx : eval.context.Ctx} {heap : eval.heap.Heap} (E : Env w A ctx heap)
    {memo : eval.outcome.Memo} {es : List Entry}
    (h : MetMemo w A ctx.program.exprs.nodes.val heap memo es) :
    StepEnvCore ctx heap w.ctx memo es :=
  ⟨E.ctxRep, E.wf, .of_fits E.rep, E.delta, E.ann ▸ E.fam.hyp.setup, h.rep, h.memoOk⟩

/-- A place met has no number and no size. -/
theorem MetPlace.no_lit {c : Ctx} {ρ : Place} (h : MetPlace c ρ) :
    (∀ q, ρ.expr ≠ .number q) ∧ ∀ m u, ρ.expr ≠ .sizeOf m u := by
  rcases h with ⟨_, _, _, he⟩ | ⟨_, _, he, -⟩ <;> rw [he] <;> exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩

theorem nodeOk_met {c : Ctx} {es : List Entry} (h : ∀ e ∈ es, Met c e) :
    TS.NodeOk c (Memo.ofEntries es) where
  dim := by
    intro ρ v hv _
    obtain ⟨e, he, rfl, hev⟩ := Lemma.Link.Lists.kd_ofEntries_exists hv
    have := (h e he).2.2.1
    rw [hev] at this
    exact this
  lit := by
    intro Φ q v hv
    obtain ⟨e, he, hp, -⟩ := Lemma.Link.Lists.kd_ofEntries_exists hv
    exact ((h e he).1.no_lit.1 q (by rw [hp])).elim
  size := by
    intro Φ m u v hv
    obtain ⟨e, he, hp, -⟩ := Lemma.Link.Lists.kd_ofEntries_exists hv
    exact ((h e he).1.no_lit.2 m u (by rw [hp])).elim
  walk := by
    intro ρ o ho _ M
    obtain ⟨e, he, rfl, rfl⟩ := Lemma.Link.Lists.kd_ofEntries_exists ho
    exact (h e he).2.2.2 M

/-- The rule of a good `given` over the extension of entries met. -/
theorem given_total (H : Hyp w A) {es : List Entry} (h : ∀ e ∈ es, Met w.ctx e) {Φ : Frame}
    {l : Nat} {fb : Option Expr} (hg : Late.GoodP w A ⟨Φ, .given l fb⟩) :
    ∃ rs o, Step w.ctx (extend w.ctx (Memo.ofEntries es)) ⟨Φ, .given l fb⟩ rs o := by
  obtain ⟨d, Γ, a, hP⟩ := good_placeTyW hg
  have hN := nodeOk_met h
  exact total_given H (extend_total _ _) hN.size_ext (walkRules_extend _ hN.walk) hP

theorem extend_le (c : Ctx) (N : Memo) : N.Le (extend c N) := fun _ _ h => extend_of c h

/-! ## One round -/

/-- The side conditions of the rule of a place met. -/
theorem met_side (F : FamWorld w A) (hrep : w.ctx.Fits) {nodes : List ir.program.Node}
    {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {es : List Entry}
    (h : MetMemo w A nodes heap memo es) (hcs : CellsSmall heap) {π : Place}
    (hm : MetPlace w.ctx π) (hg : Late.GoodP w A π) (hroom : RuleRoomOk es π heap)
    (hhas : w.ctx.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u) :
    StepSide w.ctx (Memo.ofEntries es) π := by
  obtain ⟨m0, -, hm0, hx0⟩ := spec_imp_exists MemoSpec.new_spec
  have hr0 : MemoEntriesRep nodes heap m0 [] := ⟨by rw [hm0]; exact .nil, hx0⟩
  have hnk : ∀ le, π.expr ≠ .unique le ∧ π.expr ≠ .index le := by
    intro le
    rcases hm with ⟨_, _, _, he⟩ | ⟨_, _, he, -⟩ <;> rw [he] <;> simp
  have hroom0 : RuleRoomOk [] π heap := ⟨hroom.1, Nat.zero_le _, fun a b hab => by
    rcases hm with ⟨_, _, _, he⟩ | ⟨_, _, he, -⟩ <;> rw [he] at hab <;> cases hab⟩
  have S0 := stepSide_witnesses F (.of_fits hrep) (R := fun _ => ⟨ARep.empty, [], [], [], false⟩) (m := .pass)
    (rs := []) (M := Memo.ofEntries []) (by intro ρ hρ; cases hρ) (by intro ρ x hx; cases hx)
    (by intro ρ hρ; cases hρ) (by intro ρ hρ; cases hρ) hg (fun h => by cases h)
    (cost_of_rule_room hr0 hcs hrep hroom0 hhas) (sideRaw_of_ne hnk)
  have hcost := cost_of_rule_room h.rep hcs hrep hroom hhas
  have hN := nodeOk_met h.met
  have hpend : PendingOk w.ctx (Memo.ofEntries es) := by
    intro Φ l o ho hb hr
    obtain ⟨e, he, hp, -⟩ := Lemma.Link.Lists.kd_ofEntries_exists ho
    rcases (h.met e he).1 with ⟨_, _, _, hx⟩ | ⟨l', fb', hx, -, ⟨k, hk⟩, -⟩ <;> rw [hp] at hx <;>
      cases hx
    rw [hp] at hk
    rw [hr] at hk
    cases hk
  rcases hm with ⟨_, _, _, hx⟩ | ⟨_, _, hx, -⟩ <;>
  exact {
    cost := hcost
    positions := S0.positions
    unitFits := S0.unitFits
    unitSizes := by intro _ _ he; rw [hx] at he; cases he
    prim := by intro _ _ he; rw [hx] at he; cases he
    sum := by intro _ _ _ he; rw [hx] at he; cases he
    product := by intro _ _ he; rw [hx] at he; cases he
    sort := by intro _ _ _ he; rw [hx] at he; cases he
    keyedTable := by intro _ he; rw [hx] at he; rcases he with he | he <;> cases he
    keyedRaw := by intro _ he; rw [hx] at he; rcases he with he | he <;> cases he
    keyedParts := by intro _ he; rw [hx] at he; rcases he with he | he <;> cases he
    lookupDistinct := by intro _ _ he; rw [hx] at he; cases he
    lookupParts := by intro _ _ he; rw [hx] at he; cases he
    pending := fun _ _ _ => hpend }

/-- The memo gets the entry of a place met. -/
theorem push_met {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {es : List Entry} (h : MetMemo w A nodes heap memo es)
    (hlen : es.length ≤ stepRoom) {p : eval.outcome.Place} {π : Place} {o : eval.outcome.Outcome}
    {x : Outcome} (hp : PlaceRep nodes heap p π) (ho : OutcomeRep nodes heap o x)
    (hnone : Memo.ofEntries es π = none) (hmet : Met w.ctx ⟨π, x, []⟩)
    (hg : Late.GoodP w A π ∧ Late.Rooted w A π) :
    eval.outcome.Memo.push memo { place := p, outcome := o } ⦃ m =>
      MetMemo w A nodes heap m (es ++ [⟨π, x, []⟩]) ⦄ := by
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  have hl := h.rep.1.length_eq
  refine spec_mono (MemoSpec.push_spec memo _ h.rep.2 ?_ (by omega)) ?_
  · intro i e he hpe
    obtain ⟨e', he', hre⟩ := Lemma.Ir.forall₂_getElem? h.rep.1 he
    have hpp : PlaceRep nodes heap p e'.place := by have := hre.1; rwa [hpe] at this
    obtain rfl := placeFun hp hpp
    exact Lemma.Ir.ofEntries_none h.nodup hnone _ (List.mem_of_getElem? he') rfl
  · rintro m ⟨hm, hx⟩
    have hnew : ∀ e ∈ es, e.place ≠ π := fun e he => Lemma.Ir.ofEntries_none h.nodup hnone e he
    refine ⟨⟨by rw [hm]; exact List.rel_append h.rep.1 (.cons ⟨hp, ho⟩ .nil), hx⟩, ?_, ?_, ?_⟩
    · rw [List.map_append]
      refine List.nodup_append.mpr ⟨h.nodup, by simp, ?_⟩
      intro a ha b hb hab
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      exact hnew e he (hab.trans hb)
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact h.met e he
      · rw [List.mem_singleton.mp he]; exact hmet
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact h.good e he
      · rw [List.mem_singleton.mp he]; exact hg

/-- The value that the request supplies for the `given` of a good place. -/
structure Sup (w : Late.World) (A : Annotations) (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (place : eval.outcome.Place) (lu rvu : Usize) (Φ : Frame) (fb : Option Expr) (D : Definition)
    (m : MemberDecl) (rv : ReqVal) : Prop where
  rep : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, .given lu.val fb⟩
  good : Late.GoodP w A ⟨Φ, .given lu.val fb⟩
  free : Φ.instance.argument lu.val = none
  definition : w.ctx.prog.definitions[Φ.instance.definition]? = some D
  member : D.member lu.val = some m
  req : w.ctx.req (Φ.instance.path ++ [.label lu.val]) = some rv
  val : ReqValRep ctx.request.values.val heap rvu.val rv

theorem Sup.mono {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap}
    {place : eval.outcome.Place} {lu rvu : Usize} {Φ : Frame} {fb : Option Expr} {D : Definition}
    {m : MemberDecl} {rv : ReqVal} (h : Sup w A ctx heap place lu rvu Φ fb D m rv)
    (he : HeapExtends heap heap') : Sup w A ctx heap' place lu rvu Φ fb D m rv :=
  ⟨Lemma.Link.HeapSpec.heapExtends_place he h.rep, h.good, h.free, h.definition, h.member, h.req, heapExtends_reqVal he h.val⟩

/-- A world with late reads has no supplied value. -/
theorem Sup.not_cut {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {place : eval.outcome.Place}
    {lu rvu : Usize} {Φ : Frame} {fb : Option Expr} {D : Definition} {m : MemberDecl} {rv : ReqVal}
    (h : Sup w A ctx heap place lu rvu Φ fb D m rv) (F : FamWorld w A) : ¬ w.cut := fun hc => by
  have := h.req
  rw [F.noReq hc] at this
  cases this

/-- The rule of every place met adds at most `K` cells. -/
def MetCost (w : Late.World) (A : Annotations) (K : Nat) : Prop :=
  ∀ ρ o, MetPlace w.ctx ρ → StepFree w.ctx ρ o → Late.GoodP w A ρ → Late.Rooted w A ρ →
    19 + 4 * o.listLen + suppliedCost w.ctx ρ + shapeCost ρ ≤ K

section Round

variable {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {place : eval.outcome.Place}
  {lu rvu : Usize} {Φ : Frame} {fb : Option Expr} {D : Definition} {m : MemberDecl} {rv : ReqVal}

open plan.occurrences.Direct.Insts

/-- The path cache either completes the walk or identifies an unrecorded
place whose step has the same result in every memo. -/
theorem follow_route_spec (E : Env w A ctx heap) (V : Sup w A ctx heap place lu rvu Φ fb D m rv)
    (hsr : ReqStepRoom rv) {am : alloc.vec.Vec Usize} (collected : ctx.request.amounts rvu = ok am)
    {self : eval.paths.NamedPaths} {memo : eval.outcome.Memo}
    {es : List Entry} (hM : MetMemo w A ctx.program.exprs.nodes.val heap memo es)
    (hN : NInv ctx w.ctx heap (Memo.ofEntries es) self)
    (hroom : HeapStepRoom heap) :
    ∃ empty cache initial, eval.given.KnownPaths.new = ok empty ∧
      self.paths.know_amounts ctx heap empty (alloc.vec.Vec.deref am) = ok (cache,initial) ∧
      ∃ valid, eval.given.shape_of_member ctx heap place.frame lu rvu initial = ok valid ∧
      ∃ r dst out, eval.paths.NamedPaths.known_value {self with paths := cache}
        ctx heap memo valid initial = ok (r,dst,out) ∧
        Routed w.ctx heap.cells.val.length ctx heap memo {self with paths := cache} valid initial r dst out ∧
        HeapExtends heap out ∧ WfHeap ctx.program.exprs.nodes.val out ∧ CellsSmall out ∧
        NInv ctx w.ctx out (Memo.ofEntries es) dst ∧
        match r with
        | .Ok found => out.cells.val.length + self.found.val.length ≤
              heap.cells.val.length + dst.found.val.length ∧
            KnownFull ctx.program.exprs.nodes.val out w.ctx (Memo.ofEntries es)
              (Shape w.ctx Φ.instance.definition lu.val m.ty rv) found rv ∧
            KnownHeld ctx.program.exprs.nodes.val out w.ctx (Memo.ofEntries es) found
        | .Err p => out.cells.val.length + self.found.val.length ≤
              heap.cells.val.length + dst.found.val.length + 1 ∧
            ∃ π o, PlaceRep ctx.program.exprs.nodes.val out p π ∧ Memo.ofEntries es π = none ∧
              MetPlace w.ctx π ∧ StepFree w.ctx π o ∧ Late.GoodP w A π ∧ Late.Rooted w A π := by
  -- the rule of the `given` over the extension of the entries met
  obtain ⟨rs0, o0, hst⟩ := given_total E.fam.hyp hM.met V.good
  obtain ⟨⟨pps, hI⟩, ⟨qs, As, hF⟩, hfl⟩ := hN
  obtain ⟨empty,cache,initial,hnew,hknown,shaped,hshape,r2, self1, heap1, hkv, routes, hext1, hw1, hsm1, ⟨ps1, hI1⟩, qs1, As1, hF1, -, -, -, hmatch⟩ :=
    known_value_ok (E.core hM) hroom hI hF V.rep.1 rfl V.free V.definition V.member V.req V.val hsr collected
      (extend_le _ _) hst
  have hcs1 := hsm1 E.small
  have hN1 : NInv ctx w.ctx heap1 (Memo.ofEntries es) self1 :=
    ⟨⟨ps1, hI1⟩, ⟨qs1, As1, hF1⟩, hF1.length_le hw1 (StepInput.of_fits E.rep).2.2.1⟩
  refine ⟨_,_,_,hnew,hknown,_,hshape,_,_,_,hkv,routes,hext1,hw1,hcs1,hN1,?_⟩
  cases r2 with
  | Ok found => exact ⟨hmatch.1,hmatch.2.1,hmatch.2.2.2⟩
  | Err p =>
  obtain ⟨hgr1, πp, hp, hnone, -, hsh, kp0, k, t, K, hk, hkp, hkc, hft, hK, hin⟩ := hmatch
  -- the place needed is on a path that is followed
  obtain ⟨K', hK', hmade, d, hsite⟩ := followed_made hsh hk hkp hkc hft
  obtain rfl := pathFun hK _ hK'
  have hsite' := (Ctx.sitesRight w.ctx _ _).mpr hsite
  obtain ⟨D', m', hD', hm', hsup⟩ := step_supplied_inv V.free V.req hst
  obtain rfl : D = D' := Option.some.inj (V.definition.symm.trans hD')
  obtain rfl : m = m' := Option.some.inj (V.member.symm.trans hm')
  obtain ⟨K2, I, rs, hK2, -, hat, -⟩ := named_followed hsup hsh hk hkc hkp hft
  obtain rfl := pathFun hK _ hK2
  have hpr := hin _ (extend_le _ _) I rs hat
  have hnc : ¬ w.cut := V.not_cut E.fam
  have hval := extend_valid E.fam hnc hM.met hat
  have hmp := instanceAt_met (E.fam.rhyp hnc) hat hval hmade d hsite' πp hpr
  have hgr : ∀ r ∈ rs, Late.GoodP w A r := fun r hr => Late.goodP_of_not_cut hnc
    ((RKP.instanceAt_good (E.fam.rhyp hnc) hat hval hmade d hsite').2.2.2 r hr).1
  have hgp := hgr πp hpr
  have hro := instanceAt_rooted E.fam hat (extend_out hM.met hat) hgr πp hpr
  obtain ⟨o, ho⟩ := walkPlace_free hmp.walk
  exact ⟨hgr1,πp,o,hp,hnone,hmp,ho,hgp,hro⟩

/-- The direct path, shape and route wrappers are the three successful
calls used by the round. -/
theorem direct_follow_calls {empty initial : eval.given.KnownPaths} {am : alloc.vec.Vec Usize}
    {self dst : eval.paths.NamedPaths} {cache : eval.paths.Paths} {memo : eval.outcome.Memo}
    {out : eval.heap.Heap} {shaped : Bool} {r : core.result.Result eval.given.KnownPaths eval.outcome.Place}
    (hknown : self.paths.know_amounts ctx heap empty (alloc.vec.Vec.deref am) = ok (cache,initial))
    (hshape : eval.given.shape_of_member ctx heap place.frame lu rvu initial = ok shaped)
    (hkv : eval.paths.NamedPaths.known_value {self with paths := cache} ctx heap memo shaped initial =
      ok (r,dst,out)) :
    eval.paths.Paths.try_know_amounts Lemma_irEvalPathsPathBuffer
      (Lemma_irPlanTypingSlot eval.given.KnownPath) self.paths ctx heap empty (alloc.vec.Vec.deref am) () =
      ok (.Ok (),cache,initial,()) ∧
    ∃ src raw, eval.given.supplied_member ctx heap place.frame lu = ok src ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.request.ReqVal)
        ctx.request.values rvu = ok raw ∧
      eval.given.try_shape_top Lemma_irEvalContextDimensionBuffer ctx initial src raw () = ok (.Ok shaped,()) ∧
      eval.paths.NamedPaths.try_known_value (Lemma_irPlanPremisesTableBuffer eval.outcome.Place)
        Lemma_irEvalPathsPathBuffer (Lemma_irPlanTypingSlot eval.paths.Found)
        Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer {self with paths := cache}
        ctx heap memo shaped initial () = ok (.Ok r,dst,out,()) := by
  unfold eval.paths.Paths.know_amounts at hknown
  obtain ⟨⟨decision,cache0,initial0,⟨⟩⟩,walk,finish⟩ := (bind_eq_ok ..).mp hknown
  cases decision <;> simp only [uncurry] at finish
  case Err => exact (fail_not_ok finish).elim
  cases ok_injective finish
  unfold eval.given.shape_of_member at hshape
  obtain ⟨member,read,shape⟩ := (bind_eq_ok ..).mp hshape
  obtain ⟨value,atValue,shape⟩ := (bind_eq_ok ..).mp shape
  unfold eval.given.shape_top at shape
  obtain ⟨⟨choice,⟨⟩⟩,inspect,finish⟩ := (bind_eq_ok ..).mp shape
  cases choice <;> simp only [uncurry] at finish
  case Err => exact (fail_not_ok finish).elim
  cases ok_injective finish
  unfold eval.paths.NamedPaths.known_value at hkv
  obtain ⟨⟨answer,paths,dst,⟨⟩⟩,look,finish⟩ := (bind_eq_ok ..).mp hkv
  cases answer <;> simp only [uncurry] at finish
  case Err => exact (fail_not_ok finish).elim
  cases ok_injective finish
  exact ⟨walk,member,value,read,atValue,inspect,look⟩

/-- **`NamedPaths::follow_round`**: what is known of the paths, or one entry more. -/
theorem follow_round_spec (E : Env w A ctx heap) (V : Sup w A ctx heap place lu rvu Φ fb D m rv)
    (hsr : ReqStepRoom rv) {am : alloc.vec.Vec Usize} (collected : ctx.request.amounts rvu = ok am)
    {self : eval.paths.NamedPaths} {memo : eval.outcome.Memo}
    {es : List Entry} (hM : MetMemo w A ctx.program.exprs.nodes.val heap memo es)
    (hN : NInv ctx w.ctx heap (Memo.ofEntries es) self) (known : eval.given.KnownPaths) :
    eval.paths.NamedPaths.follow_round Lemma_irEvalStacksVisitBuffer Lemma_irEvalPathsPathBuffer
      (Lemma_irPlanTypingSlot eval.given.KnownPath) (Lemma_irPlanTypingSlot eval.paths.Found)
      Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanPremisesTableBuffer eval.outcome.Place) Lemma_irEvalContextDimensionBuffer
      self ctx heap memo known (place,(lu, rvu),alloc.vec.Vec.deref am) () ⦃ r =>
      (HeapExtends heap r.2.2.1 ∧ WfHeap ctx.program.exprs.nodes.val r.2.2.1 ∧
        CellsSmall r.2.2.1) ∧
      (match r.1 with
      | .Err s => s = .Index ∧ r.2.2.2.1 = memo
      | .Ok true => es.length ≤ stepRoom ∧ ∃ e,
          MetMemo w A ctx.program.exprs.nodes.val r.2.2.1 r.2.2.2.1 (es ++ [e]) ∧
          NInv ctx w.ctx r.2.2.1 (Memo.ofEntries (es ++ [e])) r.2.1
      | .Ok false => es.length ≤ stepRoom ∧ r.2.2.2.1 = memo ∧
          NInv ctx w.ctx r.2.2.1 (Memo.ofEntries es) r.2.1 ∧
          KnownFull ctx.program.exprs.nodes.val r.2.2.1 w.ctx (Memo.ofEntries es)
            (Shape w.ctx Φ.instance.definition lu.val m.ty rv) r.2.2.2.2.1 rv ∧
          KnownHeld ctx.program.exprs.nodes.val r.2.2.1 w.ctx (Memo.ofEntries es) r.2.2.2.2.1) ∧
      ∀ K, MetCost w A K →
        r.2.2.1.cells.val.length + self.found.val.length ≤
          heap.cells.val.length + r.2.1.found.val.length + K ∧
        r.2.1.found.val.length ≤ w.ctx.requestPaths ∧
        ∀ s, r.1 = .Err s → stepRoom < r.2.2.1.cells.val.length + es.length + K ⦄ := by
  have hw : WfHeap ctx.program.exprs.nodes.val heap := E.wf.2.2.1
  have hnodes : WfExprs ctx.program.exprs.nodes.val := E.wf.1.1
  have hlen := hM.rep.1.length_eq
  unfold eval.paths.NamedPaths.follow_round
  dsimp only
  refine spec_bind (room_spec _) ?_
  intro r hr
  cases r with
  | Err s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
    exact ⟨⟨heapExtends_refl _, hw, E.small⟩, ⟨hr.1, trivial⟩, fun K _ => ⟨by omega, hN.2.2, fun _ _ => by
      have : heapRoom < heap.cells.val.length := by simpa using hr.2
      omega⟩⟩
  | Ok u =>
  have hroom : HeapStepRoom heap := by simpa [HeapStepRoom] using hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine spec_bind (step_room_spec _) ?_
  intro r1 hr1
  cases r1 with
  | Err s =>
    simp only [bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
    exact ⟨⟨heapExtends_refl _, hw, E.small⟩, ⟨hr1.1, trivial⟩, fun K _ => ⟨by omega, hN.2.2, fun _ _ => by
      have : stepRoom < memo.entries.val.length := by simpa using hr1.2
      omega⟩⟩
  | Ok u1 =>
  have hes : es.length ≤ stepRoom := by
    replace hr1 : memo.entries.val.length ≤ stepRoom := by simpa using hr1
    omega
  simp only [bind_ok]
  obtain ⟨empty,cache,initial,hnew,hknown,shaped,hshape,r2,self1,heap1,hkv,_,
    hext1,hw1,hcs1,hN1,hmatch⟩ := follow_route_spec E V hsr collected hM hN hroom
  have E1 := E.mono hext1 hw1 hcs1
  have hM1 := hM.mono hext1
  obtain ⟨walk,member,value,read,atValue,inspect,look⟩ := direct_follow_calls (self := self) (place := place) hknown hshape hkv
  simp only [hnew,walk,read,atValue,inspect,look,bind_ok,uncurry]
  cases r2 with
  | Ok found =>
    simp only [spec_ok]
    exact ⟨⟨hext1, hw1, hcs1⟩, ⟨hes, trivial, hN1, hmatch.2.1, hmatch.2.2⟩, fun K _ =>
      ⟨by have := hmatch.1; omega, hN1.2.2, fun _ h => by cases h⟩⟩
  | Err p =>
  obtain ⟨hgr1,πp,o,hp,hnone,hmp,ho,hgp,hro⟩ := hmatch
  have hcostK : ∀ K, MetCost w A K → _ := fun K hK => hK πp o hmp ho hgp hro
  obtain ⟨d', Γ, a, hP⟩ := good_placeTyW hgp
  have hhas := occ_hasExpr hP.1
  simp only
  refine spec_bind (rule_room_spec hnodes hw1 hM1.rep hM1.nodup hp (parts_room E.rep hhas)) ?_
  intro r3 hr3
  cases r3 with
  | Err s =>
    simp only [bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
    refine ⟨⟨hext1, hw1, hcs1⟩, ⟨hr3.1, trivial⟩, fun K hK => ?_⟩
    have := hcostK K hK
    refine ⟨by omega, hN1.2.2, fun _ _ => ?_⟩
    rcases hr3.2 with h | h | ⟨a, b, he, -⟩
    · omega
    · omega
    · rcases hmp with ⟨_, _, _, h⟩ | ⟨_, _, h, -⟩ <;> rw [h] at he <;> cases he
  | Ok u3 =>
  simp only [bind_ok]
  have hside := met_side E.fam E.rep hM1 hcs1 hmp hgp hr3 hhas
  have hcore := E1.core hM1
  have hE1 : StepEnv ctx heap1 w.ctx memo es :=
    ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1, hcore.2.2.2.2.2.1,
      hcore.2.2.2.2.2.2, hr3.1, hcs1⟩
  obtain ⟨r4, self2, heap2, hse, hext2, hw2, hcs2, -, hN2, hpost⟩ :=
    named_step stepRefines stepCursor_proof (keep := true) hE1 hN1 hp
      (fun q hq => (hmp.no_lit.1 q hq).elim) hhas hside (.inl rfl) (fun _ _ h => h)
      (ho.2.2 (Memo.ofEntries es)) ho.2.1
  have hext := heapExtends_trans hext1 hext2
  simp only [Lemma_irEvalStacksVisitBuffer.visit,hse,bind_ok,uncurry]
  cases r4 with
  | Err s =>
    simp only [bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
    refine ⟨⟨hext, hw2, hcs2⟩, ⟨hpost.1, trivial⟩, fun K hK => ?_⟩
    have := hcostK K hK
    obtain ⟨-, h1, h2⟩ := hpost
    simp only [nsize, List.length_nil] at h1 h2
    exact ⟨by omega, hN2.2.2, fun _ _ => by omega⟩
  | Ok s =>
  simp only [bind_ok]
  cases s with
  | Need q k =>
    obtain ⟨πq, -, -, hforced, -⟩ := hpost
    have := hforced _ (fun _ _ h => h) _ _ (ho.2.2 (Memo.ofEntries es))
    cases this
  | Done rsu ou =>
    obtain ⟨rs', o', hou, -, hst', hgr2⟩ := hpost
    obtain ⟨hrs0, rfl⟩ := Step.det (Lemma.Ir.Memo.Agree.refl' _) hst' (ho.2.2 (Memo.ofEntries es))
    simp only
    simp only [Lemma_irEvalStacksVisitBuffer.publish,Std.bind_assoc]
    refine spec_bind (push_met (hM1.mono hext2) hes (Lemma.Link.HeapSpec.heapExtends_place hext2 hp) hou hnone ⟨hmp, ho⟩ ⟨hgp, hro⟩) ?_
    intro memo1 hm1
    simp only [bind_ok,uncurry,spec_ok]
    refine ⟨⟨hext, hw2, hcs2⟩, ⟨hes, _, hm1, hN2.mono (heapExtends_refl _) (ofEntries_le_append _ _)⟩,
      fun K hK => ⟨?_, hN2.2.2, fun _ h => by cases h⟩⟩
    have := hcostK K hK
    rw [hrs0] at hgr2
    simp only [nsize, List.dedup_nil, List.length_nil, Nat.zero_max] at hgr2
    omega

/-- What following the paths of the value gives: the entries met, and what is known of the paths in
a memo that has them, with the room that the rule of the `given` needs. -/
def FollowOk (w : Late.World) (A : Annotations) (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (F : Prop) (rv : ReqVal) (f : eval.paths.Followed) : Prop :=
  ∃ es, List.Forall₂ (EntryRep nodes heap) f.met.val es ∧ (es.map (·.place)).Nodup ∧
    (∀ e ∈ es, Met w.ctx e) ∧ (∀ e ∈ es, Late.GoodP w A e.place ∧ Late.Rooted w A e.place) ∧
    es.length ≤ stepRoom ∧
    ReqStepRoom rv ∧ KnownRep nodes heap w.ctx (Memo.ofEntries es) F f.known rv ∧
    ReadBudget heap f.known rv

theorem FollowOk.mono {nodes : List ir.program.Node} {h h' : eval.heap.Heap} {F : Prop}
    {RV : ReqVal} {f : eval.paths.Followed} (hf : FollowOk w A nodes h F RV f)
    (he : HeapExtends h h') : FollowOk w A nodes h' F RV f := by
  obtain ⟨es, h1, h2, h3, h4, h5, h6, h7, ns, h8, h9⟩ := hf
  refine ⟨es, h1.imp fun _ _ hx => entryRep_mono (nodesMono_refl nodes) he hx, h2, h3, h4, h5, h6,
    fun k hk => ?_, ns, h8.imp fun _ _ hx => ?_, h9⟩
  · obtain ⟨q, i, kp, a1, a2, a3, a4, a5, a6, a7⟩ := h7 k hk
    refine ⟨q, i, kp, Lemma.Link.HeapSpec.pathRep_mono he a1, a2, a3, Lemma.Link.HeapSpec.pathRep_mono he a4, PathsSpec.ClassRep.mono he a5, a6, fun hF => ?_⟩
    have a7 := a7 hF
    cases hc : kp.class with
    | Made =>
      rw [hc] at a7
      obtain ⟨j, I, rs, b1, b2, b3, b4⟩ := a7
      exact ⟨j, I, rs, b1, b2, gv_instanceRep_ext he b3, placesMono he b4⟩
    | Pending b lb =>
      rw [hc] at a7
      obtain ⟨j, q', I, rs, b1, b0, b2, b3, b4⟩ := a7
      exact ⟨j, q', I, rs, b1, Lemma.Link.HeapSpec.pathRep_mono he b0, b2, gv_instanceRep_ext he b3, placesMono he b4⟩
    | Wrong => trivial
  · obtain ⟨q, kp, a1, a2, a3⟩ := hx
    exact ⟨q, kp, Lemma.Link.HeapSpec.pathRep_mono he a1, a2, a3⟩

/-! ## The entries met on the paths of a value -/

/-- A memo of entries met that holds only entries of the memo of `es`. -/
def MetSub (w : Late.World) (A : Annotations) (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (es : List Entry) (met : eval.outcome.Memo) (es' : List Entry) : Prop :=
  MetMemo w A nodes heap met es' ∧ (Memo.ofEntries es').Le (Memo.ofEntries es)

theorem MetSub.length_le {nodes : List ir.program.Node} {met : eval.outcome.Memo}
    {es es' : List Entry} (h : MetSub w A nodes heap es met es') : es'.length ≤ es.length := by
  have hs : es'.map (·.place) ⊆ es.map (·.place) := by
    intro π hπ
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hπ
    obtain ⟨e', he', hp, -⟩ := Lemma.Link.Lists.kd_ofEntries_exists (h.2 _ _ (Memo.ofEntries_of_mem h.1.nodup he))
    exact List.mem_map.mpr ⟨e', he', hp⟩
  simpa using (h.1.nodup.subperm hs).length_le

/-- A successful publication preserves the memo invariant on the new buffer.
The refusal branch exposes precisely the host state at the denied write. -/
def Publishes {M : Type} (buffer : eval.stacks.VisitBuffer M)
    (active : M → eval.outcome.Memo → Prop) (denied : M → eval.storage.Stop → Prop)
    (limit : Nat) : Prop :=
  ∀ s m e dst, active s m → m.entries.val.length < limit →
    m.index_of e.place = ok none → m.push e = ok dst → ∃ t,
    (buffer.publish s m e = ok (.Ok (),t,dst) ∧ active t dst) ∨
    ∃ reason rest, buffer.publish s m e = ok (.Err reason,t,rest) ∧ denied t reason

/-- **`paths::add_met`**. -/
theorem add_met_spec {M : Type} {buffer : eval.stacks.VisitBuffer M}
    {active : M → eval.outcome.Memo → Prop} {denied : M → eval.storage.Stop → Prop} {nodes : List ir.program.Node} (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {memo : eval.outcome.Memo} {es : List Entry} (hM : MetMemo w A nodes heap memo es)
    (hlen : es.length ≤ stepRoom) {reads : Slice eval.outcome.Place}
    (hreads : ∀ p ∈ reads.val, ∃ π o, PlaceRep nodes heap p π ∧ Memo.ofEntries es π = some o)
    {met : eval.outcome.Memo} {es' : List Entry} (hS : MetSub w A nodes heap es met es')
    (state : M) (initial : active state met)
    (write : Publishes buffer active denied es.length) :
    eval.paths.add_met buffer memo reads met state ⦃ z =>
      (z.1 = .Ok () ∧ active z.2.2 z.2.1 ∧
        eval.paths.add_met Lemma_irEvalStacksVisitBuffer memo reads met () = ok (.Ok (),z.2.1,()) ∧ ∃ es2, MetSub w A nodes heap es z.2.1 es2 ∧
      (Memo.ofEntries es').Le (Memo.ofEntries es2) ∧
      ∀ p ∈ reads.val, ∀ π, PlaceRep nodes heap p π → ∃ o, Memo.ofEntries es2 π = some o) ∨
      ∃ reason, z.1 = .Err reason ∧ denied z.2.2 reason ⦄ := by
  unfold eval.paths.add_met eval.paths.add_met_loop
  apply loop.spec_decr_nat
    (measure := fun s : eval.outcome.Memo × M × Usize =>
      reads.val.length - s.2.2.val)
    (inv := fun s => active s.2.1 s.1 ∧
      eval.paths.add_met Lemma_irEvalStacksVisitBuffer memo reads met () =
        eval.paths.add_met_loop Lemma_irEvalStacksVisitBuffer memo reads s.1 () s.2.2 ∧
      s.2.2.val ≤ reads.val.length ∧ ∃ es2,
      MetSub w A nodes heap es s.1 es2 ∧ (Memo.ofEntries es').Le (Memo.ofEntries es2) ∧
      ∀ (j : Nat) (p : eval.outcome.Place), j < s.2.2.val → reads.val[j]? = some p →
        ∀ π, PlaceRep nodes heap p π → ∃ o, Memo.ofEntries es2 π = some o)
  swap
  · exact ⟨initial, rfl, by simp, es', hS, fun _ _ h => h, fun j p hj => by simp at hj⟩
  rintro ⟨met1, state, k⟩ ⟨valid, running, hk, es2, hS2, hle, hdone⟩
  simp only at valid hk hS2 hle hdone
  dsimp only at running
  unfold eval.paths.add_met_loop at running
  rw [loop.eq_def] at running
  dsimp only at running
  unfold eval.paths.add_met_loop.body at running
  have hcap : reads.val.length ≤ Usize.max := reads.property
  unfold eval.paths.add_met_loop.body
  by_cases hlt : k < Slice.len reads
  · have hlt' : k.val < reads.val.length := by simpa using hlt
    simp only [hlt, ↓reduceIte]
    have hp := List.getElem?_eq_getElem hlt'
    rw [slice_index_ok hp, bind_ok]
    obtain ⟨π, o, hπ, ho⟩ := hreads _ (List.getElem_mem hlt')
    obtain ⟨r,check,hr⟩ := spec_imp_exists (index_of_entries_spec hn hw hS2.1.rep hπ)
    rw [check,bind_ok]
    obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; omega)
    cases r with
    | some i =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        bind_ok, hk1, spec_ok]
      obtain ⟨e, he, hep⟩ := hr.2 i rfl
      simp only [hlt,↓reduceIte,slice_index_ok hp,check,bind_ok,core.option.Option.is_none,
        Option.isNone_some,Bool.false_eq_true,hk1] at running
      refine ⟨⟨valid,running, by simp at hk1v; omega, es2, hS2, hle, fun j p hj hjp ρ hρ => ?_⟩, by
        simp at hk1v; omega⟩
      rcases Nat.lt_or_ge j k.val with h | h
      · exact hdone j p h hjp ρ hρ
      · obtain rfl : j = k.val := by simp at hk1v; omega
        rw [hp] at hjp
        cases hjp
        obtain rfl := placeFun hπ hρ
        exact ⟨_, hep ▸ Memo.ofEntries_of_mem hS2.1.nodup (List.mem_of_getElem? he)⟩
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      obtain ⟨r2,src,hr2⟩ := spec_imp_exists (index_of_entries_spec hn hw hM.rep hπ)
      rw [src,bind_ok]
      cases r2 with
      | none =>
        obtain ⟨e, he, hep, -⟩ := Lemma.Link.Lists.kd_ofEntries_exists ho
        exact absurd hep (hr2.1.mp rfl e he)
      | some i =>
        obtain ⟨e, he, hep⟩ := hr2.2 i rfl
        obtain ⟨x, hx, hxr⟩ := Lemma.Link.forall₂_getElem?' hM.rep.1 he
        have hmem := List.mem_of_getElem? he
        have heo : e.outcome = o := by
          have := Memo.ofEntries_of_mem hM.nodup hmem
          rw [hep, ho] at this
          exact (Option.some.inj this).symm
        have hno : Memo.ofEntries es2 π = none := Lemma.Link.Lists.ofEntries_none (hr.1.mp rfl)
        simp only [vec_index_ok hx, bind_ok]
        obtain ⟨m2,push,hm2⟩ := spec_imp_exists (push_met hS2.1 (hS2.length_le.trans hlen) (p := x.place)
          (o := x.outcome) (hep ▸ hxr.1) hxr.2 hno
          ⟨hep ▸ (hM.met e hmem).1, hep ▸ (hM.met e hmem).2⟩ (hep ▸ hM.good e hmem))
        have hnew : Memo.ofEntries (es2 ++ [⟨π, e.outcome, []⟩]) π = some e.outcome :=
          Memo.ofEntries_of_mem (e := ⟨π, e.outcome, []⟩) hm2.nodup (by simp)
        have hS3 : MetSub w A nodes heap es m2 (es2 ++ [⟨π,e.outcome,[]⟩]) := by
          refine ⟨hm2,?_⟩
          intro ρ v hv
          obtain ⟨e', he', rfl, rfl⟩ := Lemma.Link.Lists.kd_ofEntries_exists hv
          rcases List.mem_append.mp he' with he' | he'
          · exact hS2.2 _ _ (Memo.ofEntries_of_mem hS2.1.nodup he')
          · rw [List.mem_singleton.mp he', ho, heo]
        have length := hS3.length_le
        rw [List.length_append,List.length_singleton] at length
        have small : met1.entries.val.length < es.length := by
          rw [hS2.1.rep.1.length_eq]
          omega
        have absent : met1.index_of x.place = ok none := by
          have place : PlaceRep nodes heap x.place π := hep ▸ hxr.1
          obtain ⟨idx,call,facts⟩ := spec_imp_exists (index_of_entries_spec hn hw hS2.1.rep place)
          rw [facts.1.mpr (hr.1.mp rfl)] at call
          exact call
        obtain ⟨next,⟨call,live2⟩ | ⟨reason,rest,call,stop⟩⟩ := write state met1 x m2 valid small absent push
        case inr =>
          simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
          exact .inr ⟨reason,rfl,stop⟩
        simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,hk1,spec_ok]
        have hle3 := ofEntries_le_append es2 [⟨π,e.outcome,[]⟩]
        simp only [hlt,↓reduceIte,slice_index_ok hp,check,bind_ok,core.option.Option.is_none,
          Option.isNone_none,src,vec_index_ok hx,Lemma_irEvalStacksVisitBuffer.publish,push,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,hk1] at running
        refine ⟨⟨live2,running, by simp at hk1v; omega, _, hS3, fun ρ v h => hle3 _ _ (hle _ _ h),
          fun j p hj hjp ρ hρ => ?_⟩, by simp at hk1v; omega⟩
        rcases Nat.lt_or_ge j k.val with h | h
        · obtain ⟨v, hv⟩ := hdone j p h hjp ρ hρ
          exact ⟨v, hle3 _ _ hv⟩
        · obtain rfl : j = k.val := by simp at hk1v; omega
          rw [hp] at hjp
          cases hjp
          obtain rfl := placeFun hπ hρ
          exact ⟨_, hnew⟩
  · simp only [hlt, ↓reduceIte, spec_ok]
    simp only [hlt,↓reduceIte,bind_ok] at running
    refine .inl ⟨trivial,valid,running,es2, hS2, hle, fun p hp π hπ => ?_⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
    have : j < reads.val.length := (List.getElem?_eq_some_iff.mp hj).1
    exact hdone j p (by simp at hlt; omega) hj π hπ

/-- **`paths::met_on`**: the entries met on the known paths, from the memo of all that were met. -/
theorem met_on_spec {M : Type} (buffer : eval.stacks.VisitBuffer M)
    (active : M → eval.outcome.Memo → Prop) (denied : M → eval.storage.Stop → Prop)
    {nodes : List ir.program.Node} (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {memo : eval.outcome.Memo} {es : List Entry} (hM : MetMemo w A nodes heap memo es)
    (hlen : es.length ≤ stepRoom) {known : eval.given.KnownPaths}
    (hH : KnownHeld nodes heap w.ctx (Memo.ofEntries es) known)
    (state : M)
    (beginMemo : ∀ m0, eval.outcome.Memo.new = ok m0 → ∃ t,
      (buffer.begin_memo state 0#usize = ok (.Ok m0,t) ∧ active t m0) ∨
      ∃ reason, buffer.begin_memo state 0#usize = ok (.Err reason,t) ∧ denied t reason)
    (write : Publishes buffer active denied es.length) :
    eval.paths.met_on buffer memo known state ⦃ r =>
      (∃ m es', r.1 = .Ok m.entries ∧ active r.2 m ∧
        eval.paths.met_on Lemma_irEvalStacksVisitBuffer memo known () = ok (.Ok m.entries,()) ∧
        MetSub w A nodes heap es m es' ∧
        ∀ kp ∈ known.paths.val, ∀ p ∈ kp.reads.val, ∀ π, PlaceRep nodes heap p π →
          ∃ o, Memo.ofEntries es' π = some o) ∨
      ∃ reason, r.1 = .Err reason ∧ denied r.2 reason ⦄ := by
  unfold eval.paths.met_on
  obtain ⟨m0, hm0e, hm0, hx0⟩ := spec_imp_exists MemoSpec.new_spec
  obtain ⟨t,⟨call,start⟩ | ⟨reason,call,stop⟩⟩ := beginMemo m0 hm0e
  case inr =>
    simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact .inr ⟨reason,rfl,stop⟩
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  unfold eval.paths.met_on_loop
  apply loop.spec_decr_nat
    (measure := fun s : M × eval.outcome.Memo × Usize => known.paths.val.length - s.2.2.val)
    (inv := fun s => active s.1 s.2.1 ∧
      eval.paths.met_on_loop Lemma_irEvalStacksVisitBuffer memo known () m0 0#usize =
        eval.paths.met_on_loop Lemma_irEvalStacksVisitBuffer memo known () s.2.1 s.2.2 ∧
      s.2.2.val ≤ known.paths.val.length ∧ ∃ es', MetSub w A nodes heap es s.2.1 es' ∧
      ∀ (j : Nat) (kp : eval.given.KnownPath), j < s.2.2.val → known.paths.val[j]? = some kp →
        ∀ p ∈ kp.reads.val, ∀ π, PlaceRep nodes heap p π → ∃ o, Memo.ofEntries es' π = some o)
  swap
  · exact ⟨start,rfl,by simp, [], ⟨⟨⟨by rw [hm0]; exact .nil, hx0⟩, by simp, by simp, by simp⟩,
      fun ρ v h => by simp [Memo.ofEntries] at h⟩, fun j kp hj => by simp at hj⟩
  rintro ⟨t, met, i⟩ ⟨valid,eq,hi, es', hS, hdone⟩
  simp only at hi hS hdone
  have running := congrArg id eq
  dsimp only at running
  conv_rhs at running => unfold eval.paths.met_on_loop
  rw [loop.eq_def] at running
  dsimp only at running
  unfold eval.paths.met_on_loop.body at running
  have hcap : known.paths.val.length ≤ Usize.max := known.paths.property
  unfold eval.paths.met_on_loop.body
  by_cases hlt : i < alloc.vec.Vec.len known.paths
  · have hlt' : i.val < known.paths.val.length := by simpa using hlt
    simp only [hlt, ↓reduceIte]
    have hp := List.getElem?_eq_getElem hlt'
    rw [vec_index_ok hp, bind_ok]
    have hd : (alloc.vec.Vec.deref known.paths.val[i.val].reads).val =
      known.paths.val[i.val].reads.val := by simp [alloc.vec.Vec.deref]
    refine spec_bind (add_met_spec hn hw hM hlen ?_ hS t valid write) ?_
    · rw [hd]
      intro p hpm
      obtain ⟨R, hR, hRe⟩ := hH _ (List.getElem_mem hlt')
      obtain ⟨π, hπR, hπ⟩ := Lemma.Link.QuerySearch.forall₂_mem_left hR hpm
      rcases hRe with rfl | ⟨K, I, hat⟩
      · cases hπR
      · obtain ⟨v, hv⟩ := instanceAt_vals hat π hπR
        exact ⟨π, _, hπ, hv⟩
    · rintro ⟨res,m,t1⟩ (⟨rfl,valid1,subcall,es2,hS2,hle,hall⟩ | ⟨reason,rfl,stop⟩)
      case inr =>
        simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
        exact .inr ⟨reason,rfl,stop⟩
      rw [hd] at hall
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,hk1,bind_ok,spec_ok]
      dsimp only at subcall
      simp only [hlt,↓reduceIte,vec_index_ok hp,bind_ok,subcall,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,hk1] at running
      refine ⟨⟨valid1,running,by simp at hk1v; omega, es2, hS2, fun j kp hj hjp p hpm π hπ => ?_⟩, by
        simp at hk1v; omega⟩
      rcases Nat.lt_or_ge j i.val with h | h
      · obtain ⟨o, ho⟩ := hdone j kp h hjp p hpm π hπ
        exact ⟨o, hle _ _ ho⟩
      · obtain rfl : j = i.val := by simp at hk1v; omega
        rw [hp] at hjp
        cases hjp
        exact hall p hpm π hπ
  · simp only [hlt, ↓reduceIte, spec_ok]
    refine .inl ⟨met,es',rfl,valid,?_,hS,fun kp hkp => ?_⟩
    · simp only [hlt,↓reduceIte,bind_ok] at running
      unfold eval.outcome.Memo.new at hm0e
      simp only [Lemma_irEvalStacksVisitBuffer.begin_memo,hm0e,bind_ok,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
      exact running
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hkp
    have : j < known.paths.val.length := (List.getElem?_eq_some_iff.mp hj).1
    exact hdone j kp (by simp at hlt; omega) hj

/-- What is known of the paths of a value in a memo is known in one that has the entries of the
places read on them. -/
theorem known_restrict {nodes : List ir.program.Node} {c : Ctx} {M M' : Memo} {F : Prop}
    {known : eval.given.KnownPaths} (hK : KnownRep nodes heap c M F known rv) (hle : M'.Le M)
    (hall : ∀ kp ∈ known.paths.val, ∀ p ∈ kp.reads.val, ∀ π, PlaceRep nodes heap p π →
      ∃ o, M' π = some o) : KnownRep nodes heap c M' F known rv := by
  intro k hk
  obtain ⟨q, i, kp, a1, a2, a3, a4, a5, a6, a7⟩ := hK k hk
  have heq : ∀ R, List.Forall₂ (PlaceRep nodes heap) kp.reads.val R → M.EqOn M' R := by
    intro R hR r hr
    obtain ⟨p, hp, hpr⟩ := Lemma.Ir.FFold.forall₂_right_mem hR hr
    obtain ⟨o, ho⟩ := hall kp (List.mem_of_getElem? a3) p hp r hpr
    rw [ho, hle _ _ ho]
  refine ⟨q, i, kp, a1, a2, a3, a4, a5, a6, fun hF => ?_⟩
  have a7 := a7 hF
  cases hc : kp.class with
  | Made =>
    rw [hc] at a7
    obtain ⟨j, I, rs, b1, b2, b3, b4⟩ := a7
    exact ⟨j, I, rs, b1, b2.congr (heq rs b4), b3, b4⟩
  | Pending b lb =>
    rw [hc] at a7
    obtain ⟨j, q', I, rs, b1, b0, b2, b3, b4⟩ := a7
    exact ⟨j, q', I, rs, b1, b0, b2.congr (heq rs b4), b3, b4⟩
  | Wrong => trivial

/-- The places read to find an instance are at most the parts of its path. -/
theorem instanceAt_length {c : Ctx} {M : Memo} {K : Key} {I : Instance} {rs : List Place}
    (h : InstanceAt c M K I rs) : rs.length ≤ K.length := by
  induction h with
  | root => exact Nat.zero_le _
  | app _ _ _ _ hq ih => subst hq; simp; omega
  | row _ _ _ _ _ hf _ hq ih =>
    subst hq
    cases hf <;> simp <;> omega

theorem knownLen_length {c : Ctx} {M : Memo} {k : Key} {n : Nat} (h : KnownLen c M k n) :
    n ≤ k.length := by
  rcases h with ⟨-, i, r, h, rfl⟩ | ⟨q, l, j, rest, i, r, rfl, -, -, -, h, rfl⟩ | rfl
  · exact instanceAt_length h
  · have := instanceAt_length h
    simp only [List.length_append]
    omega
  · exact Nat.zero_le _

theorem knownLens_sum {c : Ctx} {M : Memo} {ks : List Key} {ns : List Nat}
    (h : List.Forall₂ (KnownLen c M) ks ns) : ns.sum ≤ (ks.map List.length).sum := by
  induction h with
  | nil => exact le_rfl
  | cons h _ ih => have := knownLen_length h; simp only [List.sum_cons, List.map_cons]; omega

theorem amountPaths_cost (v : ReqVal) : ((amountPaths v).map List.length).sum ≤ v.cost := by
  cases v with
  | amount q fs =>
    simp only [amountPaths, ReqVal.cost, List.map_map]
    refine le_trans (List.sum_le_sum fun f _ => ?_) (Nat.le_add_left _ _)
    simp only [Function.comp_apply]
    omega
  | _ => simp [amountPaths]

theorem itemPaths_cost (v : ReqVal) : ((itemPaths v).map List.length).sum ≤ v.cost := by
  cases v with
  | range a b =>
    have h1 := amountPaths_cost a
    have h2 := amountPaths_cost b
    simp only [itemPaths, ReqVal.cost, List.map_append, List.sum_append]
    omega
  | _ => simpa only [itemPaths] using amountPaths_cost _

/-- The parts of the paths that a value names are at most its cost. -/
theorem pathsRead_cost (v : ReqVal) : (v.pathsRead.map List.length).sum ≤ v.cost := by
  cases v with
  | list items =>
    have h : ∀ xs : List ReqVal, ((xs.flatMap itemPaths).map List.length).sum ≤ ReqVal.costs xs := by
      intro xs
      induction xs with
      | nil => simp [ReqVal.costs]
      | cons x xs ih =>
        have := itemPaths_cost x
        simp only [List.flatMap_cons, List.map_append, List.sum_append, ReqVal.costs]
        omega
    have := h items
    simp only [ReqVal.pathsRead, ReqVal.cost]
    omega
  | _ => simpa only [ReqVal.pathsRead] using itemPaths_cost _

/-- There are at most `P` places met. -/
def MetMax (w : Late.World) (A : Annotations) (P : Nat) : Prop :=
  ∀ πs : List Place, πs.Nodup → (∀ π ∈ πs, Late.GoodP w A π ∧ Late.Rooted w A π) → πs.length ≤ P

/-- What following the paths of a value adds at most: one round for each place met that the memo `memo` did
not have, and one more. -/
def FollowSize (w : Late.World) (A : Annotations) (rv : ReqVal) (heap heap' : eval.heap.Heap)
    (memo memo' : eval.outcome.Memo) (stop : Prop) : Prop :=
  memo.entries.val.length ≤ memo'.entries.val.length ∧ ∀ K P, MetCost w A K → MetMax w A P →
    memo'.entries.val.length ≤ P ∧
    heap'.cells.val.length ≤ heap.cells.val.length + w.ctx.requestPaths +
      (memo'.entries.val.length - memo.entries.val.length + 1) * K ∧
    (stop → stepRoom < heap'.cells.val.length + P + K + 2 * rv.cost)

theorem MetMemo.length_le {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {es : List Entry} (h : MetMemo w A nodes heap memo es) {P : Nat}
    (hP : MetMax w A P) : es.length ≤ P := by
  have := hP _ h.nodup fun π hπ => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hπ
    exact h.good e he
  simpa using this

private theorem continue_bind {α β : Type} {x : Result α} {k : α → Result β} {P : β → Prop}
    (h : x ⦃ r => k r ⦃ y => P y ⦄ ⦄) : Std.bind x k ⦃ y => P y ⦄ :=
  spec_bind h (fun _ step => step)

/-- **`paths::follow_alone`**. -/
theorem follow_alone_spec (E : Env w A ctx heap)
    (V : Sup w A ctx heap place lu rvu Φ fb D m rv) {named : eval.paths.NamedPaths}
    {memo : eval.outcome.Memo} (hNO : NamedOk w A ctx.program.exprs.nodes.val ctx heap named memo) :
    eval.paths.follow_alone ctx heap named memo place (lu, rvu) ⦃ r =>
      (HeapExtends heap r.2.1 ∧ WfHeap ctx.program.exprs.nodes.val r.2.1 ∧ CellsSmall r.2.1) ∧
      FollowSize w A rv heap r.2.1 memo r.2.2.2 (∃ s, r.1 = .Err s) ∧
      match r.1 with
      | .Err s => s = .Index
      | .Ok f => NamedOk w A ctx.program.exprs.nodes.val ctx r.2.1 r.2.2.1 r.2.2.2 ∧
          FollowOk w A ctx.program.exprs.nodes.val r.2.1
            (Shape w.ctx Φ.instance.definition lu.val m.ty rv) rv f ⦄ := by
  let memo0 := memo
  unfold eval.paths.follow_alone
  apply continue_bind
  unfold eval.paths.try_follow_alone
  obtain ⟨r,tree,hr⟩ := spec_imp_exists (tree_room_spec V.val)
  unfold eval.request.Request.tree_room at tree
  obtain ⟨⟨r0,⟨⟩⟩,check,eq⟩ := (bind_eq_ok ..).mp tree
  cases ok_injective eq
  simp only [check,uncurry,bind_ok]
  cases r with
  | Err s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
    exact ⟨⟨heapExtends_refl _, E.wf.2.2.1, E.small⟩, ⟨Nat.le_refl _, fun K P _ hP =>
      ⟨by obtain ⟨es, hM, -⟩ := hNO; rw [hM.rep.1.length_eq]; exact hM.length_le hP, by omega, fun _ => by have := hr.2; omega⟩⟩, hr.1⟩
  | Ok u =>
  have hsr := hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  have hw : WfHeap ctx.program.exprs.nodes.val heap := E.wf.2.2.1
  obtain ⟨es0, hM0, hN0⟩ := hNO
  have hlen0 := hM0.rep.1.length_eq
  obtain ⟨k0, hk0, -⟩ := KnownBase.new (c := w.ctx) (heap := heap)
  obtain ⟨am,ys,collect,-,-⟩ := try_amounts_ok V.val hsr
  have hame : ctx.request.amounts rvu = ok am := by
    simp only [eval.request.Request.amounts,collect,bind_ok,uncurry]
  simp only [collect,bind_ok,uncurry,
    eval.paths.follow_rounds,hk0]
  apply continue_bind
  unfold eval.paths.follow_rounds_loop
  apply loop.spec_decr_nat
    (measure := fun s : eval.heap.Heap × eval.paths.NamedPaths × eval.outcome.Memo ×
        plan.occurrences.Direct × eval.given.KnownPaths × Bool =>
      (if s.2.2.2.2.2 then 1 else 0) + (stepRoom + 1 - s.2.2.1.entries.val.length))
    (inv := fun s => (HeapExtends heap s.1 ∧ WfHeap ctx.program.exprs.nodes.val s.1 ∧
        CellsSmall s.1) ∧ ∃ es, MetMemo w A ctx.program.exprs.nodes.val s.1 s.2.2.1 es ∧
      NInv ctx w.ctx s.1 (Memo.ofEntries es) s.2.1 ∧ es0.length ≤ es.length ∧
      (∀ K, MetCost w A K → s.1.cells.val.length + named.found.val.length ≤
        heap.cells.val.length + s.2.1.found.val.length +
          (es.length - es0.length + if s.2.2.2.2.2 then 0 else 1) * K) ∧
      (s.2.2.2.2.2 = false → es.length ≤ stepRoom ∧
        KnownFull ctx.program.exprs.nodes.val s.1 w.ctx (Memo.ofEntries es)
          (Shape w.ctx Φ.instance.definition lu.val m.ty rv) s.2.2.2.2.1 rv ∧
        KnownHeld ctx.program.exprs.nodes.val s.1 w.ctx (Memo.ofEntries es) s.2.2.2.2.1))
  swap
  · exact ⟨⟨heapExtends_refl _, hw, E.small⟩, es0, hM0, hN0, le_rfl, fun K _ => by simp, fun h => by cases h⟩
  rintro ⟨heap1, named1, memo, ⟨⟩, known, following⟩ ⟨⟨hext, hw1, hcs1⟩, es, hM, hN, hl0, hG, hK⟩
  simp only at hext hw1 hcs1 hM hN hG hK
  have E1 := E.mono hext hw1 hcs1
  have V1 := V.mono hext
  have hlen := hM.rep.1.length_eq
  unfold eval.paths.follow_rounds_loop.body
  cases following with
  | true =>
    simp only [↓reduceIte]
    refine spec_bind (follow_round_spec E1 V1 hsr hame hM hN known) ?_
    rintro ⟨r, named2, heap2, memo2, known2,⟨⟩⟩ ⟨⟨hext2, hw2, hcs2⟩, hr, hg⟩
    simp only at hext2 hw2 hcs2 hr hg
    simp only [↓reduceIte, Nat.add_zero] at hG
    have hext' := heapExtends_trans hext hext2
    simp only [uncurry_apply_pair]
    cases r with
    | Err s =>
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
      obtain ⟨hr, rfl⟩ := hr
      refine ⟨⟨hext', hw2, hcs2⟩, ⟨by omega, fun K P hK hP => ?_⟩, hr⟩
      obtain ⟨h1, h2, h3⟩ := hg K hK
      have h4 := hG K hK
      have h5 := hM.length_le hP
      rw [hlen, hlen0, Nat.succ_mul]
      exact ⟨h5, by omega, fun _ => by have := h3 s rfl; omega⟩
    | Ok b =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
    cases b with
    | true =>
      obtain ⟨hes, e, hM2, hN2⟩ := hr
      have hl2 := hM2.rep.1.length_eq
      simp only [List.length_append, List.length_cons, List.length_nil] at hl2
      refine ⟨⟨⟨hext', hw2, hcs2⟩, _, hM2, hN2, by simp; omega, fun K hK => ?_, fun h => by cases h⟩, ?_⟩
      · obtain ⟨h1, -, -⟩ := hg K hK
        have h4 := hG K hK
        have h7 : (es ++ [e]).length - es0.length + 0 = es.length - es0.length + 1 := by simp; omega
        simp only [↓reduceIte]
        rw [h7, Nat.succ_mul]
        omega
      simp only [↓reduceIte]
      omega
    | false =>
      obtain ⟨hes, rfl, hN2, hK2⟩ := hr
      refine ⟨⟨⟨hext', hw2, hcs2⟩, es, hM.mono hext2, hN2, hl0, fun K hK => ?_, fun _ => ⟨hes, hK2⟩⟩, ?_⟩
      · obtain ⟨h1, -, -⟩ := hg K hK
        have h4 := hG K hK
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.succ_mul]
        omega
      simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte,spec_ok,uncurry,bind_ok]
    obtain ⟨hes, hKF, hKH⟩ := hK rfl
    have hsize : ∀ stop : Prop, (∀ P : Nat, es.length ≤ P → stop →
        stepRoom < heap1.cells.val.length + P + 2 * rv.cost) → FollowSize w A rv heap heap1 memo0 memo stop := by
      intro stop h
      refine ⟨by unfold memo0; omega, fun K P hK hP => ?_⟩
      have h4 := hG K hK
      have h5 := hM.length_le hP
      have h7 := hN.2.2
      simp only [Bool.false_eq_true, ↓reduceIte] at h4
      rw [hlen, hlen0]
      rw [Nat.succ_mul] at h4 ⊢
      exact ⟨h5, by omega, fun hs => by have := h P h5 hs; omega⟩
    refine spec_bind (room_spec _) ?_
    intro r hr
    cases r with
    | Err s =>
      simp only [bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
      exact ⟨⟨hext, hw1, hcs1⟩, hsize _ fun P _ _ => by
        have : heapRoom < heap1.cells.val.length := by simpa using hr.2
        omega, hr.1⟩
    | Ok u =>
    simp only [bind_ok]
    obtain ⟨r2, hr2e, hr2⟩ := reads_room_budget hw1 V1.val hsr hame hKF (fun _ _ h => h)
      (refReads := List.replicate rv.cost ⟨Φ, .given lu.val fb⟩)
      (fun _ ns h => by
        rw [List.length_replicate]
        exact (knownLens_sum h).trans (pathsRead_cost rv))
    rw [hr2e, bind_ok]
    cases r2 with
    | Err s =>
      simp only [bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
      exact ⟨⟨hext, hw1, hcs1⟩, hsize _ fun P _ _ => by
        have := hr2.2; rw [List.length_replicate] at this; omega, hr2.1⟩
    | Ok u2 =>
      simp only [bind_ok]
      refine spec_bind (met_on_spec Lemma_irEvalStacksVisitBuffer (fun _ _ => True) (fun _ _ => False)
        E1.wf.1.1 hw1 hM hes hKH () ?_ ?_) ?_
      · intro m0 created
        unfold eval.outcome.Memo.new at created
        exact ⟨(),.inl ⟨by simp only [Lemma_irEvalStacksVisitBuffer.begin_memo,created,bind_ok],trivial⟩⟩
      · intro s m e dst _ _ _ push
        exact ⟨(),.inl ⟨by simp only [Lemma_irEvalStacksVisitBuffer.publish,push,bind_ok],trivial⟩⟩
      rintro ⟨v,t⟩ (⟨m1,es1,rfl,-,-,hS1,hall⟩ | ⟨reason,-,bad⟩)
      case inr => contradiction
      simp only [uncurry,bind_ok,spec_ok]
      exact ⟨⟨hext, hw1, hcs1⟩, hsize _ (fun _ _ h => by obtain ⟨_, h⟩ := h; cases h), ⟨es, hM, hN⟩, es1, hS1.1.rep.1, hS1.1.nodup, hS1.1.met, hS1.1.good,
        hS1.length_le.trans hes, hsr, known_restrict hKF.rep hS1.2 hall, hr2⟩

end Round

end Lemma.Link.Follow
