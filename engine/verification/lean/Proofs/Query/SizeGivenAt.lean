module

public import Proofs.Query.SizeNamed
public import Proofs.Query.SizeGiven
public import Proofs.QueryAbsStepSup

/-! The sizes of the rules of a `given` (`World::given_rules`): the rows that a request gives are the
one list of the place (`AbsStep.rows_pinned`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Classical
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Link.QueryTable Lemma.Link.HeapSpec Lemma.Link.WorldEnsure Lemma.Ir.Record
open Lemma.Ir.RecordJoin Lemma.Ir.QuerySimGiven Lemma.Link.QueryLists

variable {C : Caps} {ctx : eval.context.Ctx} {w : Late.World} {w₀ : World} {S : Start}
  {P I N W L K : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec} {id : Usize}
  {π : Place} {pi : eval.outcome.Place} {wd : eval.query.world.World} {heap : eval.heap.Heap}
  {ps : List Place}

/-- The set of outcomes of the step at a `given` whose request gives rows holds one list. -/
theorem rows_rep (hS : Stage c w) (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K)
    {Φ : Frame} {l n dd : Nat} {fb : Option Expr} (hm : Late.MadeP w c.ann S ⟨Φ, .given l fb⟩)
    (hb : Φ.instance.argument l = none) (hr : c.req (Φ.keyOf l) = some (.rows n)) {D : Definition}
    {m : MemberDecl} (hD : c.prog.definitions[Φ.instance.definition]? = some D)
    (hmd : D.member l = some m) (hT : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd))
    (hw : WfHeap nodes heap) {A : ARep} {sr : List Place} (hst : StepHyp w ⟨Φ, .given l fb⟩ A sr)
    {r : eval.query.table.Rep} (hA : RepRep nodes heap r A) :
    ∃ i, RepIn L heap.cells.val i 1 r := by
  have hcut : ¬ w.cut := fun h => by rw [hS.req h] at hr; cases hr
  have one : ∀ o, Late.MayOut w ⟨Φ, .given l fb⟩ o →
      o = .val (.list (rowsOf dd Φ.instance.path l n)) := fun o ho => by
    have ho := ho.sound hS.fam.sound
    rw [hS.wide hcut] at ho
    exact rows_pinned hS.setup hb hr hD hmd hT (Ch := chOf c c.ann) ho fb rfl
  have hnp : ¬ Late.MayBePresent w ⟨Φ, .given l fb⟩ := by
    rintro ⟨o, ho, hp⟩
    rw [one o ho] at hp
    exact RecordJoin.val_not_present _ hp
  obtain ⟨T, hT, hT1, -⟩ := hst
  have one' : ∀ o, Clo T o → Late.MayOut w ⟨Φ, .given l fb⟩ o := by
    rintro o (h | ⟨⟨p, hp, hpp⟩ | ⟨o₁, o₂, h1, h2, ha⟩, -⟩)
    · exact hT1 o h
    · exact absurd ⟨p, hT1 p hp, hpp⟩ hnp
    · rw [one _ (hT1 _ h1), one _ (hT1 _ h2)] at ha
      exact absurd rfl ha.1
  cases r with
  | Top p => exact ⟨_, Nat.le_refl _⟩
  | Single v => exact ⟨0, trivial⟩
  | Plain g p =>
  refine ⟨_, Nat.le_refl _, ?_⟩
  rcases A with q | s | ⟨f, q⟩
  · exact hA.elim
  · exact hA.elim
  obtain ⟨rfl, ⟨ls, hl, hlf⟩, -⟩ := hA
  have hmem : ∀ v ∈ q.lists, Late.MayOut w ⟨Φ, .given l fb⟩ (.val v) := fun v hv =>
    one' _ ((hT.lists _ _ rfl v (hT.listsLike v hv)).mpr hv)
  constructor
  · rw [idSetRep_length hl, hlf.length_eq]
    have hnd := nodup_forall₂_inj (valueRep_inj hw) hlf hl.2.1
    rcases hq : q.lists with _ | ⟨x, _ | ⟨y, zs⟩⟩
    · simp
    · simp
    · exfalso
      rw [hq] at hnd hmem
      have := (one _ (hmem x (by simp))).trans (one _ (hmem y (by simp))).symm
      cases this
      simp at hnd
  · intro v hv
    have hv' : v.val ∈ ls := by rw [← hl.1]; exact List.mem_map_of_mem hv
    obtain ⟨x, hx, hrx⟩ := QuerySearch.forall₂_mem_left hlf hv'
    refine ⟨hrx.lt, ?_⟩
    have ho : OutcomeRep nodes heap (.Val v) (.val x) := .val hrx
    exact (outLen_le ho).trans (B.list (π := ⟨Φ, .given l fb⟩) (hs.made hm) (.inl
      ⟨fun h => hnp ((hs.top hm.1).mpr h), .inl ⟨x, rfl, hs.out hm.1 (hmem x hx)⟩⟩))

/-- `given_rows`, whose set of outcomes is read only when the request gives rows. -/
theorem given_rows_size {n : Nat} (c : eval.context.Ctx) (h : eval.heap.Heap) (s : Option Usize)
    (ty : ir.syntax.Ty) (r : eval.query.table.Rep) (e : eval.query.world.Elems)
    (hr : ∀ v k, s = some v → c.request.values.val[v.val]? = some (.Rows k) →
      Post (eval.context.Ctx.row_definition ty) fun o => ∀ d, o = some d →
        ∃ i, RepIn n h.cells.val i 1 r) :
    Post (eval.query.world.given_rows c h s ty r e) fun r =>
      OnStop r.1 (Full (h.cells.val.length + 2 * n)) ∧ Grew h (2 * n) r.2.1 := by
  have nop : OnStop (.Ok () : core.result.Result Unit eval.query.table.Halt)
      (Full (h.cells.val.length + 2 * n)) ∧ Grew h (2 * n) h :=
    ⟨trivial, (Grew.refl h).mono (Nat.zero_le _)⟩
  unfold eval.query.world.given_rows
  refine post_bind (P := fun b => b = true →
    ∃ v k, s = some v ∧ c.request.values.val[v.val]? = some (.Rows k)) ?_ ?_
  · cases s with
    | none => exact post_ok.mpr (by simp)
    | some v =>
      refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun y hy => ?_
      cases y <;> refine post_ok.mpr ?_
      case Rows k => exact fun _ => ⟨v, k, rfl, hy⟩
      all_goals simp
  intro b hb
  cases b with
  | false => exact post_ok.mpr nop
  | true =>
  obtain ⟨v, k, h1, h2⟩ := hb rfl
  simp only [↓reduceIte]
  refine post_bind (hr v k h1 h2) fun o ho => ?_
  cases o with
  | none => exact post_ok.mpr nop
  | some d =>
  obtain ⟨i, hi⟩ := ho d rfl
  clear nop ho hr hb
  have rows := eval_query_world_add_list_elements h r e hi
  rw [Nat.one_mul] at rows
  simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
  world_auto

/-- `given_rules` after `supplied_rules`. -/
theorem given_tail_size (hS : Stage c w) (hs : Seen w w₀ c.ann S)
    (B : Bounds w₀ c.ann S P I N W L K) (hL : L = C.len) {Φ : Frame} {l : Usize}
    {fb : Option Expr} (A : At nodes c w R E id.val ⟨Φ, .given l.val fb⟩ pi wd heap ps)
    (hmd : Late.MadeP w c.ann S ⟨Φ, .given l.val fb⟩) (hfit : WorldEnsure.Fit heap 64)
    (hb : Φ.instance.argument l.val = none) (hl : NatRep l l.val) {D : Definition} {m0 : MemberDecl}
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l.val = some m0)
    {j : Option Usize} (hctx : wd.ctx = ctx) {d inst : Usize}
    (hd : d.val = Φ.instance.definition) (hi : InstanceRep nodes heap inst.val Φ.instance)
    {step rep : eval.query.table.Rep} {D0 : ARep} {sr : List Place} (hD0 : RepRep nodes heap step D0)
    (hst : StepHyp w ⟨Φ, .given l.val fb⟩ D0 sr) {el : eval.query.world.Elems}
    (hw : Held C ctx wd heap) :
    Post (do
    let o1 ← eval.context.Ctx.member ctx d l
    match o1 with
    | none => fail Error.panic
    | some m =>
      let (global, self2, heap2) ←
        eval.query.world.World.supplies wd heap pi.frame l
      let path ← eval.cells.instance_path heap2 inst
      let (key, heap3) ←
        eval.cells.path_push heap2 path (eval.heap.Seg.Label l)
      let supplied ← eval.request.Request.lookup ctx.request key
      let (r1, heap4, el1) ←
        eval.query.world.given_rows ctx heap3 supplied m.ty step el
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let b1 := core.option.Option.is_none supplied
        if b1
        then
          let (r2, self3, el2) ←
            eval.query.world.World.fallback_elements self2 pi.frame j
              el1
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok global, self3, heap4, rep, el2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Bool (core.convert.FromSame eval.query.table.Halt)
                residual
            ok (r3, self3, heap4, rep, el2)
        else ok (core.result.Result.Ok global, self2, heap4, rep, el1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Bool (core.convert.FromSame eval.query.table.Halt) residual
        ok (r2, self2, heap4, rep, el1) : Result _)
      fun r => Adds C ctx wd heap (2 * C.len + 3) r.1 r.2.1 r.2.2.1 := by
  have hcx := hS.ctx
  subst hcx
  subst hctx
  have hca := (At.penv hS A).agree
  refine post_bind (post_spec (given_member hca.prog hca.tables d l)) ?_
  intro o ho
  rw [hd, hD] at ho
  dsimp only at ho
  rw [hm] at ho
  obtain ⟨mr, rfl, hmr⟩ := ho
  simp only
  refine post_bind (post_and (post_spec (supplies_at hS A (hfit.room (by omega)) A.rep.1 hl))
    (eval_query_world_World_supplies hw pi.frame l)) ?_
  rintro ⟨b, W1, heap1⟩ ⟨⟨hbs, hg1, p1, hW1, hI1⟩, z1⟩
  dsimp only [uncurry] at hbs hg1 hW1 z1 ⊢
  have M1 := A.paths hS hI1 hg1
  rw [← hW1] at M1
  obtain ⟨M1, A1⟩ := M1
  have hctx1 : W1.ctx = wd.ctx := by rw [hW1]
  have hfit1 := hfit.grew hg1
  have hi1 := heapExtends_instance hg1.1 hi
  refine post_bind (post_spec (gv_instance_path hi1)) ?_
  intro path hpath
  refine post_bind (post_and (post_spec (Apply.path_push_grew (Machine.gvInternAt_of A.exprs)
    (s := .Label l) (g := .label l.val) hg1.2.1 (hfit1.room (by omega)) hpath hl))
    (eval_cells_path_push _ _ _)) ?_
  rintro ⟨key, heap2⟩ ⟨⟨hg2, hkey⟩, g2⟩
  dsimp only [uncurry] at hg2 hkey g2 ⊢
  obtain ⟨M2, A2⟩ := A1.grew hg2
  have hext2 := heapExtends_trans hg1.1 hg2.1
  have hreq := (At.penv hS A2).req
  rw [hctx1] at hreq
  refine post_bind (post_spec (given_request_lookup hg2.2.1 hreq hkey)) ?_
  intro supplied hsup
  refine post_bind (given_rows_size (n := L) _ _ _ _ _ _ fun v k hv hk => ?_) ?_
  · rcases hsup with ⟨h, -⟩ | ⟨v', y, h, hy, hry⟩
    · rw [hv] at h; cases h
    rw [hv] at h
    cases h
    obtain ⟨y', hy', hiff⟩ := reqVal_cell hy
    cases hy'.symm.trans hk
    obtain ⟨n, rfl⟩ := hiff.mp ⟨k, rfl⟩
    refine post_mono (post_spec (Encode.row_definition_agree mr.ty m0.ty hmr.2.1)) ?_
    rintro o ⟨-, ho⟩ f hf
    exact rows_rep hS hs B hmd hb hry hD hm (ho f hf) hg2.2.1 hst
      (WorldMono.repRep_mono hext2 hD0)
  rintro ⟨r1, heap3, el1⟩ ⟨z3, z4⟩
  dsimp only [uncurry] at z3 z4 ⊢
  subst hL
  have z5 := z1.size
  have z6 := g2.size
  have z7 := z1.caps.mono (g2.cells.trans z4.cells)
  have z8 := z4.size
  have z9 := z1.cells.trans (g2.cells.trans z4.cells)
  unfold held at z5
  have fall := fun f b e => eval_query_world_World_fallback_elements z7 f b e
  clear hsup hreq hkey hpath hi1 M1 M2 A1 A2 A hst hmr hca B hs hS hI1 hW1
  size_walk
  all_goals size_end

/-- **`World::given_rules`**. -/
theorem given_rules_size (hS : Stage c w) (hrep : c.Representable) (hδ : c.δ = δRust)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S))
    (A : At nodes c w R E id.val π pi wd heap ps) (hmd : Late.MadeP w c.ann S π)
    (hfit : WorldEnsure.Fit heap 0) {step rep : eval.query.table.Rep} {D0 B0 : ARep}
    {sr : List Place} (hD0 : RepRep nodes heap step D0) (hst : StepHyp w π D0 sr)
    (hB : RepOf nodes heap rep B0) {el : eval.query.world.Elems} {T0 : Thunk → Prop}
    {F : Place → Prop} (hel : ElemsOf nodes heap ps el T0 F) (hw : Held C ctx wd heap) :
    Post (eval.query.world.World.given_rules wd heap pi step rep el) fun r =>
      Adds C ctx wd heap (givenRules C) r.1 r.2.1 r.2.2.1 := by
  have hcx := hS.ctx
  subst hcx
  have nop : ∀ {b}, Adds C ctx wd heap (givenRules C)
      (.Ok b : core.result.Result Bool _) wd heap := fun {b} => ⟨trivial, .refl hw _⟩
  obtain ⟨Φ, x⟩ := π
  have hN := A.known.core.nodesEq
  rcases given_node A.rep.2 with ⟨u, j, l, fb, hnode, rfl, ⟨hul, hlt⟩, hj⟩ | ⟨n, hn, hG, hx⟩
  swap
  · rw [given_rules_other (hN ▸ hn) hG]
    exact post_ok.mpr nop
  subst hul
  unfold eval.query.world.World.given_rules
  rw [s1_node_index wd.ctx pi _ (hN ▸ hnode), bind_ok]
  dsimp only
  refine post_bind (post_spec (gv_frame_instance A.rep.1)) fun i hi => ?_
  refine post_bind (post_spec (gv_instance_argument hi u)) fun o ho => ?_
  cases o with
  | some t =>
    simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
    exact post_ok.mpr nop
  | none =>
  have hb : Φ.instance.argument u.val = none := ho
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨D, m, hD, hm⟩ := given_member_of_good hS A.good
  refine post_bind (post_spec (gv_instance_definition hi)) fun d hd => ?_
  refine post_bind (post_and (post_spec (unsettled_spec hS hrep hδ A hfit A.rep.1 ⟨rfl, hlt⟩ hD hm))
    (eval_query_world_World_unsettled hw pi.frame u)) ?_
  rintro ⟨r, W1, heap1⟩ ⟨⟨hr, hg1, M1, A1⟩, z1, z2⟩
  dsimp only [uncurry] at hr hg1 M1 A1 z1 z2 ⊢
  have y1 := z2.size
  cases r with
  | Err s =>
    refine post_ok.mpr ⟨?_, z2.mono (by unfold givenRules; omega)⟩
    exact stopOf_stop.mpr (by
      have : Full C.tree := z1
      unfold Full givenRules held at *; omega)
  | Ok b =>
  have hun : b = true ↔ w.Unsettled Φ u.val m.ty := hr
  simp only
  have hfit1 := hfit.grew hg1
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hctx1 : W1.ctx = ctx := z2.caps.same
    rw [M1.step.ctx.symm.trans hctx1]
    refine post_mono (given_tail_size hS hs B hC.len A1 hmd (hfit1.mono (by omega)) hb
      ⟨rfl, hlt⟩ hD hm hctx1 hd.1 (heapExtends_instance hg1.1 hi)
      (WorldMono.repRep_mono hg1.1 hD0) hst z2.caps) ?_
    rintro r ⟨a, b⟩
    have := hC.lists
    refine ⟨a.mono fun h => h.mono ?_, (z2.trans b).mono ?_⟩ <;>
      (unfold givenRules; rw [this]; omega)
  | true =>
    have hU := hun.mp rfl
    simp only [↓reduceIte]
    have E1 := At.penv hS A1
    refine post_bind (post_and (post_spec (supplied_rules_spec (w := w) (W := W1)
      ⟨(A1.ctxRep hS).1, A1.known.core.wfCtx.1, hδ, E1.agree.tables⟩ A1.known.core.nodesEq hg1.2.1
      A1.known.core.small (hfit1.mono (by omega)) A1.rep hb hD hm hU
      (fun dd h => by
        by_cases hc : w.cut
        · exact A1.known.core.kind.mpr hc
        · exact absurd h (unsettled_no_rows hS hc A.good hD hm hU dd)) (hB.mono hg1.1)
      (hel.mono hg1.1 (List.prefix_refl ps)).1))
      (eval_query_world_World_supplied_rules z2.caps pi rep el)) ?_
    rintro ⟨r1, W2, heap2, rep2, el2⟩ ⟨⟨hW2, herr, hok⟩, z3, z4⟩
    dsimp only [uncurry] at hW2 herr hok z3 z4 ⊢
    subst hW2
    have y2 := z4.size
    refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
    swap
    · refine post_residual (post_ok.mpr ⟨StopOf.mono z3 fun h => h.mono ?_, (z2.trans z4).mono ?_⟩) <;>
        (unfold givenRules; omega)
    obtain ⟨hext2, hw2, hsm2, hfit2, -, -, -⟩ := hok () rfl
    obtain ⟨M2, A2⟩ := A1.grow hext2 hw2 hsm2
    have hext := heapExtends_trans hg1.1 hext2
    have hctx1 : W2.ctx = ctx := z2.caps.same
    rw [M1.step.ctx.symm.trans hctx1]
    refine post_mono (given_tail_size hS hs B hC.len A2 hmd (hfit2.mono (by omega)) hb
      ⟨rfl, hlt⟩ hD hm hctx1 hd.1 (heapExtends_instance hext hi) (WorldMono.repRep_mono hext hD0)
      hst z4.caps) ?_
    rintro r ⟨a, b⟩
    have := hC.lists
    refine ⟨a.mono fun h => h.mono ?_, ((z2.trans z4).trans b).mono ?_⟩ <;>
      (unfold givenRules; rw [this]; omega)

end Lemma.Size
