module

public import Proofs.Query.WorldHeap
public import Proofs.Query.DirectLate
public import Proofs.Query.WalkCalls
public import Proofs.Query.RuleKey
public import Proofs.Query.WorldStage

/-! **A list operator whose list may be present**: `body_rules` of `world.rs`. It reads the list
and the body at the unknown element (`bodyPlace`), joins `Top` (and for `product` the record of the
body), and for `map` adds the body at the unknown element to the elements. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.Lists
open plan.occurrences.Direct.Insts Lemma.Link.WorldStorage

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-! ## The node -/

/-- The nodes of a list operator with a body: the list, the body, whether it is `product`, whether
it is `map`. -/
def bodyNode2 : ir.program.Node → Option (Usize × Usize × Bool × Bool)
  | .Map l b => some (l, b, false, true)
  | .Filter l b | .Sort l b _ | .Find l b | .Any l b | .All l b | .Sum l b _ =>
    some (l, b, false, false)
  | .Product l b => some (l, b, true, false)
  | _ => none

theorem bodyNode2_of_expr {i : Nat} {x : Expr} (hx : ExprRep nodes i x) :
    ∃ n, nodes[i]? = some n ∧
      ((x.bodyOp? = none ∧ bodyNode2 n = none) ∨
       ∃ l b ul ub pb mb, x.bodyOp? = some (l, b) ∧ bodyNode2 n = some (ul, ub, pb, mb) ∧
         ExprRep nodes ul.val l ∧ ExprRep nodes ub.val b ∧ (pb = true ↔ x = .product l b) ∧
         (mb = true ↔ x = .map l b)) := by
  cases hx <;> refine ⟨_, by assumption, ?_⟩ <;>
    first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr ⟨_, _, _, _, _, _, rfl, rfl, by assumption, by assumption, by simp, by simp⟩

/-- The body frame and both read IDs are known. A product recalls the
body, and a map registers its pending thunk after the outcome join. -/
def bodyTail {M : Type} (records : eval.query.world.RecordBuffer M)
    (ids : eval.table.IndexBuffer M) (maps : eval.steps_lists.MapBuffer M) (host5 : M)
    (self3 : eval.query.world.World) (heap2 : eval.heap.Heap)
    (rep : eval.query.table.Rep) (reads2 : eval.query.table.IdSet) (el : eval.query.world.Elems)
    (val2 b : Usize) (product map : Bool) :
    Result ((core.result.Result Unit eval.query.table.Halt) ×
      eval.query.world.World × eval.heap.Heap × eval.query.table.Rep ×
      eval.query.table.IdSet × eval.query.world.Elems × M) := do
  if product
  then
    let (r7, self4, host6) ←
      eval.query.world.World.try_recall records self3
        { frame := val2, expr := b } host5
    let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r7
    match cf5 with
    | core.ops.control_flow.ControlFlow.Continue val3 =>
      let (r8, host7) ←
        eval.query.table.Rep.try_join ids rep
          val3.rep host6
      let r9 ← eval.query.astep.lists.allocated r8
      let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r9
      match cf6 with
      | core.ops.control_flow.ControlFlow.Continue val4 =>
        let (r10, host8) ←
          eval.query.table.Parts.try_empty ids
            host7
        let r11 ← eval.query.astep.lists.allocated r10
        let cf7 ←
          core.result.Result.Insts.CoreOpsTry.branch r11
        match cf7 with
        | core.ops.control_flow.ControlFlow.Continue val5 =>
          let (r12, host9) ←
            eval.query.table.Rep.try_join ids
              val4 (eval.query.table.Rep.Top val5) host8
          let r13 ← eval.query.astep.lists.allocated r12
          let cf8 ←
            core.result.Result.Insts.CoreOpsTry.branch r13
          match cf8 with
          | core.ops.control_flow.ControlFlow.Continue val6 =>
            if map
            then
              let (r14, host10, heap3) ←
                maps.stepsListBufferInst.pending
                  host9 heap2 b val2
              let r15 ← eval.query.astep.lists.allocated r14
              let cf9 ←
                core.result.Result.Insts.CoreOpsTry.branch r15
              match cf9 with
              | core.ops.control_flow.ControlFlow.Continue val7
                =>
                let (r16, is, host11) ←
                  eval.query.table.IdSet.try_insert
                    ids el.elems val7 host10
                let r17 ← eval.query.astep.lists.allocated r16
                let cf10 ←
                  core.result.Result.Insts.CoreOpsTry.branch r17
                match cf10 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  ok (core.result.Result.Ok (), self4, heap3,
                    val6, reads2, { el with elems := is },
                    host11)
                | core.ops.control_flow.ControlFlow.Break
                  residual =>
                  let r18 ←
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      Unit (core.convert.FromSame
                      eval.query.table.Halt) residual
                  ok (r18, self4, heap3, val6, reads2,
                    { el with elems := is }, host11)
              | core.ops.control_flow.ControlFlow.Break residual
                =>
                let r16 ←
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame
                    eval.query.table.Halt) residual
                ok (r16, self4, heap3, val6, reads2, el, host10)
            else
              ok (core.result.Result.Ok (), self4, heap2, val6,
                reads2, el, host9)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r14 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame
                eval.query.table.Halt) residual
            ok (r14, self4, heap2, val4, reads2, el, host9)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r12 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame eval.query.table.Halt)
              residual
          ok (r12, self4, heap2, val4, reads2, el, host8)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r10 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame eval.query.table.Halt)
            residual
        ok (r10, self4, heap2, rep, reads2, el, host7)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r8 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame eval.query.table.Halt)
          residual
      ok (r8, self4, heap2, rep, reads2, el, host6)
  else
    let (r7, host6) ←
      eval.query.table.Parts.try_empty ids host5
    let r8 ← eval.query.astep.lists.allocated r7
    let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r8
    match cf5 with
    | core.ops.control_flow.ControlFlow.Continue val3 =>
      let (r9, host7) ←
        eval.query.table.Rep.try_join ids rep
          (eval.query.table.Rep.Top val3) host6
      let r10 ← eval.query.astep.lists.allocated r9
      let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r10
      match cf6 with
      | core.ops.control_flow.ControlFlow.Continue val4 =>
        if map
        then
          let (r11, host8, heap3) ←
            maps.stepsListBufferInst.pending
              host7 heap2 b val2
          let r12 ← eval.query.astep.lists.allocated r11
          let cf7 ←
            core.result.Result.Insts.CoreOpsTry.branch r12
          match cf7 with
          | core.ops.control_flow.ControlFlow.Continue val5 =>
            let (r13, is, host9) ←
              eval.query.table.IdSet.try_insert
                ids el.elems val5 host8
            let r14 ← eval.query.astep.lists.allocated r13
            let cf8 ←
              core.result.Result.Insts.CoreOpsTry.branch r14
            match cf8 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok (), self3, heap3, val4,
                reads2, { el with elems := is }, host9)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r15 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame
                  eval.query.table.Halt) residual
              ok (r15, self3, heap3, val4, reads2,
                { el with elems := is }, host9)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r13 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame
                eval.query.table.Halt) residual
            ok (r13, self3, heap3, val4, reads2, el, host8)
        else
          ok (core.result.Result.Ok (), self3, heap2, val4,
            reads2, el, host7)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r11 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame eval.query.table.Halt)
            residual
        ok (r11, self3, heap2, rep, reads2, el, host7)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r9 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame eval.query.table.Halt)
          residual
      ok (r9, self3, heap2, rep, reads2, el, host6)

/-- The rest of `body_rules` once the node is known: the list `l`, the body `b`, whether it is
`product`, whether it is `map` (the text of the translation). -/
def bodyCore {M : Type} (records : eval.query.world.RecordBuffer M)
    (ids : eval.table.IndexBuffer M) (maps : eval.steps_lists.MapBuffer M) (state : M)
    (self : eval.query.world.World) (heap : eval.heap.Heap) (pi : eval.outcome.Place)
    (rep : eval.query.table.Rep) (reads : eval.query.table.IdSet) (el : eval.query.world.Elems)
    (l b : Usize) (product map : Bool) :
    Result ((core.result.Result Unit eval.query.table.Halt) ×
      eval.query.world.World × eval.heap.Heap × eval.query.table.Rep ×
      eval.query.table.IdSet × eval.query.world.Elems × M) := do
  let (r, self1, host1) ←
    eval.query.world.World.try_recall records self
      { pi with expr := l } state
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b1 ← eval.query.table.Rep.is_top val.rep
    if b1
    then
      let (r1, self2, reads1, host2) ←
        eval.query.world.World.try_insert_id records self1
          { pi with expr := l } reads host1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r2, host3, heap1) ←
          maps.stepsListBufferInst.pending host2 heap l
            pi.frame
        let r3 ← eval.query.astep.lists.allocated r2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (r4, host4, heap2) ←
            maps.bind host3 heap1 pi val1 0#usize
          let r5 ← eval.query.astep.lists.allocated r4
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let (r6, self3, reads2, host5) ←
              eval.query.world.World.try_insert_id records self2
                { frame := val2, expr := b } reads1 host4
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              bodyTail records ids maps host5 self3 heap2 rep reads2 el val2 b product map
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r7 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame eval.query.table.Halt) residual
              ok (r7, self3, heap2, rep, reads2, el, host5)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r6 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame eval.query.table.Halt) residual
            ok (r6, self2, heap2, rep, reads1, el, host4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame eval.query.table.Halt) residual
          ok (r4, self2, heap1, rep, reads1, el, host3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame eval.query.table.Halt) residual
        ok (r2, self2, heap, rep, reads1, el, host2)
    else ok (core.result.Result.Ok (), self1, heap, rep, reads, el, host1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame eval.query.table.Halt) residual
    ok (r1, self1, heap, rep, reads, el, host1)

theorem body_rules_none {M : Type} (records : eval.query.world.RecordBuffer M)
    (ids : eval.table.IndexBuffer M) (maps : eval.steps_lists.MapBuffer M) (state : M)
    {self : eval.query.world.World} {heap : eval.heap.Heap}
    {pi : eval.outcome.Place} {rep : eval.query.table.Rep} {reads : eval.query.table.IdSet}
    {el : eval.query.world.Elems} {n : ir.program.Node}
    (hn : self.ctx.program.exprs.nodes.val[pi.expr.val]? = some n) (hb : bodyNode2 n = none) :
    eval.query.world.World.body_rules records ids
      maps self heap pi rep reads el state =
      ok (core.result.Result.Ok (), self, heap, rep, reads, el, state) := by
  unfold eval.query.world.World.body_rules
  rw [s1_node_index self.ctx pi n hn, bind_ok]
  cases n <;> simp only [bodyNode2, reduceCtorEq] at hb <;> simp only [eval.query.world.body_op, bind_ok]

theorem body_rules_some {M : Type} (records : eval.query.world.RecordBuffer M)
    (ids : eval.table.IndexBuffer M) (maps : eval.steps_lists.MapBuffer M) (state : M)
    {self : eval.query.world.World} {heap : eval.heap.Heap}
    {pi : eval.outcome.Place} {rep : eval.query.table.Rep} {reads : eval.query.table.IdSet}
    {el : eval.query.world.Elems} {n : ir.program.Node} {l b : Usize} {pb mb : Bool}
    (hn : self.ctx.program.exprs.nodes.val[pi.expr.val]? = some n)
    (hb : bodyNode2 n = some (l, b, pb, mb)) :
    eval.query.world.World.body_rules records ids
      maps self heap pi rep reads el state =
      bodyCore records ids maps state self heap pi rep reads el l b pb mb := by
  unfold eval.query.world.World.body_rules
  rw [s1_node_index self.ctx pi n hn, bind_ok]
  cases n <;> simp only [bodyNode2, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hb <;>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hb <;> simp only [eval.query.world.body_op, bind_ok] <;> rfl

/-! ## The elements of `map` -/

theorem mapEls_notTop {R : Place → ARec} {Φ : Frame} {x l b : Expr}
    (hbo : x.bodyOp? = some (l, b)) (ht : (R ⟨Φ, l⟩).rep.isTop = false) :
    mapEls R ⟨Φ, x⟩ = [] := by
  cases x <;> simp only [Expr.bodyOp?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hbo <;>
    simp [mapEls]
  obtain ⟨rfl, rfl⟩ := hbo
  simp [ht]

theorem mapEls_notMap {R : Place → ARec} {Φ : Frame} {x l b : Expr}
    (hm : x ≠ .map l b) (hbo : x.bodyOp? = some (l, b)) : mapEls R ⟨Φ, x⟩ = [] := by
  cases x <;> simp only [Expr.bodyOp?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hbo <;>
    simp [mapEls]
  obtain ⟨rfl, rfl⟩ := hbo
  exact absurd rfl hm

theorem mapEls_map {R : Place → ARec} {Φ : Frame} {l b : Expr}
    (ht : (R ⟨Φ, l⟩).rep.isTop = true) :
    mapEls R ⟨Φ, .map l b⟩ = [.pending b (bodyPlace ⟨Φ, .map l b⟩ l b).frame] := by
  simp [mapEls, ht]

theorem mapEls_none {R : Place → ARec} {Φ : Frame} {x : Expr} (hbo : x.bodyOp? = none) :
    mapEls R ⟨Φ, x⟩ = [] := by
  cases x <;> simp_all [Expr.bodyOp?, mapEls]

/-- **`body_rules` once the node is known.** -/
theorem body_core_spec (hS : Stage c w) {Φ : Frame} {x l b : Expr}
    (A : At nodes c w R E id.val ⟨Φ, x⟩ pi W heap ps) (hfit : Fit heap 0)
    (hbo : x.bodyOp? = some (l, b)) {ul ub : Usize} (hul : ExprRep nodes ul.val l)
    (hub : ExprRep nodes ub.val b) {pb mb : Bool} (hpb : pb = true ↔ x = .product l b)
    (hmb : mb = true ↔ x = .map l b) {rep : eval.query.table.Rep} {B : ARep}
    (hB : RepOf nodes heap rep B)
    {reads : eval.query.table.IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S)
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    bodyCore Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalSteps_listsMapBuffer () W heap pi rep reads el ul ub pb mb ⦃ r =>
      Post nodes c w R E id.val ⟨Φ, x⟩ W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' => Fit r.2.2.1 16 ∧
        RepOf nodes r.2.2.1 r.2.2.2.1 (bodyRep R ⟨Φ, x⟩ B) ∧
        PlacesOf ps' r.2.2.2.2.1 (fun σ => S σ ∨ σ ∈ bodyReads R ⟨Φ, x⟩) ∧
        ElemsOf nodes r.2.2.1 ps' r.2.2.2.2.2.1 (fun t => T0 t ∨ t ∈ mapEls R ⟨Φ, x⟩) F ∧
        Late.ARec.Rep w ⟨Φ, l⟩ (R ⟨Φ, l⟩) ∧
        (x = .product l b → Late.MayBePresent w ⟨Φ, l⟩ →
          Late.ARec.Rep w (bodyPlace ⟨Φ, x⟩ l b) (R (bodyPlace ⟨Φ, x⟩ l b))) ⦄ := by
  have H := hS.fam.ranked
  have hwe := A.exprs
  have hp := A.rep
  have hlp : PlaceRep nodes heap { pi with expr := ul } ⟨Φ, l⟩ := ⟨hp.1, hul⟩
  have hbl := below_operand H A.good (Or.inl (by simp [hbo] : x.bodyOp?.map (·.1) = some l))
  unfold bodyCore bodyTail
  simp only [try_recall_eq,try_insert_eq,Lemma_irEvalSteps_listsMapBuffer.bind,
    Lemma_irEvalStepsListBuffer.pending,direct_insert_id,join_eq,direct_empty_parts,
    eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
    Std.bind_assoc,uncurry,bind_ok]
  refine spec_bind (recall_spec A hlp hbl) ?_
  rintro ⟨r, W1⟩ hr1
  simp only
  cases r with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    exact hr1.err
  | Ok lr =>
  simp only [bind_ok]
  obtain ⟨ps1, n1, M1, K1, ⟨⟨hlr, -⟩, hrec, -⟩⟩ := hr1
  dsimp only at M1 K1
  have A1 := A.next M1 K1
  refine spec_bind (rep_is_top_spec hlr) ?_
  intro bt hbt
  cases bt with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    have hnt : (R ⟨Φ, l⟩).rep.isTop = false := by
      cases e : (R ⟨Φ, l⟩).rep with
      | top P => cases hbt.mpr ⟨P, e⟩
      | _ => rfl
    refine ⟨ps1, n1, M1, K1, hfit.mono (by omega), ?_,
      (hr.mono M1.step.places).congr fun σ => ?_,
      ⟨hel.1.congr fun t => ?_, hel.2.mono M1.step.places⟩, hrec, fun _ hm => ?_⟩
    · simp only [bodyRep, hbo, hnt, Bool.false_eq_true, ↓reduceIte]; exact hB
    · simp [bodyReads, hbo, hnt]
    · simp [mapEls_notTop hbo hnt]
    · rw [(Lemma.Ir.AbsStep.rep_isTop hrec).mpr hm] at hnt; cases hnt
  | true =>
  have htop : (R ⟨Φ, l⟩).rep.isTop = true := by
    obtain ⟨P, hP⟩ := hbt.mp rfl
    rw [hP]; rfl
  have hbb : Below w c.ann ⟨Φ, x⟩ (bodyPlace ⟨Φ, x⟩ l b) :=
    below_body H A.good hbo ((Lemma.Ir.AbsStep.rep_isTop hrec).mp htop)
  simp only [↓reduceIte]
  refine spec_bind (insert_id_spec A1 hlp (hr.mono M1.step.places)) ?_
  rintro ⟨r, W2, reads1⟩ hr2
  simp only
  cases r with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    exact hr2.err.after M1
  | Ok i =>
  simp only [bind_ok]
  obtain ⟨ps2, n2, M2, K2, hi⟩ := hr2
  dsimp only at M2 K2 hi
  have A2 := A1.next M2 K2
  have M02 := M1.trans M2
  have hrd1 := hi
  refine spec_bind (thunk_pending_spec heap ul pi.frame l Φ A2.known.wf hwe
    (hfit.room (by omega)) hul hp.1) ?_
  rintro ⟨lt, heap1⟩ ⟨hg1, hlt⟩
  simp only
  have hfit1 := hfit.grew hg1
  have hp1 := heapExtends_place hg1.1 hp
  refine spec_bind (frame_extend_spec heap1 pi.frame pi.expr lt 0#usize Φ x _ 0 hg1.2.1 hwe
    (hfit1.room (by omega)) hp1.1 hp1.2 hlt ⟨rfl, by unfold wordLimit; norm_num⟩) ?_
  rintro ⟨bf, heap2⟩ ⟨hg2, hbf⟩
  simp only
  have hg := hg1.trans hg2
  have hfit2 := hfit.grew hg
  obtain ⟨M3, A3⟩ := A2.grew hg
  have M03 := M02.trans M3
  have hbp : PlaceRep nodes heap2 { frame := bf, expr := ub } (bodyPlace ⟨Φ, x⟩ l b) :=
    ⟨hbf, hub⟩
  refine spec_bind (insert_id_spec A3 hbp (hrd1.mono M3.step.places)) ?_
  rintro ⟨r, W3, reads2⟩ hr3
  simp only
  cases r with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    exact hr3.err.after M03
  | Ok j =>
  simp only [bind_ok]
  obtain ⟨ps3, n3, M4, K4, hj⟩ := hr3
  dsimp only at M4 K4 hj
  have A4 := A3.next M4 K4
  have M04 := M03.trans M4
  have hrd2 := hj
  have hrd : PlacesOf ps3 reads2 fun σ => S σ ∨ σ ∈ bodyReads R ⟨Φ, x⟩ := by
    refine hrd2.congr fun σ => ?_
    simp only [bodyReads, hbo, htop, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
      or_assoc]
  have hB2 := hB.mono hg.1
  cases pb with
  | true =>
    have hxp := hpb.mp rfl
    have hmbf : mb = false := by
      cases e : mb
      · rfl
      · have := hmb.mp e; rw [hxp] at this; cases this
    simp only [↓reduceIte, hmbf, Bool.false_eq_true]
    refine spec_bind (recall_spec A4 hbp hbb) ?_
    rintro ⟨r, W4⟩ hr4
    simp only
    cases r with
    | Err h =>
      simp only [bind_ok, from_halt, spec_ok]
      exact hr4.err.after M04
    | Ok br =>
    simp only [bind_ok]
    obtain ⟨ps4, n4, M5, K5, ⟨⟨hbr, -⟩, hbrec, -⟩⟩ := hr4
    dsimp only at M5 K5
    refine spec_bind (hB2.join A4.known.wf (hfit2.mono (by omega)) hbr) ?_
    intro rep1 hrep1
    refine spec_bind (parts_empty_spec nodes heap2) ?_
    intro pp hpp
    refine spec_bind (hrep1.join_top A4.known.wf (hfit2.mono (by omega)) hpp) ?_
    intro rep2 hrep2
    have M05 := M04.trans M5
    refine (spec_ok _).mpr ⟨ps4, _, M05, K5, hfit2.mono (by omega), ?_,
      hrd.mono M5.step.places,
      ⟨(hel.1.mono hg.1).congr fun t => ?_, hel.2.mono M05.step.places⟩, hrec, fun _ _ => hbrec⟩
    · have e1 : bodyRep R ⟨Φ, x⟩ B =
          ARep.join eqvV (ARep.join eqvV B (R (bodyPlace ⟨Φ, x⟩ l b)).rep) topR := by
        simp only [bodyRep, hbo, htop, ↓reduceIte]
        simp only [hxp, ↓reduceIte]
      rw [e1]; exact hrep2
    · rw [mapEls_notMap (fun hm => by rw [hxp] at hm; cases hm) hbo]
      simp
  | false =>
    have hxp : x ≠ .product l b := fun hx => by cases hpb.mpr hx
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine spec_bind (parts_empty_spec nodes heap2) ?_
    intro pp hpp
    refine spec_bind (hB2.join_top A4.known.wf (hfit2.mono (by omega)) hpp) ?_
    intro rep1 hrep1
    have e1 : bodyRep R ⟨Φ, x⟩ B = ARep.join eqvV B topR := by
      simp only [bodyRep, hbo, htop, ↓reduceIte]
      simp only [hxp, ↓reduceIte]
    cases mb with
    | false =>
      have hxm : x ≠ .map l b := fun hx => by cases hmb.mpr hx
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨ps3, _, M04, K4, hfit2.mono (by omega), ?_, hrd,
        ⟨(hel.1.mono hg.1).congr fun t => ?_, hel.2.mono M04.step.places⟩, hrec,
        fun h => absurd h hxp⟩
      · rw [e1]; exact hrep1
      · simp [mapEls_notMap hxm hbo]
    | true =>
      have hxm := hmb.mp rfl
      simp only [↓reduceIte]
      refine spec_bind (thunk_pending_spec heap2 ub bf b _ A4.known.wf hwe
        (hfit2.room (by omega)) hub hbf) ?_
      rintro ⟨i2, heap3⟩ ⟨hg3, hi2⟩
      simp only
      have hfit3 := hfit2.grew hg3
      obtain ⟨M5, A5⟩ := A4.grew hg3
      have M05 := M04.trans M5
      refine spec_bind ((hel.1.mono (heapExtends_trans hg.1 hg3.1)).insert hi2
        (hfit3.room (by omega))) ?_
      rintro ⟨_, is⟩ his
      refine (spec_ok _).mpr ⟨ps3, _, M05, A5.known, hfit3.mono (by omega), ?_, hrd,
        ⟨his.congr fun t => ?_, hel.2.mono M05.step.places⟩, hrec, fun h => absurd h hxp⟩
      · rw [e1]; exact hrep1.mono hg3.1
      · subst hxm
        rw [mapEls_map htop]
        simp [bodyPlace]

/-- **`World::body_rules`**: a list operator whose list may be present. -/
theorem body_rules_spec (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    (hfit : Fit heap 0) {rep : eval.query.table.Rep} {B : ARep} (hB : RepOf nodes heap rep B)
    {reads : eval.query.table.IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S)
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    eval.query.world.World.body_rules Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalSteps_listsMapBuffer W heap pi rep reads el () ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' => Fit r.2.2.1 16 ∧
        RepOf nodes r.2.2.1 r.2.2.2.1 (bodyRep R π B) ∧
        PlacesOf ps' r.2.2.2.2.1 (fun σ => S σ ∨ σ ∈ bodyReads R π) ∧
        ElemsOf nodes r.2.2.1 ps' r.2.2.2.2.2.1 (fun t => T0 t ∨ t ∈ mapEls R π) F ∧
        (∀ l b, π.expr.bodyOp? = some (l, b) →
          Late.ARec.Rep w ⟨π.frame, l⟩ (R ⟨π.frame, l⟩)) ∧
        ∀ l b, π.expr = .product l b → Late.MayBePresent w ⟨π.frame, l⟩ →
          Late.ARec.Rep w (bodyPlace π l b) (R (bodyPlace π l b)) ⦄ := by
  obtain ⟨Φ, x⟩ := π
  have hN := A.known.core.nodesEq
  obtain ⟨n, hn, hcase⟩ := bodyNode2_of_expr A.rep.2
  rcases hcase with ⟨hbo, hb⟩ | ⟨l, b, ul, ub, pb, mb, hbo, hb, hul, hub, hpb, hmb⟩
  · rw [body_rules_none Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalSteps_listsMapBuffer () (hN ▸ hn) hb, spec_ok]
    refine A.ok ⟨hfit.mono (by omega), ?_, hr.congr fun σ => ?_,
      ⟨hel.1.congr fun t => ?_, hel.2⟩, ?_, ?_⟩
    · simp only [bodyRep, hbo]; exact hB
    · simp [bodyReads, hbo]
    · simp [mapEls_none hbo]
    · simp [hbo]
    · rintro l b (rfl : x = _)
      simp [Expr.bodyOp?] at hbo
  · rw [body_rules_some Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalSteps_listsMapBuffer () (hN ▸ hn) hb]
    refine spec_mono (body_core_spec hS A hfit hbo hul hub hpb hmb hB hr hel) ?_
    rintro r h
    refine h.mono ?_
    rintro _ ps' ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, h3, h4, fun l' b' hb' => ?_, fun l' b' hx hm => ?_⟩
    · simp only [hbo, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact h5
    · simp only at hx
      subst hx
      simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hbo
      obtain ⟨rfl, rfl⟩ := hbo
      exact h6 rfl hm

end Lemma.Link.WorldEnsure
