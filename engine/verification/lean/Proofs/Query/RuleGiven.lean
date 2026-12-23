module

public import Proofs.Query.RuleSupplied
public import Proofs.Query.RuleUnsettled
public import Proofs.Query.RuleRows
public import Proofs.QueryRankStepGiven

/-! **`World::given_rules`** (`world.rs`): what a request that may yet change a `given` may supply
(`givenRep`, `suppliedEls`), the elements of the rows that the request gives (`givenRowsEls`), those
of the fallback that the request leaves (`fallbackSrc`), and whether the place has global reads
(`OpenGiven`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure
open plan.occurrences.Direct.Insts

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.Lists

/-! ## The model -/

section Model

variable {w : Late.World}

/-- The place is no `given` that no argument binds. -/
def GivenOff (π : Place) : Prop :=
  ∀ l fb, π.expr = .given l fb → π.frame.instance.argument l ≠ none

theorem givenOff_model {π : Place} (h : GivenOff π) (st : ARep) (R : Place → ARec) (A : ARep) :
    suppliedEls w π = [] ∧ givenRowsEls w st π = [] ∧ fallbackSrc w R π = [] ∧
      ¬ Late.OpenGiven w π ∧
      givenRep w π A = A := by
  obtain ⟨Φ, x⟩ := π
  have hO : ¬ OpenedAt w ⟨Φ, x⟩ := by
    rintro ⟨l, fb, D, m, hx, hb, -⟩
    exact h l fb hx hb
  refine ⟨?_, ?_, ?_, ?_, by simp [givenRep, hO]⟩
  · unfold suppliedEls
    split
    · rename_i l fb hx
      split
      · split
        · exact absurd ‹_ ∧ _›.1 (h l fb hx)
        · rfl
      · rfl
    · rfl
  · unfold givenRowsEls
    split
    · rename_i l fb hx
      split
      · split
        · exact absurd ‹_ ∧ _›.1 (h l fb hx)
        · rfl
      · rfl
    · rfl
  · unfold fallbackSrc
    split
    · rename_i l e hx
      split
      · exact absurd ‹_ ∧ _›.1 (h l (some e) hx)
      · rfl
    · rfl
  · rintro ⟨Φ', l, fb, D, m, he, hb, -⟩
    cases he
    exact h l fb rfl hb

section Free

variable {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl}
  (hb : Φ.instance.argument l = none)
  (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
include hb hD hm

omit hb in
theorem memberOf_free : memberOf? w Φ.instance l = some m := by simp [memberOf?, hD, hm]

theorem opened_free_iff : OpenedAt w ⟨Φ, .given l fb⟩ ↔ w.Unsettled Φ l m.ty := by
  constructor
  · rintro ⟨l', fb', D', m', he, -, hD', hm', hU⟩
    cases he
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    exact hU
  · intro hU
    exact ⟨l, fb, D, m, rfl, hb, hD, hm, hU⟩

omit hb in
theorem suppliedEls_settled (hU : ¬ w.Unsettled Φ l m.ty) :
    suppliedEls w ⟨Φ, .given l fb⟩ = [] := by
  simp only [suppliedEls, memberOf_free hD hm]
  split
  · exact absurd ‹_ ∧ _›.2 hU
  · rfl

theorem givenRep_settled (hU : ¬ w.Unsettled Φ l m.ty) (A : ARep) :
    givenRep w ⟨Φ, .given l fb⟩ A = A := by
  simp [givenRep, (opened_free_iff hb hD hm).not.mpr hU]

theorem givenRowsEls_free (st : ARep) (t : Thunk) :
    t ∈ givenRowsEls w st ⟨Φ, .given l fb⟩ ↔
      (∃ n, w.ctx.req (Φ.keyOf l) = some (.rows n)) ∧ rowDef? m.ty ≠ none ∧
        t ∈ elemsOfVals (listsOf st) := by
  simp only [givenRowsEls, memberOf_free hD hm]
  split
  · rename_i hc
    exact ⟨fun ht => ⟨hc.2.1, hc.2.2, ht⟩, fun h => h.2.2⟩
  · rename_i hc
    simp only [List.not_mem_nil, false_iff]
    exact fun h => hc ⟨hb, h.1, h.2.1⟩

theorem openGiven_free : Late.OpenGiven w ⟨Φ, .given l fb⟩ ↔ w.Supplies Φ l := by
  constructor
  · rintro ⟨Φ', l', fb', D', m', he, -, -, -, hs⟩
    cases he
    exact hs
  · intro hs
    exact ⟨Φ, l, fb, D, m, rfl, hb, hD, hm, hs⟩

end Free

/-- The node of a `given`, or of anything else. -/
theorem given_node {i : Nat} {x : Expr} (hx : ExprRep nodes i x) :
    (∃ u j l fbx, nodes[i]? = some (.Given u j) ∧ x = .given l fbx ∧ NatRep u l ∧
      (match j with
        | none => fbx = none
        | some j => ∃ e, fbx = some e ∧ ExprRep nodes j.val e)) ∨
    (∃ n, nodes[i]? = some n ∧ (∀ u j, n ≠ .Given u j) ∧ ∀ l fb, x ≠ .given l fb) := by
  cases hx with
  | givenNone h hl => exact Or.inl ⟨_, none, _, none, h, rfl, hl, rfl⟩
  | givenSome h hl he => exact Or.inl ⟨_, some _, _, _, h, rfl, hl, _, rfl, he⟩
  | _ =>
    refine Or.inr ⟨_, by assumption, ?_, ?_⟩ <;> intro _ _ h <;> cases h

theorem given_rules_other {W : eval.query.world.World} {heap : eval.heap.Heap}
    {p : eval.outcome.Place} {step rep : eval.query.table.Rep}
    {el : eval.query.world.Elems} {n : ir.program.Node}
    {M : Type} {paths : eval.paths.PathBuffer M} {known : plan.typing.Slot M eval.given.KnownPath}
    {amount : plan.typing.Slot M Usize} {search : eval.context.SearchBuffer M}
    {dimension : eval.context.DimensionBuffer M} {supply : eval.query.astep.SupplyBuffer M}
    {rows : eval.cells.RowBuffer M} {index : eval.table.IndexBuffer M}
    {records : eval.query.world.RecordBuffer M} {state : M}
    (hn : W.ctx.program.exprs.nodes.val[p.expr.val]? = some n) (hG : ∀ u j, n ≠ .Given u j) :
    eval.query.world.World.given_rules paths known amount search dimension supply rows index
      records W heap p step rep el state = ok (.Ok false,W,heap,rep,el,state) := by
  unfold eval.query.world.World.given_rules
  rw [s1_node_index W.ctx p n hn, bind_ok]
  cases n <;> first | rfl | exact absurd rfl (hG _ _)

end Model

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-- **The member of a `given` at a good place exists**. -/
theorem given_member_of_good (hS : Stage c w) {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hg : Late.GoodP w c.ann ⟨Φ, .given l fb⟩) :
    ∃ D m, c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m := by
  obtain ⟨d, Γ, a, hP⟩ := Family.good_placeTyW hg
  obtain ⟨-, -, hd, D, m, hD, hm, -⟩ := TS.GivenP.given_ctx hS.fam.hyp hP
  subst hd
  rw [hS.ctx] at hD
  exact ⟨D, m, hD, hm⟩

/-- A `given` whose value may still change is of no list of rows: a list that a request may supply
has a fallback, and a value of rows names no unit. -/
theorem unsettled_no_rows (hS : Stage c w) (hnc : ¬ w.cut) {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hg : Late.GoodP w c.ann ⟨Φ, .given l fb⟩) {D : Definition} {m : MemberDecl}
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hU : w.Unsettled Φ l m.ty) (dd : Nat) : ¬ RowsOf m.ty dd := by
  intro hT
  have H : RHyp w c.ann := hS.fam.rhyp hnc
  rw [← hS.ctx] at hD
  rcases hU with hs | ⟨rv, f, -, hsh, hf, -⟩
  · obtain ⟨k, hk, hn, hko⟩ := H.sup Φ l hs
    have hnl := Ren.ms_no_list H.setup (Lemma.Ir.QueryDepthW.Rank.RKR.goodF_inst hg.1.inv.2).atSite hk hn hko D m hD hm
    rcases hT with h | h
    · exact hnl _ h
    · exact hnl _ h
  · have hnt := (RKP.shape_names hsh hf).2 dd
    rcases hT with h | h
    · exact hnt.1 h
    · exact hnt.2 h

/-- The fallback that the request leaves is below the `given`. -/
theorem below_fallback (hS : Stage c w) {Φ : Frame} {l : Nat} {e : Expr}
    (hg : Late.GoodP w c.ann ⟨Φ, .given l (some e)⟩) (hb : Φ.instance.argument l = none)
    (hr : c.req (Φ.keyOf l) = none) :
    Below w c.ann ⟨Φ, .given l (some e)⟩ ⟨Φ, e⟩ := by
  exact below_of_step hS.fam hg (M := fun _ => some (w.ctx.raise Φ .present))
    (Lemma.Ir.Step.givenFallback hb (by rw [hS.ctx]; exact hr) rfl) (k := 0) rfl
    (throughOk_none rfl rfl) fun j hj => by omega

/-! ## The rows that the request gives -/

/-- **`given_rows`**: the elements of the lists of the abstract step at a `given` of a list of rows
whose rows the request gives. -/
theorem given_rows_spec {ctx : eval.context.Ctx} (hw : WfHeap nodes heap)
    {supplied : Option Usize} {y : Option ReqVal}
    (hsup : (supplied = none ∧ y = none) ∨ ∃ (v : Usize) (x : ReqVal), supplied = some v ∧
      ReqValRep ctx.request.values.val heap v.val x ∧ y = some x)
    {ty : ir.syntax.Ty} {T : Ty} (hty : TyRep ty T)
    {step : eval.query.table.Rep} {A : ARep} (hA : RepRep nodes heap step A)
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} (hE : ThunksOf nodes heap el.elems T0) :
    eval.query.world.given_rows Lemma_irEvalCellsRowBuffer directIds ctx heap supplied ty step el () ⦃ r =>
      ElemsGrew nodes heap el (fun t => T0 t ∨
        ((∃ n, y = some (.rows n)) ∧ rowDef? T ≠ none ∧ t ∈ elemsOfVals (listsOf A))) (r.1,r.2.1,r.2.2.1) ⦄ := by
  have hkeep : ¬ ((∃ n, y = some (.rows n)) ∧ rowDef? T ≠ none) →
      (ok (.Ok (), heap, el, ()) : Result (core.result.Result Unit eval.query.table.Halt ×
        eval.heap.Heap × eval.query.world.Elems × Unit)) ⦃ r =>
      ElemsGrew nodes heap el (fun t => T0 t ∨
        ((∃ n, y = some (.rows n)) ∧ rowDef? T ≠ none ∧ t ∈ elemsOfVals (listsOf A))) (r.1,r.2.1,r.2.2.1) ⦄ :=
    fun h => by
      rw [spec_ok]
      exact (ElemsGrew.refl hw hE).mono fun t => ⟨fun h' => h'.elim _root_.id
        fun h'' => absurd ⟨h''.1, h''.2.1⟩ h, Or.inl⟩
  have hrd : (rowDef? T ≠ none) ↔ ∃ f, T = .list (.inst {f}) ∨ T = .list (.row f) := by
    unfold rowDef?
    split <;> simp_all
  unfold eval.query.world.given_rows
  rcases hsup with ⟨rfl, rfl⟩ | ⟨v, x, rfl, hx, rfl⟩
  · simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact hkeep (by simp)
  · obtain ⟨cv, hcv, hrows⟩ := reqVal_cell hx
    dsimp only
    rw [Lemma.Link.HeapSpec.vec_index_ok hcv, bind_ok]
    cases cv
    case Rows n =>
      obtain ⟨n', rfl⟩ := hrows.mp ⟨n, rfl⟩
      simp only [bind_ok, ↓reduceIte]
      refine spec_bind (Encode.row_definition_agree ty T hty) ?_
      rintro o ⟨hon, hos⟩
      cases o with
      | none =>
        simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        refine hkeep fun h => ?_
        obtain ⟨f, hf⟩ := hrd.mp h.2
        exact hon rfl f hf
      | some f =>
        simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
        have hT : rowDef? T ≠ none := hrd.mpr ⟨f.val, hos f rfl⟩
        refine spec_bind (add_list_elements_spec hw hA hE) ?_
        rintro ⟨r, heap1, el1, ⟨⟩⟩ hr
        have hr' := hr.mono (E' := fun t => T0 t ∨ ((∃ n, some (ReqVal.rows n') = some (.rows n)) ∧
          rowDef? T ≠ none ∧ t ∈ elemsOfVals (listsOf A))) fun t =>
            or_congr Iff.rfl ⟨fun h => h.2.2, fun h => ⟨⟨n', rfl⟩, hT, h⟩⟩
        simp only [uncurry]
        cases r with
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
          exact hr'
        | Err h =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
          exact hr'
    all_goals
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      refine hkeep fun h => ?_
      obtain ⟨n, e⟩ := h.1
      obtain ⟨_, e'⟩ := hrows.mpr ⟨n, Option.some.inj e⟩
      cases e'

/-! ## The fallback -/

/-- **`World::fallback_elements`**: the elements and the families of the fallback, when it may have
an outcome. -/
theorem fallback_elements_spec (hS : Stage c w) {Φ : Frame} {l : Nat} {fb : Option Expr}
    (A : At nodes c w R E id.val ⟨Φ, .given l fb⟩ pi W heap ps) (hfit : Fit heap 1024)
    (hb : Φ.instance.argument l = none) (hr : c.req (Φ.keyOf l) = none) {j : Option Usize}
    (hj : match j with
      | none => fb = none
      | some j => ∃ e, fb = some e ∧ ExprRep nodes j.val e)
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    eval.query.world.World.fallback_elements Lemma_irEvalQueryWorldRecordBuffer directIds W pi.frame j el () ⦃ r =>
      Post nodes c w R E id.val ⟨Φ, .given l fb⟩ W heap ps r.1 r.2.1 heap fun _ ps' =>
        ElemsOf nodes heap ps' r.2.2.1
          (fun t => T0 t ∨ ∃ ρ ∈ fallbackSrc w R ⟨Φ, .given l fb⟩,
            t ∈ (R ρ).elems)
          (fun σ => F σ ∨ ∃ ρ ∈ fallbackSrc w R ⟨Φ, .given l fb⟩,
            σ ∈ (R ρ).families) ∧
        ∀ e, fb = some e → Late.ARec.Rep w ⟨Φ, e⟩ (R ⟨Φ, e⟩) ⦄ := by
  unfold eval.query.world.World.fallback_elements
  cases j with
  | none =>
    subst hj
    simp only [spec_ok]
    refine A.ok ⟨⟨hel.1.congr fun t => ?_, hel.2.congr fun t => ?_⟩, fun e h => (by cases h)⟩ <;>
      simp [fallbackSrc]
  | some j =>
    obtain ⟨e, rfl, he⟩ := hj
    have hr' : w.ctx.req (Φ.keyOf l) = none := by rw [hS.ctx]; exact hr
    simp only [WorldStorage.try_recall_eq,Std.bind_assoc,uncurry,bind_ok]
    refine spec_bind (recall_spec A (p := { frame := pi.frame, expr := j }) (ρ := ⟨Φ, e⟩)
      ⟨A.rep.1, he⟩ (below_fallback hS A.good hb hr)) ?_
    rintro ⟨r, W1⟩ hr1
    cases r with
    | Err h =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
      exact hr1.err
    | Ok t =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨ps1, n, M, K, hrec, hex, hways, hsize⟩ := hr1
      dsimp only at M K hrec
      have hel1 := hel.mono (heapExtends_refl heap) M.step.places
      obtain ⟨b, hbe, hbi⟩ := spec_imp_exists (rep_is_empty_spec hrec.1)
      rw [hbe, bind_ok]
      have hemp : b = true ↔ (R ⟨Φ, e⟩).rep.isEmptyB = true := by
        rw [hbi]
        generalize (R ⟨Φ, e⟩).rep = A0
        cases A0 with
        | plain f q => cases f <;> simp [ARep.isEmptyB]
        | _ => simp [ARep.isEmptyB]
      cases b with
      | true =>
        have hne := hemp.mp rfl
        simp only [↓reduceIte, spec_ok]
        refine ⟨ps1, n, M, K, ⟨hel1.1.congr fun t => ?_, hel1.2.congr fun t => ?_⟩,
          fun e' h => by cases h; exact hex⟩ <;>
          simp [fallbackSrc, hne]
      | false =>
        have hne : (R ⟨Φ, e⟩).rep.isEmptyB = false := by
          rw [Bool.eq_false_iff]; exact fun h => by simpa using hemp.mpr h
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine spec_bind (elems_try_add_spec hel1 hrec hfit K.core.placesRoom) ?_
        rintro ⟨res, el1, ⟨⟩⟩ ⟨eq,hel2⟩
        dsimp only at eq hel2
        subst res
        simp only [uncurry,eval.query.astep.lists.allocated,bind_ok,spec_ok]
        refine ⟨ps1, n, M, K, ⟨hel2.1.congr fun t => ?_, hel2.2.congr fun t => ?_⟩,
          fun e' h => by cases h; exact hex⟩ <;>
          simp [fallbackSrc, hne, hb, hr']

/-! ## `given_rules` -/

/-- The suffix shared by the settled and unsettled cases, with the
allocation interfaces of the current caller. -/
def givenTail {M : Type} (paths : eval.paths.PathBuffer M)
    (app : eval.steps.ApplicationBuffer M) (rows : eval.cells.RowBuffer M)
    (index : eval.table.IndexBuffer M) (records : eval.query.world.RecordBuffer M)
    (ctx : eval.context.Ctx) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (pi : eval.outcome.Place) (d l inst : Usize) (j : Option Usize)
    (step rep : eval.query.table.Rep) (el : eval.query.world.Elems) (state : M) :
    Result (core.result.Result Bool eval.query.table.Halt × eval.query.world.World ×
      eval.heap.Heap × eval.query.table.Rep × eval.query.world.Elems × M) :=
  do
    let o1 ← eval.context.Ctx.member ctx d l
    match o1 with
    | none => fail Error.panic
    | some m =>
      let (r1, self2, heap2, host2) ←
        eval.query.world.World.try_supplies paths
          app W heap
          pi.frame l state
      let r2 ← eval.query.astep.lists.allocated r1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let path ← eval.cells.instance_path heap2 inst
        let (r3, host3, heap3) ←
          app.extend host2
            heap2 path (eval.heap.Seg.Label l)
        let r4 ← eval.query.astep.lists.allocated r3
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let supplied ←
            eval.request.Request.lookup ctx.request val1
          let (r5, heap4, el1, host4) ←
            eval.query.world.given_rows rows
              index ctx heap3 supplied m.ty step el
              host3
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let b1 := core.option.Option.is_none supplied
            if b1
            then
              let (r6, self3, el2, host5) ←
                eval.query.world.World.fallback_elements records
                  index self2 pi.frame j el1 host4
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                ok (core.result.Result.Ok val, self3, heap4, rep, el2,
                  host5)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r7 ←
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Bool (core.convert.FromSame eval.query.table.Halt)
                    residual
                ok (r7, self3, heap4, rep, el2, host5)
            else
              ok (core.result.Result.Ok val, self2, heap4, rep, el1,
                host4)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r6 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Bool (core.convert.FromSame eval.query.table.Halt)
                residual
            ok (r6, self2, heap4, rep, el1, host4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Bool (core.convert.FromSame eval.query.table.Halt) residual
          ok (r5, self2, heap3, rep, el, host3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Bool (core.convert.FromSame eval.query.table.Halt) residual
        ok (r3, self2, heap2, rep, el, host2)

/-- `given_rules` after `supplied_rules`. -/
theorem given_tail_spec (hS : Stage c w) {Φ : Frame} {l : Usize} {fb : Option Expr}
    (A : At nodes c w R E id.val ⟨Φ, .given l.val fb⟩ pi W heap ps) (hfit : Fit heap 64)
    (hb : Φ.instance.argument l.val = none) (hl : NatRep l l.val) {D : Definition} {m0 : MemberDecl}
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l.val = some m0)
    {j : Option Usize}
    (hj : match j with
      | none => fb = none
      | some j => ∃ e, fb = some e ∧ ExprRep nodes j.val e)
    {ctx : eval.context.Ctx} (hctx : W.ctx = ctx) {d inst : Usize}
    (hd : d.val = Φ.instance.definition) (hi : InstanceRep nodes heap inst.val Φ.instance)
    {step rep : eval.query.table.Rep} {C B : ARep} (hC : RepRep nodes heap step C)
    (hB : RepOf nodes heap rep B) {el : eval.query.world.Elems} {T0 : Thunk → Prop}
    {F : Place → Prop} (hel : ElemsOf nodes heap ps el T0 F) :
    (givenTail Lemma_irEvalPathsPathBuffer Lemma_irEvalStepsApplicationBuffer
      Lemma_irEvalCellsRowBuffer directIds Lemma_irEvalQueryWorldRecordBuffer
      ctx W heap pi d l inst j step rep el ()) ⦃ r =>
      Post nodes c w R E id.val ⟨Φ, .given l.val fb⟩ W heap ps r.1 r.2.1 r.2.2.1 fun b ps' =>
        (b = true ↔ Late.OpenGiven w ⟨Φ, .given l.val fb⟩) ∧
        RepOf nodes r.2.2.1 r.2.2.2.1 B ∧
        ElemsOf nodes r.2.2.1 ps' r.2.2.2.2.1
          (fun t => T0 t ∨
            t ∈ givenRowsEls w C ⟨Φ, .given l.val fb⟩ ∨
            ∃ ρ ∈ fallbackSrc w R ⟨Φ, .given l.val fb⟩, t ∈ (R ρ).elems)
          (fun σ => F σ ∨ ∃ ρ ∈ fallbackSrc w R ⟨Φ, .given l.val fb⟩,
            σ ∈ (R ρ).families) ∧
        ∀ e, fb = some e → c.req (Φ.keyOf l.val) = none →
          Late.ARec.Rep w ⟨Φ, e⟩ (R ⟨Φ, e⟩) ⦄ := by
  unfold givenTail
  have hcx := hS.ctx
  subst hcx
  subst hctx
  have hca := (At.penv hS A).agree
  refine spec_bind (given_member hca.prog hca.tables d l) ?_
  intro o ho
  rw [hd, hD] at ho
  dsimp only at ho
  rw [hm] at ho
  obtain ⟨mr, rfl, hmr⟩ := ho
  simp only
  refine spec_bind (supplies_at hS A (hfit.room (by omega)) A.rep.1 hl) ?_
  rintro ⟨res, W1, heap1, ⟨⟩⟩ ⟨⟨b, eq, hbs⟩, hg1, p1, hW1, hI1⟩
  dsimp only at eq
  subst res
  dsimp only at hbs hg1 hW1
  have M1 := A.paths hS hI1 hg1
  rw [← hW1] at M1
  obtain ⟨M1, A1⟩ := M1
  have hctx1 : W1.ctx = W.ctx := by rw [hW1]
  simp only [uncurry,eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  have hfit1 := hfit.grew hg1
  have hi1 := heapExtends_instance hg1.1 hi
  refine spec_bind (gv_instance_path hi1) ?_
  intro path hpath
  simp only [Lemma_irEvalStepsApplicationBuffer.extend,Std.bind_assoc]
  refine spec_bind (Apply.path_push_grew (Machine.gvInternAt_of A.exprs) (s := .Label l)
    (g := .label l.val) hg1.2.1 (hfit1.room (by omega)) hpath hl) ?_
  rintro ⟨key, heap2⟩ ⟨hg2, hkey⟩
  dsimp only at hg2 hkey
  simp only [uncurry,bind_ok]
  obtain ⟨M2, A2⟩ := A1.grew hg2
  have hfit2 : Fit heap2 66 := hfit1.grew hg2
  have hext2 := heapExtends_trans hg1.1 hg2.1
  have hreq := (At.penv hS A2).req
  rw [hctx1] at hreq
  refine spec_bind (given_request_lookup hg2.2.1 hreq hkey) ?_
  intro supplied hsup
  refine spec_bind (given_rows_spec (T := m0.ty) hg2.2.1 (y := w.ctx.req (Φ.keyOf l.val)) hsup hmr.2.1
    (WorldMono.repRep_mono hext2 hC) (hel.1.mono hext2)) ?_
  rintro ⟨r2, heap3, el2, ⟨⟩⟩ hr2
  simp only [uncurry]
  cases r2 with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    have : h = .Stop .Index := hr2
    subst this
    rfl
  | Ok _ =>
    simp only [bind_ok]
    obtain ⟨hext3, hw3, hsm3, hfit3, hfam3, hT3⟩ := hr2
    dsimp only at hext3 hw3 hsm3 hfit3 hfam3 hT3
    obtain ⟨M3, A3⟩ := A2.grow hext3 hw3 (hsm3 A2.known.core.small)
    have M := (M1.trans M2).trans M3
    have hB3 := hB.mono (heapExtends_trans hext2 hext3)
    have hel3 : ElemsOf nodes heap3 ps el2 (fun t => T0 t ∨
        t ∈ givenRowsEls w C ⟨Φ, .given l.val fb⟩) F :=
      ⟨hT3.congr fun t => or_congr Iff.rfl
        (givenRowsEls_free (w := w) hb hD hm C t), by rw [hfam3]; exact hel.2⟩
    have hop : b = true ↔ Late.OpenGiven w ⟨Φ, .given l.val fb⟩ :=
      hbs.trans (openGiven_free (w := w) hb hD hm).symm
    rcases hsup with ⟨rfl, hnone⟩ | ⟨v, x, rfl, -, hsome⟩
    · simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      refine spec_bind (fallback_elements_spec hS A3 ((hfit3 66 (by omega) hfit2).mono (by omega))
        hb hnone hj hel3) ?_
      rintro ⟨r3, W4, el4, ⟨⟩⟩ hr3
      simp only [uncurry]
      cases r3 with
      | Err h =>
        simp only [bind_ok, from_halt, spec_ok]
        exact hr3.err.after M
      | Ok _ =>
        simp only [bind_ok, spec_ok]
        obtain ⟨ps4, n, M4, K4, hel4, hex⟩ := hr3
        refine ⟨ps4, _, M.trans M4, K4, hop, hB3, ⟨hel4.1.congr fun t => or_assoc.symm, hel4.2⟩,
          fun e he _ => hex e he⟩
    · simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      have hfs : fallbackSrc w R ⟨Φ, .given l.val fb⟩ = [] := by
        have h' : w.ctx.req (Φ.keyOf l.val) = some x := by rw [hS.ctx]; exact hsome
        cases fb <;> simp [fallbackSrc, h']
      refine ⟨ps, _, M, A3.known, hop, hB3, ⟨hel3.1.congr fun t => by simp [hfs],
        hel3.2.congr fun t => by simp [hfs]⟩, fun e _ h => ?_⟩
      have h' : w.ctx.req (Φ.keyOf l.val) = some x := hsome
      rw [h] at h'
      cases h'

/-- **`World::given_rules`**: what a request that may yet change the place may supply, the rows that
the request gives, the fallback, and whether the place has global reads (`OpenGiven`). -/
theorem given_rules_spec (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (A : At nodes c w R E id.val π pi W heap ps) (hfit : Fit heap 0) {step rep : eval.query.table.Rep}
    {C B : ARep} {sr : List Place} (hC : RepRep nodes heap step C)
    (hst : StepHyp w π C sr) (hB : RepOf nodes heap rep B)
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    eval.query.world.World.given_rules Lemma_irEvalPathsPathBuffer Machine.knownSlot
      Machine.amountDirect Lemma_irEvalContextSearchBuffer Lemma_irEvalContextDimensionBuffer
      Lemma_irEvalQueryAstepSupplyBuffer Lemma_irEvalCellsRowBuffer directIds
      Lemma_irEvalQueryWorldRecordBuffer W heap pi step rep el () ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun b ps' =>
        (b = true ↔ Late.OpenGiven w π) ∧
        RepOf nodes r.2.2.1 r.2.2.2.1 (givenRep w π B) ∧
        ElemsOf nodes r.2.2.1 ps' r.2.2.2.2.1
          (fun t => T0 t ∨ t ∈ suppliedEls w π ∨
            t ∈ givenRowsEls w C π ∨
            ∃ ρ ∈ fallbackSrc w R π, t ∈ (R ρ).elems)
          (fun σ => F σ ∨ ∃ ρ ∈ fallbackSrc w R π, σ ∈ (R ρ).families) ∧
        ∀ l e, π.expr = .given l (some e) → π.frame.instance.argument l = none →
          w.ctx.req (π.frame.keyOf l) = none →
          Late.ARec.Rep w ⟨π.frame, e⟩ (R ⟨π.frame, e⟩) ⦄ := by
  have hcx := hS.ctx
  subst hcx
  obtain ⟨Φ, x⟩ := π
  have hN := A.known.core.nodesEq
  rcases given_node A.rep.2 with ⟨u, j, l, fb, hnode, rfl, ⟨hul, hlt⟩, hj⟩ | ⟨n, hn, hG, hx⟩
  swap
  · rw [given_rules_other (hN ▸ hn) hG, spec_ok]
    obtain ⟨h1, h2, h3, h4, h5⟩ := givenOff_model (w := w) (π := ⟨Φ, x⟩)
      (fun l fb he => absurd he (hx l fb)) C R B
    refine A.ok ⟨by simp [h4], by rw [h5]; exact hB, ?_, fun l e he => absurd he (hx l _)⟩
    exact ⟨hel.1.congr fun t => by simp [h1, h2, h3], hel.2.congr fun t => by simp [h3]⟩
  subst hul
  unfold eval.query.world.World.given_rules
  rw [s1_node_index W.ctx pi _ (hN ▸ hnode), bind_ok]
  dsimp only
  refine spec_bind (gv_frame_instance A.rep.1) ?_
  intro i hi
  refine spec_bind (gv_instance_argument hi u) ?_
  intro o ho
  cases o with
  | some t =>
    obtain ⟨T0, hT0, -⟩ := ho
    simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, spec_ok]
    obtain ⟨h1, h2, h3, h4, h5⟩ := givenOff_model (w := w)
      (π := ⟨Φ, .given u.val fb⟩) (fun l fb he => by cases he; simp [hT0]) C R B
    refine A.ok ⟨by simp [h4], by rw [h5]; exact hB, ?_, fun l e he hb => ?_⟩
    · exact ⟨hel.1.congr fun t => by simp [h1, h2, h3], hel.2.congr fun t => by simp [h3]⟩
    · cases he
      rw [show Φ.instance.argument u.val = some T0 from hT0] at hb
      cases hb
  | none =>
  have hb : Φ.instance.argument u.val = none := ho
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨D, m, hD, hm⟩ := given_member_of_good hS A.good
  refine spec_bind (gv_instance_definition hi) ?_
  intro d hd
  refine spec_bind (unsettled_spec hS hrep hδ A hfit A.rep.1 ⟨rfl, hlt⟩ hD hm) ?_
  rintro ⟨r, W1, heap1, ⟨⟩⟩ ⟨hr, hg1, M1, A1, -⟩
  dsimp only at hr hg1 M1 A1
  simp only [uncurry]
  cases r with
  | Err s =>
    simp only [spec_ok]
    have : s = .Index := hr.1
    subst this
    rfl
  | Ok b =>
  have hun : b = true ↔ w.Unsettled Φ u.val m.ty := hr
  simp only
  have hfit1 := hfit.grew hg1
  have hel1 := hel.mono hg1.1 (List.prefix_refl ps)
  have hfin : ∀ {E' : Thunk → Prop} {r : core.result.Result Bool eval.query.table.Halt ×
      eval.query.world.World × eval.heap.Heap × eval.query.table.Rep × eval.query.world.Elems × Unit}
      {B' : ARep}, B' = givenRep w ⟨Φ, .given u.val fb⟩ B →
      (∀ t, E' t ↔ T0 t ∨ t ∈ suppliedEls w ⟨Φ, .given u.val fb⟩) →
      ∀ {W2 heap2 n}, Move nodes w.ctx w id.val W heap ps W2 heap2 ps n →
      (Post nodes w.ctx w R E id.val ⟨Φ, .given u.val fb⟩ W2 heap2 ps r.1 r.2.1 r.2.2.1 fun b ps' =>
        (b = true ↔ Late.OpenGiven w ⟨Φ, .given u.val fb⟩) ∧
        RepOf nodes r.2.2.1 r.2.2.2.1 B' ∧
        ElemsOf nodes r.2.2.1 ps' r.2.2.2.2.1
          (fun t => E' t ∨
            t ∈ givenRowsEls w C ⟨Φ, .given u.val fb⟩ ∨
            ∃ ρ ∈ fallbackSrc w R ⟨Φ, .given u.val fb⟩, t ∈ (R ρ).elems)
          (fun σ => F σ ∨ ∃ ρ ∈ fallbackSrc w R ⟨Φ, .given u.val fb⟩,
            σ ∈ (R ρ).families) ∧
        ∀ e, fb = some e → w.ctx.req (Φ.keyOf u.val) = none →
          Late.ARec.Rep w ⟨Φ, e⟩ (R ⟨Φ, e⟩)) →
      Post nodes w.ctx w R E id.val ⟨Φ, .given u.val fb⟩ W heap ps r.1 r.2.1 r.2.2.1 fun b ps' =>
        (b = true ↔ Late.OpenGiven w ⟨Φ, .given u.val fb⟩) ∧
        RepOf nodes r.2.2.1 r.2.2.2.1 (givenRep w ⟨Φ, .given u.val fb⟩ B) ∧
        ElemsOf nodes r.2.2.1 ps' r.2.2.2.2.1
          (fun t => T0 t ∨ t ∈ suppliedEls w ⟨Φ, .given u.val fb⟩ ∨
            t ∈ givenRowsEls w C ⟨Φ, .given u.val fb⟩ ∨
            ∃ ρ ∈ fallbackSrc w R ⟨Φ, .given u.val fb⟩, t ∈ (R ρ).elems)
          (fun σ => F σ ∨ ∃ ρ ∈ fallbackSrc w R ⟨Φ, .given u.val fb⟩,
            σ ∈ (R ρ).families) ∧
        ∀ l e, (Expr.given u.val fb) = .given l (some e) → Φ.instance.argument l = none →
          w.ctx.req (Φ.keyOf l) = none →
          Late.ARec.Rep w ⟨Φ, e⟩ (R ⟨Φ, e⟩) := by
    intro E' r B' hB' hE' W2 heap2 n M h
    subst hB'
    refine (h.after M).mono fun b ps' ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, ⟨h3.1.congr fun t => ?_, h3.2⟩,
      fun l e he _ hr => ?_⟩
    · rw [hE', or_assoc]
    · cases he
      exact h4 e rfl (by rw [← hS.ctx]; exact hr)
  cases b with
  | false =>
    have hnu : ¬ w.Unsettled Φ u.val m.ty := fun h => by simpa using hun.mpr h
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine spec_mono (given_tail_spec hS A1 (hfit1.mono (by omega)) hb ⟨rfl, hlt⟩ hD hm hj
      M1.step.ctx hd.1 (heapExtends_instance hg1.1 hi) (WorldMono.repRep_mono hg1.1 hC)
      (hB.mono hg1.1) hel1) ?_
    intro r hr
    exact hfin (givenRep_settled (w := w) hb hD hm hnu B).symm
      (fun t => by simp [suppliedEls_settled (w := w) hD hm hnu]) M1 hr
  | true =>
    have hU := hun.mp rfl
    simp only [↓reduceIte]
    have E1 := At.penv hS A1
    refine spec_bind (supplied_rules_spec (w := w) (W := W1)
      ⟨(A1.ctxRep hS).1, A1.known.core.wfCtx.1, hδ, E1.agree.tables⟩ A1.known.core.nodesEq hg1.2.1
      A1.known.core.small (hfit1.mono (by omega)) A1.rep hb hD hm (A.good.1.possibleRow _) hU
      (fun dd h => by
        by_cases hc : w.cut
        · exact A1.known.core.kind.mpr hc
        · exact absurd h (unsettled_no_rows hS hc A.good hD hm hU dd)) (hB.mono hg1.1) hel1.1) ?_
    rintro ⟨r1, W2, heap2, rep2, el2, ⟨⟩⟩ ⟨hW2, herr, hok⟩
    dsimp only at hW2 herr hok
    subst hW2
    simp only [uncurry]
    cases r1 with
    | Err h =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
      have := herr h rfl
      subst this
      rfl
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨hext2, hw2, hsm2, hfit2, hfam2, hT2, hB2⟩ := hok () rfl
      obtain ⟨M2, A2⟩ := A1.grow hext2 hw2 hsm2
      have hext := heapExtends_trans hg1.1 hext2
      refine spec_mono (given_tail_spec hS A2 (hfit2.mono (by omega)) hb ⟨rfl, hlt⟩ hD hm hj
        M1.step.ctx hd.1 (heapExtends_instance hext hi) (WorldMono.repRep_mono hext hC)
        hB2 ⟨hT2, by rw [hfam2]; exact hel1.2⟩) ?_
      intro r hr
      exact hfin rfl (fun t => Iff.rfl) (M1.trans M2) hr


end Lemma.Link.WorldEnsure
