module
public import Proofs.Query.SearchRangeGiven
public import Proofs.Query.SearchRangeAppend

/-! The dimension in a unit result or primitive write uses only the program's measures.
This applies to a failing rounding step as well as a returned numeric amount. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room
open Lemma.Machine Lemma.Machine.GlobalBytes
namespace Lemma.Link.QuerySearch

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.TS Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.OutcomeReach Lemma.Ir.AbsStep HeapSpec

namespace RangeWrites

variable {w : World} {A : Annotations} {N cells base : Nat}

theorem measureRoom {P : Program} (plan : P.queryRoom A N cells base ≤ AddressWidth.w32.roomLimit) :
    P.measures.length * dimBytes ≤ AddressWidth.w32.roomLimit := by
  have v : P.measures.length * bInteger ≤ P.queryRoom A N cells base := by
    unfold Program.queryRoom
    exact le_foldr_max_of_mem (by simp)
  exact (Nat.mul_le_mul_left _ (show dimBytes ≤ bInteger by decide)).trans (v.trans plan)

theorem unitAt {ctx h m es p s hv fs} {c : Ctx}
    (plan : c.prog.measures.length * dimBytes ≤ AddressWidth.w32.roomLimit)
    (count : fs.val.length * idBytes ≤ AddressWidth.w32.roomLimit)
    (env : StepEnv ctx h c m es) (work : RawWork ctx h m p s hv)
    (node : ctx.program.exprs.nodes.val[p.expr.val]? = some (.Unit fs))
    (done : ∀ rs o, s = .Done rs o → CellsSmall hv ∧ hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit) :
    RangeWrites h hv := by
  obtain ⟨call, _, _, slot, size, made⟩ := work
  cases Option.some.inj (node.symm.trans slot)
  unfold eval.steps.step at call
  obtain ⟨_, index, call⟩ := (bind_eq_ok ..).mp call
  cases Option.some.inj (node.symm.trans (QueryCanon.vec_index_eq_ok index))
  refine unitWith made call done ?_
  intro me dim heap nd i len path put
  have width : me.deref.val.length ≤ 2^28 := by simpa [len, nodeParts] using size
  have bound := narrowBound ⟨c, F1.envParts env.core⟩ width path
  rw [env.1.1.2.1.length_eq] at bound
  exact intern put.1 ((Nat.mul_le_mul_right dimBytes bound).trans plan)

private theorem inputs {Φ op args d Γ ns a M os vals views}
    (hyp : Hyp w A) (memo : MemoTyW w.ctx.prog A M)
    (place : PlaceTyW w.ctx.prog A ⟨Φ, .prim op args⟩ d Γ ns a)
    (read : Gets M (args.map fun e => (⟨Φ, e⟩ : Place)) os)
    (values : os.mapM Outcome.value? = some vals) (viewed : vals.mapM Ir.view = some views)
    {k} (key : F1.ViewSupp views k) : k < w.ctx.prog.measures.length := by
  obtain ⟨pair, mem, nonzero⟩ := key
  obtain ⟨v, vis, view⟩ := TS.mapM_mem viewed pair mem
  obtain ⟨_, inside, found⟩ := gets_mem_right read (Rank.RKB.mapM_mem values v vis)
  obtain ⟨e, inArgs, rfl⟩ := List.mem_map.mp inside
  obtain ⟨_, valid⟩ := typedP_of hyp place (by simp [Expr.IsSizeOf])
  cases valid with
  | @prim _ _ ts E len typed _ _ =>
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp inArgs
    have hit : i < ts.length := by omega
    have ty := typed _ (show (args[i], ts[i]) ∈ args.zip ts from
      List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
    obtain ⟨_, vt⟩ := part_valTyW hyp memo place rfl (by simp [Expr.IsGiven])
      (by simp only [Expr.parts]; exact List.getElem_mem hi) found ty
    have wf := typed_wf hyp place ty
    cases v <;> simp [Ir.view] at view
    all_goals try (subst pair; simp at nonzero)
    rename_i q meas
    cases meas with
    | ratio => cases Option.some.inj view; simp at nonzero
    | dimension D =>
      cases Option.some.inj view
      cases vt with
      | scalar is =>
        generalize teq : ts[i] = t at wf is
        cases t <;> simp only [Value.OfElem] at is
        obtain ⟨rfl, _⟩ := is
        exact (List.getElem?_eq_some_iff.mp
          (wf.2 _ (Finsupp.mem_support_iff.mpr nonzero)).1).1

private theorem paidOperand {P : Program} {x : primitives.Operand} {h i hv}
    (plan : P.measures.length * dimBytes ≤ AddressWidth.w32.roomLimit)
    (valid : x.Valid) (out : F1.Out (fun k => k < P.measures.length) x.toValue)
    (write : OperandWrite h x i hv) : RangeWrites h hv := by
  obtain ⟨_, write⟩ := write
  obtain ⟨sc, dim⟩ := x
  cases sc with
  | Bool | Text => exact intern write.1 trivial
  | Ratio =>
    obtain ⟨_, _, put⟩ := write
    exact intern put.1 trivial
  | Num q =>
    obtain ⟨_, _, _, _, put⟩ := write
    split at put
    · exact intern put.1 trivial
    apply intern put.1
    have shape := valid.1.2.1
    have count : dim.val.length ≤ P.measures.length := by
      rw [← List.length_map (f := fun z : Usize × I64 => z.1.val)]
      apply pairwise_lt_length_le (List.pairwise_map.mpr shape.1)
      intro k mem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
      have nz : dimOf dim.val p.1.val ≠ 0 := by
        rw [dimOf_mem shape hp]
        exact shape.2 p hp
      have nonempty : dimOf dim.val ≠ 0 := fun eq => nz (by rw [eq]; rfl)
      exact out (Rational.toQ q) (dimOf dim.val)
        (by simp [primitives.Operand.toValue, primitives.Sc.toIr, make, nonempty]) _ nz
    exact (Nat.mul_le_mul_right dimBytes (by simpa using count : dim.deref.val.length ≤ _)).trans
      plan

private theorem paidPrimitive {ctx : eval.context.Ctx} {h f op vs o hv M Φ args d Γ ns a xs os}
    (hyp : Hyp w A) (plan : w.ctx.prog.measures.length * dimBytes ≤ AddressWidth.w32.roomLimit)
    (memo : MemoTyW w.ctx.prog A M) (lit : LitMemo M)
    (place : PlaceTyW w.ctx.prog A ⟨Φ, .prim (opIr op) args⟩ d Γ ns a)
    (read : Gets M (args.map fun e => (⟨Φ, e⟩ : Place)) os)
    (values : os.mapM Outcome.value? = some xs)
    (reps : ValuesRep ctx.program.exprs.nodes.val h vs xs)
    (small : CellsSmall h) (room : HeapStepRoom h) (delta : w.ctx.δ = δRust)
    (path : PrimitivePath ctx h f op vs o hv)
    (cap : vs.val.length * idBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h hv := by
  obtain ⟨_, _, app, _, _, call, _, result⟩ := path
  have side := side_prim hyp memo lit place read values
  have bound : ∀ v, Op.apply δRust op.toIr xs = some (.ok v) → v.DimBounded := by
    intro v hv
    apply side.2 (.val v)
    simp [primOut, delta, F1.opIr_eq, hv]
  have ok := (spec_at (F1.applied_to_spec op vs xs (fun x _ => F1.dimensionRoom x)
    reps small side.1 bound) call).1
  have supported {r} (res : Op.apply δRust op.toIr xs = some r) :
      F1.ResOut (fun k => k < w.ctx.prog.measures.length) r := by
    cases viewed : xs.mapM Ir.view with
    | none => rw [F1.apply_none_of_view_none viewed] at res; contradiction
    | some pairs =>
      have supp := F1.apply_out δRust op.toIr xs pairs viewed r res
      constructor
      · intro v eq q D val k nz
        exact inputs hyp memo place read values viewed (supp.1 v eq q D val k nz)
      intro v eq q D val k nz
      exact inputs hyp memo place read values viewed (supp.2 v eq q D val k nz)
  cases app with
  | Undefined => contradiction
  | Done x =>
    obtain ⟨_, put, _⟩ := result
    cases res : Op.apply δRust op.toIr xs with
    | none => rw [res] at ok; exact ok.elim
    | some r =>
      cases r with
      | error => rw [res] at ok; exact ok.elim
      | ok v =>
        rw [res] at ok
        obtain ⟨valid, rfl⟩ := ok
        exact paidOperand plan valid ((supported res).1 _ rfl) put
  | Fault cause =>
    obtain ⟨_, _, fault, act⟩ := result
    refine causeRaiseWith fault act ?_ cap
    rintro x i rfl put tail
    cases res : Op.apply δRust op.toIr xs with
    | none => rw [res] at ok; exact ok.elim
    | some r =>
      cases r with
      | ok => rw [res] at ok; exact ok.elim
      | error c =>
        rw [res] at ok
        cases c with
        | stepNotPositive v =>
          obtain ⟨valid, rfl⟩ := ok
          exact (paidOperand plan valid ((supported res).2 _ rfl) put).trans tail
        | _ => exact ok.elim

private theorem primRep {nodes i e op args} (rep : ExprRep nodes i e)
    (node : nodes[i]? = some (.Prim op args)) : ∃ xs, e = .prim (opIr op) xs := by
  cases rep <;> simp_all

theorem primAtTyped {ctx h m es p π s hv op args}
    (hyp : Hyp w A) (plan : w.ctx.prog.measures.length * dimBytes ≤ AddressWidth.w32.roomLimit)
    (env : StepEnv ctx h w.ctx m es) (rep : PlaceRep ctx.program.exprs.nodes.val h p π)
    (memo : MemoTyW w.ctx.prog A (Memo.ofEntries es)) (lit : LitMemo (Memo.ofEntries es))
    (good : GoodP w A π)
    (work : RawWork ctx h m p s hv)
    (node : ctx.program.exprs.nodes.val[p.expr.val]? = some (.Prim op args))
    (done : ∀ rs o, s = .Done rs o → CellsSmall hv ∧ hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit)
    (cap : args.val.length * idBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h hv := by
  obtain ⟨call, _, _, slot, _, made⟩ := work
  cases Option.some.inj (node.symm.trans slot)
  unfold eval.steps.step at call
  obtain ⟨_, index, call⟩ := (bind_eq_ok ..).mp call
  cases Option.some.inj (node.symm.trans (QueryCanon.vec_index_eq_ok index))
  refine primWith made call done ?_
  intro places os vs heap o build gather test act len
  cases s1_strict_values_heap test
  obtain ⟨Φ, e⟩ := π
  obtain ⟨fr, expr⟩ := rep
  simp only at fr expr
  obtain ⟨xs, rfl⟩ := primRep expr node
  obtain ⟨_, _, _, _, place⟩ := good_placeTyW good
  have inputs := spec_at (Lists.places_of_rep p.frame Φ args.deref xs fr
    (by simpa [Expr.parts, nodeParts, ids] using expr.parts_rep node)) build
  obtain ⟨outs, reps, read⟩ := (Helper.gather_proof ctx h w.ctx m es places.deref
    (xs.map fun e => ⟨Φ, e⟩) env.core (by simpa using inputs)).1 os gather
  have wf := env.2.1.2.2.1
  obtain ⟨_, vals, strict, values⟩ := spec_at (s1_strict wf (s1_pure_room (Lists.pureEnv_self env))
    os.deref (os' := outs) (by simpa using reps)) test
  have vr : ValuesRep ctx.program.exprs.nodes.val h vs.deref vals := by
    rw [ValuesRep, deref_val]; exact values
  exact paidPrimitive hyp plan memo lit place read strict vr (f1_env_small env)
    env.2.2.2.2.2.2.2.1 env.2.2.2.1 act (by simpa [len] using cap)

theorem primAt {ctx h m es p π s hv op args R mode ps}
    (hyp : Hyp w A) (plan : w.ctx.prog.measures.length * dimBytes ≤ AddressWidth.w32.roomLimit)
    (env : StepEnv ctx h w.ctx m es) (rep : PlaceRep ctx.program.exprs.nodes.val h p π)
    (wits : WitMemo w.ctx R mode ps (Memo.ofEntries es))
    (domain : ∀ ρ x, Memo.ofEntries es ρ = some x → ρ ∈ ps)
    (records : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (sites : ∀ ρ ∈ ps, GoodP w A ρ)
    (good : GoodP w A π) (hst : SearchStep mode π)
    (work : RawWork ctx h m p s hv)
    (node : ctx.program.exprs.nodes.val[p.expr.val]? = some (.Prim op args))
    (done : ∀ rs o, s = .Done rs o → CellsSmall hv ∧ hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit)
    (cap : args.val.length * idBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h hv := by
  have modeOK : mode ≠ .cond := by
    intro eq
    obtain ⟨xs, eq'⟩ := primRep rep.2 node
    rcases hst.2 eq with ⟨_, h | h⟩ | ⟨_, _, _, h⟩ <;> rw [eq'] at h <;> contradiction
  have memo := memoTyW_witnesses_of_ne_cond hyp w.ctx modeOK wits domain records sites
  have lit := litMemo_witnesses w.ctx wits domain records
  exact primAtTyped hyp plan env rep memo lit good work node done cap

end RangeWrites
end Lemma.Link.QuerySearch
