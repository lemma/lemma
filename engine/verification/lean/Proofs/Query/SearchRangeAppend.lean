module
public import Proofs.Query.SearchRangeCounts
public import Proofs.Steps.ListsStepGather
public import Proofs.Steps.PureProofs
public import Proofs.QueryOutcomeChainSibBind
public import Proofs.QueryRankStepBasicBase

/-! The two lists consumed by an append come from the actual gathered memo entries. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room
open Lemma.Machine Lemma.Machine.GlobalBytes
namespace Lemma.Link.QuerySearch

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.TS Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.OutcomeReach Lemma.Ir.AbsStep HeapSpec

namespace RangeWrites

variable {w : World} {A : Annotations} {L : Limits} {R : Place → ARec}
  {mode : Mode} {ps : List Place} {es : List Entry}

theorem gatheredList {nodes h vals reads os xs P A N}
    (bound : ∀ ρ v ts, Memo.ofEntries es ρ = some (.val v) → v.asList? = some ts →
      ∃ o ∈ occs P A N, ts.length ≤ o.a.length)
    (read : Gets (Memo.ofEntries es) reads os) (strict : os.mapM Outcome.value? = some xs)
    (reps : ValuesRep nodes h vals xs) {i x n} (get : vals.index_usize i = ok x)
    (len : eval.cells.list_len h x = ok (some n)) :
    ∃ o ∈ occs P A N, n.val ≤ o.a.length := by
  have inside := List.mem_of_getElem? (QueryCanon.slice_index_eq_ok get)
  obtain ⟨v, mem, rep⟩ := QuerySearch.forall₂_mem_left reps
    (List.mem_map_of_mem (f := UScalar.val) inside)
  obtain ⟨ρ, _, atMemo⟩ := gets_mem_right read (Rank.RKB.mapM_mem strict v mem)
  have count := spec_at (Lists.list_len_spec h x v rep) len
  cases list : v.asList? with
  | none => rw [list] at count; contradiction
  | some ts =>
    rw [list] at count
    rw [show n.val = ts.length from count]
    exact bound ρ v ts atMemo list

theorem appendAtWith {N ctx h m p π s hv a b} {c : Ctx}
    (plan : Lmax c.prog A N * bOutcome ≤ AddressWidth.w32.roomLimit)
    (env : StepEnv ctx h c L m es) (rep : PlaceRep ctx.program.exprs.nodes.val h p π)
    (bound : ∀ ρ v ts, Memo.ofEntries es ρ = some (.val v) → v.asList? = some ts →
      ∃ o ∈ occs c.prog A N, ts.length ≤ o.a.length)
    (work : RawWork ctx h m p s hv)
    (node : ctx.program.exprs.nodes.val[p.expr.val]? = some (.Append a b))
    (done : ∀ rs o, s = .Done rs o → CellsSmall hv ∧ hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit) :
    RangeWrites h hv := by
  obtain ⟨call, _, _, slot, _, made⟩ := work
  cases Option.some.inj (node.symm.trans slot)
  rw [Lists.step_eq_append node] at call
  obtain ⟨⟨ids, mk, eq, _, places, g, make, _, get, _, post⟩, finish⟩ := made
  simp only [eval.steps_lists.step_append, mk, bind_ok, make, get] at call
  cases g with
  | Need => cases Result.ok_injective call; exact same _
  | Got os =>
    obtain ⟨res, heap, test, srcs, _⟩ := post os rfl
    simp only [test, bind_ok, Std.uncurry_apply_pair] at call
    cases res with
    | Violation o =>
      cases Result.ok_injective call
      exact strictFailure srcs (done _ _ rfl).1 (done _ _ rfl).2
    | Values vs =>
      cases s1_strict_values_heap test
      obtain ⟨_, act, _⟩ := finish ids mk places os vs h make get test
      have args := rep.2.parts_rep node
      have inputs := spec_at (Lists.places_of_rep p.frame π.frame ids.deref π.expr.parts rep.1
        (by simpa [eq, nodeParts] using args)) make
      obtain ⟨outs, reps, read⟩ := (Helper.gather_proof ctx h c L m es places.deref
        (π.expr.parts.map fun e => ⟨π.frame, e⟩) env.core
        (by simpa using inputs)).1 os get
      have wf := env.2.1.2.2.1
      obtain ⟨_, xs, strict, values⟩ := spec_at (s1_strict wf (s1_pure_room (Lists.pureEnv_self env))
        os.deref (os' := outs) (by simpa using reps)) test
      have vr : ValuesRep ctx.program.exprs.nodes.val h vs.deref xs := by
        rw [ValuesRep, deref_val]; exact values
      refine append act ?_
      intro left right l r il ir ll lr
      obtain ⟨_, la, lb⟩ := gatheredList bound read strict vr il ll
      obtain ⟨_, ra, rb⟩ := gatheredList bound read strict vr ir lr
      exact append_room plan la ra lb rb

theorem appendAt {N ctx h m p π s hv a b} (hyp : Hyp w A L)
    (plan : Lmax w.ctx.prog A N * bOutcome ≤ AddressWidth.w32.roomLimit)
    (env : StepEnv ctx h w.ctx L m es) (rep : PlaceRep ctx.program.exprs.nodes.val h p π)
    (wits : WitMemo w.ctx R mode ps (Memo.ofEntries es))
    (domain : ∀ ρ x, Memo.ofEntries es ρ = some x → ρ ∈ ps)
    (records : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (good : ∀ ρ ∈ ps, GoodP w A ρ)
    (work : RawWork ctx h m p s hv)
    (node : ctx.program.exprs.nodes.val[p.expr.val]? = some (.Append a b))
    (done : ∀ rs o, s = .Done rs o → CellsSmall hv ∧ hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit) :
    RangeWrites h hv := by
  refine appendAtWith plan env rep ?_ work node done
  intro ρ v ts atMemo list
  have present := domain ρ _ atMemo
  obtain ⟨_, may, _, same⟩ := witness_real (records ρ present) w.ctx mode (wits ρ present _ atMemo)
  rw [same v rfl] at may
  have ordinary : ¬ ρ.expr.IsSizeOf := by
    cases eq : ρ.expr <;> try exact id
    exact (OutcomeSib.not_sizeOf_of_list may list _ _ eq).elim
  exact good_operand hyp (good ρ present) ordinary may list N

end RangeWrites
end Lemma.Link.QuerySearch
