module
public import Proofs.Query.SearchRangeStep
public import Proofs.Query.SearchScaleFault

/-! Arithmetic steps write frame roots, measured amounts and requirements. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room
open Lemma.Machine Lemma.Machine.GlobalBytes

namespace Lemma.Link.QuerySearch

open HeapSpec

namespace RangeWrites

variable {h hv u : eval.heap.Heap}

theorem sizes {ctx ns os ps} (work : SizePath ctx h ns os ps hv) : RangeWrites h hv := by
  refine history Prod.fst Prod.snd work.1 ?_
  rintro ⟨heap, v, i⟩ r ⟨_, _, _, step⟩
  rcases r with ⟨heap', v', j⟩ | ⟨v', heap'⟩
  · obtain ⟨_, _, opt, _, _, _, edge⟩ := step
    cases opt with
    | none => exact edge.symm ▸ same _
    | some =>
      obtain ⟨_, _, _, _, put, _⟩ := edge
      exact intern put.1 trivial
  · exact step.symm ▸ same _

theorem numberWrites {xs} (path : NumberWrites h xs u) : RangeWrites h u := by
  induction path with
  | nil => exact same _
  | cons _ put _ ih => exact (intern put.1 trivial).trans ih

private theorem dimensionThen {d i}
    (put : DraftCall h d i u) (fromSpan : ∀ {heap c}, CellDraft heap c d →
      (∀ n ∈ dimLens c, n * dimBytes ≤ AddressWidth.w32.roomLimit) → DraftRanges d)
    (tail : RangeWrites u hv)
    (dims : ∀ c, hv.cells.val[i.val]? = some c →
        ∀ n ∈ dimLens c, n * dimBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h hv := by
  refine ⟨(Replay.intern_ok_len put.1).trans tail.length, ?_⟩
  intro inv spare
  have made := Replay.intern_ok_light inv put.1 (tail.length.trans_lt spare)
  obtain ⟨c, get, view⟩ := made.2.2.2.2.1
  have ext := (tail.run (Replay.lightInv_of_internLight made) spare).2.1
  have fit := dims c (prefix_getElem? ext.1 get)
  apply (RangeWrites.trans (RangeWrites.intern put.1 ?_) tail).run inv spare
  exact fromSpan ((view_eq_ok_iff ..).mp view) fit

theorem amountThen {q d i}
    (put : DraftCall h (.Amount q (.Dimension d)) i u) (tail : RangeWrites u hv)
    (dims : ∀ c, hv.cells.val[i.val]? = some c →
        ∀ n ∈ dimLens c, n * dimBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h hv := by
  refine dimensionThen put ?_ tail dims
  intro heap c actual fit
  cases c <;> try exact False.elim actual
  rename_i m
  have dim := actual.2
  cases m <;> try exact False.elim dim
  simpa only [dimLens, measDimLens, List.mem_singleton, forall_eq, DraftRanges,
    dim.2, spanOf_length dim.1] using fit

theorem operandThen {x i} (work : OperandWrite h x i u) (tail : RangeWrites u hv)
    (dims : ∀ c, hv.cells.val[i.val]? = some c →
        ∀ n ∈ dimLens c, n * dimBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h hv := by
  obtain ⟨_, write⟩ := work
  cases e : x.sc <;> rw [e] at write
  case Bool | Text => exact (intern write.1 trivial).trans tail
  case Radical | Pair =>
    obtain ⟨_, _, _, parts, put⟩ := write
    refine (numberWrites parts).trans (dimensionThen put ?_ tail dims)
    intro heap c actual fit
    cases c <;> try exact False.elim actual
    simpa only [dimLens, List.mem_singleton, forall_eq, DraftRanges, actual.2.2,
      spanOf_length actual.2.1] using fit
  case Ratio =>
    obtain ⟨_, _, put⟩ := write
    exact (intern put.1 trivial).trans tail
  case Num =>
    obtain ⟨_, _, _, _, put⟩ := write
    split at put
    · exact (intern put.1 trivial).trans tail
    exact amountThen put tail dims

private theorem causeThen {op vs cause req} (path : CausePath h op vs cause req u)
    (tail : RangeWrites u hv)
    (step : ∀ x i, cause = .StepNotPositive x → OperandWrite h x i u → RangeWrites u hv → RangeWrites h hv) :
    RangeWrites h hv := by
  obtain ⟨call, write⟩ := path
  cases cause with
  | StepNotPositive x =>
    obtain ⟨_, put, _⟩ := write
    exact step x _ rfl put tail
  | OutsideDomain | PrecisionNotEnough =>
    obtain ⟨_, _, rest⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective rest
    exact tail
  | _ => subst u; exact tail

theorem causeRaiseWith {op vs cause req ctx f o} (path : CausePath h op vs cause req u)
    (act : RaisePath ctx u f req o hv)
    (step : ∀ x i, cause = .StepNotPositive x → OperandWrite h x i u → RangeWrites u hv → RangeWrites h hv)
    (cap : vs.val.length * idBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h hv := by
  refine causeThen path (raise act ?_) step
  intro rd eq
  obtain ⟨call, write⟩ := path
  cases cause with
  | StepNotPositive =>
    obtain ⟨_, _, rfl⟩ := write
    cases Result.ok_injective eq
    simp [reqDraftIdLens]
  | OutsideDomain | PrecisionNotEnough =>
    obtain ⟨_, copy, len, _⟩ := write
    simp only [eval.outcomes.cause_requirement, copy, bind_ok] at call
    cases Result.ok_injective call
    cases Result.ok_injective eq
    simpa [reqDraftIdLens, len] using cap
  | _ =>
    cases Result.ok_injective call
    cases Result.ok_injective eq
    simp [reqDraftIdLens]

theorem foldFault {args x op} (which : op = .Mul ∨ op = .Add) (work : ApplyWork op args (.Fault (.StepNotPositive x))) :
    False := by
  have noExact (k d r) : primitives.exact k d r ≠ ok (.Fault (.StepNotPositive x)) := by
    cases k <;> cases d <;> cases r <;> simp [primitives.exact, primitives.made]
  obtain ⟨_, _, branches⟩ := work
  split at branches
  · obtain ⟨⟨a, d⟩, _, call, _⟩ := branches
    rcases which with rfl | rfl <;> cases a <;> simp [primitives.unary, primitives.number, primitives.ratio, primitives.function, bind_eq_ok] at call
  split at branches
  · obtain ⟨a,b,_,_,call,_⟩ := branches
    exact noArithmeticStep x a b op (which.imp_right Or.inr) call
  contradiction

theorem primitiveOfNum {ctx f vs o} (path : PrimitivePath ctx h f .Mul vs o hv)
    (num : ∀ v, o = .Val v → ∃ x, hv.cells.val[v.val]? = some (.Num x))
    (cap : vs.val.length * idBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h hv := by
  obtain ⟨_, _, a, _, _, _, work, result⟩ := path
  cases a with
  | Undefined => contradiction
  | Done =>
    obtain ⟨v, put, eq⟩ := result
    obtain ⟨x, idx⟩ := num v eq
    refine operandThen put (same _) ?_
    intro c get
    cases Option.some.inj (idx.symm.trans get)
    simp [dimLens]
  | Fault =>
    obtain ⟨_, _, fault, act⟩ := result
    refine causeRaiseWith fault act ?_ cap
    rintro x _ rfl _ _
    exact (foldFault (.inl rfl) work).elim

theorem primWith {ctx m} {p : eval.outcome.Place} {op es} {s : eval.outcome.Stepped}
    (made : RawOperands h m p.frame es ∧ ValueFinish h m p.frame es
      (fun ps vs => ∃ o, PrimitivePath ctx h p.frame op vs.deref o hv ∧ s = .Done ps o))
    (call : eval.steps.step_prim ctx h m p op es true = ok (s,hv))
    (done : ∀ rs o, s = .Done rs o → CellsSmall hv ∧ hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit)
    (paid : ∀ ps os (vs : alloc.vec.Vec Usize) heap o, eval.reads.places_of p.frame es = ok ps →
      eval.reads.gather m ps.deref = ok (.Got os) → eval.outcomes.strict h os.deref = ok (.Values vs, heap) →
      PrimitivePath ctx h p.frame op vs.deref o hv → vs.val.length = es.val.length → RangeWrites h hv) :
    RangeWrites h hv := by
  obtain ⟨⟨ps,g,places,psPath,get,gather,post⟩,finish⟩ := made
  rw [prim_inputs_eq ctx h m p op es ps places] at call
  simp only [F1Phase, get, bind_ok] at call
  cases g with
  | Need => cases Result.ok_injective call; exact same _
  | Got os =>
    obtain ⟨res,heap,test,srcs,values⟩ := post os rfl
    simp only [test,bind_ok,Std.uncurry_apply_pair] at call
    cases res with
    | Violation o =>
      cases Result.ok_injective call
      exact strictFailure srcs (done _ _ rfl).1 (done _ _ rfl).2
    | Values vs =>
      obtain ⟨o, act, _⟩ := finish ps os vs heap places get test
      have vlen : vs.val.length = os.val.length := by simpa using (values vs rfl).2.1
      have olen : os.val.length = ps.val.length := by simpa using gather.2.1
      have plen : ps.val.length = es.val.length := by simpa using psPath.2.1
      exact paid ps os vs heap o places get test act (vlen.trans (olen.trans plen))

theorem operandStored {x i} (path : OperandWrite h x i hv)
    (cap : x.dimension.val.length * dimBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h hv := by
  obtain ⟨_,write⟩ := path
  obtain ⟨sc,d⟩ := x
  cases sc with
  | Num =>
    obtain ⟨_,_,_,_,put⟩ := write
    split at put
    · exact intern put.1 trivial
    exact intern put.1 (by simpa [DraftRanges] using cap)
  | Radical | Pair =>
    obtain ⟨_,_,_,parts,put⟩ := write
    exact (numberWrites parts).trans (intern put.1 (by simpa [DraftRanges] using cap))
  | Bool | Text => exact intern write.1 trivial
  | Ratio =>
    obtain ⟨_,_,put⟩ := write
    exact intern put.1 trivial

theorem scaleStored {x i} (path : ScaleWrite h x i hv)
    (cap : x.dimension.val.length * dimBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h hv := by
  obtain ⟨_,write⟩ := path
  cases eq : x.sc <;> rw [eq] at write
  case Num =>
    obtain ⟨_,_,put⟩ := write
    exact intern put.1 (by simpa [DraftRanges] using cap)
  all_goals exact operandStored write cap

theorem exactAmount {ctx f es d vs n o} (work : ExactAmountPath ctx h f es d vs n o hv)
    (cap : d.val.length * dimBytes ≤ AddressWidth.w32.roomLimit)
    (count : es.val.length * idBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h hv := by
  obtain ⟨_,_,_,len,result,run,last⟩ := work
  cases result with
  | Value =>
    obtain ⟨v,_,_,same,_,put,_⟩ := last
    exact scaleStored put (by simpa [same] using cap)
  | Failed =>
    obtain ⟨_,_,path,act⟩ := last
    refine causeRaiseWith path act ?_ (by rwa [len])
    rintro x _ rfl _ _
    exact (noScaleStep run).elim

theorem unitWith {ctx m p fs s} (work : UnitRaw ctx h m p fs s hv)
    (call : eval.steps.step_unit ctx h m p fs = ok (s,hv))
    (done : ∀ rs o, s = .Done rs o → CellsSmall hv ∧ hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit)
    (count : fs.val.length * idBytes ≤ AddressWidth.w32.roomLimit)
    (paid : ∀ (me : Narrow) dim, me.val.length = fs.val.length →
      NarrowPath ctx (alloc.vec.Vec.deref me) dim →
      dim.deref.val.length * dimBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h hv := by
  obtain ⟨_, _, _, _, _, g, start, factors, places, _, get, _, rest⟩ := work
  simp only [eval.steps.step_unit, start, places, get, bind_ok, Std.uncurry_apply_pair] at call
  cases g with
  | Need => cases Result.ok_injective call; exact same _
  | Got os =>
    obtain ⟨_, _, next, build, path, read, _, rest⟩ := rest
    have front := sizes path
    simp only [build, read, bind_ok, Std.uncurry_apply_pair] at call
    cases next with
    | Need => cases Result.ok_injective call; exact front
    | Got extra =>
      obtain ⟨_, _, join, _, concat, _, res, heap, test, srcs, values⟩ := rest
      simp only [join, concat, test, bind_ok, Std.uncurry_apply_pair] at call
      refine front.trans ?_
      cases res with
      | Violation o =>
        cases Result.ok_injective call
        exact strictFailure srcs (done _ _ rfl).1 (done _ _ rfl).2
      | Values vs =>
        cases s1_strict_values_heap test
        obtain ⟨_, _, _, _, nar, _, _, _, _, _, out⟩ := values vs rfl
        have limit := paid _ _ factors.2.2.2.2.1 nar
        rcases out with ⟨_,exactPath | ⟨_,product,_,_,finish⟩⟩
        · exact exactAmount exactPath limit (by simpa [factors.2.2.2.1] using count)
        cases product with
        | Fails =>
          exact raise finish (by intro rd eq; cases Result.ok_injective eq; simp [reqDraftIdLens])
        | Done =>
          obtain ⟨_, _, _, put, _⟩ := finish
          exact intern put.1 limit

end RangeWrites
end Lemma.Link.QuerySearch
