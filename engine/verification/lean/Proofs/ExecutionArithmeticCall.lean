module
public import Proofs.ExecutionArithmeticValue
public import Proofs.ExecutionStated
public import Proofs.Machine.Env

/-! Arithmetic requests one sequence of temporary buffers. The
calculation either stops on that sequence or produces one operand or
requirement. Only a rejected rounding step can intern a value before
raising the requirement. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom F1

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {nodes : List ir.program.Node}
    {ctx : context.Ctx} {f : Usize} {op : ir.syntax.Op} {vs : Slice Usize}
    {xs : List Value} {answer : outcomes.Primitive}

/-- A domain or precision violation records the actual argument IDs.
Exact operations retain their zero-argument diagnostic bound. -/
def DiagnosticWidth (op : Op) (n : Nat) := n ≤ 2 ∧ (ordinaryStep op → n = 0)

theorem DiagnosticWidth.empty {op : Op} : DiagnosticWidth op 0 :=
  ⟨Nat.zero_le _,fun _ => rfl⟩

def ArithmeticCharge (op : Op) (bound : Nat) (events : List Event) : Prop :=
  ∃ stride ≤ 16, ∃ inputs writes, ApplicationWrites (ordinaryStep op) stride 0 (2 * measureLimit) inputs ∧
    (ArithmeticValue bound writes ∨
      ∃ n k, DiagnosticWidth op n ∧ k ≤ 8 ∧ writes = freshEvents n k) ∧ events = inputs ++ writes

theorem ArithmeticCharge.layout {bits work bound events op} (cost : ArithmeticCharge op bound events)
    (width : bits = Usize.numBits) (le : bound ≤ work)
    (cells : (work + 1) * 96 < 2 ^ (bits - 1)) : Addressable bits events := by
  obtain ⟨_,small,_,_,inputs,value,rfl⟩ := cost
  apply (inputs.layout small width).append
  rcases value with regular | ⟨n,k,⟨few,_⟩,size,rfl⟩
  · exact regular.layout width le cells
  · have := Nat.mul_le_mul few size
    unfold freshEvents
    split <;> simp [Addressable]; omega

theorem ArithmeticCharge.inputs {stride xs bound op} (size : stride ≤ 16)
    (call : ApplicationWrites (ordinaryStep op) stride 0 (2 * measureLimit) xs) : ArithmeticCharge op bound xs :=
  ⟨stride,size,xs,[],call,.inl (.inl .empty),by simp⟩

def PrimReady (host : storage.Storage M) (ctx : context.Ctx) (h : heap.Heap) (f : Usize)
    (op : ir.syntax.Op) : outcomes.Primitive → Prop
  | .Value _ => True
  | .Fails req => op.toIr ≠ .not ∧ ∃ draft n, DiagnosticWidth op.toIr n ∧
      SingleCause host ctx h f req draft n
      (fun h owner => h.try_primitive_source host owner req)
      (outcomes.try_raise_primitive host ctx h f req)
  | .Undefined => False

abbrev applyCall (host : storage.Storage M) (h : heap.Heap) (op : ir.syntax.Op) (vs : Slice Usize) :=
  outcomes.try_apply_primitive (cells.OperandBuffer.Blanket host)
    (plan.premises.TableBuffer.Blanket (Usize × I64) host)
    (plan.premises.TableBuffer.Blanket Usize host) h op vs

theorem StrictHost.application (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap ctx.program.exprs.nodes.val h)
    (room : h.cells.val.length + 2 ≤ Usize.max)
    (active : steps.arithmetic_step op vs.len = ok true)
    (rep : ValuesRep ctx.program.exprs.nodes.val h vs xs)
    (bounded : ∀ z ∈ xs, z.DimBounded)
    (result : ∀ z, Op.apply δRust op.toIr xs = some (.ok z) → z.DimBounded)
    (ordinary : outcomes.apply_primitive h op vs = ok (answer,out))
    (defined : answer ≠ .Undefined) (f : Usize) :
    ∃ writes, ArithmeticCharge op.toIr h.cells.val.length writes ∧ ∃ next,
      (applyCall host h op vs state = ok (.Ok answer,out,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        PrimReady host ctx out f op answer ∧ Lists.Grew ctx.program.exprs.nodes.val h out 1) ∨
      ∃ reason, applyCall host h op vs state = ok (.Err reason,h,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  obtain ⟨a,read,meaning,keys,failedKeys⟩ :=
    spec_imp_exists (applied_to_spec op vs xs (fun x _ => dimensionRoom x) rep bounded result)
  rw [primitive_call,read,bind_ok] at ordinary
  have known : a ≠ .Undefined := by
    rintro rfl
    cases ok_injective ordinary
    exact defined rfl
  obtain ⟨events,budget,execute⟩ := checked_application active rep bounded result read known
  have shape := arithmetic_shape (op := op.toIr) (n := vs.len.val)
    (ok_injective ((arithmetic_step_arity op vs.len).symm.trans active)) δRust xs
  obtain ⟨layout,_,planner⟩ := b.dimension.planner
  obtain ⟨stride,bytes,terms⟩ := planner.copies.dimensions
  have small : stride.val ≤ 16 := bytes.trans_le layout.copies.dimension
  have charge := budget stride.val
  obtain ⟨t,⟨call,alive,pass⟩ | ⟨reason,denied,size,bad⟩⟩ := execute
    (prior := prior) (state := state) (CopyTrace.checked_fresh b.magnitudes.fresh width)
    (CopyTrace.checked_fresh terms width) ⟨here,paid⟩
  case inr =>
    refine ⟨_,.inputs small charge,t,.inr ⟨reason,?_,?_⟩⟩
    · simp [applyCall,outcomes.try_apply_primitive,cells.OperandBuffer.Blanket,
        units.AmountBuffer.Blanket,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · rcases bad with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨size,fail⟩
  simp only [applyCall,outcomes.try_apply_primitive,cells.OperandBuffer.Blanket,
    units.AmountBuffer.Blanket,call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  cases a with
  | Undefined => contradiction
  | Done x =>
    cases eq : Op.apply δRust op.toIr xs with
    | none => rw [eq] at meaning; exact meaning.elim
    | some res =>
    rw [eq] at meaning shape
    cases res with
    | error => exact meaning.elim
    | ok v =>
    obtain ⟨good,rfl⟩ := meaning
    obtain ⟨⟨id,dst⟩,store,done⟩ := (bind_eq_ok ..).mp ordinary
    cases ok_injective done
    have grow := value_of_operand_spec valid room good.1 (keys x rfl)
    rw [store,spec_ok] at grow
    obtain ⟨_,cost,u,attempt⟩ := b.operand_value width alive pass valid room good (keys x rfl) shape store
    refine ⟨_,⟨_,small,_,_,charge,.inl cost,rfl⟩,u,?_⟩
    rw [← List.append_assoc]
    rcases attempt with ⟨stored,now,granted⟩ | ⟨reason,stop,failure⟩
    · exact .inl ⟨by simp [stored,uncurry],
        now,granted,trivial,grow.1⟩
    · exact .inr ⟨reason,by simp [stop,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from],failure⟩
  | Fault cause =>
    cases eq : Op.apply δRust op.toIr xs with
    | none => rw [eq] at meaning; exact meaning.elim
    | some res =>
    rw [eq] at meaning shape
    cases res with
    | ok => exact meaning.elim
    | error why =>
    obtain ⟨⟨req,dst⟩,issue,done⟩ := (bind_eq_ok ..).mp ordinary
    cases ok_injective done
    rw [primitive_requirement] at issue
    cases cause <;> cases why <;> try exact meaning.elim
    case BeyondExact.beyondExact =>
      cases ok_injective issue
      refine ⟨_,.inputs small charge,t,.inl ⟨?_,alive,pass,⟨shape,_,0,.empty,.exactLimit op⟩,
        (Lists.Grew.refl valid).mono (by decide)⟩⟩
      simp [outcomes.try_cause_requirement,uncurry]
    case DivisionByZero.divisionByZero =>
      cases ok_injective issue
      refine ⟨_,.inputs small charge,t,.inl ⟨?_,alive,pass,⟨shape,_,0,.empty,.zeroDivisor⟩,
        (Lists.Grew.refl valid).mono (by decide)⟩⟩
      simp [outcomes.try_cause_requirement,uncurry]
    case StepNotPositive.stepNotPositive step v =>
      obtain ⟨good,rfl⟩ := meaning
      obtain ⟨⟨id,last⟩,store,done⟩ := (bind_eq_ok ..).mp issue
      cases ok_injective done
      have grow := value_of_operand_spec valid room good.1 (failedKeys step rfl)
      rw [store,spec_ok] at grow
      obtain ⟨_,cost,u,attempt⟩ := b.operand_value width alive pass valid room good
        (failedKeys step rfl) shape.2 store
      refine ⟨_,⟨_,small,_,_,charge,.inl cost,rfl⟩,u,?_⟩
      rw [← List.append_assoc]
      rcases attempt with ⟨stored,now,granted⟩ | ⟨reason,stop,failure⟩
      · exact .inl ⟨by simp [outcomes.try_cause_requirement,stored,uncurry,core.result.Result.Insts.CoreOpsTry.branch],
          now,granted,⟨shape.1,_,0,.empty,.rejectedStep grow.2⟩,grow.1⟩
      · exact .inr ⟨reason,by simp [outcomes.try_cause_requirement,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from],failure⟩

    all_goals
      obtain ⟨values,read,content⟩ := spec_imp_exists (kd_copy_ids_spec vs)
      obtain ⟨args,same,copy⟩ := fresh_slice_checked core.marker.CopyUsize vs
      have eq : args = values := by apply alloc.vec.Vec.ext; exact same.trans content.symm
      subst args
      simp only [read,bind_ok] at issue
      cases ok_injective issue
      have held : List.Forall₂ (ValueRep ctx.program.exprs.nodes.val h) (ids values) xs := by
        simpa only [ids,content,ValuesRep] using rep
      have few : DiagnosticWidth op.toIr vs.val.length := by
        refine ⟨?_,fun ordinary => (shape.2 ordinary).elim⟩
        rw [arithmetic_step_arity] at active
        have arity := ok_injective active
        cases op <;> simp [arithmeticArity,ir.syntax.Op.toIr] at arity <;> omega
      obtain ⟨word,wordBytes,buffer⟩ := planner.copies.ids
      have unitSize : word.val ≤ 8 := wordBytes.trans_le layout.copies.word
      obtain ⟨u,accept | ⟨reason,denied,size,bad⟩⟩ := copy
        (state := t) (prior := prior ++ events stride.val)
        (CopyTrace.checked_fresh buffer width) ⟨alive,pass⟩
      · obtain ⟨accepted,here,paid⟩ := accept
        refine ⟨_,⟨_,small,_,_,charge,.inr ⟨_,_,few,unitSize,rfl⟩,rfl⟩,u,?_⟩
        rw [← List.append_assoc]
        refine .inl ⟨?_,here,paid,?_,
          (Lists.Grew.refl valid).mono (by decide)⟩
        · simp [outcomes.try_cause_requirement,accepted,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        · have limited : DiagnosticWidth op.toIr values.val.length := by rw [content]; exact few
          first | exact ⟨shape.1,_,_,limited,.domain op held⟩
                | exact ⟨shape.1,_,_,limited,.precision op held⟩
      · refine ⟨_,⟨_,small,_,_,charge,.inr ⟨_,_,few,unitSize,rfl⟩,rfl⟩,u,?_⟩
        rw [← List.append_assoc]
        refine .inr ⟨reason,?_,?_⟩
        · simp [outcomes.try_cause_requirement,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
        · rcases bad with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨size,fail⟩

end Lemma.Ir.Execution
