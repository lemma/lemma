module
public import Proofs.Admission.Ends
public import Proofs.Admission.DecideNode

/-! The check of a node returns for every node, or it stops at a request that the machine does not
pass. It says whether the node has its fields: for a large number that includes the gcd. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.Admission
open HeapSpec PlanRoom

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {s : InferenceLayout} {entry : Usize} {g : Growth}

/-- A call that returns on the trace of the machine ends at its history. -/
theorem EndsAt.of_returns {α : Type} {events : List Event}
    {call : CopyTrace.Call α M} {value : α} {post : α → Prop}
    (h : (CopyTrace.checked m live).Returns (prior ++ events) call value) (holds : post value) :
    call ⦃ r => EndsAt m live prior r.1 r.2 post ⦄ := by
  obtain ⟨next,⟨run,alive,passed⟩ | ⟨reason,run,failed⟩⟩ := h
  · rw [run,spec_ok]
    exact EndsAt.granted alive passed holds
  · rw [run,spec_ok]
    exact ⟨events,fun _ eq => (by cases eq),
      fun _ eq => (by cases eq; exact growthStop_of_write failed)⟩

/-- The copy of the limbs returns. After a grant the count of the limbs leaves room for one more. -/
theorem try_copy_ends (physical : ValidationHost host m live s entry g)
    (here : live state prior) (paid : Passed m prior) (a : math.naturals.Natural) :
    math.naturals.try_copy (plan.premises.TableBuffer.Blanket U32 host) state
      (alloc.vec.Vec.deref a.limbs) ⦃ r =>
      EndsAt m live prior r.1 r.2 (fun x => x = a ∧ a.limbs.val.length + 1 < Usize.max) ⦄ := by
  have width := physical.observed.width
  have fresh : (CopyTrace.checked m live).Fresh (plan.premises.TableBuffer.Blanket U32 host) 4 :=
    CopyTrace.checked_fresh physical.observed.limbs width
  obtain ⟨next,⟨run,alive,passed⟩ | ⟨reason,run,failed⟩⟩ := copy_checked a fresh
    (show (CopyTrace.checked m live).live state prior from ⟨here,paid⟩)
  · beta_reduce at run
    rw [run,spec_ok]
    refine EndsAt.granted alive passed ⟨rfl,?_⟩
    by_cases zero : a.limbs.val.length = 0
    · scalar_tac
    have fits := Passed.layout passed (n := a.limbs.val.length * 4) (by simp [freshEvents,zero])
    have lim : Usize.max = 2 ^ m.bits - 1 := by simp [width,Usize.max,Usize.numBits]
    have bits : m.bits = 32 ∨ m.bits = 64 := by
      rw [width,Usize.numBits,UScalarTy.Usize_numBits_eq]
      exact System.Platform.numBits_eq
    rcases bits with eq | eq <;> rw [eq] at fits lim <;> omega
  · beta_reduce at run
    rw [run,spec_ok]
    exact ⟨freshEvents a.limbs.val.length 4,fun _ eq => (by cases eq),
      fun _ eq => (by cases eq; exact growthStop_of_write failed)⟩

theorem try_gcd_ends (physical : ValidationHost host m live s entry g)
    (here : live state prior) (paid : Passed m prior) {a b : math.naturals.Natural}
    (ha : Natural.Wf a) (hb : Natural.Wf b) :
    math.naturals.try_gcd (plan.premises.TableBuffer.Blanket U32 host) state a b ⦃ r =>
      EndsAt m live prior r.1 r.2 (fun common => Natural.Wf common ∧
        Natural.value common = Nat.gcd (Natural.value a) (Natural.value b)) ⦄ := by
  obtain ⟨⟨first,middle⟩,copyA,endA⟩ := spec_imp_exists (try_copy_ends physical here paid a)
  cases first with
  | Err reason =>
    have run : math.naturals.try_gcd (plan.premises.TableBuffer.Blanket U32 host) state a b =
        ok (.Err reason,middle) := by
      simp [math.naturals.try_gcd,copyA,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    rw [run,spec_ok]
    exact EndsAt.stopped endA
  | Ok x =>
    obtain ⟨events,alive,passed,rfl,roomA⟩ := EndsAt.opened endA
    obtain ⟨⟨second,last⟩,copyB,endB⟩ := spec_imp_exists (try_copy_ends physical alive passed b)
    cases second with
    | Err reason =>
      have run : math.naturals.try_gcd (plan.premises.TableBuffer.Blanket U32 host) state x b =
          ok (.Err reason,last) := by
        simp [math.naturals.try_gcd,copyA,copyB,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      rw [run,spec_ok]
      exact EndsAt.extend (EndsAt.stopped endB)
    | Ok y =>
      obtain ⟨_,_,_,_,roomB⟩ := EndsAt.opened endB
      obtain ⟨common,_,wf,value,_,run⟩ := gcd_checked ha hb roomA roomB
      have fresh : (CopyTrace.checked m live).Fresh
          (plan.premises.TableBuffer.Blanket U32 host) 4 :=
        CopyTrace.checked_fresh physical.observed.limbs physical.observed.width
      exact EndsAt.of_returns (run fresh
        (show (CopyTrace.checked m live).live state prior from ⟨here,paid⟩)) ⟨wf,value⟩

theorem unique_representation_ends (physical : ValidationHost host m live s entry g)
    (here : live state prior) (paid : Passed m prior) (node : ir.program.Node) :
    plan.admission.unique_representation host state node ⦃ r =>
      EndsAt m live prior r.1 r.2 (fun b => b = true ↔ (storedNode node).Fields) ⦄ := by
  have limit : plan.admission.EXPRESSION_LIMIT = ok nodeLimitWord := by
    rw [plan.admission.EXPRESSION_LIMIT]; rfl
  obtain ⟨b,run,is⟩ := node_decides node
  unfold plan.admission.unique_representation
  simp only [limit,run,bind_ok]
  cases b with
  | false =>
    simp only [Bool.false_eq_true,ite_false,spec_ok]
    refine EndsAt.here here paid ?_
    simp only [Bool.false_eq_true,false_iff] at is ⊢
    exact fun fields => is ((fields_iff node).mp fields).1
  | true =>
    have shape := is.mp rfl
    simp only [ite_true]
    cases node
    case Number r =>
      cases r with
      | Small x =>
        rw [spec_ok]
        exact EndsAt.here here paid (by simp [fields_iff,shape])
      | Large p =>
        have parts : numberShape (.Large p) := shape.2
        obtain ⟨⟨r,next⟩,call,ended⟩ := spec_imp_exists
          (try_gcd_ends physical here paid parts.2.1 parts.2.2.1)
        simp only [call,bind_ok,uncurry]
        cases r with
        | Err reason =>
          simp only [branch_err,residual_err,bind_ok,spec_ok]
          exact EndsAt.stopped ended
        | Ok common =>
          obtain ⟨events,alive,passed,wf,value⟩ := EndsAt.opened ended
          obtain ⟨one,test,isOne⟩ := spec_imp_exists (is_one_spec wf)
          simp only [branch_ok,test,bind_ok,spec_ok]
          refine EndsAt.granted alive passed ?_
          rw [isOne,value,fields_iff]
          simp only [shape,true_and,ir.program.Node.Number.injEq,
            math.rationals.Rational.Large.injEq,forall_eq']
    all_goals
      rw [spec_ok]
      exact EndsAt.here here paid (by simp [fields_iff,shape])

/-- A node with its fields has the one representation of its value. -/
theorem node_valid_of_fields {n : ir.program.Node} (fields : (storedNode n).Fields) :
    NodeValid n := by
  cases n <;> try exact True.intro
  case Number r =>
    obtain ⟨shape,coprime⟩ := (fields_iff _).mp fields
    cases r with
    | Small x =>
      obtain ⟨b,run,is⟩ := small_decides x
      have yes : b = true := is.mpr shape.2
      subst yes
      exact checked_small run
    | Large a =>
      obtain ⟨pos,num,den,sign,large,_,_⟩ := shape.2
      exact ⟨⟨num,den,Nat.pos_of_ne_zero pos,coprime a rfl,fun neg zero => sign ⟨neg,zero⟩⟩,
        large⟩

end Lemma.Link.Admission
