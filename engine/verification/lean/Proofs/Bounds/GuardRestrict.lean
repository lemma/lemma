module
public import Proofs.Bounds.GuardActive
public import Proofs.Bounds.GuardGate
public import Proofs.Query.ConditionPass

/-! The direct pass allocates one row and one counter per memo entry.
Only active entries can add edges. The pending queue never exceeds the
memo width and uses no extra index for a sentinel. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness PatternWitness.Work plan.occurrences.Direct.Insts

variable {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {region : Region c} {es : List Entry} {root : outcome.Place} {π g : Place}
  {base same : Place → Bool} {b : Bool} {k : Key} {seeds flags : Slice Bool}

variable [DecidableEq Place]

theorem direct_finish {needs : Place → Option (List Place)} {slack : Place → Nat}
    {v : Votes} {target : Place → Prop} (unique : (es.map Entry.place).Nodup)
    (reg : Registered (es.map Entry.place) v (reverseIndex needs (es.map Entry.place)))
    (counter : Counters (es.map Entry.place) v.left.val (start needs slack (es.map Entry.place)).left)
    (rules : Closure es needs slack target) :
    ∃ out, Votes.finish (Lemma_irPlanPremisesTableBuffer _) v () = ok (.Ok out,()) ∧
      Decides es target out := by
  let users := fun x => (reverseIndex needs (es.map Entry.place) x).reverse
  have adj : Indexed needs users (es.map Entry.place) := by
    intro x y
    simpa [users] using indexed needs unique x y
  obtain ⟨stack,first,rep⟩ := spec_imp_exists (started counter)
  obtain ⟨out,second,left,counts,done⟩ := spec_imp_exists
    (dispatch unique reg adj (es.map Entry.place).length (by simp) (initial unique) rep)
  have spec := finished rules adj _ _ [] (Nat.le_refl _) (initial unique)
    .nil (List.nil_subset _) (by simp)
  refine ⟨out,?_,left,counts,fun x inside => (done x).trans (spec.2.2 x inside)⟩
  simp only [Votes.finish,propagate,Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,first,second]

theorem direct_pass_rows {decision : Place → Prop} {i : Usize} {v : Votes}
    (input : QueryInputs ctx h c memo es root π)
    (meaning : Closure es (inputs (gate c.prog base same b)) (allowanceAt (gate c.prog base same b))
      decision)
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (aligned : FlagsFor (es.map Entry.place) flags.val same)
    (small : ∀ (i : Usize) y,
      (es.map Entry.place)[i.val]? = some y → base y = false → ∀ q,
      (indexAt (gate c.prog base same b) (es.map Entry.place) i.val q).length +
        allowance y ≤ Usize.max)
    (index : i.val ≤ es.length)
    (built : Prefix (es.map Entry.place) (gate c.prog base same b) i.val v) :
    ∃ out, restrict_loop Lemma_irEvalCellsFrameBuffer (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanTypingSlot _) ctx.program ctx.annotations ctx.tables ctx.request h
      memo.entries memo.slots seeds () flags b v i = ok (.Ok out,h,()) ∧
      Decides es decision out := by
  have count : memo.entries.val.length = es.length := input.memo.1.length_eq
  have entries := memo.entries.property
  have size := alloc.vec.Vec.len_val memo.entries
  simp only [alloc.vec.Vec.length] at size
  unfold restrict_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i < memo.entries.len
  case neg =>
    have eq : i.val = (es.map Entry.place).length := by rw [List.length_map]; scalar_tac
    rw [eq] at built
    obtain ⟨reg,counts⟩ := built.complete
    obtain ⟨out,call,correct⟩ := direct_finish input.total.1.1 reg counts meaning
    exact ⟨out,by simp [restrict_loop.body,lt,call],correct⟩
  have inside : i.val < es.length := by scalar_tac
  obtain ⟨j,add,inc⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have succ : j.val = i.val + 1 := by scalar_tac
  obtain ⟨e,get⟩ : ∃ e, es[i.val]? = some e := ⟨_,List.getElem?_eq_getElem inside⟩
  have key : (es.map Entry.place)[i.val]? = some e.place := by simp [get]
  simp only [restrict_loop.body,lt,↓reduceIte,slice_index_ok (initial _ _ key),bind_ok]
  cases seed : base e.place with
  | true =>
    have cap : i.val < v.left.val.length := by rw [built.size,List.length_map]; exact inside
    simp only [↓reduceIte,vec_index_mut_ok (List.getElem?_eq_getElem cap),uncurry,add,bind_ok]
    have cont := built.seed key seed
    rw [← succ] at cont
    exact direct_pass_rows input meaning initial aligned small (by omega) cont
  | false =>
    have few := small i _ key seed
    obtain ⟨dst,call,post⟩ := direct_gate (split := ⟨flags,b⟩) input get seed aligned built.rows built.size few
    have cont := built.settle key seed post
    rw [← succ] at cont
    simp only [Bool.false_eq_true,↓reduceIte,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,add]
    exact direct_pass_rows input meaning initial aligned small (by omega) cont
termination_by es.length - i.val
decreasing_by all_goals omega

theorem direct_pass {i : Usize} {v : Votes}
    (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ region.seed q k))
    (meaning : Closure es (inputs (gate c.prog base same b)) (allowanceAt (gate c.prog base same b))
      (fun x => region.split g b x k))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (aligned : FlagsFor (es.map Entry.place) flags.val same)
    (small : activeTraffic region es ≤ Usize.max)
    (index : i.val ≤ es.length)
    (built : Prefix (es.map Entry.place) (gate c.prog base same b) i.val v) :
    ∃ out, restrict_loop Lemma_irEvalCellsFrameBuffer (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanTypingSlot _) ctx.program ctx.annotations ctx.tables ctx.request h
      memo.entries memo.slots seeds () flags b v i = ok (.Ok out,h,()) ∧
      Decides es (fun x => region.split g b x k) out :=
  direct_pass_rows input meaning initial aligned (fun i y key seed q =>
    (active_index_space (i := i) (y := y) (same := same) (b := b) key seed required q).trans small) index built

theorem direct_restricted_closure {decision : Place → Prop}
    (input : QueryInputs ctx h c memo es root π)
    (closure : ∀ same : Place → Bool,
      (∀ q, HasEntry es q → (same q = true ↔ ConditionAt c.prog g q)) →
      Closure es (inputs (gate c.prog base same b)) (allowanceAt (gate c.prog base same b))
        decision)
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (length : flags.val.length = es.length)
    (marks : Aligned c.prog es g flags.val)
    (small : ∀ same, ∀ (i : Usize) y,
      (es.map Entry.place)[i.val]? = some y → base y = false → ∀ q,
      (indexAt (gate c.prog base same b) (es.map Entry.place) i.val q).length +
        allowance y ≤ Usize.max) :
    ∃ out, query.conditions.restrict Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanTypingSlot _) ctx h memo seeds flags b () = ok (.Ok out,h,()) ∧
      Decides es decision out := by
  let test := fun q => decide (q ∈ ConditionAt.flags es g)
  have meaning : ∀ q, HasEntry es q → (test q = true ↔ ConditionAt c.prog g q) := by
    intro q inside
    simp only [test,decide_eq_true_eq,(ConditionAt.flags_spec input.total.1 g).2,inside,true_and]
  have count : memo.entries.len.val = es.length := input.memo.1.length_eq
  obtain ⟨⟨a,z⟩,call,init⟩ := spec_imp_exists (fill memo.entries.len 0#usize
    ⟨alloc.vec.Vec.new Indices,alloc.vec.Vec.new Usize⟩ ⟨rfl,rfl⟩ (by simp))
  rw [count] at init
  simp only [query.conditions.restrict,Votes.new,Lemma_irPlanPremisesTableBuffer.fresh,call,
    uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  exact direct_pass_rows input (closure test meaning) initial
    (aligned_inputs length marks meaning) (small test) (by simp) (begin_prefix (by simpa using init))

theorem direct_restricted_rows (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ region.seed q k))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (length : flags.val.length = es.length)
    (marks : Aligned c.prog es g flags.val)
    (small : ∀ same, ∀ (i : Usize) y,
      (es.map Entry.place)[i.val]? = some y → base y = false → ∀ q,
      (indexAt (gate c.prog base same b) (es.map Entry.place) i.val q).length +
        allowance y ≤ Usize.max) :
    ∃ out, query.conditions.restrict Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanTypingSlot _) ctx h memo seeds flags b () = ok (.Ok out,h,()) ∧
      Decides es (fun x => region.split g b x k) out :=
  direct_restricted_closure input (fun test meaning =>
    region.closure (same := test) input.setup input.total required meaning)
    initial length marks small

theorem direct_restricted (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ region.seed q k))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (length : flags.val.length = es.length)
    (marks : Aligned c.prog es g flags.val)
    (small : activeTraffic region es ≤ Usize.max) :
    ∃ out, query.conditions.restrict Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanTypingSlot _) ctx h memo seeds flags b () = ok (.Ok out,h,()) ∧
      Decides es (fun x => region.split g b x k) out :=
  direct_restricted_rows input required initial length marks (fun same i y key seed q =>
    (active_index_space (i := i) (y := y) (same := same) (b := b) key seed required q).trans small)

end Lemma.Ir.Execution.Conditions
