module
public import Proofs.Query.ConditionBoth

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness PatternWitness.Work PlanRoom

variable {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {region : Region c} {es : List Entry} {root : outcome.Place} {π g : Place}
  {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {word slot : Usize} {bound : Nat}
  {base same : Place → Bool} {b : Bool} {k : Key} {seeds flags : Slice Bool}

variable [DecidableEq Place] {stride bit target : Usize} {ids : Slice Usize}

omit [DecidableEq Place] in
theorem Verdict.finish {goal : Prop} {found : Bool} (active : live state prior)
    (paid : Passed m prior) (exactly : found = true ↔ goal) :
    Verdict m live prior h goal (.Ok found,h,state) :=
  by
    refine ⟨rfl,[],by simp [Addressable],.inl ?_⟩
    rw [List.append_nil]
    exact ⟨active,paid,_,rfl,exactly⟩

set_option maxHeartbeats 550000 in
theorem guard_loop_active {state : M} {prior : List Event} {i : Usize} {found : Bool} {gs : List Place} {goal : Prop}
    (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ region.seed q k))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (remaining : Row (es.map Entry.place) (ids.val.drop i.val) gs)
    (invariant : goal ↔ found = true ∨ ∃ g ∈ gs, Joint c π k g)
    (ready : ActiveReady region host m live word slot stride bit bound es)
    (active : live state prior) (paid : Passed m prior) :
    mandatory_loop (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      ctx.program ctx.annotations ctx.tables ctx.request h memo seeds target ids state found i
      ⦃ r => Verdict m live prior h goal r ⦄ := by
  unfold mandatory_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases yes : found = true
  · simp only [mandatory_loop.body,yes,↓reduceIte,bind_ok,spec_ok]
    exact Verdict.finish active paid (iff_of_true rfl (invariant.mpr (.inl yes)))
  simp only [mandatory_loop.body,Bool.eq_false_iff.mpr yes,Bool.false_eq_true,↓reduceIte]
  by_cases lt : i.val < ids.val.length
  case neg =>
    have done : ¬ i < ids.len := by simpa using lt
    have empty := remaining.length_eq
    have nil : gs = [] := List.length_eq_zero_iff.mp (by rw [← empty,List.length_drop]; omega)
    simp only [done,↓reduceIte,bind_ok,spec_ok]
    exact Verdict.finish active paid (by simpa [nil,yes] using invariant.symm)
  have more : i < ids.len := by simpa using lt
  have cap := ids.property
  obtain ⟨j,add,inc⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have succ : j.val = i.val + 1 := by scalar_tac
  rw [List.drop_eq_getElem_cons lt] at remaining
  cases remaining with
  | cons pick tail =>
    obtain ⟨⟨r,h1,s⟩,call,eq,writes,space,res⟩ := spec_imp_exists
      (both_calls_active within input required initial atTarget pick ready active paid)
    dsimp only at eq res
    subst h1
    simp only [more,↓reduceIte,slice_index_ok (List.getElem?_eq_getElem lt),call,uncurry,
      bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    rcases res with ⟨here,pass,out,rfl,answer⟩ | ⟨rfl,denied⟩
    · simp only [bind_ok,add]
      refine Verdict.prepend space ?_
      rw [← succ] at tail
      exact guard_loop_active (goal := goal) (found := out) within input required initial atTarget tail
        (by rw [invariant,answer]; simp [yes]) ready here pass
    · simp only [bind_ok,WorldId.from_err,spec_ok]
      exact ⟨rfl,_,space,.inr ⟨rfl,denied⟩⟩
termination_by ids.val.length - i.val
decreasing_by omega

theorem guard_loop {state : M} {prior : List Event} {i : Usize} {found : Bool} {gs : List Place} {goal : Prop}
    (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ region.seed q k))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (remaining : Row (es.map Entry.place) (ids.val.drop i.val) gs)
    (invariant : goal ↔ found = true ∨ ∃ g ∈ gs, Joint c π k g)
    (ready : Ready host m live word slot stride bit bound es)
    (active : live state prior) (paid : Passed m prior) :
    mandatory_loop (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      ctx.program ctx.annotations ctx.tables ctx.request h memo seeds target ids state found i
      ⦃ r => Verdict m live prior h goal r ⦄ := by
  exact guard_loop_active within input required initial atTarget remaining invariant
    (ready.active region) active paid

/-- The caller may order guards freely. Each successful short circuit
witnesses necessity, and a negative result accounts for every guard. -/
theorem mandatory_checked_active {guards : List Place}
    (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ region.seed q k))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards)
    (ready : ActiveReady region host m live word slot stride bit bound es)
    (active : live state prior) (paid : Passed m prior) :
    query.conditions.mandatory (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      ctx h memo seeds target ids state ⦃ r =>
        Verdict m live prior h (RefinedRequired c c.ann π {g | g ∈ guards} k) r ⦄ := by
  simp only [query.conditions.mandatory,slice_index_ok (initial _ _ atTarget),bind_ok]
  have first := required _ (entry_of_at atTarget)
  by_cases done : base π = true
  · simp only [done,↓reduceIte,spec_ok]
    exact Verdict.finish active paid (iff_of_true rfl (first.mp done within).refined)
  obtain ⟨⟨r,h1,s⟩,call,eq,writes,space,res⟩ := spec_imp_exists
    (both_calls_active within input required initial atTarget atTarget ready active paid)
  dsimp only at eq res
  subst h1
  simp only [Bool.eq_false_iff.mpr done,Bool.false_eq_true,↓reduceIte,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rcases res with ⟨here,pass,out,rfl,answer⟩ | ⟨rfl,denied⟩
  · simp only [bind_ok]
    refine Verdict.prepend space ?_
    have old : ¬ RequiredByForm c c.ann π k := fun hit =>
      done (first.mpr (fun _ => (ReportedRequired.bounds input.setup).1 hit))
    exact guard_loop_active within input required initial atTarget (gs := guards) (by simpa using mapped)
      (by rw [RefinedRequired.decisions,answer]; simp [old,Joint,or_and_right,exists_or])
      ready here pass
  · simp only [bind_ok,WorldId.from_err,spec_ok]
    exact ⟨rfl,_,space,.inr ⟨rfl,denied⟩⟩

theorem mandatory_checked {guards : List Place}
    (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ region.seed q k))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards)
    (ready : Ready host m live word slot stride bit bound es)
    (active : live state prior) (paid : Passed m prior) :
    query.conditions.mandatory (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      ctx h memo seeds target ids state ⦃ r =>
        Verdict m live prior h (RefinedRequired c c.ann π {g | g ∈ guards} k) r ⦄ := by
  exact mandatory_checked_active within input required initial atTarget mapped
    (ready.active region) active paid

end Lemma.Ir.Execution.Conditions
