module
public import Proofs.Runtime
public import Proofs.Unbounded.ExplainCalls

/-! `explain` and `try_explain` at every size of the request.

The call returns: the explanation of the place, or a stop. It does not fail and it does not
diverge. No statement of this file has a premise on the work of an answer, on room, on a layout or
on what the host grants; the premises are the representation of the context, the memo of an answer
and, for the checked call, the contract of the host.

* `explain_total`, `try_explain_total`: the call returns, an answer is the explanation that the
  law gives, in the order of the memo, and a stop of the direct call is for the indices.
* `explain_ends`, `try_explain_ends`, `admitted_explain`: the same, and a stop for the indices is
  said of what the memo of the call and the returned heap hold at the check (`ExplainHeld`); every
  other stop of the checked call is a request for storage of the call (`ExplainStorageStop`).
* `explain_model_ends`: a run of `explain` of the functions that meets its contract returns or
  stops for the index of its work.

`Lemma.Machine.explain_answer` proves the first group for the work `W` of the answer; `W` is no
premise there, it describes the stop. The second group replaces that description. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Unbounded

open Lemma.Link Lemma.Link.Lists Lemma.Ir Lemma.Machine

variable {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {memo : eval.outcome.Memo}
    {es : List Entry} {place : eval.outcome.Place} {π : Place}

/-- What the walk of `explain` works under, for the memo of an answer: the number that holds the
cells of the heap and of every entry is the cells of the heap and the work of the answer. It is
found for every memo of an answer; no size is a premise. -/
theorem explainFix (env : AnswerEnv ctx heap c memo es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) :
    WalkFix (rustNamed stepRefines stepCursor_proof) ctx c memo es heap
      (heap.cells.val.length + machineWork c es) := by
  have hset : Setup c c.ann := env.2.2.2.2.1
  have hA : IsAnswer c es := env.2.2.2.2.2.2.1
  have valid := ratesOf_valid (determinism c) hA
  have hcost : (es.map (explCost c)).sum ≤ entryRate c es * es.length + supSum c es := by
    refine sum_le_rate (g := fun e => suppliedCost c e.place) fun e he => ?_
    have h1 := valid.done es hA (fun x hx => ⟨x, hx, rfl⟩) e he
    simp only [ratesOf] at h1
    unfold explCost
    omega
  have hbud := machineWork_explain c es (cells := 0) (Nat.zero_le _)
  exact
    { allE := hall, db := Lemma.F1.f1_dimBounded_answer hset hA hall,
      num := numsFit_answer hset hA hall,
      has := placesInProgram_answer hset hA hall, env := env,
      work := (machineWork_for c es).mono (Nat.le_add_left _ _),
      room := by omega }

/-- **`explain` returns, at every size.** On the memo of an answer and a place with an entry, the
call returns. It gives the explanation of the place, in a heap that extends the heap of the call:
entries that the law of `explain` gives, in the order of the memo. Or it gives a stop, and the
stop is for the indices. -/
theorem explain_total (env : AnswerEnv ctx heap c memo es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i)
    (hpl : PlaceRep ctx.program.exprs.nodes.val heap place π) (hentry : HasEntry es π) :
    ∃ r replay, eval.explain ctx heap memo place = ok (r, replay) ∧
      HeapExtends heap replay ∧ WfHeap ctx.program.exprs.nodes.val replay ∧
      match r with
      | .Err s => s = .Index
      | .Ok xs => ∃ entries,
          List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val replay) xs.val entries ∧
          ExplainLaw c π entries ∧ entries.Sublist es := by
  obtain ⟨⟨r, replay⟩, call, ⟨ext, valid, post⟩, -, -⟩ := spec_imp_exists
    (explain_answer stepRefines stepCursor_proof determinism env hall hpl hentry)
  refine ⟨r, replay, call, ext, valid, ?_⟩
  cases r with
  | Err s =>
    obtain ⟨kind, -⟩ := post
    exact kind
  | Ok xs =>
    obtain ⟨-, entries, decoded, law⟩ := post
    exact ⟨entries, decoded, law⟩

/-- **`explain` ends, and a stop names what the call holds.** As `explain_total`; and when the
call stops, `ExplainHeld` holds of the memo of the call and of the heap that the call returns: a
count that the call holds is more than the part of the indices that its check names. -/
theorem explain_ends (env : AnswerEnv ctx heap c memo es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i)
    (hpl : PlaceRep ctx.program.exprs.nodes.val heap place π) (hentry : HasEntry es π) :
    ∃ r replay, eval.explain ctx heap memo place = ok (r, replay) ∧
      HeapExtends heap replay ∧ WfHeap ctx.program.exprs.nodes.val replay ∧
      match r with
      | .Err s => s = .Index ∧ ExplainHeld c es replay
      | .Ok xs => ∃ entries,
          List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val replay) xs.val entries ∧
          ExplainLaw c π entries ∧ entries.Sublist es := by
  obtain ⟨r, replay, call, ext, valid, post⟩ := explain_total env hall hpl hentry
  refine ⟨r, replay, call, ext, valid, ?_⟩
  cases r with
  | Err s => exact explain_place_held (explainFix env hall) hpl hentry call
  | Ok xs => exact post

/-- **`try_explain` returns, at every size.** On the memo of an answer and a place with an entry,
with a host that meets its contract, the checked call returns. It gives the explanation
(`ExplanationOk`), or a stop. A stop that is not for the indices is a request for storage of the
call (`ExplainStorageStop`): it names the state of the host, the history of the call and the
first event that the machine does not meet. Nothing is asked of what the host grants. -/
theorem try_explain_total (env : AnswerEnv ctx heap c memo es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i)
    (hpl : PlaceRep ctx.program.exprs.nodes.val heap place π) (hentry : HasEntry es π)
    {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine} {initial : M}
    {live : M → List Execution.Event → Prop} {word entry : Usize}
    (physical : ExplanationHost host m initial live word entry)
    (width : m.bits = Usize.numBits) :
    ∃ r replay, eval.try_explain host ctx heap memo place initial = ok (r, replay) ∧
      HeapExtends heap replay ∧ WfHeap ctx.program.exprs.nodes.val replay ∧
      match r with
      | .Err reason => reason = .Index ∨
          ExplainStorageStop host m initial memo es (heap.cells.val.length + machineWork c es)
            word.val entry.val reason
      | .Ok xs => ExplanationOk host m initial live word.val entry.val ctx c memo es π replay xs := by
  obtain ⟨_, _, _, _, checked⟩ := spec_imp_exists
    (explain_answer stepRefines stepCursor_proof determinism env hall hpl hentry)
  obtain ⟨r, replay, call, ext, valid, result⟩ := checked physical width
  refine ⟨r, replay, call, ext, valid, ?_⟩
  cases r with
  | Ok xs => exact result
  | Err reason =>
    rcases result with (size | growth | ⟨_, retained⟩) | finish
    · exact .inl size.1
    · exact .inr (.inl growth)
    · exact .inr (.inr (.inl retained))
    · exact .inr (.inr (.inr finish))

/-- **`try_explain` ends, and a stop names what the call holds or asks.** As `try_explain_total`;
and a stop for the indices at a check of room has `ExplainHeld` of the memo of the call and of the
returned heap. Every other stop is a request for storage of the call. -/
theorem try_explain_ends (env : AnswerEnv ctx heap c memo es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i)
    (hpl : PlaceRep ctx.program.exprs.nodes.val heap place π) (hentry : HasEntry es π)
    {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine} {initial : M}
    {live : M → List Execution.Event → Prop} {word entry : Usize}
    (physical : ExplanationHost host m initial live word entry)
    (width : m.bits = Usize.numBits) :
    ∃ r replay, eval.try_explain host ctx heap memo place initial = ok (r, replay) ∧
      HeapExtends heap replay ∧ WfHeap ctx.program.exprs.nodes.val replay ∧
      match r with
      | .Err reason => (reason = .Index ∧ ExplainHeld c es replay) ∨
          ExplainStorageStop host m initial memo es (heap.cells.val.length + machineWork c es)
            word.val entry.val reason
      | .Ok xs => ExplanationOk host m initial live word.val entry.val ctx c memo es π replay xs := by
  obtain ⟨r, replay, call, ext, valid, result⟩ :=
    try_explain_total env hall hpl hentry physical width
  refine ⟨r, replay, call, ext, valid, ?_⟩
  cases r with
  | Ok xs => exact result
  | Err reason =>
    exact checked_explanation_held (explainFix env hall) hpl hentry physical width call

open Aeneas Aeneas.Std Result in
/-- **The explanation of a root of an admitted request, at every size.** After `plan` accepts, the
list check finds no missing list, `intake` accepts and the checked evaluation of the roots returns
its memo, `explain` of every root place returns: the explanation, or a stop for the indices with
what the memo and the returned heap hold at the check (`ExplainHeld`). The premises are those of
`admitted_completion`; none is on a size. -/
theorem admitted_explain {d : PlanData} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} (planRep : PlanRep d c.prog c.ann)
    (planned : plan.plan d.program d.annotations = ok (.Ok (.Ok ())))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok (.Ok none))
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (init : InitialHeap c heap)
    (hc : c.Representable) (hd : c.δ = δRust)
    (intake : eval.intake.intake ctx heap = ok true)
    {M : Type} {host : eval.storage.Storage M} {machine : Execution.Machine} {initial : M}
    (physical : Execution.EvalHost host machine initial)
    (width : machine.bits = Usize.numBits)
    {memo : eval.outcome.Memo} {roots} {finished : eval.heap.Heap}
    (call : eval.evaluate_reserved host ctx heap initial = ok (.Ok (memo, roots), finished)) :
    ∃ es, EvalLaw c es ∧ MemoRep c ctx.program.exprs.nodes.val finished memo es ∧
      ∀ place π, PlaceRep ctx.program.exprs.nodes.val finished place π → c.RootPlace π →
        ∃ r replay, eval.explain ctx finished memo place = ok (r, replay) ∧
          HeapExtends finished replay ∧ WfHeap ctx.program.exprs.nodes.val replay ∧
          match r with
          | .Err s => s = .Index ∧ ExplainHeld c es replay
          | .Ok xs => ∃ entries,
              List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val replay) xs.val entries ∧
              ExplainLaw c π entries ∧ entries.Sublist es := by
  obtain ⟨-, setup⟩ := admitted_setup planRep planned lists rep wf hc intake
  have hc := admitted_fits planRep planned hc
  obtain ⟨E, hE⟩ := setup.structural.evaluate
  have check := checkedRoots physical width rep wf init hc hd setup hE
  rw [call, spec_ok] at check
  obtain ⟨es, ps, order, -, env, law, places, rootsOk⟩ := check
  refine ⟨es, law, env.2.2.2.2.2.1, ?_⟩
  intro place π atPlace root
  exact explain_ends env (fun i e he => (law.2.2 i e he).imp_left PlacedIn.root) atPlace
    (law.2.1 π root)

/-- **`explain` of the functions returns or stops.** A run of `explain` that meets its contract
(`Answering.explain_placed`) is not broken. It returns entries of the law, or it stops for the
index of its work, which the machine does not have. The work is not a premise. -/
theorem explain_model_ends {F : Functions} {W : Works} {c : Ctx} {A : Annotations} {π : Place}
    {ts : List Entry} {law : List Entry → Prop}
    (meets : (F.explain c A π).Meets F.machine
      (Lemma.Ir.Execution.demand (W.answer c ts)) law) :
    (∃ xs, F.explain c A π = .returned xs ∧ law xs) ∨
      (F.explain c A π = .stopped (.index (64 * W.answer c ts)) ∧
        ¬ 64 * W.answer c ts < 2 ^ F.machine.bits) := by
  cases hr : F.explain c A π with
  | returned xs => exact .inl ⟨xs, rfl, meets.sound xs hr⟩
  | broken => exact absurd hr meets.safe
  | stopped cause =>
    right
    obtain ⟨prior, e, rest, he, hc, _⟩ := meets.stopped cause hr
    have hl := congrArg List.length he
    simp [Lemma.Ir.Execution.demand] at hl
    have hp : prior = [] := List.length_eq_zero_iff.mp (by omega)
    subst hp
    simp [Lemma.Ir.Execution.demand] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [Lemma.Ir.Execution.Event.check] at hc
    split at hc
    · cases hc
    · cases hc; exact ⟨rfl, by assumption⟩

end Lemma.Unbounded
