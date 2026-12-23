module
public import Proofs.Math.ApproximateStorage
public import Proofs.Query.Post

/-! Composition of the limb histories for a compound arithmetic operation.
The same requests suffice for every incoming history. Refusals end at
the first ungranted request, including in the middle of an iteration. -/
@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Ir.Execution
namespace Lemma.Proofs.Approximate

def Corresponds {α : Type} (view : Result α) (run : ArithmeticRun α) : Prop :=
  ∀ x, view = ok x → ∃ events, LimbWrites 65536 events ∧ LimbResult run x events

open Classical in
noncomputable def certified : Monitor where
  visit q := if q.Sized then q.run else .fail .panic
  pass q := fun h => ite_eq_left (c := q.Sized) h
  guard P x := if P then x else .fail .panic
  checked x h := by simp only [h, ↓reduceIte]

variable {α β : Type}

theorem Request.replay (q : Request α) : Corresponds (certified.visit q) q.checked := by
  intro x raw
  unfold certified at raw
  dsimp only at raw
  split at raw
  · rename_i h
    obtain ⟨r,events,eq,writes,_,checked⟩ := Request.stored h
    rw [eq] at raw
    cases ok_injective raw
    exact ⟨events,writes,checked⟩
  · exact False.elim (by simp at raw)

def Monitor.seal (watch : Monitor) (value : Result α) (run : ArithmeticRun α) : Result α :=
  watch.guard (Corresponds value run) value

theorem Corresponds.seal {value : Result α} {run : ArithmeticRun α}
    (h : Corresponds value run) (watch : Monitor) : watch.seal value run = value := by
  exact watch.checked value (P := Corresponds value run) h

theorem sealed_call (value : Result α) (run : ArithmeticRun α) :
    Corresponds (certified.seal value run) run := by
  intro x raw
  simp only [Monitor.seal, certified] at raw
  split at raw
  · rename_i h
    exact h x raw
  · simp at raw

theorem Corresponds.done (a : α) : Corresponds (ok a) (fun _ s => ok (.Ok a,s)) := by
  intro x raw
  cases ok_injective raw
  refine ⟨[], .empty, ?_⟩
  intro M trace slot state prior fresh live
  rw [List.append_nil]
  exact CopyTrace.done _ live

theorem Corresponds.pureReturn {α : Type} (x : Result α) :
    Corresponds x (fun _ s => do let a ← x; ok (.Ok a, s)) := by
  intro a raw
  simp only [raw, bind_ok]
  exact Corresponds.done a a rfl

theorem Corresponds.bind {first : Result α} {run : ArithmeticRun α}
    {k : α → Result β}
    {rest : ∀ {M : Type}, plan.premises.TableBuffer M U32 →
      core.result.Result α eval.storage.Stop → M → CopyTrace.Call β M}
    (h : Corresponds first run)
    (halt : ∀ {M : Type} (slot : plan.premises.TableBuffer M U32) (s : M) reason,
      rest slot (.Err reason) s = ok (.Err reason,s))
    (follow : ∀ a, Corresponds (k a) (fun slot s => rest slot (.Ok a) s)) :
    Corresponds (Aeneas.Std.bind first k) (fun slot s =>
      Aeneas.Std.bind (run slot s) (uncurry (rest slot))) := by
  intro x raw
  obtain ⟨a,step,tail⟩ := (HeapSpec.bind_eq_ok ..).mp raw
  obtain ⟨es,bounded,call⟩ := h a step
  obtain ⟨rest,writes,later⟩ := follow a x tail
  refine ⟨_, .append bounded writes, ?_⟩
  apply LimbResult.next call later
  · intro M slot s t grant
    simp only [grant,bind_ok,uncurry]
  · intro M slot s t reason refused
    simp only [refused,bind_ok,uncurry,halt]

theorem Corresponds.pureCall {first : Result α} {k : α → Result β} {next : α → ArithmeticRun β}
    (follow : ∀ a, Corresponds (k a) (next a)) :
    Corresponds (Aeneas.Std.bind first k) (fun slot s => do
       let a ← first
       next a slot s) := by
  intro x raw
  obtain ⟨a,step,tail⟩ := (HeapSpec.bind_eq_ok ..).mp raw
  simp only [step, bind_ok]
  exact follow a x tail

scoped macro "limb_step " source:term " as " arg:ident : tactic =>
  `(tactic| (
    refine Corresponds.bind ?_ ?_ ?_
    · exact $source
    · intros
      simp [core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    intro $arg:ident
    simp only [bind_ok]))

/-- For every finite successful calculation, assemble its reservations
in iteration order. Numerical termination is proved by the loop invariant. -/
theorem Corresponds.iterate {γ : Type} {body : α → Result (ControlFlow α γ)}
    {run : α → ArithmeticRun β} (out : γ → β)
    (turn : ∀ a b, body a = ok b →
      match b with
      | .cont y => ∃ es, LimbWrites 65536 es ∧ ∀ z tail, LimbResult (run y) z tail →
          LimbResult (run a) z (es ++ tail)
      | .done z => LimbResult (run a) (out z) []) (x : α) :
    Corresponds (do let z ← loop body x; ok (out z)) (run x) := by
  let Q : α → γ → Prop := fun a b => ∃ events, LimbWrites 65536 events ∧ LimbResult (run a) (out b) events
  suffices h : ∀ a, Post (loop body a) (Q a) by
    intro z raw
    obtain ⟨y,e,r⟩ := (HeapSpec.bind_eq_ok ..).mp raw
    cases ok_injective r
    exact (h x).out e
  refine loop.fixpoint_induct body (fun f => ∀ a, Post (f a) (Q a)) ?_ ?_
  · exact Lean.Order.admissible_pi_apply (fun a z => Post z (Q a)) fun a => post_admissible (Q a)
  · intro f ih a
    refine post_bind (P := fun r => body a = ok r) (post_iff.mpr fun _ e => e) ?_
    rintro (y|z) step
    · obtain ⟨es,writes,next⟩ := turn a (.cont y) step
      apply post_mono (ih y)
      rintro r ⟨tail,bs,call⟩
      exact ⟨_, .append writes bs, next _ tail call⟩
    · exact post_ok.mpr ⟨[], .empty, turn a (.done z) step⟩

theorem Corresponds.finish {run : ArithmeticRun α} {x : α}
    (eq : ∀ {M : Type} (slot : plan.premises.TableBuffer M U32) (s : M),
      run slot s = ok (.Ok x,s)) : LimbResult run x [] := by
  intro M trace slot state prior fresh live
  change trace.Returns (prior ++ []) (run slot state) x
  rw [List.append_nil,eq]
  exact CopyTrace.done _ live

end Lemma.Proofs.Approximate
