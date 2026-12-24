module
public import Proofs.Query.HostSpaceMachine
public import Proofs.Plan.ExpressionStorage
public import Proofs.Query.Post

/-! The checked code and the direct code are the same generic functions with two storages: one that
asks the host before each growth, and `Direct`, which asks nothing. This file relates the two runs.

`Sim x y` says: when the direct run `y` returns, the checked run `x` returns. Either it returns the
same values, with the host at a live state whose history the machine passed, or it stops at the
first request that the machine does not pass. No statement here has a premise on a size. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Ir.Execution Lemma.Link.PlanRoom Lemma.Proofs

namespace Lemma.Simulation

/-- The values of the two runs: equal, and where the checked run has a host the direct run has the
value of `Direct`. -/
class Paired (M : Type) (α β : Type) where
  rel : (M → Prop) → α → β → Prop

variable {M : Type}

instance (priority := high) Paired.same {α : Type} : Paired M α α := ⟨fun _ a b => a = b⟩
instance Paired.host : Paired M M plan.occurrences.Direct := ⟨fun P a _ => P a⟩
instance Paired.pair {α β γ δ : Type} [Paired M α β] [Paired M γ δ] : Paired M (α × γ) (β × δ) :=
  ⟨fun P a b => rel P a.1 b.1 ∧ rel P a.2 b.2⟩
instance Paired.flow {α β γ δ : Type} [Paired M α β] [Paired M γ δ] :
    Paired M (ControlFlow α γ) (ControlFlow β δ) :=
  ⟨fun P a b => match a,b with
    | .cont a, .cont b => rel P a b
    | .done a, .done b => rel P a b
    | _, _ => False⟩

/-- The error of a call that carries the stop of the storage. -/
class Carries (E : Type) where
  carry : eval.storage.Stop → E

instance : Carries eval.storage.Stop := ⟨id⟩
instance : Carries eval.query.table.Halt := ⟨.Stop⟩

/-- A value that holds a stop with the property `G`. -/
class Stopping (α : Type) where
  stop : (eval.storage.Stop → Prop) → α → Prop

instance (priority := low) Stopping.never {α : Type} : Stopping α := ⟨fun _ _ => False⟩
instance Stopping.result {α E : Type} [Carries E] : Stopping (core.result.Result α E) :=
  ⟨fun G r => ∃ reason, r = .Err (Carries.carry reason) ∧ G reason⟩
instance Stopping.pair {α β : Type} [Stopping α] [Stopping β] : Stopping (α × β) :=
  ⟨fun G r => stop G r.1 ∨ stop G r.2⟩
/-- The place where a loop keeps the error until its next round. -/
instance Stopping.kept {E : Type} [Carries E] : Stopping (Option E) :=
  ⟨fun G r => ∃ reason, r = some (Carries.carry reason) ∧ G reason⟩
instance Stopping.flow {α β : Type} [Stopping α] [Stopping β] : Stopping (ControlFlow α β) :=
  ⟨fun G r => match r with
    | .cont a => stop G a
    | .done b => stop G b⟩

variable {m : Machine} {live : M → List Event → Prop} {prior : List Event}

/-- The end of the checked run next to the value of the direct run. -/
def Ended (m : Machine) (live : M → List Event → Prop) (prior : List Event) {α β : Type}
    [Paired M α β] [Stopping α] (a : α) (b : β) : Prop :=
  ∃ writes, (Passed m (prior ++ writes) ∧ Paired.rel (fun s => live s (prior ++ writes)) a b) ∨
    Stopping.stop (GrowthStop m (prior ++ writes)) a

/-- When the direct run returns, the checked run ends next to it. -/
def Sim (m : Machine) (live : M → List Event → Prop) (prior : List Event) {α β : Type}
    [Paired M α β] [Stopping α] (x : Result α) (y : Result β) : Prop :=
  ∀ b, y = ok b → ∃ a, x = ok a ∧ Ended m live prior a b

theorem Ended.extend {α β : Type} [Paired M α β] [Stopping α] {a : α} {b : β}
    {events : List Event} (h : Ended m live (prior ++ events) a b) : Ended m live prior a b := by
  obtain ⟨writes,h⟩ := h
  exact ⟨events ++ writes,by simpa only [List.append_assoc] using h⟩

section Rules
variable {α β γ δ : Type} [Paired M α β] [Stopping α] [Paired M γ δ] [Stopping γ]

theorem Sim.ret (paid : Passed m prior) {a : α} {b : β}
    (same : Paired.rel (fun s => live s prior) a b) : Sim m live prior (ok a) (ok b) := by
  intro b' run
  obtain rfl := ok_injective run
  exact ⟨a,rfl,[],.inl (by simpa using And.intro paid same)⟩

theorem Sim.absurd_fail {x : Result α} {e : Error} :
    Sim m live prior x (.fail e : Result β) := by
  intro b run; simp at run

/-- A call, and what follows it: from any later history that the machine passed, or from a stop. -/
theorem Sim.bind {x : Result α} {y : Result β} {k : α → Result γ} {k' : β → Result δ}
    (first : Sim m live prior x y)
    (next : ∀ (history : List Event) a b, Passed m history →
      Paired.rel (fun s => live s history) a b → Sim m live history (k a) (k' b))
    (stops : ∀ (G : eval.storage.Stop → Prop) a, Stopping.stop G a →
      ∃ c, k a = .ok c ∧ Stopping.stop G c) :
    Sim m live prior (Std.bind x k) (Std.bind y k') := by
  intro d run
  obtain ⟨b,direct,rest⟩ := (Lemma.Link.HeapSpec.bind_eq_ok ..).mp run
  obtain ⟨a,checked,writes,⟨passed,same⟩ | stop⟩ := first b direct
  · obtain ⟨c,call,ended⟩ := next _ a b passed same d rest
    exact ⟨c,by rw [checked,bind_ok]; exact call,ended.extend⟩
  · obtain ⟨c,call,kept⟩ := stops _ a stop
    exact ⟨c,by rw [checked,bind_ok]; exact call,writes,.inr kept⟩

/-- A call that answers with a value or a stop, next to the direct call that always has the value. -/
theorem Sim.bind_checked {ε : Type} {x : Result α} {y : Result ε} {wrap : ε → β}
    {k : α → Result γ} {k' : ε → Result δ}
    (first : Sim m live prior x (Std.bind y fun e => ok (wrap e)))
    (next : ∀ (history : List Event) a e, Passed m history →
      Paired.rel (fun s => live s history) a (wrap e) → Sim m live history (k a) (k' e))
    (stops : ∀ (G : eval.storage.Stop → Prop) a, Stopping.stop G a →
      ∃ c, k a = .ok c ∧ Stopping.stop G c) :
    Sim m live prior (Std.bind x k) (Std.bind y k') := by
  intro d run
  obtain ⟨e,direct,rest⟩ := (Lemma.Link.HeapSpec.bind_eq_ok ..).mp run
  obtain ⟨a,checked,writes,⟨passed,same⟩ | stop⟩ := first (wrap e) (by rw [direct,bind_ok])
  · obtain ⟨c,call,ended⟩ := next _ a e passed same d rest
    exact ⟨c,by rw [checked,bind_ok]; exact call,ended.extend⟩
  · obtain ⟨c,call,kept⟩ := stops _ a stop
    exact ⟨c,by rw [checked,bind_ok]; exact call,writes,.inr kept⟩

theorem Sim.assoc {ε ζ : Type} {x : Result γ} {a : Result ε} {f : ε → Result ζ}
    {k : ζ → Result δ} (h : Sim m live prior x (Std.bind a fun e => Std.bind (f e) k)) :
    Sim m live prior x (Std.bind (Std.bind a f) k) := by
  rw [Std.bind_assoc]; exact h

theorem Sim.assoc_left {ε ζ : Type} {y : Result δ} {a : Result ε} {f : ε → Result ζ}
    {k : ζ → Result γ} (h : Sim m live prior (Std.bind a fun e => Std.bind (f e) k) y) :
    Sim m live prior (Std.bind (Std.bind a f) k) y := by
  rw [Std.bind_assoc]; exact h

/-- A step of the checked run alone, which returns. -/
theorem Sim.left {ε : Type} {x : Result ε} {k : ε → Result γ} {y : Result δ}
    (total : ∃ a, x = ok a) (next : ∀ a, x = ok a → Sim m live prior (k a) y) :
    Sim m live prior (Std.bind x k) y := by
  obtain ⟨a,call⟩ := total
  rw [call,bind_ok]
  exact next a call

/-- A step that asks the host nothing is the same step in both runs. -/
theorem Sim.pure {ε : Type} {x : Result ε} {k : ε → Result γ} {k' : ε → Result δ}
    (next : ∀ a, x = .ok a → Sim m live prior (k a) (k' a)) :
    Sim m live prior (Std.bind x k) (Std.bind x k') := by
  intro d run
  obtain ⟨b,direct,rest⟩ := (Lemma.Link.HeapSpec.bind_eq_ok ..).mp run
  obtain ⟨c,call,ended⟩ := next b direct d rest
  exact ⟨c,by rw [direct,bind_ok]; exact call,ended⟩

theorem Sim.of_eq {x x' : Result α} {y y' : Result β} (h : Sim m live prior x y) (left : x' = x)
    (right : y' = y) : Sim m live prior x' y' := by subst left right; exact h

end Rules

/-- What a loop that returned did: some rounds that go on, and one that is done. -/
inductive Rounds {S R : Type} (body : S → Result (ControlFlow S R)) (r : R) : Nat → S → Prop where
  | done {s} : body s = ok (.done r) → Rounds body r 0 s
  | cont {n s t} : body s = ok (.cont t) → Rounds body r n t → Rounds body r (n + 1) s

theorem rounds_of_loop {S R : Type} {body : S → Result (ControlFlow S R)} (s : S) (r : R)
    (run : loop body s = ok r) : ∃ n, Rounds body r n s := by
  suffices h : ∀ s, Post (loop body s) fun r => ∃ n, Rounds body r n s from (h s).out run
  refine loop.fixpoint_induct body
    (fun f => ∀ s, Post (f s) fun r => ∃ n, Rounds body r n s) ?_ ?_
  · exact Lean.Order.admissible_pi_apply
      (fun s z => Post z fun r => ∃ n, Rounds body r n s) fun s => post_admissible _
  · intro f ih s
    refine post_bind (P := fun flow => body s = ok flow) (post_iff.mpr fun _ e => e) ?_
    rintro (t | q) first
    · exact post_mono (ih t) fun r ⟨n,h⟩ => ⟨n + 1,.cont first h⟩
    · exact post_ok.mpr ⟨0,.done first⟩

/-- Two loops whose rounds end next to each other end next to each other. A round that starts with a
kept stop is the last one, and gives the stop. -/
theorem Sim.loop {S S' R R' : Type} [Paired M S S'] [Paired M R R'] [Stopping S] [Stopping R]
    {body : S → Result (ControlFlow S R)} {body' : S' → Result (ControlFlow S' R')}
    (round : ∀ (history : List Event) s s', Passed m history →
      Paired.rel (fun h => live h history) s s' → Sim m live history (body s) (body' s'))
    (kept : ∀ (G : eval.storage.Stop → Prop) s, Stopping.stop G s →
      ∃ r, body s = .ok (.done r) ∧ Stopping.stop G r)
    {s : S} {s' : S'} (paid : Passed m prior) (start : Paired.rel (fun h => live h prior) s s') :
    Sim m live prior (loop body s) (loop body' s') := by
  intro r run
  obtain ⟨n,h⟩ := rounds_of_loop s' r run
  clear run
  have ends : ∀ {past : List Event} {flow : ControlFlow S R} {q : R'} (writes : List Event),
      Stopping.stop (GrowthStop m (past ++ writes)) flow →
      ∃ a, (match flow with | .done b => ok b | .cont t => Aeneas.Std.loop body t) = ok a ∧
        Ended m live past a q := by
    intro past flow q writes stop
    cases flow with
    | done b => exact ⟨b,rfl,writes,.inr stop⟩
    | cont t =>
      obtain ⟨b,call,held⟩ := kept _ t stop
      refine ⟨b,?_,writes,.inr held⟩
      dsimp only
      rw [Aeneas.Std.loop,call]
      simp only [bind_ok]
  induction h generalizing s prior with
  | done last =>
    obtain ⟨flow,call,writes,end_⟩ := round prior _ _ paid start _ last
    rw [Aeneas.Std.loop,call]
    simp only [bind_ok]
    rcases end_ with ⟨passed,same⟩ | stop
    · cases flow with
      | cont => exact same.elim
      | done q => exact ⟨q,rfl,writes,.inl ⟨passed,same⟩⟩
    · obtain ⟨a,run,ended⟩ := ends (q := r) writes stop
      exact ⟨a,by cases flow <;> exact run,ended⟩
  | cont step _ ih =>
    obtain ⟨flow,call,writes,end_⟩ := round prior _ _ paid start _ step
    rw [Aeneas.Std.loop,call]
    simp only [bind_ok]
    rcases end_ with ⟨passed,same⟩ | stop
    · cases flow with
      | cont t => obtain ⟨q,run,ended⟩ := ih passed same; exact ⟨q,run,ended.extend⟩
      | done => exact same.elim
    · obtain ⟨a,run,ended⟩ := ends (q := r) writes stop
      exact ⟨a,by cases flow <;> exact run,ended⟩

/-- The rule for a loop whose state holds no host. -/
theorem Sim.loop_same {S R : Type} [Stopping S] [Stopping R]
    {body body' : S → Result (ControlFlow S R)}
    (round : ∀ (history : List Event) s, Passed m history →
      Sim m live history (body s) (body' s))
    (kept : ∀ (G : eval.storage.Stop → Prop) s, Stopping.stop G s →
      ∃ r, body s = .ok (.done r) ∧ Stopping.stop G r)
    {s : S} (paid : Passed m prior) :
    Sim m live prior (Aeneas.Std.loop body s) (Aeneas.Std.loop body' s) := by
  refine Sim.loop (fun history s s' passed same => ?_) kept paid (Eq.refl s)
  obtain rfl : s = s' := same
  intro b run
  obtain ⟨a,call,writes,⟨passed,same⟩ | stop⟩ := round history s passed b run
  · obtain rfl : a = b := same
    exact ⟨a,call,writes,.inl ⟨passed,by cases a <;> exact rfl⟩⟩
  · exact ⟨a,call,writes,.inr stop⟩

end Lemma.Simulation
