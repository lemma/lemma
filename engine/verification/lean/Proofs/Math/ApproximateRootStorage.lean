module
public import Proofs.Math.ApproximateRoots

/-! Host-sensitive execution of the root calculations. A bracket or
Newton estimate becomes the next loop state only on a successful return. -/
@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Ir.Execution
open Lemma.math.naturals (Natural)
open Lemma.math.roots (Guess Bracket)
namespace Lemma.Proofs.Approximate

namespace Watch.roots

theorem half_call (a : Natural) :
    Corresponds (half certified a) (fun slot s => math.roots.half slot s a) := by
  unfold half math.roots.half
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step Request.replay (.small 2#u32) as two
  limb_step Request.replay (.divide a two) as d
  exact Corresponds.done _

theorem nearer_call (a x : Natural) :
    Corresponds (nearer certified a x) (fun slot s => math.roots.nearer slot s a x) := by
  unfold nearer math.roots.nearer
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step Request.replay (.divide a x) as d
  limb_step Request.replay (.add x d.quotient) as sum
  exact half_call sum

theorem guess_call (a x : Natural) :
    Corresponds (guess certified a x) (fun slot s => math.roots.guess slot s a x) := by
  unfold guess math.roots.guess
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step nearer_call a x as n
  exact Corresponds.done _

theorem power_at_most_call (x e a : Natural) :
    Corresponds (power_at_most certified x e a)
      (fun slot s => math.roots.power_at_most slot s x e a) := by
  unfold power_at_most math.roots.power_at_most
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step Request.replay (.power x e) as p
  cases p with
  | none => exact Corresponds.done _
  | some y =>
    intro b eq
    refine ⟨[], .empty, ?_⟩
    apply Corresponds.finish
    intro M slot s
    change math.naturals.at_most y a = ok b at eq
    simp only [eq, bind_ok]

theorem halved_call (x : Bracket) (a e : Natural) :
    Corresponds (halved certified x a e) (fun slot s => math.roots.halved slot s x a e) := by
  unfold halved math.roots.halved
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step Request.replay (.add x.lower x.upper) as sum
  limb_step half_call sum as m
  limb_step power_at_most_call m e a as b
  cases b <;> exact Corresponds.done _

theorem is_wide_call (x : Bracket) :
    Corresponds (is_wide certified x) (fun slot s => math.roots.is_wide slot s x) := by
  unfold is_wide math.roots.is_wide
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step Request.replay .one as o
  limb_step Request.replay (.add x.lower o) as n
  refine Corresponds.pureCall ?_
  intro b
  exact Corresponds.done _

theorem tested_call (x : Bracket) :
    Corresponds (tested certified x) (fun slot s => math.roots.tested slot s x) := by
  unfold tested math.roots.tested
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step is_wide_call x as wide
  exact Corresponds.done _

theorem bisect_step_call (x : Bracket) (a e : Natural) :
    Corresponds (bisectStep certified x a e) (fun slot s => math.roots.bisect_step slot s x a e) := by
  unfold bisectStep math.roots.bisect_step
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step halved_call x a e as y
  exact tested_call y

theorem when_power_call (x e a : Natural) :
    Corresponds (when_power certified x e a) (fun slot s => math.roots.when_power slot s x e a) := by
  unfold when_power math.roots.when_power
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step Request.replay (.power x e) as p
  cases p with
  | none => exact Corresponds.done _
  | some y =>
    refine Corresponds.pureCall ?_
    intro b
    cases b <;> exact Corresponds.done _

theorem positive_call (a : Natural) : Corresponds (positive_square_root certified a)
    (fun slot s => math.roots.positive_square_root slot s a) := by
  unfold positive_square_root math.roots.positive_square_root
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  refine Corresponds.pureCall fun bits => ?_
  refine Corresponds.pureCall fun k => ?_
  refine Corresponds.pureCall fun e => ?_
  limb_step Request.replay (.powerOfTwo e) as start
  limb_step guess_call a start as initial
  refine Corresponds.iterate (body := positive_square_root_loop.body certified a)
    (run := fun x => fun slot s => math.roots.positive_square_root_loop slot s a x)
    Guess.current ?_ initial
  intro x r body
  unfold positive_square_root_loop.body at body
  obtain ⟨b,eq,rest⟩ := (HeapSpec.bind_eq_ok ..).mp body
  cases b with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at rest
    cases ok_injective rest
    apply Corresponds.finish
    intro M slot s
    rw [math.roots.positive_square_root_loop,loop.eq_1]
    simp [math.roots.positive_square_root_loop.body,eq]
  | true =>
    simp only [↓reduceIte] at rest
    obtain ⟨y,step,out⟩ := (HeapSpec.bind_eq_ok ..).mp rest
    cases ok_injective out
    obtain ⟨events,writes,call⟩ := guess_call a x.next y step
    refine ⟨events,writes,?_⟩
    intro z tail later
    apply LimbResult.next call later
    · intro M slot s t grant
      rw [math.roots.positive_square_root_loop,loop.eq_1]
      simp only [math.roots.positive_square_root_loop.body,eq,grant,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,bind_ok,↓reduceIte]
      rfl
    · intro M slot s t reason refused
      rw [math.roots.positive_square_root_loop,loop.eq_1]
      simp [math.roots.positive_square_root_loop.body,eq,refused,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem bisected_call (a e : Natural) : Corresponds (bisected certified a e)
    (fun slot s => math.roots.bisected slot s a e) := by
  unfold bisected math.roots.bisected
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  refine Corresponds.pureCall fun n => ?_
  refine Corresponds.pureCall fun d => ?_
  refine Corresponds.pureCall fun j => ?_
  refine Corresponds.pureCall fun i => ?_
  refine Corresponds.pureCall fun bits => ?_
  limb_step Request.replay .one as o
  limb_step Request.replay (.powerOfTwo bits) as upper
  limb_step tested_call ⟨o,upper⟩ as start
  refine Corresponds.iterate (body := bisected_loop.body certified a e)
    (run := fun x => fun slot s => math.roots.bisected_loop slot s a e x)
    (fun x => x.1.lower) ?_ start
  rintro ⟨x,b⟩ r body
  unfold bisected_loop.body at body
  cases b with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at body
    cases ok_injective body
    apply Corresponds.finish
    intro M slot s
    rw [math.roots.bisected_loop,loop.eq_1]
    simp [math.roots.bisected_loop.body,uncurry]
  | true =>
    simp only [↓reduceIte] at body
    obtain ⟨y,step,out⟩ := (HeapSpec.bind_eq_ok ..).mp body
    cases ok_injective out
    obtain ⟨events,writes,call⟩ := bisect_step_call x a e y step
    refine ⟨events,writes,?_⟩
    intro z tail later
    apply LimbResult.next call later
    · intro M slot s t grant
      rw [math.roots.bisected_loop,loop.eq_1]
      simp only [math.roots.bisected_loop.body,grant,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,bind_ok,↓reduceIte]
      rfl
    · intro M slot s t reason refused
      rw [math.roots.bisected_loop,loop.eq_1]
      simp [math.roots.bisected_loop.body,refused,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem floor_call (a : Natural) :
    Corresponds (floorRoot certified a) (fun slot s => math.roots.try_square_root slot s a) := by
  unfold floorRoot math.roots.try_square_root
  refine Corresponds.pureCall ?_
  intro b
  cases b with
  | false => exact positive_call a
  | true =>
    simp only [↓reduceIte,math.naturals.zero,bind_ok]
    exact Request.replay .zero

theorem perfect_call (a : Natural) : Corresponds (perfectSquare certified a)
    (fun slot s => math.roots.try_exact_square_root slot s a) := by
  unfold perfectSquare math.roots.try_exact_square_root
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step floor_call a as r
  limb_step Request.replay (.multiply r r) as square
  refine Corresponds.pureCall ?_
  intro b
  cases b <;> exact Corresponds.done _

theorem exact_call (a e : Natural) : Corresponds (exactRoot certified a e)
    (fun slot s => math.roots.try_exact_root slot s a e) := by
  unfold exactRoot math.roots.try_exact_root
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  refine Corresponds.pureCall ?_
  intro b
  cases b with
  | true =>
    simp only [↓reduceIte]
    limb_step Request.replay .one as o
    exact Corresponds.done _
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    refine Corresponds.pureCall ?_
    intro small
    cases small with
    | false => exact Corresponds.done _
    | true =>
      simp only [↓reduceIte]
      limb_step bisected_call a e as r
      exact when_power_call r e a

end Watch.roots

/-- A numerical postcondition and the corresponding checked execution. -/
def Stored {α : Type} (value : Result α) (run : ArithmeticRun α) (P : α → Prop) : Prop :=
  ∃ x events, value = ok x ∧ P x ∧ LimbWrites 65536 events ∧ LimbResult run x events

theorem Corresponds.store {α : Type} {view value : Result α} {run : ArithmeticRun α} {P : α → Prop}
    (calls : Corresponds view run) (arithmetic : WP.spec view P)
    (direct : ∀ x, run (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer U32) () =
      ok (.Ok x,()) → value = ok x) : Stored value run P := by
  obtain ⟨x,raw,post⟩ := spec_imp_exists arithmetic
  obtain ⟨events,writes,call⟩ := calls x raw
  exact ⟨x,events,direct x call.direct,post,writes,call⟩

theorem Stored.spec {α : Type} {value : Result α} {run : ArithmeticRun α} {P : α → Prop}
    (stored : Stored value run P) (watch : Monitor) : WP.spec (watch.seal value run) P := by
  obtain ⟨x,events,raw,post,writes,call⟩ := stored
  have h : Corresponds value run := by
    intro y e
    rw [raw] at e
    cases ok_injective e
    exact ⟨events,writes,call⟩
  rw [h.seal watch,raw]
  exact (spec_ok _).mpr post

theorem Stored.result {α : Type} {value : Result α} {run : ArithmeticRun α} {P : α → Prop}
    (stored : Stored value run P) : WP.spec value P := by
  obtain ⟨x, _, raw, post, _⟩ := stored
  rw [raw]
  exact (spec_ok _).mpr post

theorem Corresponds.granted_spec {α : Type} {view : Result α} {run : ArithmeticRun α} {P : α → Prop}
    (calls : Corresponds view run) (arithmetic : WP.spec view P) :
    Stored (granted run) run P := by
  refine calls.store arithmetic ?_
  intro x direct
  simp only [granted, direct, bind_ok, plan.types.copied]
  rfl

namespace Watch.roots

def square_root (watch : Monitor) (a : Natural) : Result Natural :=
  watch.seal (granted (fun slot s => math.roots.try_square_root slot s a)) (fun slot s => math.roots.try_square_root slot s a)

def exact_square_root (watch : Monitor) (a : Natural) : Result (Option Natural) :=
  watch.seal (granted (fun slot s => math.roots.try_exact_square_root slot s a)) (fun slot s => math.roots.try_exact_square_root slot s a)

def exact_root (watch : Monitor) (a e : Natural) : Result (Option Natural) :=
  watch.seal (granted (fun slot s => math.roots.try_exact_root slot s a e)) (fun slot s => math.roots.try_exact_root slot s a e)

end Watch.roots

theorem square_root_checked {a : Natural} (ha : LimbsWithin 4000 a) :
    Stored (granted (fun slot s => math.roots.try_square_root slot s a)) (fun slot s => math.roots.try_square_root slot s a)
      (fun r => Natural.Wf r ∧ Natural.value r = Nat.sqrt (Natural.value a)) := by
  exact Corresponds.granted_spec (Watch.roots.floor_call a) (floorRoot_spec_monitored certified ha)

theorem exact_square_root_checked {a : Natural} (ha : LimbsWithin 4000 a) :
    Stored (granted (fun slot s => math.roots.try_exact_square_root slot s a)) (fun slot s => math.roots.try_exact_square_root slot s a)
      (IsRoot (Natural.value a) 2) := by
  exact Corresponds.granted_spec (Watch.roots.perfect_call a) (perfectSquare_spec_monitored certified ha)

theorem exact_root_checked {a q : Natural} (ha : Natural.Wf a) (hq : Natural.Wf q)
    (h0 : 0 < Natural.value a) (hal : Natural.value a < limit) (h2 : 2 ≤ Natural.value q)
    (hql : Natural.value q < limit) :
    Stored (granted (fun slot s => math.roots.try_exact_root slot s a q)) (fun slot s => math.roots.try_exact_root slot s a q)
      (IsRoot (Natural.value a) (Natural.value q)) := by
  exact Corresponds.granted_spec (Watch.roots.exact_call a q) (exactRoot_spec_monitored certified ha hq h0 hal h2 hql)

theorem square_root_spec_monitored (watch : Monitor) {a : Natural} (ha : LimbsWithin 4000 a) :
    Watch.roots.square_root watch a ⦃ r => Natural.Wf r ∧
      Natural.value r = Nat.sqrt (Natural.value a) ⦄ :=
  (square_root_checked ha).spec watch

theorem exact_square_root_spec_monitored (watch : Monitor) {a : Natural} (ha : LimbsWithin 4000 a) :
    Watch.roots.exact_square_root watch a ⦃ r => IsRoot (Natural.value a) 2 r ⦄ :=
  (exact_square_root_checked ha).spec watch

theorem exact_root_spec_monitored (watch : Monitor) {a q : Natural} (ha : Natural.Wf a) (hq : Natural.Wf q)
    (h0 : 0 < Natural.value a) (hal : Natural.value a < limit) (h2 : 2 ≤ Natural.value q)
    (hql : Natural.value q < limit) :
    Watch.roots.exact_root watch a q ⦃ r => IsRoot (Natural.value a) (Natural.value q) r ⦄ :=
  (exact_root_checked ha hq h0 hal h2 hql).spec watch

end Lemma.Proofs.Approximate
