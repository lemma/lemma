module
public import Proofs.Math.ApproximateEnclosures

/-! Reservation order in the four-term and odd-power series. -/
@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Ir.Execution
open Lemma.math.naturals (Natural)
open Lemma.math.enclosures (Fraction Taylor Powers)
namespace Lemma.Proofs.Approximate.Watch.enclosures

theorem over_call (a : Natural) (n : U32) :
    Corresponds (over certified a n) (fun slot s => math.enclosures.over slot s a n) := by
  unfold over math.enclosures.over
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step Request.replay _ as divisor
  limb_step Request.replay _ as division
  exact Corresponds.done _

theorem times_call (a : Natural) (x : Fraction) :
    Corresponds (times certified a x) (fun slot s => math.enclosures.times slot s a x) := by
  unfold times math.enclosures.times
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step Request.replay _ as product
  limb_step Request.replay _ as division
  exact Corresponds.done _

theorem next_term_call (a : Natural) (x : Fraction) (i : U32) :
    Corresponds (next_term certified a x i) (fun slot s => math.enclosures.next_term slot s a x i) := by
  unfold next_term math.enclosures.next_term
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step times_call a x as term
  exact over_call term i

theorem taylor_round_call (sums : Taylor) (x : Fraction) :
    Corresponds (taylor_round certified sums x)
      (fun slot s => math.enclosures.taylor_round slot s sums x) := by
  unfold taylor_round math.enclosures.taylor_round
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  refine Corresponds.pureCall fun i => ?_
  limb_step next_term_call sums.term x i as first
  refine Corresponds.pureCall fun j => ?_
  limb_step next_term_call first x j as second
  refine Corresponds.pureCall fun k => ?_
  limb_step next_term_call second x k as third
  refine Corresponds.pureCall fun l => ?_
  limb_step next_term_call third x l as term
  limb_step Request.replay _ as a
  limb_step Request.replay _ as b
  limb_step Request.replay _ as c
  limb_step Request.replay _ as d
  exact Corresponds.done _

theorem powers_round_call (sums : Powers) (x : Fraction) :
    Corresponds (powers_round certified sums x)
      (fun slot s => math.enclosures.powers_round slot s sums x) := by
  unfold powers_round math.enclosures.powers_round
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step times_call sums.power x as next
  limb_step over_call sums.power sums.exponent as current
  limb_step Request.replay _ as even
  refine Corresponds.pureCall fun i => ?_
  limb_step over_call next i as following
  limb_step Request.replay _ as odd
  limb_step times_call next x as power
  refine Corresponds.pureCall fun exponent => ?_
  exact Corresponds.done _

private def seriesRun {α : Type} (term : α → Natural) (step : α → ArithmeticRun α)
    (sums : α) : ArithmeticRun α :=
  fun slot s => loop (fun (t,a) => do
        let zero ← math.naturals.is_zero (term a)
        if zero then ok (done (.Ok a,t)) else
          let (r,u) ← step a slot t
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | .Continue b => ok (cont (u,b))
          | .Break residual =>
            let e ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
              (core.convert.FromSame eval.storage.Stop) residual
            ok (done (e,u))) (s,sums)

/-- Both series stop on the first zero term. Their terminal state is the
last fully computed sum. A failed round returns its own host immediately. -/
private theorem series {α : Type} (term : α → Natural) (round : α → Result α)
    (step : α → ArithmeticRun α) (calls : ∀ a, Corresponds (round a) (step a)) (sums : α) :
    Corresponds (loop (fun a => do
      let zero ← math.naturals.is_zero (term a)
      if zero then ok (done a) else
        let b ← round a
        ok (cont b)) sums)
      (seriesRun term step sums) := by
  let body := fun a => do
    let zero ← math.naturals.is_zero (term a)
    if zero then ok (done a) else
      let b ← round a
      ok (cont b)
  intro x raw
  have finished : (do let y ← loop body sums; ok (id y)) = ok x := by
    change loop body sums = ok x at raw
    rw [raw,bind_ok]; rfl
  refine Corresponds.iterate (body := body) (run := seriesRun term step) id ?_ sums x finished
  intro a b h
  obtain ⟨z,eq,rest⟩ := (HeapSpec.bind_eq_ok ..).mp h
  cases z with
  | true =>
    simp only [↓reduceIte] at rest
    cases ok_injective rest
    apply Corresponds.finish
    intro M slot s
    rw [seriesRun,loop.eq_1]
    simp [eq]
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at rest
    obtain ⟨y,advance,endTurn⟩ := (HeapSpec.bind_eq_ok ..).mp rest
    cases ok_injective endTurn
    obtain ⟨es,writes,call⟩ := calls a y advance
    refine ⟨es,writes,?_⟩
    intro z tail later
    apply LimbResult.next call later
    · intro M slot s t grant
      rw [seriesRun,loop.eq_1]
      simp only [seriesRun,eq,grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok,Bool.false_eq_true,↓reduceIte]
    · intro M slot s t reason refused
      rw [seriesRun,loop.eq_1]
      simp [eq,refused,uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem taylor_call (x : Fraction) (p : Usize) :
    Corresponds (taylor certified x p) (fun slot s => math.enclosures.taylor slot s x p) := by
  unfold taylor math.enclosures.taylor
  rw [Watch.zero,certified.pass .zero trivial]
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  refine Corresponds.pureCall fun z => ?_
  limb_step Request.replay _ as u
  convert series Taylor.term (fun a => taylor_round certified a x)
    (fun a => fun slot s => math.enclosures.taylor_round slot s a x)
    (fun a => taylor_round_call a x) ⟨z,z,z,z,u,0#u32⟩ using 1
  · rfl
  · funext M slot s
    unfold math.enclosures.taylor_loop seriesRun
    congr 1
    funext ⟨t,a⟩
    simp only [math.enclosures.taylor_loop.body]
    congr 1
    funext b
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte]
      congr 1
      funext ⟨r,u⟩
      cases r <;> simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    · rfl

theorem powers_call (x : Fraction) (p : Usize) :
    Corresponds (powers certified x p) (fun slot s => math.enclosures.powers slot s x p) := by
  unfold powers math.enclosures.powers
  rw [Watch.zero,certified.pass .zero trivial]
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step Request.replay _ as n
  limb_step Request.replay _ as d
  limb_step Request.replay _ as u
  refine Corresponds.pureCall fun z => ?_
  limb_step times_call u x as a
  convert series Powers.power (fun s => powers_round certified s ⟨n,d⟩)
    (fun b => fun slot s => math.enclosures.powers_round slot s b ⟨n,d⟩)
    (fun b => powers_round_call b ⟨n,d⟩) ⟨z,z,a,1#u32⟩ using 1
  · rfl
  · funext M slot s
    unfold math.enclosures.powers_loop seriesRun
    congr 1
    funext ⟨t,a⟩
    simp only [math.enclosures.powers_loop.body]
    congr 1
    funext b
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte]
      congr 1
      funext ⟨r,u⟩
      cases r <;> simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    · rfl

end Lemma.Proofs.Approximate.Watch.enclosures
