module
public import Proofs.Steps.GivenAmountTail
/-! `loop`, one step at a time, and the body of the loop over the factors of an
amount. -/

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
namespace Lemma.Link

open Lemma.Ir
theorem ga_loop_eq {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x = (do
      let r ← body x
      match r with
      | ControlFlow.cont x' => loop body x'
      | ControlFlow.done y => ok y) := by
  rw [loop]
  rfl

theorem ga_loop_cont {α β : Type} (body : α → Result (ControlFlow α β)) (x x' : α)
    (hb : body x = ok (ControlFlow.cont x')) : loop body x = loop body x' := by
  rw [ga_loop_eq, hb]
  simp only [bind_ok]

theorem ga_loop_done {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) (y : β)
    (hb : body x = ok (ControlFlow.done y)) : loop body x = ok y := by
  rw [ga_loop_eq, hb]
  simp only [bind_ok]

theorem ga_loop_ok {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) (y : β)
    (h : loop body x = ok y) :
    ∃ r, body x = ok r ∧ ((∃ x', r = ControlFlow.cont x' ∧ loop body x' = ok y) ∨
      r = ControlFlow.done y) := by
  rw [ga_loop_eq] at h
  obtain ⟨r, hr⟩ : ∃ r, body x = ok r := by
    cases hb : body x with
    | ret r => exact ⟨r, rfl⟩
    | vis i k =>
      rw [hb] at h
      simp at h
    | div =>
      rw [hb] at h
      simp at h
  rw [hr] at h
  simp only [bind_ok] at h
  refine ⟨r, hr, ?_⟩
  cases r with
  | cont x' => exact Or.inl ⟨x', rfl, h⟩
  | done y' =>
    right
    have : y' = y := Result.ok_injective h
    rw [this]
theorem ga_bind_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (do let a ← m; f a : Result β) = ok y) : ∃ a, m = ok a ∧ f a = ok y := by
  cases hm : m with
  | ret a =>
    rw [hm] at h
    exact ⟨a, rfl, by simpa using h⟩
  | vis i k =>
    rw [hm] at h
    simp at h
  | div =>
    rw [hm] at h
    simp at h

/-- What the loop does after the outcome of a factor. -/
def amCont (reads : alloc.vec.Vec eval.outcome.Place) (os : alloc.vec.Vec eval.outcome.Outcome)
    (i : Usize)
    (r : core.result.Result (alloc.vec.Vec eval.outcome.Place × eval.outcome.Outcome)
      eval.outcome.Place) (heap1 : eval.heap.Heap) :
    Result (ControlFlow (eval.heap.Heap × alloc.vec.Vec eval.outcome.Place ×
      alloc.vec.Vec eval.outcome.Outcome × Usize) (eval.outcome.Stepped × eval.heap.Heap)) :=
  match r with
  | .Ok p =>
    let (r1, o) := p
    do
    let reads1 ← eval.given.reads_amount_loop0_loop0 reads r1 0#usize
    let os1 ← alloc.vec.Vec.push os o
    let i2 ← i + 1#usize
    ok (ControlFlow.cont (heap1, reads1, os1, i2))
  | .Err p => ok (ControlFlow.done (eval.outcome.Stepped.Need p 0#usize, heap1))

/-- The body of the loop over the factors, for a factor that there is. -/
theorem am_body_eq (ctx : eval.context.Ctx) (memo : eval.outcome.Memo) (known : eval.given.KnownPaths)
    (s : eval.given.Sup)
    (n : math.rationals.Rational) (fs : Slice eval.request.ReqFactor) (heap : eval.heap.Heap)
    (reads : alloc.vec.Vec eval.outcome.Place) (os : alloc.vec.Vec eval.outcome.Outcome) (i : Usize)
    (f : eval.request.ReqFactor) (hlt : i.val < fs.val.length) (hf : fs.val[i.val]? = some f) :
    eval.given.reads_amount_loop0.body ctx.program ctx.annotations ctx.tables ctx.request memo known s n fs heap reads os i = (do
      let (r, heap1) ← eval.given.read_factor ctx heap memo known s f.path
      amCont reads os i r heap1) := by
  have hcmp : i < Slice.len fs := by
    have := Slice.len_val fs
    scalar_tac
  have hidx : Slice.index_usize fs i = ok f := by
    simp [Slice.index_usize, hf]
  unfold eval.given.reads_amount_loop0.body
  simp only [hcmp, ↓reduceIte, hidx, bind_ok]
  rfl

/-- The body of the loop, when every factor has been read: the rest of the rule. -/
theorem am_end_ok (ctx : eval.context.Ctx) (memo : eval.outcome.Memo) (known : eval.given.KnownPaths)
    (s : eval.given.Sup)
    (n : math.rationals.Rational) (fs : Slice eval.request.ReqFactor) (heap : eval.heap.Heap)
    (reads : alloc.vec.Vec eval.outcome.Place) (os : alloc.vec.Vec eval.outcome.Outcome) (i : Usize)
    (hge : fs.val.length ≤ i.val) :
    (∀ y, eval.given.amount_sizes ctx heap memo s n fs { reads := reads, outcomes := os } = ok y →
      eval.given.reads_amount_loop0.body ctx.program ctx.annotations ctx.tables ctx.request memo known s n fs heap reads os i = ok (ControlFlow.done y)) ∧
    (∀ r, eval.given.reads_amount_loop0.body ctx.program ctx.annotations ctx.tables ctx.request memo known s n fs heap reads os i = ok r →
      ∃ y, eval.given.amount_sizes ctx heap memo s n fs { reads := reads, outcomes := os } = ok y ∧
        r = ControlFlow.done y) := by
  have hcmp : ¬ i < Slice.len fs := by
    have := Slice.len_val fs
    scalar_tac
  have hbody : eval.given.reads_amount_loop0.body ctx.program ctx.annotations ctx.tables ctx.request memo known s n fs heap reads os i = (do
      let (s1, heap1) ← eval.given.amount_sizes ctx heap memo s n fs
        { reads := reads, outcomes := os }
      ok (ControlFlow.done (s1, heap1))) := by
    unfold eval.given.reads_amount_loop0.body
    simp only [hcmp, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · rintro ⟨s1, heap1⟩ hy
    rw [hbody, hy]
    simp
  · intro r hr
    rw [hbody] at hr
    obtain ⟨⟨s1, heap1⟩, hAS, hr2⟩ := ga_bind_ok hr
    refine ⟨(s1, heap1), hAS, ?_⟩
    simpa using hr2.symm

theorem amCont_ok_iff (reads : alloc.vec.Vec eval.outcome.Place)
    (os : alloc.vec.Vec eval.outcome.Outcome) (i : Usize)
    (rs : alloc.vec.Vec eval.outcome.Place) (o : eval.outcome.Outcome) (heap1 : eval.heap.Heap)
    {r_ : ControlFlow (eval.heap.Heap × alloc.vec.Vec eval.outcome.Place ×
      alloc.vec.Vec eval.outcome.Outcome × Usize) (eval.outcome.Stepped × eval.heap.Heap)}
    (h : amCont reads os i (.Ok (rs, o)) heap1 = ok r_) :
    ∃ reads1 os1 i2, eval.given.reads_amount_loop0_loop0 reads rs 0#usize = ok reads1 ∧
      alloc.vec.Vec.push os o = ok os1 ∧ i + 1#usize = ok i2 ∧
      r_ = ControlFlow.cont (heap1, reads1, os1, i2) := by
  unfold amCont at h
  simp only at h
  obtain ⟨reads1, h1, h⟩ := ga_bind_ok h
  obtain ⟨os1, h2, h⟩ := ga_bind_ok h
  obtain ⟨i2, h3, h⟩ := ga_bind_ok h
  exact ⟨reads1, os1, i2, h1, h2, h3, (Result.ok_injective h).symm⟩

theorem amCont_ok (reads : alloc.vec.Vec eval.outcome.Place)
    (os : alloc.vec.Vec eval.outcome.Outcome) (i : Usize)
    (rs : alloc.vec.Vec eval.outcome.Place) (o : eval.outcome.Outcome) (heap1 : eval.heap.Heap)
    {reads1 : alloc.vec.Vec eval.outcome.Place} {os1 : alloc.vec.Vec eval.outcome.Outcome}
    {i2 : Usize} (h1 : eval.given.reads_amount_loop0_loop0 reads rs 0#usize = ok reads1)
    (h2 : alloc.vec.Vec.push os o = ok os1) (h3 : i + 1#usize = ok i2) :
    amCont reads os i (.Ok (rs, o)) heap1 = ok (ControlFlow.cont (heap1, reads1, os1, i2)) := by
  unfold amCont
  simp only [h1, h2, h3, bind_ok]

theorem amCont_err (reads : alloc.vec.Vec eval.outcome.Place)
    (os : alloc.vec.Vec eval.outcome.Outcome) (i : Usize) (p : eval.outcome.Place)
    (heap1 : eval.heap.Heap) :
    amCont reads os i (.Err p) heap1 = ok (ControlFlow.done (eval.outcome.Stepped.Need p 0#usize, heap1)) := by
  unfold amCont
  rfl

theorem ga_push {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] :=
  gv_spec_ok (alloc.vec.Vec.push_spec v x h)

theorem ga_add_one (i : Usize) (h : i.val + 1 ≤ Usize.max) :
    ∃ i2, i + 1#usize = ok i2 ∧ i2.val = i.val + 1 := by
  obtain ⟨i2, h1, h2⟩ := gv_spec_ok (Usize.add_spec (x := i) (y := 1#usize) (by simpa using h))
  exact ⟨i2, h1, by simpa using h2⟩

end Lemma.Link
