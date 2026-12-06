module
public import Proofs.Steps.ListsFound
public import Proofs.Steps.ListsSrcFun
public import Proofs.Steps.ListsOperand
public import Proofs.Steps.PureJunction
public import Proofs.Explains

/-! Package CURSOR (part A): what a rule stepped again with the cursor of its `Need` uses. A loop
whose body steps over the first elements without changing its state but the index runs from the
cursor as from 0 (`cursor_loop_skip`). A memo whose entries extend those of another (as a prefix),
in a heap that extends the other heap, has every outcome of the other (`cursor_memo_ext`). A place
that the memo has an outcome of has a place of the heap (`cursor_memo_place`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.Cursor

open Lemma.Ir Lemma.Link.Lists

/-! ## Loops -/

theorem cursor_loop_eq {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x = (do
      let r ← body x
      match r with
      | ControlFlow.cont x' => loop body x'
      | ControlFlow.done y => ok y) := by
  rw [loop]
  rfl

theorem cursor_loop_cont {α β : Type} (body : α → Result (ControlFlow α β)) (x x' : α)
    (hb : body x = ok (ControlFlow.cont x')) : loop body x = loop body x' := by
  rw [cursor_loop_eq, hb]
  simp only [bind_ok]

theorem cursor_loop_done {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) (y : β)
    (hb : body x = ok (ControlFlow.done y)) : loop body x = ok y := by
  rw [cursor_loop_eq, hb]
  simp only [bind_ok]

/-- A loop that ends with `ok` took a first step that ended with `ok`. -/
theorem cursor_loop_ok {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) (y : β)
    (h : loop body x = ok y) :
    ∃ r, body x = ok r ∧ ((∃ x', r = ControlFlow.cont x' ∧ loop body x' = ok y) ∨
      r = ControlFlow.done y) := by
  rw [cursor_loop_eq] at h
  cases hb : body x with
  | ret r =>
    rw [hb] at h
    simp only [bind_ok] at h
    refine ⟨r, rfl, ?_⟩
    cases r with
    | cont x' => exact Or.inl ⟨x', rfl, h⟩
    | done y' => exact Or.inr (by rw [Result.ok_injective h])
  | vis i k => rw [hb] at h; simp at h
  | div => rw [hb] at h; simp at h

/-- A loop over a chain of states, each step of which continues to the next, gives from the first
state what it gives from the last. -/
theorem cursor_loop_skip {α β : Type} (body : α → Result (ControlFlow α β)) (f : Nat → α) :
    ∀ m, (∀ j, j < m → body (f j) = ok (ControlFlow.cont (f (j + 1)))) →
      loop body (f 0) = loop body (f m) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    rw [ih (fun j hj => h j (by omega))]
    exact cursor_loop_cont body _ _ (h m (by omega))

/-- `cursor_loop_skip` for a state that the index, a `usize`, determines. -/
theorem cursor_loop_skip_usize {σ β : Type} (body : σ → Result (ControlFlow σ β)) (g : Usize → σ)
    (k : Usize) (hstep : ∀ j : Usize, j.val < k.val → ∃ j' : Usize, j'.val = j.val + 1 ∧
      body (g j) = ok (ControlFlow.cont (g j'))) :
    loop body (g 0#usize) = loop body (g k) := by
  have key : ∀ m, m ≤ k.val → ∀ j : Usize, j.val + m = k.val →
      loop body (g j) = loop body (g k) := by
    intro m
    induction m with
    | zero =>
      intro _ j hj
      have : j = k := UScalar.eq_of_val_eq (by omega)
      rw [this]
    | succ m ih =>
      intro hm j hj
      obtain ⟨j', hj', hb⟩ := hstep j (by omega)
      rw [cursor_loop_cont body _ _ hb]
      exact ih (by omega) j' (by omega)
  exact key k.val le_rfl 0#usize (by simp)

theorem cursor_bind_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : Std.bind m f = ok y) : ∃ a, m = ok a ∧ f a = ok y := (bind_eq_ok m f y).mp h

open Lean Elab Tactic Meta in
/-- Split a hypothesis `bind m f = ok y` into `m = ok a` and `f a = ok y`, when its left side is a
bind. -/
elab "cursor_split_bind " h:ident : tactic => withMainContext do
  let ld ← getLocalDeclFromUserName h.getId
  let ty ← instantiateMVars ld.type
  let some (_, lhs, _) := ty.eq? | throwError "cursor_split_bind: not an equation"
  let f := lhs.getAppFn
  unless f.isConstOf ``Bind.bind || f.isConstOf ``Aeneas.Std.bind do
    throwError m!"cursor_split_bind: not a bind: {f}"
  evalTactic (← `(tactic| obtain ⟨_, -, $h:ident⟩ := cursor_bind_ok $h))

/-- A chain of binds that ends with `ok` of a `Done`, or fails, is not `ok` of a `Need`: split
every bind and every match of the hypothesis, and see each end. -/
syntax "cursor_not_need " ident : tactic
macro_rules
  | `(tactic| cursor_not_need $h:ident) => `(tactic| (
      repeat' (first
        | (cursor_split_bind $h:ident; try simp only [uncurry] at $h:ident)
        | (simp only [uncurry] at $h:ident)
        | (split at $h:ident))
      all_goals (simp at $h:ident; done)))

/-- What a rule starts from, in parts. -/
theorem env_parts {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es) :
    MemoReads ctx.program.exprs.nodes.val heap memo es ∧
    WfHeap ctx.program.exprs.nodes.val heap ∧ WfExprs ctx.program.exprs.nodes.val :=
  ⟨hE.core.memoReads, hE.2.1.2.2.1, hE.2.1.1.1⟩

theorem usize_succ {k : Usize} (hk : k.val + 1 ≤ Usize.max) :
    ∃ i', (k + 1#usize : Result Usize) = ok i' ∧ i'.val = k.val + 1 := by
  obtain ⟨w, hw, hwv⟩ := spec_imp_exists (Usize.add_spec (x := k) (y := 1#usize) (by simpa using hk))
  exact ⟨w, hw, by simpa using hwv⟩

/-! ## The memo -/

theorem forall₂_append_split {α β : Type} {R : α → β → Prop} :
    ∀ (l1 l2 : List α) (bs : List β), List.Forall₂ R (l1 ++ l2) bs →
      ∃ A B, List.Forall₂ R l1 A ∧ List.Forall₂ R l2 B ∧ bs = A ++ B := by
  intro l1
  induction l1 with
  | nil => intro l2 bs h; exact ⟨[], bs, .nil, h, rfl⟩
  | cons a l1 ih =>
    intro l2 bs h
    cases h with
    | cons hab hr =>
      obtain ⟨A, B, hA, hB, rfl⟩ := ih l2 _ hr
      exact ⟨_ :: A, B, .cons hab hA, hB, rfl⟩

/-- Two sequences of entries with the same places and outcomes give the same memo. -/
theorem ofEntries_eq_of_map {A B : List Entry}
    (h : A.map (fun e => (e.place, e.outcome)) = B.map (fun e => (e.place, e.outcome))) :
    Memo.ofEntries A = Memo.ofEntries B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a A ih =>
    cases B with
    | nil => simp at h
    | cons b B =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨hp, ho⟩, ht⟩ := h
      have hπ := ih ht
      funext π
      have hx := congrFun hπ π
      unfold Memo.ofEntries at hx ⊢
      by_cases hq : b.place = π
      · simp [hp, hq, ho]
      · simpa [List.find?_cons, hp, hq] using hx

/-- The entries of a memo after which another has more give a memo that a prefix of its entries
gives. -/
theorem cursor_memo_prefix {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {memo0 memo : eval.outcome.Memo} {es0 es : List Entry}
    (h0 : MemoEntriesRep nodes heap memo0 es0) (h : MemoEntriesRep nodes heap memo es)
    (hp : memo0.entries.val <+: memo.entries.val) :
    ∃ A B, Memo.ofEntries A = Memo.ofEntries es0 ∧ es = A ++ B := by
  obtain ⟨rest, hr⟩ := hp
  obtain ⟨hf, -⟩ := h
  obtain ⟨hf0, -⟩ := h0
  rw [← hr] at hf
  obtain ⟨A, B, hA, hB, rfl⟩ := forall₂_append_split _ _ _ hf
  have hlA := hA.length_eq
  have hl0 := hf0.length_eq
  refine ⟨A, B, ofEntries_eq_of_map (List.ext_getElem (by simp; omega) fun i ha hb => ?_), rfl⟩
  simp only [List.length_map] at ha hb
  have hi : i < memo0.entries.val.length := by omega
  have x1 := (List.forall₂_iff_get.mp hA).2 i hi ha
  have x2 := (List.forall₂_iff_get.mp hf0).2 i hi hb
  simp only [List.get_eq_getElem] at x1 x2
  simp only [List.getElem_map]
  rw [placeFun x1.1 x2.1, outcomeFun x1.2 x2.2]

theorem ofEntries_prefix {es0 es : List Entry} (hp : es0 <+: es) {x : Place} {v : Outcome}
    (h : Memo.ofEntries es0 x = some v) : Memo.ofEntries es x = some v := by
  obtain ⟨rest, rfl⟩ := hp
  unfold Memo.ofEntries at h ⊢
  rw [List.find?_append]
  obtain ⟨e, he, hv⟩ := Option.map_eq_some_iff.mp h
  rw [he]
  simpa using hv

/-- A memo whose entries extend those of another, in a heap that extends its heap, has every outcome
of the other. -/
theorem cursor_memo_ext {nodes : List ir.program.Node} {heap0 heap : eval.heap.Heap}
    {memo0 memo : eval.outcome.Memo} {es0 es : List Entry}
    (h0 : MemoEntriesRep nodes heap0 memo0 es0) (h : MemoEntriesRep nodes heap memo es)
    (hext : HeapExtends heap0 heap) (hp : memo0.entries.val <+: memo.entries.val) :
    ∀ x v, Memo.ofEntries es0 x = some v → Memo.ofEntries es x = some v :=
  fun _ _ hx => by
    obtain ⟨A, B, hA, rfl⟩ := cursor_memo_prefix (HeapSpec.heapExtends_memoEntries hext h0) h hp
    rw [← hA] at hx
    exact ofEntries_prefix ⟨B, rfl⟩ hx

/-- A place that the memo has an outcome of is a place of the heap. -/
theorem cursor_memo_place {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {es : List Entry} (h : MemoEntriesRep nodes heap memo es) {π : Place}
    {v : Outcome} (hv : Memo.ofEntries es π = some v) :
    ∃ p, PlaceRep nodes heap p π := by
  unfold Memo.ofEntries at hv
  obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hv
  have hmem := List.mem_of_find?_eq_some he
  have heq : e.place = π := by simpa using List.find?_some he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  obtain ⟨hl, hr⟩ := List.forall₂_iff_get.mp h.1
  have hi' : i < memo.entries.val.length := by rw [hl]; exact hi
  have := hr i hi' hi
  simp only [List.get_eq_getElem] at this
  exact ⟨_, heq ▸ this.1⟩

/-- The frame of an element binds the thunk of the element, which is a thunk of the heap. -/
theorem frame_extend_thunk {nodes : List ir.program.Node} {heap : eval.heap.Heap} {f : Nat}
    {Φ : Frame} {op : Expr} {t : Ir.Thunk} {j : Nat}
    (h : FrameRep nodes heap f (Φ.extend op t j)) : ∃ t0, ThunkRep nodes heap t0 t := by
  unfold Frame.extend at h
  cases h with
  | cons _ _ _ ht _ _ _ => exact ⟨_, ht⟩

/-- A place that the memo has an outcome of, in the frame of an element: the frame and the thunk
of the element are in the heap. -/
theorem cursor_memo_elem {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {es : List Entry} (h : MemoEntriesRep nodes heap memo es) {Φ : Frame}
    {op e : Expr} {t : Ir.Thunk} {j : Nat} {v : Outcome}
    (hv : Memo.ofEntries es ⟨Φ.extend op t j, e⟩ = some v) :
    (∃ f0, FrameRep nodes heap f0 (Φ.extend op t j)) ∧ ∃ t0, ThunkRep nodes heap t0 t := by
  obtain ⟨p, hp⟩ := cursor_memo_place h hv
  exact ⟨⟨_, hp.1⟩, frame_extend_thunk hp.1⟩

/-! ## The list operand -/

/-- The list operand of a rule, when it gives elements: a list of the memo. -/
theorem cursor_operand0 {ctx : eval.context.Ctx} {heap0 : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo0 : eval.outcome.Memo} {es0 : List Entry} (hE0 : StepEnv ctx heap0 c L memo0 es0)
    (frame l : Usize) (Φ : Frame) (le : Expr)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap0 frame.val Φ)
    (hl : ExprRep ctx.program.exprs.nodes.val l.val le) :
    ∀ r, eval.steps_lists.list_operand heap0 memo0 frame l = ok r → r.2 = heap0 ∧
      ∀ p v n, r.1 = .Elements p v n → ∃ x ts, Memo.ofEntries es0 ⟨Φ, le⟩ = some (.val x) ∧
        ValueRep ctx.program.exprs.nodes.val heap0 v.val x ∧ x.asList? = some ts ∧
        n.val = ts.length := by
  intro r hr
  obtain ⟨hm, hwf, hprog⟩ := env_parts hE0
  rcases list_operand_spec heap0 memo0 es0 frame l Φ le hm hwf hprog hΦ hl (listRoom_of_env hE0)
    with ⟨_, _, _, e, hf⟩ | hs
  · rw [hf] at hr; simp at hr
  · obtain ⟨r', hr', hpost⟩ := spec_imp_exists hs
    rw [hr] at hr'
    cases Result.ok_injective hr'
    obtain ⟨h1, hpost⟩ := hpost
    refine ⟨h1, fun p v n hpvn => ?_⟩
    rw [hpvn] at hpost
    cases hM : Memo.ofEntries es0 ⟨Φ, le⟩ with
    | none => rw [hM] at hpost; exact hpost.elim
    | some o =>
      rw [hM] at hpost
      cases o with
      | violation _ _ => exact hpost.elim
      | val x =>
        obtain ⟨-, hx, ts, hts, hn, -⟩ := hpost
        exact ⟨x, ts, rfl, hx, hts, hn⟩

/-- The list operand of a rule, in a memo that has the list: its elements. -/
theorem cursor_operand1 {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (frame l : Usize) (Φ : Frame) (le : Expr)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hl : ExprRep ctx.program.exprs.nodes.val l.val le) (x : Value) (ts : List Ir.Thunk)
    (hM : Memo.ofEntries es ⟨Φ, le⟩ = some (.val x)) (hts : x.asList? = some ts) :
    ∃ p v n, eval.steps_lists.list_operand heap memo frame l = ok (.Elements p v n, heap) ∧
      ValueRep ctx.program.exprs.nodes.val heap v.val x ∧ n.val = ts.length := by
  obtain ⟨hm, hwf, hprog⟩ := env_parts hE
  rcases list_operand_spec heap memo es frame l Φ le hm hwf hprog hΦ hl (listRoom_of_env hE)
    with ⟨x', hx', hn', -⟩ | hs
  · rw [hM] at hx'
    cases hx'
    rw [hts] at hn'
    cases hn'
  · obtain ⟨⟨lr, h1⟩, hr, hh1, hpost⟩ := spec_imp_exists hs
    simp only at hh1 hpost
    subst hh1
    rw [hM] at hpost
    cases lr with
    | Need _ => exact hpost.elim
    | Pass _ _ => exact hpost.elim
    | Elements p v n =>
      obtain ⟨-, hx, ts', hts', hn, -⟩ := hpost
      rw [hts] at hts'
      cases hts'
      exact ⟨p, v, n, hr, hx, hn⟩

end Lemma.Link.Cursor
