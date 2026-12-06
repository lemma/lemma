module
public import Proofs.Steps.ReplayRead

/-! Runs of functions of the heap, and how they compose. A reader (`Reads`) gives in a well formed
heap that extends the heap of its first run what it gave there. A function that changes the heap
(`Runs`) leaves a heap at least as long as the one it was given; when its first run started in a heap
whose index agrees and whose arrays have few chunks, and left room for one more cell, it left such
a heap, which extends the one it was given, and it gives in a well formed heap that extends the
heap that it left the same result and leaves that heap unchanged. Each takes a condition on the
result under which it replays (a reader of the memo replays only what it found), and gives a fact
about the result of its first run (that a loop's state decreases). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Replay

open Lemma.Ir Lemma.Link HeapSpec

/-- A result that holds a heap: the heap it holds, and the result with another heap. -/
class HasHeap (γ : Type) where
  get : γ → eval.heap.Heap
  set : γ → eval.heap.Heap → γ

/-- A state of a loop that holds a heap. -/
class StateHeap (σ : Type) where
  sget : σ → eval.heap.Heap
  sset : σ → eval.heap.Heap → σ

instance (α : Type) : HasHeap (α × eval.heap.Heap) where
  get r := r.2
  set r h := (r.1, h)

instance (A : Type) : StateHeap (eval.heap.Heap × A) where
  sget x := x.1
  sset x h := (h, x.2)

instance (A : Type) : StateHeap (eval.request.Request × eval.heap.Heap × A) where
  sget x := x.2.1
  sset x h := (x.1, h, x.2.2)

instance (σ β : Type) [StateHeap σ] : HasHeap (ControlFlow σ (β × eval.heap.Heap)) where
  get
    | .cont x => StateHeap.sget x
    | .done y => y.2
  set
    | .cont x, h => .cont (StateHeap.sset x h)
    | .done y, h => .done (y.1, h)

section Defs

variable (nodes : List ir.program.Node)

/-- `g1` gives in a well formed heap that extends `h0` what `g0` gave in `h0`, when that satisfies
`P`; what `g0` gave satisfies `Q`. -/
def Reads {β : Type} (g0 g1 : eval.heap.Heap → Result β) (P Q : β → Prop) : Prop :=
  ∀ h0 r, g0 h0 = ok r → Q r ∧
    (P r → ∀ h, HeapExtends h0 h → WfHeap nodes h → g1 h = ok r)

/-- What a run of `f0` keeps, and that `f1` replays it when its result satisfies `G`; what `f0`
gave satisfies `Q`. -/
def Runs {γ : Type} [HasHeap γ] (f0 f1 : eval.heap.Heap → Result γ) (G Q : γ → Prop) : Prop :=
  ∀ h0 r, f0 h0 = ok r → Q r ∧ h0.cells.val.length ≤ (HasHeap.get r).cells.val.length ∧
    (LightInv h0 → (HasHeap.get r).cells.val.length < Usize.max →
      LightInv (HasHeap.get r) ∧ HeapExtends h0 (HasHeap.get r) ∧
      (G r → ∀ h, HeapExtends (HasHeap.get r) h → WfHeap nodes h → f1 h = ok (HasHeap.set r h)))

end Defs

/-- A condition on the result of a loop, for the step of a body that ends it. -/
def DoneP {σ β : Type} (G : β → Prop) : ControlFlow σ β → Prop
  | .cont _ => True
  | .done y => G y

/-- The measure of the state that a step of a body continues with is below `n`. -/
def ContLt {σ β : Type} (m : σ → Nat) (n : Nat) : ControlFlow σ β → Prop
  | .cont x' => m x' < n
  | .done _ => True

variable {nodes : List ir.program.Node}

/-! ## Readers -/

theorem reads_pure {β : Type} (x : Result β) (P : β → Prop) :
    Reads nodes (fun _ => x) (fun _ => x) P (fun r => x = ok r) :=
  fun _ _ H => ⟨H, fun _ _ _ _ => H⟩

theorem reads_mono {β : Type} {g0 g1 : eval.heap.Heap → Result β} {P Q P' Q' : β → Prop}
    (hg : Reads nodes g0 g1 P Q) (hP : ∀ r, Q r → P' r → P r) (hQ : ∀ r, Q r → Q' r) :
    Reads nodes g0 g1 P' Q' :=
  fun h0 r H => ⟨hQ r (hg h0 r H).1, fun hp => (hg h0 r H).2 (hP r (hg h0 r H).1 hp)⟩

theorem reads_ok {β : Type} (v : β) (P Q : β → Prop) (hQ : Q v) :
    Reads nodes (fun _ => ok v) (fun _ => ok v) P Q :=
  reads_mono (reads_pure (ok v) P) (fun _ _ h => h) (fun _ e => by rw [← Result.ok_injective e]; exact hQ)

/-- A computation that reads no heap, whose result satisfies `Q`. -/
theorem reads_end {β : Type} (x : Result β) {P Q : β → Prop} (hQ : ∀ r, x = ok r → Q r) :
    Reads nodes (fun _ => x) (fun _ => x) P Q :=
  reads_mono (reads_pure x P) (fun _ _ h => h) hQ

/-- A leaf of a reader that reads no heap. -/
macro "rleaf" : tactic =>
  `(tactic| first | exact reads_ok _ _ _ trivial | exact reads_end _ (fun _ _ => trivial))

theorem reads_fail {β : Type} (e e' : Error) (P Q : β → Prop) :
    Reads nodes (fun _ => fail e) (fun _ => fail e') P Q := by
  intro h0 r H
  simp at H

theorem reads_bind {β γ : Type} {g0 g1 : eval.heap.Heap → Result β} {Pg Qg : β → Prop}
    {K0 K1 : β → eval.heap.Heap → Result γ} {P Q : γ → Prop}
    (hg : Reads nodes g0 g1 Pg Qg) (hk : ∀ a, Qg a → Reads nodes (K0 a) (K1 a) P Q)
    (hP : ∀ a h r, Qg a → K0 a h = ok r → P r → Pg a) :
    Reads nodes (fun h => Std.bind (g0 h) (fun a => K0 a h))
      (fun h => Std.bind (g1 h) (fun a => K1 a h)) P Q := by
  intro h0 r H
  obtain ⟨a, ha, H⟩ := gvr_bind_ok_inv H
  obtain ⟨hqa, hga⟩ := hg h0 a ha
  obtain ⟨hq, hk1⟩ := hk a hqa h0 r H
  refine ⟨hq, fun hp h hx hw => ?_⟩
  simp only
  rw [hga (hP a h0 r hqa H hp) h hx hw, bind_ok]
  exact hk1 hp h hx hw

/-- A computation that reads no heap, then a reader. -/
theorem reads_pbind {β γ : Type} {x : Result β}
    {K0 K1 : β → eval.heap.Heap → Result γ} {P Q : γ → Prop}
    (hk : ∀ a, x = ok a → Reads nodes (K0 a) (K1 a) P Q) :
    Reads nodes (fun h => Std.bind x (fun a => K0 a h))
      (fun h => Std.bind x (fun a => K1 a h)) P Q :=
  reads_bind (reads_pure x (fun _ => True)) hk (fun _ _ _ _ _ _ => trivial)

/-- A reader of the cells and arrays alone. -/
theorem reads_of {β : Type} {g : eval.heap.Heap → Result β}
    (hg : ∀ h0 h r, HeapExtends h0 h → g h0 = ok r → g h = ok r) (P : β → Prop) :
    Reads nodes g g P (fun _ => True) :=
  fun h0 r H => ⟨trivial, fun _ h hx _ => hg h0 h r hx H⟩

/-- A loop whose body reads the heap, and whose state decreases in a measure. -/
theorem reads_loop {σ β : Type} {b0 b1 : eval.heap.Heap → σ → Result (ControlFlow σ β)}
    (m : σ → Nat) {P : β → Prop}
    (hb : ∀ x, Reads nodes (fun h => b0 h x) (fun h => b1 h x) (DoneP P) (ContLt m (m x)))
    (x : σ) :
    Reads nodes (fun h => loop (b0 h) x) (fun h => loop (b1 h) x) P (fun _ => True) := by
  intro h0 r H
  refine ⟨trivial, fun hp h hx hw => ?_⟩
  suffices ∀ n x, m x = n → ∀ y, loop (b0 h0) x = ok y → P y → loop (b1 h) x = ok y from
    this _ x rfl r H hp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn y H hp
    obtain ⟨r, hr, hcase⟩ := ga_loop_ok (b0 h0) x y H
    obtain ⟨hq, hre⟩ := hb x h0 r hr
    rcases hcase with ⟨x', rfl, H'⟩ | rfl
    · rw [ga_loop_cont (b1 h) x x' (hre trivial h hx hw)]
      exact ih (m x') (by rw [← hn]; exact hq) x' rfl y H' hp
    · exact ga_loop_done (b1 h) x y (hre hp h hx hw)

/-! ## Runs -/

@[simp] theorem get_pair {α : Type} (a : α) (h : eval.heap.Heap) :
    HasHeap.get (a, h) = h := rfl

@[simp] theorem set_pair {α : Type} (a : α) (h h' : eval.heap.Heap) :
    HasHeap.set (a, h) h' = (a, h') := rfl

theorem runs_ok {γ : Type} [HasHeap γ] (mk : eval.heap.Heap → γ)
    (hmk : ∀ h0 h, HasHeap.get (mk h0) = h0 ∧ HasHeap.set (mk h0) h = mk h)
    (G Q : γ → Prop) (hQ : ∀ h, Q (mk h)) :
    Runs nodes (fun h => ok (mk h)) (fun h => ok (mk h)) G Q := by
  intro h0 r H
  simp only [ok.injEq] at H
  subst H
  rw [(hmk h0 h0).1]
  exact ⟨hQ h0, le_refl _, fun hl _ => ⟨hl, heapExtends_refl _, fun _ h _ _ => by
    rw [(hmk h0 h).2]⟩⟩

theorem runs_fail {γ : Type} [HasHeap γ] (e e' : Error) (G Q : γ → Prop) :
    Runs nodes (fun _ => fail e) (fun _ => fail e') G Q := by
  intro h0 r H
  simp at H

theorem runs_mono {γ : Type} [HasHeap γ] {f0 f1 : eval.heap.Heap → Result γ}
    {G Q G' Q' : γ → Prop} (hf : Runs nodes f0 f1 G Q) (hG : ∀ r, Q r → G' r → G r)
    (hQ : ∀ r, Q r → Q' r) : Runs nodes f0 f1 G' Q' := by
  intro h0 r H
  obtain ⟨hq, hlen, hrun⟩ := hf h0 r H
  exact ⟨hQ r hq, hlen, fun hl hroom => ⟨(hrun hl hroom).1, (hrun hl hroom).2.1,
    fun hg => (hrun hl hroom).2.2 (hG r hq hg)⟩⟩

/-- A computation that reads no heap, then a run. -/
theorem runs_pbind {β γ : Type} [HasHeap γ] {x : Result β}
    {K0 K1 : β → eval.heap.Heap → Result γ} {G Q : γ → Prop}
    (hk : ∀ a, x = ok a → Runs nodes (K0 a) (K1 a) G Q) :
    Runs nodes (fun h => Std.bind x (fun a => K0 a h))
      (fun h => Std.bind x (fun a => K1 a h)) G Q := by
  intro h0 r H
  obtain ⟨a, ha, H⟩ := gvr_bind_ok_inv H
  obtain ⟨hq, hlen, hrun⟩ := hk a ha h0 r H
  refine ⟨hq, hlen, fun hl hroom => ?_⟩
  obtain ⟨hl1, hx1, hre⟩ := hrun hl hroom
  refine ⟨hl1, hx1, fun hG h hx hw => ?_⟩
  simp only
  rw [ha, bind_ok]
  exact hre hG h hx hw

/-- A reader, then a run. -/
theorem runs_rbind {β γ : Type} [HasHeap γ] {g0 g1 : eval.heap.Heap → Result β}
    {Pg Qg : β → Prop} {K0 K1 : β → eval.heap.Heap → Result γ} {G Q : γ → Prop}
    (hg : Reads nodes g0 g1 Pg Qg) (hk : ∀ a, Qg a → Runs nodes (K0 a) (K1 a) G Q)
    (hP : ∀ a h r, Qg a → K0 a h = ok r → G r → Pg a) :
    Runs nodes (fun h => Std.bind (g0 h) (fun a => K0 a h))
      (fun h => Std.bind (g1 h) (fun a => K1 a h)) G Q := by
  intro h0 r H
  obtain ⟨a, ha, H⟩ := gvr_bind_ok_inv H
  obtain ⟨hqa, hga⟩ := hg h0 a ha
  obtain ⟨hq, hlen, hrun⟩ := hk a hqa h0 r H
  refine ⟨hq, hlen, fun hl hroom => ?_⟩
  obtain ⟨hl1, hx1, hre⟩ := hrun hl hroom
  refine ⟨hl1, hx1, fun hG h hx hw => ?_⟩
  simp only
  rw [hga (hP a h0 r hqa H hG) h (heapExtends_trans hx1 hx) hw, bind_ok]
  exact hre hG h hx hw

/-- A run, then a run. -/
theorem runs_mbind {β γ : Type} [HasHeap γ]
    {g0 g1 : eval.heap.Heap → Result (β × eval.heap.Heap)} {Pg : β → Prop}
    {Qg : β × eval.heap.Heap → Prop}
    {K0 K1 : β → eval.heap.Heap → Result γ} {G Q : γ → Prop}
    (hg : Runs nodes g0 g1 (fun p => Pg p.1) Qg) (hk : ∀ a, Runs nodes (K0 a) (K1 a) G Q)
    (hP : ∀ a h r, K0 a h = ok r → G r → Pg a) :
    Runs nodes (fun h => Std.bind (g0 h) (uncurry K0))
      (fun h => Std.bind (g1 h) (uncurry K1)) G Q := by
  intro h0 r H
  obtain ⟨⟨a, hm⟩, ha, H⟩ := gvr_bind_ok_inv H
  simp only [uncurry_apply_pair] at H
  obtain ⟨-, hlen0, hrun0⟩ := hg h0 (a, hm) ha
  obtain ⟨hq, hlen1, hrun1⟩ := hk a hm r H
  simp only [get_pair] at hlen0 hrun0
  refine ⟨hq, le_trans hlen0 hlen1, fun hl hroom => ?_⟩
  obtain ⟨hlm, hxm, hrem⟩ := hrun0 hl (lt_of_le_of_lt hlen1 hroom)
  obtain ⟨hl1, hx1, hre1⟩ := hrun1 hlm hroom
  refine ⟨hl1, heapExtends_trans hxm hx1, fun hG h hx hw => ?_⟩
  simp only
  rw [hrem (hP a hm r H hG) h (heapExtends_trans hx1 hx) hw, set_pair, bind_ok, uncurry_apply_pair]
  exact hre1 hG h hx hw

/-- A loop whose body runs, and whose state decreases in a measure. -/
theorem runs_loop {σ β : Type} [StateHeap σ]
    {b0 b1 : σ → Result (ControlFlow σ (β × eval.heap.Heap))} (m : σ → Nat)
    (hsg : ∀ (x : σ), StateHeap.sset x (StateHeap.sget x) = x)
    {G : β × eval.heap.Heap → Prop}
    (hb : ∀ x, Runs nodes (fun h => b0 (StateHeap.sset x h)) (fun h => b1 (StateHeap.sset x h))
      (DoneP G) (ContLt m (m x))) (x : σ) :
    Runs nodes (fun h => loop b0 (StateHeap.sset x h)) (fun h => loop b1 (StateHeap.sset x h))
      G (fun _ => True) := by
  suffices ∀ n x, m x = n → ∀ h0 r, loop b0 (StateHeap.sset x h0) = ok r →
      h0.cells.val.length ≤ r.2.cells.val.length ∧
      (LightInv h0 → r.2.cells.val.length < Usize.max →
        LightInv r.2 ∧ HeapExtends h0 r.2 ∧
        (G r → ∀ h, HeapExtends r.2 h → WfHeap nodes h →
          loop b1 (StateHeap.sset x h) = ok (r.1, h))) by
    intro h0 r H
    obtain ⟨hlen, hrun⟩ := this _ x rfl h0 r H
    exact ⟨trivial, hlen, hrun⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn h0 r H
    obtain ⟨c, hc, hcase⟩ := ga_loop_ok _ _ r H
    obtain ⟨hq, hlen, hrun⟩ := hb x h0 c hc
    rcases hcase with ⟨x', rfl, H'⟩ | rfl
    · have hx' : StateHeap.sset x' (StateHeap.sget x') = x' := hsg x'
      rw [← hx'] at H'
      obtain ⟨hlen', hrun'⟩ := ih (m x') (by rw [← hn]; exact hq) x' rfl _ r H'
      refine ⟨le_trans hlen hlen', fun hl hroom => ?_⟩
      obtain ⟨hl1, hx1, hre⟩ := hrun hl (lt_of_le_of_lt hlen' hroom)
      obtain ⟨hl2, hx2, hre2⟩ := hrun' hl1 hroom
      refine ⟨hl2, heapExtends_trans hx1 hx2, fun hG h hx hw => ?_⟩
      rw [ga_loop_cont _ _ _ (hre trivial h (heapExtends_trans hx2 hx) hw)]
      exact hre2 hG h hx hw
    · refine ⟨hlen, fun hl hroom => ?_⟩
      obtain ⟨hl1, hx1, hre⟩ := hrun hl hroom
      exact ⟨hl1, hx1, fun hG h hx hw => ga_loop_done _ _ _ (hre hG h hx hw)⟩

/-! ## The heap -/

theorem runs_intern (d : eval.heap.Draft) (G : Usize × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.heap.Heap.intern h d) (fun h => eval.heap.Heap.intern h d) G
      (fun _ => True) := by
  intro h0 r H
  have H' : eval.heap.Heap.intern h0 d = ok (r.1, r.2) := H
  refine ⟨trivial, intern_ok_len H', fun hl hroom => ?_⟩
  have hL := intern_ok_light hl H' hroom
  exact ⟨lightInv_of_internLight hL, hL.1, fun _ h hx hw => intern_replay hl H' hx hw⟩

theorem reads_cell (i : Usize) (P : eval.heap.Cell → Prop) :
    Reads nodes
      (fun h => alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell) h.cells i)
      (fun h => alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell) h.cells i)
      P (fun _ => True) :=
  reads_of (fun _ _ _ hx H => rx_cell hx H) P

/-! ## Tests of the shape of the code -/

theorem runs_path_push (p : Usize) (s : eval.heap.Seg) (G : Usize × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.cells.path_push h p s) (fun h => eval.cells.path_push h p s) G
      (fun _ => True) := by
  unfold eval.cells.path_push
  exact runs_intern _ G

theorem runs_member_place (i l e : Usize) (G : eval.outcome.Place × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.cells.member_place h i l e)
      (fun h => eval.cells.member_place h i l e) G (fun _ => True) := by
  unfold eval.cells.member_place eval.cells.make_frame
  exact runs_mbind (Pg := fun _ => True) (runs_intern _ _)
    (fun a => runs_ok (fun h => (_, h)) (fun _ _ => ⟨rfl, rfl⟩) G _ (fun _ => trivial))
    (fun _ _ _ _ _ => trivial)

end Lemma.Link.Replay
