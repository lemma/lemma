module
public import Proofs.Heap.Frame
public import Proofs.Steps.Replay
import all Aeneas.Data.Coinductive.ITreeWP.DWLP

/-! The indexes of the tables with keys (`heap.lookups`) that the rule of a place adds.

Only `intern_table` (engine/src/core/eval/keyed.rs) pushes to `lookups`, and only for a new table cell
(`Heap::intern` adds a cell only when `find` has none equal). Every other function of the heap that
the rule of a place calls leaves `lookups` as it is and never shortens the cells (`Kp`). So a rule
changes `lookups` only when it is done with a table that is a cell made in it (`step_lookups`).
These are facts of every result `ok` (`OkP`), with no premise on the heap; one theorem for each
function of the heap that `eval.steps.step` reaches, callees first. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Aeneas.Data.Coinductive

namespace Lemma.Bytes.Lk

open Lemma.Link Lemma.Link.HeapSpec

/-- Every result `ok` of `m` satisfies `P`. -/
def OkP {γ : Type} (P : γ → Prop) (m : Result γ) : Prop := ∀ z, m = ok z → P z

/-- The heap `h` keeps the indexes of `h0` and has at least its cells. -/
def Kp (h0 h : eval.heap.Heap) : Prop :=
  h.lookups = h0.lookups ∧ h0.cells.val.length ≤ h.cells.val.length

theorem Kp.refl (h : eval.heap.Heap) : Kp h h := ⟨rfl, le_refl _⟩

/-- The heap keeps the indexes of `h0`, or the outcome is a table that is a cell not in `h0`. -/
abbrev KpO (h0 : eval.heap.Heap) (o : Option eval.outcome.Outcome) (h : eval.heap.Heap) : Prop :=
  Kp h0 h ∨ ∃ v : Usize, o = some (.Val v) ∧ h0.cells.val.length ≤ v.val

/-- The heap keeps the indexes of `h0`, or the rule is done with a table that is a cell not in
`h0`. -/
abbrev KpS (h0 : eval.heap.Heap) (s : eval.outcome.Stepped) (h : eval.heap.Heap) : Prop :=
  Kp h0 h ∨ ∃ (rs : alloc.vec.Vec eval.outcome.Place) (v : Usize),
    s = .Done rs (.Val v) ∧ h0.cells.val.length ≤ v.val

theorem okP_bind {α γ : Type} {P : γ → Prop} {x : Result α} {k : α → Result γ}
    (h : ∀ a, x = ok a → OkP P (k a)) : OkP P (Std.bind x k) := by
  intro z hz
  obtain ⟨a, ha, hk⟩ := (bind_eq_ok _ _ _).mp hz
  exact h a ha z hk

theorem okP_bind_tc {α γ : Type} {P : γ → Prop} {x : Result α} {k : α → Result γ}
    (h : ∀ a, x = ok a → OkP P (k a)) : OkP P (x >>= k) :=
  okP_bind h

theorem okP_ok {γ : Type} {P : γ → Prop} {v : γ} (h : P v) : OkP P (ok v) := by
  intro z hz
  rw [← Result.ok_injective hz]
  exact h

theorem okP_fail {γ : Type} {P : γ → Prop} (e : Error) : OkP P (fail e) := by
  intro z hz
  simp at hz

/-- A bind whose first part is a program written in place (a `match`, an `if`, a `do`): its results
`ok` satisfy what the rest needs. -/
theorem okP_bind_in {α γ : Type} {P : γ → Prop} {x : Result α} {k : α → Result γ}
    (h : OkP (fun a => OkP P (k a)) x) : OkP P (Std.bind x k) :=
  okP_bind fun a ha => h a ha

/-- The leaf `ok` of a program written in place: what the rest needs of its value. -/
theorem okP_ok_in {α γ : Type} {P : γ → Prop} {k : α → Result γ} {v : α}
    (h : OkP P (k v)) : OkP (fun a => OkP P (k a)) (ok v) :=
  okP_ok h

/-- The first part of a bind written in place that is a call: its results `ok`, one by one. -/
theorem okP_in_intro {α γ : Type} {P : γ → Prop} {x : Result α} {k : α → Result γ}
    (h : ∀ a, x = ok a → OkP P (k a)) : OkP (fun a => OkP P (k a)) x :=
  fun a ha => h a ha

/-- A bind of a value `ok`. -/
theorem okP_bind_ok {α γ : Type} {P : γ → Prop} {v : α} {k : α → Result γ}
    (h : OkP P (k v)) : OkP P (Std.bind (ok v) k) :=
  okP_bind fun a ha => by rw [← Result.ok_injective ha]; exact h

theorem okP_mono {γ : Type} {P Q : γ → Prop} {m : Result γ} (h : OkP P m)
    (hPQ : ∀ z, P z → Q z) : OkP Q m :=
  fun z hz => hPQ z (h z hz)

theorem uncurry_eta {α β γ : Type} (f : α → β → γ) (p : α × β) : Std.uncurry f p = f p.1 p.2 := by
  obtain ⟨a, b⟩ := p
  rfl

/-- A step of the body of a loop: it continues in a state of `I`, or ends in `Q`. -/
def CF {α β : Type} (I : α → Prop) (Q : β → Prop) : ControlFlow α β → Prop
  | .cont x' => I x'
  | .done y => Q y

unseal Result in
/-- Every result `ok` of a loop satisfies `Q` when every result `ok` of its body keeps an
invariant of the state and ends in `Q`. -/
theorem okP_loop {α β : Type} {f : α → Result (ControlFlow α β)} (I : α → Prop) {Q : β → Prop}
    (h : ∀ x, I x → OkP (CF I Q) (f x))
    {x : α} (hx : I x) : OkP Q (loop f x) := by
  have key : ∀ x, I x → DWLP failFree (loop f x) (fun z _ => Q z) () := by
    refine loop.fixpoint_induct f
      (fun F => ∀ x, I x → DWLP failFree (F x) (fun z _ => Q z) ()) ?_ ?_
    · exact Lean.Order.admissible_pi_apply _ fun x => Lean.Order.admissible_pi _ fun _ =>
        DWLP.admissible failFree (fun z _ => Q z) ()
    · intro F hF x hx
      refine DWLP.bind (Q₁ := fun r _ => f x = ok r) (dwlp_of_ok (f x) _ fun _ h => h) ?_
      rintro r ⟨⟩ hr
      have := h x hx r hr
      cases r with
      | cont x' => exact hF x' this
      | done y => exact DWLP.ret_iff.mpr this
  exact fun z hz => ok_of_dwlp (key x hx) hz

/-- The theorem of this file for the function `c`: `kp_` and its name without `Lemma.eval.`, dots as
`_`. -/
meta def kpName (c : Lean.Name) : Lean.Name :=
  let s := c.toString (escape := false)
  let s := if s.startsWith "Lemma.eval." then (s.drop 11).toString else s
  `Lemma.Bytes.Lk ++ Lean.Name.mkSimple ("kp_" ++ s.replace "." "_")

/-- What the hypothesis `h : f .. = ok z` of a function of the heap `f` gives: the theorem of `f`
(`kpName`). -/
syntax "kp_fact " term : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| kp_fact $h) => withMainContext do
    let ty ← instantiateMVars (← inferType (← elabTerm h none))
    let some (_, lhs, _) := ty.eq? | throwError "kp_fact: not an equation"
    let some c := lhs.getAppFn.constName? | throwError "kp_fact: not a call"
    let n := kpName c
    unless (← getEnv).contains n do throwError "kp_fact: no theorem for {c}"
    evalTactic (← `(tactic| have := $(mkIdent n) (by assumption) _ $h))

/-- The goal `OkP _ (f ..)` of a function of the heap `f`: the theorem of `f` (`kpName`), as it
is or through `Or.inl`. -/
syntax "kp_call" : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| kp_call) => withMainContext do
    let g := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
    unless g.isAppOfArity ``OkP 3 do throwError "kp_call: not OkP"
    let some c := (g.getArg! 2).getAppFn.constName? | throwError "kp_call: not a call"
    let n := kpName c
    unless (← getEnv).contains n do throwError "kp_call: no theorem for {c}"
    evalTactic (← `(tactic| first
      | exact $(mkIdent n) (by assumption)
      | exact okP_mono ($(mkIdent n) (by assumption)) (fun _ h => Or.inl h)))

/-- A bind whose first part is a `match`, an `if` or a `do` written in place (`okP_bind_in`). -/
syntax "kp_inline" : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| kp_inline) => withMainContext do
    let g := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
    unless g.isAppOfArity ``OkP 3 do throwError "kp_inline: not OkP"
    let m := g.getArg! 2
    let some b := m.getAppFn.constName? | throwError "kp_inline: not a bind"
    unless b == ``Std.bind && m.getAppNumArgs == 4 do throwError "kp_inline: not a bind"
    let x := (m.getArg! 2).cleanupAnnotations
    let some c := x.getAppFn.constName? | throwError "kp_inline: not in place"
    unless c == ``ite || c == ``dite || c == ``Std.bind || (← isMatcher c) do
      throwError "kp_inline: not in place"
    evalTactic (← `(tactic| apply okP_bind_in))

/-- The leaves that need more than an assumption. -/
syntax "kp_leaf" : tactic

macro_rules
  | `(tactic| kp_leaf) => `(tactic| fail "no leaf")

/-- Split a hypothesis that is a pair, and its last component while it is one. -/
syntax "kp_split " ident : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| kp_split $h:ident) => withMainContext do
    let some d := (← getLCtx).findFromUserName? h.getId | return
    let ty ← whnfR (← instantiateMVars d.type)
    if ty.isAppOfArity ``Prod 2 then
      evalTactic (← `(tactic| (rcases $h:ident with ⟨$h:ident, b⟩; kp_split b)))

/-- The leaves `ok`: an assumption, or one of its cases. -/
macro "kp_close" : tactic => `(tactic| first | assumption | exact Kp.refl _ | exact Or.inl ‹_› | exact Or.inl (Kp.refl _) | trivial | kp_leaf)

/-- Walk a program of the heap: calls of functions of the heap, binds, `if` and `match`, and the
leaves `ok` and `fail`. -/
macro "kp_run" : tactic => `(tactic| repeat' (first
  | (with_reducible exact okP_fail _)
  | kp_call
  | ((with_reducible apply okP_ok_in); (try dsimp only); (try simp only [uncurry_eta]))
  | kp_inline
  | ((with_reducible apply okP_bind_ok); (try simp only [uncurry_eta]); (try dsimp only))
  | ((with_reducible apply okP_ok); (try dsimp only [CF]); (try dsimp only); all_goals kp_close)
  | ((first | (with_reducible apply okP_bind) | (with_reducible apply okP_bind_tc)); intro a ha;
      kp_split a;
      (try (kp_fact ha)); (try simp only [uncurry_eta]); (try dsimp only at *))
  | split
  | ((with_reducible apply okP_in_intro); intro a ha;
      kp_split a;
      (try (kp_fact ha)); (try simp only [uncurry_eta]); (try dsimp only at *))
  | (simp only [uncurry_eta])
  | (dsimp only)))

/-! ## The heap -/

/-- `grow` changes only the index. -/
theorem kp_heap_Heap_grow {h0 heap : eval.heap.Heap} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z) (eval.heap.Heap.grow heap) := by
  intro z H
  have e := Replay.grow_ok_cells H
  unfold eval.heap.Heap.grow at H
  obtain ⟨_, H⟩ := Replay.bind_ok_tail H
  obtain ⟨_, H⟩ := Replay.bind_ok_tail H
  obtain ⟨_, H⟩ := Replay.bind_ok_tail H
  obtain ⟨_, H⟩ := Replay.bind_ok_tail H
  cases (Result.ok_injective H)
  exact ⟨hk.1, by rw [e]; exact hk.2⟩


theorem kp_heap_Heap_put_number {h0 : eval.heap.Heap} {self : eval.heap.Heap} {x : eval.heap.NumberDraft} (hk : Kp h0 self) :
    OkP (fun z => Kp h0 z.2)
      (eval.heap.Heap.put_number self x) := by
  unfold eval.heap.Heap.put_number
  kp_run


theorem kp_heap_Heap_put_measure {h0 : eval.heap.Heap} {self : eval.heap.Heap} {m : eval.heap.MeasDraft} (hk : Kp h0 self) :
    OkP (fun z => Kp h0 z.2)
      (eval.heap.Heap.put_measure self m) := by
  unfold eval.heap.Heap.put_measure
  kp_run


theorem kp_heap_Heap_put_req {h0 : eval.heap.Heap} {self : eval.heap.Heap} {r : eval.heap.ReqDraft} (hk : Kp h0 self) :
    OkP (fun z => Kp h0 z.2)
      (eval.heap.Heap.put_req self r) := by
  unfold eval.heap.Heap.put_req
  kp_run


theorem kp_heap_Heap_place {h0 : eval.heap.Heap} {self : eval.heap.Heap} {d : eval.heap.Draft} (hk : Kp h0 self) :
    OkP (fun z => Kp h0 z.2)
      (eval.heap.Heap.place self d) := by
  unfold eval.heap.Heap.place
  kp_run


/-- `Heap::intern` keeps the indexes: it finds a cell, or places the draft (which keeps them) and
pushes a cell. -/
theorem kp_heap_Heap_intern {h0 heap : eval.heap.Heap} {d : eval.heap.Draft} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2) (eval.heap.Heap.intern heap d) := by
  intro z H
  have H' : eval.heap.Heap.intern heap d = ok (z.1, z.2) := H
  refine ⟨?_, le_trans hk.2 (Replay.intern_ok_len H')⟩
  rw [← hk.1]
  unfold eval.heap.Heap.intern at H
  obtain ⟨o, -, H⟩ := gvr_bind_ok_inv H
  cases o with
  | some id => cases (Result.ok_injective H); rfl
  | none =>
    obtain ⟨_, H⟩ := Replay.bind_ok_tail H
    obtain ⟨_, H⟩ := Replay.bind_ok_tail H
    obtain ⟨s1, hs1, H⟩ := gvr_bind_ok_inv H
    obtain ⟨⟨c, s2⟩, hpl, H⟩ := gvr_bind_ok_inv H
    obtain ⟨_, H⟩ := Replay.bind_ok_tail H
    obtain ⟨_, H⟩ := Replay.bind_ok_tail H
    obtain ⟨_, H⟩ := Replay.bind_ok_tail H
    obtain ⟨_, H⟩ := Replay.bind_ok_tail H
    obtain ⟨_, H⟩ := Replay.bind_ok_tail H
    obtain ⟨⟨_, _⟩, H⟩ := Replay.bind_ok_tail H
    cases (Result.ok_injective H)
    have e1 : Kp heap s1 := by
      split at hs1
      · exact kp_heap_Heap_grow (Kp.refl heap) _ hs1
      · cases (Result.ok_injective hs1); exact Kp.refl _
    exact (kp_heap_Heap_place e1 _ hpl).1


theorem kp_cells_value_inst {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {«instance» : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.cells.value_inst heap «instance») := by
  unfold eval.cells.value_inst
  kp_run


theorem kp_cells_thunk_ready {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {value : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.cells.thunk_ready heap value) := by
  unfold eval.cells.thunk_ready
  kp_run


theorem kp_cells_element {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {value : Std.Usize} {k : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.cells.element heap value k) := by
  unfold eval.cells.element
  kp_run


theorem kp_cells_as_list_prefix_loop_body {h0 : eval.heap.Heap} {value : Std.Usize} {count : Std.Usize} {n : Std.Usize} {heap : eval.heap.Heap} {thunks : alloc.vec.Vec Std.Usize} {i : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => Kp h0 y.2))
      (eval.cells.as_list_prefix_loop.body value count n heap thunks i) := by
  unfold eval.cells.as_list_prefix_loop.body
  kp_run

theorem kp_cells_as_list_prefix_loop {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {value : Std.Usize} {count : Std.Usize} {n : Std.Usize} {thunks : alloc.vec.Vec Std.Usize} {i : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.cells.as_list_prefix_loop heap value count n thunks i) := by
  unfold eval.cells.as_list_prefix_loop
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1, s2⟩ hs
  dsimp only at hs ⊢
  exact kp_cells_as_list_prefix_loop_body hs


theorem kp_cells_as_list_prefix {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {value : Std.Usize} {count : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.cells.as_list_prefix heap value count) := by
  unfold eval.cells.as_list_prefix
  kp_run


theorem kp_cells_frame_extend {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {frame : Std.Usize} {operator : Std.Usize} {thunk : Std.Usize} {j : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.cells.frame_extend heap frame operator thunk j) := by
  unfold eval.cells.frame_extend
  kp_run


theorem kp_cells_make_frame {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {«instance» : Std.Usize} {owner : Option Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.cells.make_frame heap «instance» owner) := by
  unfold eval.cells.make_frame
  kp_run


theorem kp_cells_make_instance {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {definition : Std.Usize} {path : Std.Usize} {args : alloc.vec.Vec eval.heap.Arg} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.cells.make_instance heap definition path args) := by
  unfold eval.cells.make_instance
  kp_run


theorem kp_cells_member_place {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {«instance» : Std.Usize} {label : Std.Usize} {expr : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.cells.member_place heap «instance» label expr) := by
  unfold eval.cells.member_place
  kp_run


theorem kp_cells_path_push {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {path : Std.Usize} {seg : eval.heap.Seg} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.cells.path_push heap path seg) := by
  unfold eval.cells.path_push
  kp_run


theorem kp_cells_thunk_pending {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {expr : Std.Usize} {frame : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.cells.thunk_pending heap expr frame) := by
  unfold eval.cells.thunk_pending
  kp_run


theorem kp_cells_value_bool {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {b : Bool} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.cells.value_bool heap b) := by
  unfold eval.cells.value_bool
  kp_run


theorem kp_cells_value_list {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {thunks : alloc.vec.Vec Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.cells.value_list heap thunks) := by
  unfold eval.cells.value_list
  kp_run


theorem kp_cells_value_num {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {q : math.rationals.Rational} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.cells.value_num heap q) := by
  unfold eval.cells.value_num
  kp_run


theorem kp_exact_store {h0 heap : eval.heap.Heap} {x : math.quadratic.Quadratic}
    (hk : Kp h0 heap) : OkP (fun z => Kp h0 z.2) (eval.exact.store heap x) := by
  unfold eval.exact.store
  kp_run

theorem kp_exact_store_pair {h0 heap : eval.heap.Heap} {x : math.biquadratic.Biquadratic}
    (hk : Kp h0 heap) : OkP (fun z => Kp h0 z.2) (eval.exact.store_pair heap x) := by
  unfold eval.exact.store_pair
  kp_run

theorem kp_cells_value_of_operand {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {operand : primitives.Operand} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.cells.value_of_operand heap operand) := by
  unfold eval.cells.value_of_operand
  kp_run


theorem kp_units_size_place {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {«name» : (Std.Usize × Std.Usize)} {o : eval.outcome.Outcome} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.units.size_place ctx heap «name» o) := by
  unfold eval.units.size_place
  kp_run


theorem kp_units_size_places_loop_body {h0 : eval.heap.Heap} {p : ir.program.Program} {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request} {names : Slice (Std.Usize × Std.Usize)} {os : Slice eval.outcome.Outcome} {heap : eval.heap.Heap} {places : alloc.vec.Vec eval.outcome.Place} {i : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => Kp h0 y.2))
      (eval.units.size_places_loop.body p a t r names os heap places i) := by
  unfold eval.units.size_places_loop.body
  kp_run

theorem kp_units_size_places_loop {h0 : eval.heap.Heap} {p : ir.program.Program} {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request} {heap : eval.heap.Heap} {names : Slice (Std.Usize × Std.Usize)} {os : Slice eval.outcome.Outcome} {places : alloc.vec.Vec eval.outcome.Place} {i : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.units.size_places_loop p a t r heap names os places i) := by
  unfold eval.units.size_places_loop
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1, s2⟩ hs
  dsimp only at hs ⊢
  exact kp_units_size_places_loop_body hs


theorem kp_units_size_places {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {names : Slice (Std.Usize × Std.Usize)} {os : Slice eval.outcome.Outcome} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.units.size_places ctx heap names os) := by
  unfold eval.units.size_places
  kp_run


theorem kp_outcomes_violation_of {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {sources : Slice Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.outcomes.violation_of heap sources) := by
  unfold eval.outcomes.violation_of
  kp_run


theorem kp_outcomes_combined {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {os : Slice eval.outcome.Outcome} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.outcomes.combined heap os) := by
  unfold eval.outcomes.combined
  kp_run


theorem kp_outcomes_strict {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {os : Slice eval.outcome.Outcome} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.outcomes.strict heap os) := by
  unfold eval.outcomes.strict
  kp_run


theorem kp_outcomes_subject {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {frame : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.outcomes.subject ctx heap frame) := by
  unfold eval.outcomes.subject
  kp_run


theorem kp_outcomes_source {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {frame : Std.Usize} {requirement : eval.heap.Requirement} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.outcomes.source ctx heap frame requirement) := by
  unfold eval.outcomes.source
  kp_run


theorem kp_outcomes_raise {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {frame : Std.Usize} {requirement : eval.heap.Requirement} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.outcomes.raise ctx heap frame requirement) := by
  unfold eval.outcomes.raise
  kp_run


theorem kp_outcomes_cause_requirement {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {op : ir.syntax.Op} {vs : Slice Std.Usize} {cause : primitives.Cause} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.outcomes.cause_requirement heap op vs cause) := by
  unfold eval.outcomes.cause_requirement
  kp_run


theorem kp_units_store_scale {h0 heap : eval.heap.Heap} {x : primitives.Operand}
    (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2) (eval.units.store_scale heap x) := by
  unfold eval.units.store_scale
  kp_run

theorem kp_units_exact_amount {h0 heap : eval.heap.Heap} {ctx : eval.context.Ctx}
    {frame : Std.Usize} {exponents : Slice Std.I64} {dimension : Slice (Std.Usize × Std.I64)}
    {vs : Slice Std.Usize} {n : Option math.rationals.Rational} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2) (eval.units.exact_amount ctx heap frame exponents dimension vs n) := by
  unfold eval.units.exact_amount
  dsimp only
  split
  · exact okP_ok hk
  unfold eval.units.exact_amount_loop
  refine okP_loop (I := fun _ => True) ?_ trivial
  intro i _
  unfold eval.units.exact_amount_loop.body
  kp_run

theorem kp_units_supplied_out {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {frame : Std.Usize} {n : math.rationals.Rational} {exponents : Slice Std.I64} {dimension : Slice (Std.Usize × Std.I64)} {vs : Slice Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.units.supplied_out ctx heap frame n exponents dimension vs) := by
  unfold eval.units.supplied_out
  kp_run


theorem kp_given_amount_sizes {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {s : eval.given.Sup} {n : math.rationals.Rational} {fs : Slice eval.request.ReqFactor} {gave : eval.given.PathsGave} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.given.amount_sizes ctx heap memo s n fs gave) := by
  unfold eval.given.amount_sizes
  kp_run


theorem kp_given_classify_loop_body {h0 : eval.heap.Heap} {p : ir.program.Program} {a : ir.annotations.Annotations} {t : eval.context.Tables} {segs : alloc.vec.Vec eval.heap.Seg} {r : eval.request.Request} {heap : eval.heap.Heap} {current : Std.Usize} {i : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.2.1) (fun y => Kp h0 y.2))
      (eval.given.classify_loop.body p a t segs r heap current i) := by
  unfold eval.given.classify_loop.body
  kp_run

theorem kp_given_classify_loop {h0 : eval.heap.Heap} {p : ir.program.Program} {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request} {heap : eval.heap.Heap} {segs : alloc.vec.Vec eval.heap.Seg} {current : Std.Usize} {i : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.given.classify_loop p a t r heap segs current i) := by
  unfold eval.given.classify_loop
  refine okP_loop (I := fun s => Kp h0 s.2.1) ?_ hk
  rintro ⟨s0, s1, s2, s3⟩ hs
  dsimp only at hs ⊢
  exact kp_given_classify_loop_body hs


theorem kp_given_classify {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {q : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.given.classify ctx heap q) := by
  unfold eval.given.classify
  kp_run


theorem kp_given_instance_at_loop0_body {h0 : eval.heap.Heap} {e : ir.program.Exprs} {v : alloc.vec.Vec ir.program.Definition} {v1 : alloc.vec.Vec ir.program.MeasureDecl} {i : Std.Usize} {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request} {memo : eval.outcome.Memo} {segs : alloc.vec.Vec eval.heap.Seg} {heap : eval.heap.Heap} {«instance» : Std.Usize} {path : Std.Usize} {reads : alloc.vec.Vec eval.outcome.Place} {i1 : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => Kp h0 y.2))
      (eval.given.instance_at_loop0.body e v v1 i a t r memo segs heap «instance» path reads i1) := by
  unfold eval.given.instance_at_loop0.body
  kp_run

theorem kp_given_instance_at_loop0 {h0 : eval.heap.Heap} {e : ir.program.Exprs} {v : alloc.vec.Vec ir.program.Definition} {v1 : alloc.vec.Vec ir.program.MeasureDecl} {i : Std.Usize} {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {segs : alloc.vec.Vec eval.heap.Seg} {«instance» : Std.Usize} {path : Std.Usize} {reads : alloc.vec.Vec eval.outcome.Place} {i1 : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.given.instance_at_loop0 e v v1 i a t r heap memo segs «instance» path reads i1) := by
  unfold eval.given.instance_at_loop0
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1, s2, s3, s4⟩ hs
  dsimp only at hs ⊢
  exact kp_given_instance_at_loop0_body hs


theorem kp_given_instance_at {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {q : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.given.instance_at ctx heap memo q) := by
  unfold eval.given.instance_at
  kp_run


theorem kp_given_path_read {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {q : Std.Usize} {«class» : eval.given.PathClass} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.given.path_read ctx heap memo q «class») := by
  unfold eval.given.path_read
  kp_run


theorem kp_given_read_factor {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {s : eval.given.Sup} {q : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.given.read_factor ctx heap memo s q) := by
  unfold eval.given.read_factor
  kp_run


theorem kp_given_reads_amount_loop0_body {h0 : eval.heap.Heap} {p : ir.program.Program} {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request} {memo : eval.outcome.Memo} {s : eval.given.Sup} {n : math.rationals.Rational} {fs : Slice eval.request.ReqFactor} {heap : eval.heap.Heap} {reads : alloc.vec.Vec eval.outcome.Place} {os : alloc.vec.Vec eval.outcome.Outcome} {i : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => Kp h0 y.2))
      (eval.given.reads_amount_loop0.body p a t r memo s n fs heap reads os i) := by
  unfold eval.given.reads_amount_loop0.body
  kp_run

theorem kp_given_reads_amount_loop0 {h0 : eval.heap.Heap} {p : ir.program.Program} {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {s : eval.given.Sup} {n : math.rationals.Rational} {fs : Slice eval.request.ReqFactor} {reads : alloc.vec.Vec eval.outcome.Place} {os : alloc.vec.Vec eval.outcome.Outcome} {i : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.given.reads_amount_loop0 p a t r heap memo s n fs reads os i) := by
  unfold eval.given.reads_amount_loop0
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1, s2, s3⟩ hs
  dsimp only at hs ⊢
  exact kp_given_reads_amount_loop0_body hs


theorem kp_given_reads_amount {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {s : eval.given.Sup} {n : math.rationals.Rational} {fs : Slice eval.request.ReqFactor} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.given.reads_amount ctx heap memo s n fs) := by
  unfold eval.given.reads_amount
  kp_run


theorem kp_outcomes_apply_primitive {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {op : ir.syntax.Op} {vs : Slice Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.outcomes.apply_primitive heap op vs) := by
  unfold eval.outcomes.apply_primitive
  kp_run


theorem kp_outcomes_prim_out {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {frame : Std.Usize} {op : ir.syntax.Op} {vs : Slice Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.outcomes.prim_out ctx heap frame op vs) := by
  unfold eval.outcomes.prim_out
  kp_run


theorem kp_given_reads_ratio {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {s : eval.given.Sup} {n : math.rationals.Rational} {u : eval.request.RatioUnit} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.given.reads_ratio ctx heap s n u) := by
  unfold eval.given.reads_ratio
  kp_run


theorem kp_given_wrong {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {s : eval.given.Sup} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.given.wrong ctx heap s) := by
  unfold eval.given.wrong
  kp_run


theorem kp_given_reads_leaf {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {s : eval.given.Sup} {e : ir.syntax.Elem} {id : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.given.reads_leaf ctx heap memo s e id) := by
  unfold eval.given.reads_leaf
  kp_run


theorem kp_orders_ordered_range {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {a : Std.Usize} {b : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.orders.ordered_range heap a b) := by
  unfold eval.orders.ordered_range
  kp_run


theorem kp_lists_range_out {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {vs : Slice Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.lists.range_out heap vs) := by
  unfold eval.lists.range_out
  kp_run


theorem kp_given_reads_elem {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {s : eval.given.Sup} {e : ir.syntax.Elem} {id : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.given.reads_elem ctx heap memo s e id) := by
  unfold eval.given.reads_elem
  kp_run


theorem kp_given_reads_top_loop0_loop0_body {h0 : eval.heap.Heap} {p : ir.program.Program} {a : ir.annotations.Annotations} {t : eval.context.Tables} {v : alloc.vec.Vec eval.request.ReqVal} {v1 : alloc.vec.Vec (Std.Usize × Std.Usize)} {v2 : alloc.vec.Vec Std.Usize} {memo : eval.outcome.Memo} {i : Std.Usize} {i1 : Std.Usize} {i2 : Std.Usize} {i3 : Std.Usize} {e : ir.syntax.Elem} {items : alloc.vec.Vec Std.Usize} {e1 : ir.syntax.Elem} {heap : eval.heap.Heap} {reads : alloc.vec.Vec eval.outcome.Place} {os : alloc.vec.Vec eval.outcome.Outcome} {i4 : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => Kp h0 y.1))
      (eval.given.reads_top_loop0_loop0.body p a t v v1 v2 memo i i1 i2 i3 e items e1 heap reads os i4) := by
  unfold eval.given.reads_top_loop0_loop0.body
  kp_run

theorem kp_given_reads_top_loop0_loop0 {h0 : eval.heap.Heap} {p : ir.program.Program} {a : ir.annotations.Annotations} {t : eval.context.Tables} {v : alloc.vec.Vec eval.request.ReqVal} {v1 : alloc.vec.Vec (Std.Usize × Std.Usize)} {v2 : alloc.vec.Vec Std.Usize} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {i : Std.Usize} {i1 : Std.Usize} {i2 : Std.Usize} {i3 : Std.Usize} {e : ir.syntax.Elem} {items : alloc.vec.Vec Std.Usize} {e1 : ir.syntax.Elem} {reads : alloc.vec.Vec eval.outcome.Place} {os : alloc.vec.Vec eval.outcome.Outcome} {i4 : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.1)
      (eval.given.reads_top_loop0_loop0 p a t v v1 v2 heap memo i i1 i2 i3 e items e1 reads os i4) := by
  unfold eval.given.reads_top_loop0_loop0
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1, s2, s3⟩ hs
  dsimp only at hs ⊢
  exact kp_given_reads_top_loop0_loop0_body hs


theorem kp_given_reads_top_loop0_loop1_body {h0 : eval.heap.Heap} {vs : alloc.vec.Vec Std.Usize} {heap : eval.heap.Heap} {thunks : alloc.vec.Vec Std.Usize} {k : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => Kp h0 y.1))
      (eval.given.reads_top_loop0_loop1.body vs heap thunks k) := by
  unfold eval.given.reads_top_loop0_loop1.body
  kp_run

theorem kp_given_reads_top_loop0_loop1 {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {vs : alloc.vec.Vec Std.Usize} {thunks : alloc.vec.Vec Std.Usize} {k : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.1)
      (eval.given.reads_top_loop0_loop1 heap vs thunks k) := by
  unfold eval.given.reads_top_loop0_loop1
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1, s2⟩ hs
  dsimp only at hs ⊢
  exact kp_given_reads_top_loop0_loop1_body hs


theorem kp_given_reads_top_loop0_body {h0 : eval.heap.Heap} {p : ir.program.Program} {a : ir.annotations.Annotations} {t : eval.context.Tables} {v : alloc.vec.Vec eval.request.ReqVal} {v1 : alloc.vec.Vec (Std.Usize × Std.Usize)} {v2 : alloc.vec.Vec Std.Usize} {memo : eval.outcome.Memo} {i : Std.Usize} {i1 : Std.Usize} {i2 : Std.Usize} {i3 : Std.Usize} {e : ir.syntax.Elem} {items : alloc.vec.Vec Std.Usize} {e1 : ir.syntax.Elem} {heap : eval.heap.Heap} {i4 : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => Kp h0 y.2))
      (eval.given.reads_top_loop0.body p a t v v1 v2 memo i i1 i2 i3 e items e1 heap i4) := by
  unfold eval.given.reads_top_loop0.body
  kp_run

theorem kp_given_reads_top_loop0 {h0 : eval.heap.Heap} {p : ir.program.Program} {a : ir.annotations.Annotations} {t : eval.context.Tables} {v : alloc.vec.Vec eval.request.ReqVal} {v1 : alloc.vec.Vec (Std.Usize × Std.Usize)} {v2 : alloc.vec.Vec Std.Usize} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {i : Std.Usize} {i1 : Std.Usize} {i2 : Std.Usize} {i3 : Std.Usize} {e : ir.syntax.Elem} {items : alloc.vec.Vec Std.Usize} {e1 : ir.syntax.Elem} {i4 : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.given.reads_top_loop0 p a t v v1 v2 heap memo i i1 i2 i3 e items e1 i4) := by
  unfold eval.given.reads_top_loop0
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1⟩ hs
  dsimp only at hs ⊢
  exact kp_given_reads_top_loop0_body hs


theorem kp_given_rows_list_loop_body {h0 : eval.heap.Heap} {definition : Std.Usize} {n : Std.Usize} {list_path : Std.Usize} {heap : eval.heap.Heap} {thunks : alloc.vec.Vec Std.Usize} {j : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => Kp h0 y.1))
      (eval.given.rows_list_loop.body definition n list_path heap thunks j) := by
  unfold eval.given.rows_list_loop.body
  kp_run

theorem kp_given_rows_list_loop {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {definition : Std.Usize} {n : Std.Usize} {list_path : Std.Usize} {thunks : alloc.vec.Vec Std.Usize} {j : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.1)
      (eval.given.rows_list_loop heap definition n list_path thunks j) := by
  unfold eval.given.rows_list_loop
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1, s2⟩ hs
  dsimp only at hs ⊢
  exact kp_given_rows_list_loop_body hs


theorem kp_given_rows_list {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {s : eval.given.Sup} {definition : Std.Usize} {n : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.given.rows_list heap s definition n) := by
  unfold eval.given.rows_list
  kp_run


theorem kp_given_reads_top {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {s : eval.given.Sup} {id : Std.Usize} {cursor : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.given.reads_top ctx heap memo s id cursor) := by
  unfold eval.given.reads_top
  kp_run


theorem kp_given_step_given {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {l : Std.Usize} {fallback : Option Std.Usize} {cursor : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.given.step_given ctx heap memo place l fallback cursor) := by
  unfold eval.given.step_given
  kp_run


/-! ## Tables with keys -/

/-- `intern_table` keeps the indexes, or gives a table that is a cell made in it: it pushes an index
only when the table is the cell that `Heap::intern` added (`table = made`). -/
theorem kp_keyed_intern_table {h0 heap : eval.heap.Heap} {rows : Slice eval.heap.Row}
    {vs : Slice Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2 ∨ h0.cells.val.length ≤ z.1.val)
      (eval.keyed.intern_table heap rows vs) := by
  unfold eval.keyed.intern_table
  apply okP_bind
  rintro ⟨t, h1⟩ ha
  have h1k := kp_heap_Heap_intern hk _ ha
  simp only [uncurry_eta]
  dsimp only at h1k ⊢
  split
  · rename_i heq
    refine okP_mono (P := fun z => z.1 = t) (by kp_run) ?_
    intro z hz
    right
    rw [hz, heq, alloc.vec.Vec.len_val]
    exact hk.2
  · exact okP_ok (Or.inl h1k)

macro_rules | `(tactic| kp_leaf) => `(tactic|
  (obtain hh | hh := ‹Kp _ _ ∨ _ ≤ _›) <;> first | exact Or.inl hh | exact Or.inr ⟨_, rfl, hh⟩)

theorem kp_keyed_key_place {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {«instance» : Std.Usize} {m : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.keyed.key_place ctx heap «instance» m) := by
  unfold eval.keyed.key_place
  kp_run


theorem kp_outcomes_raise_all_loop_body {h0 : eval.heap.Heap} {p : ir.program.Program} {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request} {frame : Std.Usize} {requirements : Slice eval.heap.Requirement} {heap : eval.heap.Heap} {sources : alloc.vec.Vec Std.Usize} {i : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => Kp h0 y.1))
      (eval.outcomes.raise_all_loop.body p a t r frame requirements heap sources i) := by
  unfold eval.outcomes.raise_all_loop.body
  kp_run

theorem kp_outcomes_raise_all_loop {h0 : eval.heap.Heap} {p : ir.program.Program} {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request} {heap : eval.heap.Heap} {frame : Std.Usize} {requirements : Slice eval.heap.Requirement} {sources : alloc.vec.Vec Std.Usize} {i : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.1)
      (eval.outcomes.raise_all_loop p a t r heap frame requirements sources i) := by
  unfold eval.outcomes.raise_all_loop
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1, s2⟩ hs
  dsimp only at hs ⊢
  exact kp_outcomes_raise_all_loop_body hs


theorem kp_outcomes_raise_all {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {frame : Std.Usize} {requirements : Slice eval.heap.Requirement} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.outcomes.raise_all ctx heap frame requirements) := by
  unfold eval.outcomes.raise_all
  kp_run


theorem kp_keyed_keyed_rows {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {frame : Std.Usize} {index : Bool} {rows : alloc.vec.Vec eval.heap.Row} {vs : Slice Std.Usize}
    (hk : Kp h0 heap) :
    OkP (fun z => KpO h0 z.1 z.2) (eval.keyed.keyed_rows ctx heap frame index rows vs) := by
  unfold eval.keyed.keyed_rows
  kp_run


theorem kp_keyed_keyed_out {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {frame : Std.Usize} {index : Bool} {vs : Slice Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => KpO h0 z.1 z.2) (eval.keyed.keyed_out ctx heap frame index vs) := by
  unfold eval.keyed.keyed_out
  kp_run

macro_rules | `(tactic| kp_leaf) => `(tactic|
  (obtain hh | ⟨v, hv, hle⟩ := ‹KpO _ _ _›) <;>
    first | exact Or.inl hh | (cases hv; exact Or.inr ⟨_, _, rfl, hle⟩))

theorem kp_keyed_lookup_out {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {frame : Std.Usize} {vs : Slice Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.keyed.lookup_out ctx heap frame vs) := by
  unfold eval.keyed.lookup_out
  kp_run


theorem kp_lists_append_out_loop0_body {h0 : eval.heap.Heap} {vs : Slice Std.Usize} {m : Std.Usize} {heap : eval.heap.Heap} {thunks : alloc.vec.Vec Std.Usize} {i : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => Kp h0 y.1))
      (eval.lists.append_out_loop0.body vs m heap thunks i) := by
  unfold eval.lists.append_out_loop0.body
  kp_run

theorem kp_lists_append_out_loop0 {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {vs : Slice Std.Usize} {m : Std.Usize} {thunks : alloc.vec.Vec Std.Usize} {i : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.1)
      (eval.lists.append_out_loop0 heap vs m thunks i) := by
  unfold eval.lists.append_out_loop0
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1, s2⟩ hs
  dsimp only at hs ⊢
  exact kp_lists_append_out_loop0_body hs


theorem kp_lists_append_out_loop1_body {h0 : eval.heap.Heap} {vs : Slice Std.Usize} {n : Std.Usize} {heap : eval.heap.Heap} {thunks : alloc.vec.Vec Std.Usize} {j : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => Kp h0 y.1))
      (eval.lists.append_out_loop1.body vs n heap thunks j) := by
  unfold eval.lists.append_out_loop1.body
  kp_run

theorem kp_lists_append_out_loop1 {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {vs : Slice Std.Usize} {n : Std.Usize} {thunks : alloc.vec.Vec Std.Usize} {j : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.1)
      (eval.lists.append_out_loop1 heap vs n thunks j) := by
  unfold eval.lists.append_out_loop1
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1, s2⟩ hs
  dsimp only at hs ⊢
  exact kp_lists_append_out_loop1_body hs


theorem kp_lists_append_out {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {vs : Slice Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.lists.append_out heap vs) := by
  unfold eval.lists.append_out
  kp_run


theorem kp_lists_fold_out_loop_body {h0 : eval.heap.Heap} {p : ir.program.Program} {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request} {heap : eval.heap.Heap} {frame : Std.Usize} {op : ir.syntax.Op} {acc : Std.Usize} {vs : Slice Std.Usize} {made : Option primitives.Operand} {i : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun _ => True) (fun y => Kp h0 y.2))
      (eval.lists.fold_out_loop.body p a t r heap frame op acc vs made i) := by
  unfold eval.lists.fold_out_loop.body
  kp_run

theorem kp_lists_fold_out_loop {h0 : eval.heap.Heap} {p : ir.program.Program} {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request} {heap : eval.heap.Heap} {frame : Std.Usize} {op : ir.syntax.Op} {acc : Std.Usize} {vs : Slice Std.Usize} {made : Option primitives.Operand} {i : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.lists.fold_out_loop p a t r heap frame op acc vs made i) := by
  unfold eval.lists.fold_out_loop
  refine okP_loop (I := fun _ => True) ?_ trivial
  rintro ⟨s0, s1⟩ -
  exact kp_lists_fold_out_loop_body hk


theorem kp_lists_fold_out {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {frame : Std.Usize} {op : ir.syntax.Op} {acc : Std.Usize} {vs : Slice Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.lists.fold_out ctx heap frame op acc vs) := by
  unfold eval.lists.fold_out
  kp_run


theorem kp_lists_member_out {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {vs : Slice Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.lists.member_out heap vs) := by
  unfold eval.lists.member_out
  kp_run


theorem kp_lists_product_out {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {frame : Std.Usize} {vs : Slice Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.lists.product_out ctx heap frame vs) := by
  unfold eval.lists.product_out
  kp_run


theorem kp_lists_zero_of {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {ty : ir.syntax.Elem} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.lists.zero_of heap ty) := by
  unfold eval.lists.zero_of
  kp_run


theorem kp_lists_sum_out {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {frame : Std.Usize} {ty : ir.syntax.Elem} {vs : Slice Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.lists.sum_out ctx heap frame ty vs) := by
  unfold eval.lists.sum_out
  kp_run


theorem kp_lists_top_out {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {frame : Std.Usize} {vs : Slice Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.lists.top_out ctx heap frame vs) := by
  unfold eval.lists.top_out
  kp_run


theorem kp_outcomes_junction {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {absorbing : Bool} {os : Slice eval.outcome.Outcome} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.outcomes.junction heap absorbing os) := by
  unfold eval.outcomes.junction
  kp_run


theorem kp_reads_element_place {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {operator : Std.Usize} {frame : Std.Usize} {thunk : Std.Usize} {j : Std.Usize} {expr : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.reads.element_place heap operator frame thunk j expr) := by
  unfold eval.reads.element_place
  kp_run


theorem kp_steps_step_self {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {place : eval.outcome.Place} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps.step_self heap place) := by
  unfold eval.steps.step_self
  kp_run


theorem kp_steps_step_name {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {l : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps.step_name ctx heap memo place l true) := by
  unfold eval.steps.step_name
  kp_run


theorem kp_steps_step_project {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {e : Std.Usize} {l : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps.step_project ctx heap memo place e l) := by
  unfold eval.steps.step_project
  kp_run


theorem kp_steps_step_apply_loop0_body {h0 : eval.heap.Heap} {positions : alloc.vec.Vec Std.Usize} {heap : eval.heap.Heap} {path : Std.Usize} {k : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => Kp h0 y.1))
      (eval.steps.step_apply_loop0.body positions heap path k) := by
  unfold eval.steps.step_apply_loop0.body
  kp_run

theorem kp_steps_step_apply_loop0 {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {path : Std.Usize} {positions : alloc.vec.Vec Std.Usize} {k : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.1)
      (eval.steps.step_apply_loop0 heap path positions k) := by
  unfold eval.steps.step_apply_loop0
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1, s2⟩ hs
  dsimp only at hs ⊢
  exact kp_steps_step_apply_loop0_body hs


theorem kp_steps_step_apply_loop1_body {h0 : eval.heap.Heap} {i : Std.Usize} {args : Slice ir.program.Argument} {heap : eval.heap.Heap} {arguments : alloc.vec.Vec eval.heap.Arg} {a : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => Kp h0 y.1))
      (eval.steps.step_apply_loop1.body i args heap arguments a) := by
  unfold eval.steps.step_apply_loop1.body
  kp_run

theorem kp_steps_step_apply_loop1 {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {i : Std.Usize} {args : Slice ir.program.Argument} {arguments : alloc.vec.Vec eval.heap.Arg} {a : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.1)
      (eval.steps.step_apply_loop1 heap i args arguments a) := by
  unfold eval.steps.step_apply_loop1
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1, s2⟩ hs
  dsimp only at hs ⊢
  exact kp_steps_step_apply_loop1_body hs


theorem kp_steps_step_apply {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {place : eval.outcome.Place} {f : Std.Usize} {n : Std.Usize} {args : Slice ir.program.Argument} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps.step_apply heap place f n args) := by
  unfold eval.steps.step_apply
  kp_run


theorem kp_units_unit_out {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {frame : Std.Usize} {exponents : Slice Std.I64} {dimension : Slice (Std.Usize × Std.I64)} {vs : Slice Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.units.unit_out ctx heap frame exponents dimension vs) := by
  unfold eval.units.unit_out
  kp_run


theorem kp_steps_step_unit {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {factors : Slice ir.program.Factor} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps.step_unit ctx heap memo place factors) := by
  unfold eval.steps.step_unit
  kp_run


theorem kp_steps_step_prim {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {op : ir.syntax.Op} {es : Slice Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps.step_prim ctx heap memo place op es true) := by
  unfold eval.steps.step_prim eval.steps.strict_prim
  kp_run


theorem kp_steps_step_strict {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {kind : eval.steps.StrictKind} {es : Slice Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps.step_strict heap memo place kind es) := by
  unfold eval.steps.step_strict
  kp_run


theorem kp_steps_step_junction {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {absorbing : Bool} {es : Slice Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps.step_junction heap memo place absorbing es) := by
  unfold eval.steps.step_junction
  kp_run


theorem kp_steps_junction_at {h0 heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {place : eval.outcome.Place} {absorbing : Bool} {es : Slice Std.Usize} {cursor : Std.Usize}
    (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps.junction_at heap memo place absorbing es cursor) := by
  unfold eval.steps.junction_at
  kp_run

theorem kp_steps_step_violate {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {goal : Std.Usize} {es : Slice Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps.step_violate ctx heap memo place goal es) := by
  unfold eval.steps.step_violate
  kp_run


theorem kp_steps_step_list_loop_body {h0 : eval.heap.Heap} {place : eval.outcome.Place} {es : Slice Std.Usize} {heap : eval.heap.Heap} {thunks : alloc.vec.Vec Std.Usize} {i : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => Kp h0 y.1))
      (eval.steps.step_list_loop.body place es heap thunks i) := by
  unfold eval.steps.step_list_loop.body
  kp_run

theorem kp_steps_step_list_loop {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {place : eval.outcome.Place} {es : Slice Std.Usize} {thunks : alloc.vec.Vec Std.Usize} {i : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.1)
      (eval.steps.step_list_loop heap place es thunks i) := by
  unfold eval.steps.step_list_loop
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1, s2⟩ hs
  dsimp only at hs ⊢
  exact kp_steps_step_list_loop_body hs


theorem kp_steps_step_list {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {place : eval.outcome.Place} {es : Slice Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps.step_list heap place es) := by
  unfold eval.steps.step_list
  kp_run


theorem kp_steps_lists_step_append {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {a : Std.Usize} {b : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps_lists.step_append heap memo place a b) := by
  unfold eval.steps_lists.step_append
  kp_run


theorem kp_steps_lists_list_operand {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {frame : Std.Usize} {l : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps_lists.list_operand heap memo frame l) := by
  unfold eval.steps_lists.list_operand
  kp_run


theorem kp_steps_lists_step_map_loop_body {h0 : eval.heap.Heap} {i : Std.Usize} {i1 : Std.Usize} {body : Std.Usize} {v : Std.Usize} {n : Std.Usize} {heap : eval.heap.Heap} {thunks : alloc.vec.Vec Std.Usize} {j : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => Kp h0 y.1))
      (eval.steps_lists.step_map_loop.body i i1 body v n heap thunks j) := by
  unfold eval.steps_lists.step_map_loop.body
  kp_run

theorem kp_steps_lists_step_map_loop {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {i : Std.Usize} {i1 : Std.Usize} {body : Std.Usize} {v : Std.Usize} {n : Std.Usize} {thunks : alloc.vec.Vec Std.Usize} {j : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.1)
      (eval.steps_lists.step_map_loop heap i i1 body v n thunks j) := by
  unfold eval.steps_lists.step_map_loop
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1, s2⟩ hs
  dsimp only at hs ⊢
  exact kp_steps_lists_step_map_loop_body hs


theorem kp_steps_lists_step_map {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {l : Std.Usize} {body : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps_lists.step_map heap memo place l body) := by
  unfold eval.steps_lists.step_map
  kp_run


theorem kp_steps_lists_first_missing_loop_body {h0 : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {list : eval.steps_lists.ListAt} {expr : Std.Usize} {heap : eval.heap.Heap} {k : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => Kp h0 y.2))
      (eval.steps_lists.first_missing_loop.body memo place list expr heap k) := by
  unfold eval.steps_lists.first_missing_loop.body
  kp_run

theorem kp_steps_lists_first_missing_loop {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {list : eval.steps_lists.ListAt} {expr : Std.Usize} {k : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps_lists.first_missing_loop heap memo place list expr k) := by
  unfold eval.steps_lists.first_missing_loop
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1⟩ hs
  dsimp only at hs ⊢
  exact kp_steps_lists_first_missing_loop_body hs


theorem kp_steps_lists_first_missing {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {list : eval.steps_lists.ListAt} {expr : Std.Usize} {cursor : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps_lists.first_missing heap memo place list expr cursor) := by
  unfold eval.steps_lists.first_missing
  kp_run


theorem kp_steps_lists_element_reads_loop_body {h0 : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {v : Std.Usize} {n : Std.Usize} {expr : Std.Usize} {heap : eval.heap.Heap} {ts : alloc.vec.Vec Std.Usize} {places : alloc.vec.Vec eval.outcome.Place} {os : alloc.vec.Vec eval.outcome.Outcome} {k : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => Kp h0 y.1))
      (eval.steps_lists.element_reads_loop.body memo place v n expr heap ts places os k) := by
  unfold eval.steps_lists.element_reads_loop.body
  kp_run

theorem kp_steps_lists_element_reads_loop {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {v : Std.Usize} {n : Std.Usize} {expr : Std.Usize} {ts : alloc.vec.Vec Std.Usize} {places : alloc.vec.Vec eval.outcome.Place} {os : alloc.vec.Vec eval.outcome.Outcome} {k : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.1)
      (eval.steps_lists.element_reads_loop heap memo place v n expr ts places os k) := by
  unfold eval.steps_lists.element_reads_loop
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1, s2, s3, s4⟩ hs
  dsimp only at hs ⊢
  exact kp_steps_lists_element_reads_loop_body hs


theorem kp_steps_lists_element_reads {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {v : Std.Usize} {n : Std.Usize} {expr : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps_lists.element_reads heap memo place v n expr) := by
  unfold eval.steps_lists.element_reads
  kp_run


theorem kp_steps_lists_step_elementwise {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {body : eval.steps_lists.Body} {kind : eval.steps_lists.Kind} {cursor : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps_lists.step_elementwise ctx heap memo place body kind cursor) := by
  unfold eval.steps_lists.step_elementwise
  kp_run


theorem kp_steps_lists_find_reads_loop_body {h0 : eval.heap.Heap} {place : eval.outcome.Place} {v : Std.Usize} {n : Std.Usize} {cond : Std.Usize} {heap : eval.heap.Heap} {reads : alloc.vec.Vec eval.outcome.Place} {k : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => Kp h0 y.2))
      (eval.steps_lists.find_reads_loop.body place v n cond heap reads k) := by
  unfold eval.steps_lists.find_reads_loop.body
  kp_run

theorem kp_steps_lists_find_reads_loop {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {place : eval.outcome.Place} {v : Std.Usize} {n : Std.Usize} {cond : Std.Usize} {reads : alloc.vec.Vec eval.outcome.Place} {k : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps_lists.find_reads_loop heap place v n cond reads k) := by
  unfold eval.steps_lists.find_reads_loop
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1, s2⟩ hs
  dsimp only at hs ⊢
  exact kp_steps_lists_find_reads_loop_body hs


theorem kp_steps_lists_find_reads {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {place : eval.outcome.Place} {p : eval.outcome.Place} {v : Std.Usize} {n : Std.Usize} {cond : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps_lists.find_reads heap place p v n cond) := by
  unfold eval.steps_lists.find_reads
  kp_run


theorem kp_steps_lists_step_find_loop0_body {h0 : eval.heap.Heap} {p : ir.program.Program} {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request} {memo : eval.outcome.Memo} {i : Std.Usize} {i1 : Std.Usize} {cond : Std.Usize} {p1 : eval.outcome.Place} {v : Std.Usize} {n : Std.Usize} {stop : eval.steps_lists.FindStop} {heap : eval.heap.Heap} {k : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.2.1) (fun y => Kp h0 y.2))
      (eval.steps_lists.step_find_loop0.body p a t r memo i i1 cond p1 v n stop heap k) := by
  unfold eval.steps_lists.step_find_loop0.body
  kp_run

theorem kp_steps_lists_step_find_loop0 {h0 : eval.heap.Heap} {stop : eval.steps_lists.FindStop} {p : ir.program.Program} {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {i : Std.Usize} {i1 : Std.Usize} {cond : Std.Usize} {p1 : eval.outcome.Place} {v : Std.Usize} {n : Std.Usize} {k : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps_lists.step_find_loop0 stop p a t r heap memo i i1 cond p1 v n k) := by
  unfold eval.steps_lists.step_find_loop0
  refine okP_loop (I := fun s => Kp h0 s.2.1) ?_ hk
  rintro ⟨s0, s1, s2⟩ hs
  dsimp only at hs ⊢
  exact kp_steps_lists_step_find_loop0_body hs


theorem kp_steps_lists_step_find {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {l : Std.Usize} {cond : Std.Usize} {cursor : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps_lists.step_find ctx heap memo place l cond cursor) := by
  unfold eval.steps_lists.step_find
  kp_run


theorem kp_steps_lists_junction_stop_loop_body {h0 : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {list : eval.steps_lists.ListAt} {body : eval.steps_lists.Body} {absorbing : Bool} {heap : eval.heap.Heap} {k : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => Kp h0 y.2))
      (eval.steps_lists.junction_stop_loop.body memo place list body absorbing heap k) := by
  unfold eval.steps_lists.junction_stop_loop.body
  kp_run

theorem kp_steps_lists_junction_stop_loop {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {list : eval.steps_lists.ListAt} {body : eval.steps_lists.Body} {absorbing : Bool} {k : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps_lists.junction_stop_loop heap memo place list body absorbing k) := by
  unfold eval.steps_lists.junction_stop_loop
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1⟩ hs
  dsimp only at hs ⊢
  exact kp_steps_lists_junction_stop_loop_body hs


theorem kp_steps_lists_junction_stop {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {list : eval.steps_lists.ListAt} {body : eval.steps_lists.Body} {absorbing : Bool} {cursor : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps_lists.junction_stop heap memo place list body absorbing cursor) := by
  unfold eval.steps_lists.junction_stop
  kp_run


theorem kp_steps_lists_step_quantifier {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {body : eval.steps_lists.Body} {absorbing : Bool} {cursor : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps_lists.step_quantifier heap memo place body absorbing cursor) := by
  unfold eval.steps_lists.step_quantifier
  kp_run


theorem kp_steps_lists_step_top {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {l : Std.Usize} {n : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps_lists.step_top ctx heap memo place l n) := by
  unfold eval.steps_lists.step_top
  kp_run


theorem kp_steps_lists_step_end {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {l : Std.Usize} {first : Bool} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps_lists.step_end ctx heap memo place l first) := by
  unfold eval.steps_lists.step_end
  kp_run


theorem kp_steps_lists_key_read_loop_body {h0 : eval.heap.Heap} {p : ir.program.Program} {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request} {memo : eval.outcome.Memo} {«instance» : Std.Usize} {n : Std.Usize} {heap : eval.heap.Heap} {places : alloc.vec.Vec eval.outcome.Place} {outcomes : alloc.vec.Vec eval.outcome.Outcome} {m : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => Kp h0 y.2))
      (eval.steps_lists.key_read_loop.body p a t r memo «instance» n heap places outcomes m) := by
  unfold eval.steps_lists.key_read_loop.body
  kp_run

theorem kp_steps_lists_key_read_loop {h0 : eval.heap.Heap} {p : ir.program.Program} {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {«instance» : Std.Usize} {n : Std.Usize} {places : alloc.vec.Vec eval.outcome.Place} {outcomes : alloc.vec.Vec eval.outcome.Outcome} {m : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps_lists.key_read_loop p a t r heap memo «instance» n places outcomes m) := by
  unfold eval.steps_lists.key_read_loop
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1, s2, s3⟩ hs
  dsimp only at hs ⊢
  exact kp_steps_lists_key_read_loop_body hs


theorem kp_steps_lists_key_read {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {«instance» : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps_lists.key_read ctx heap memo «instance») := by
  unfold eval.steps_lists.key_read
  kp_run


theorem kp_steps_lists_element_read {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {v : Std.Usize} {k : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps_lists.element_read ctx heap memo v k) := by
  unfold eval.steps_lists.element_read
  kp_run


theorem kp_steps_lists_step_keyed_loop0_loop0_body {h0 : eval.heap.Heap} {p : ir.program.Program} {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request} {memo : eval.outcome.Memo} {v : Std.Usize} {n : Std.Usize} {heap : eval.heap.Heap} {reads : alloc.vec.Vec eval.outcome.Place} {items : alloc.vec.Vec eval.steps_lists.Item} {i : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => Kp h0 y.1))
      (eval.steps_lists.step_keyed_loop0_loop0.body p a t r memo v n heap reads items i) := by
  unfold eval.steps_lists.step_keyed_loop0_loop0.body
  kp_run

theorem kp_steps_lists_step_keyed_loop0_loop0 {h0 : eval.heap.Heap} {p : ir.program.Program} {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {v : Std.Usize} {n : Std.Usize} {reads : alloc.vec.Vec eval.outcome.Place} {items : alloc.vec.Vec eval.steps_lists.Item} {i : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.1)
      (eval.steps_lists.step_keyed_loop0_loop0 p a t r heap memo v n reads items i) := by
  unfold eval.steps_lists.step_keyed_loop0_loop0
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1, s2, s3⟩ hs
  dsimp only at hs ⊢
  exact kp_steps_lists_step_keyed_loop0_loop0_body hs


theorem kp_steps_lists_item_outcomes_loop0_body {h0 : eval.heap.Heap} {items : Slice eval.steps_lists.Item} {heap : eval.heap.Heap} {os : alloc.vec.Vec eval.outcome.Outcome} {i : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => Kp h0 y.2))
      (eval.steps_lists.item_outcomes_loop0.body items heap os i) := by
  unfold eval.steps_lists.item_outcomes_loop0.body
  kp_run

theorem kp_steps_lists_item_outcomes_loop0 {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {items : Slice eval.steps_lists.Item} {os : alloc.vec.Vec eval.outcome.Outcome} {i : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps_lists.item_outcomes_loop0 heap items os i) := by
  unfold eval.steps_lists.item_outcomes_loop0
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1, s2⟩ hs
  dsimp only at hs ⊢
  exact kp_steps_lists_item_outcomes_loop0_body hs


theorem kp_steps_lists_item_outcomes {h0 : eval.heap.Heap} {heap : eval.heap.Heap} {items : Slice eval.steps_lists.Item} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps_lists.item_outcomes heap items) := by
  unfold eval.steps_lists.item_outcomes
  kp_run


theorem kp_steps_lists_step_keyed_loop0_body {h0 : eval.heap.Heap} {p : ir.program.Program}
    {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request}
    {memo : eval.outcome.Memo} {i : Std.Usize} {index : Bool} {p1 : eval.outcome.Place}
    {v : Std.Usize} {n : Std.Usize} {heap : eval.heap.Heap} {i1 : Std.Usize} (hk : Kp h0 heap) :
    OkP (CF (fun x' => Kp h0 x'.1) (fun y => KpS h0 y.1 y.2))
      (eval.steps_lists.step_keyed_loop0.body p a t r memo i index p1 v n heap i1) := by
  unfold eval.steps_lists.step_keyed_loop0.body
  kp_run

theorem kp_steps_lists_step_keyed_loop0 {h0 : eval.heap.Heap} {p : ir.program.Program}
    {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request}
    {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {i : Std.Usize} {index : Bool}
    {p1 : eval.outcome.Place} {v : Std.Usize} {n : Std.Usize} {i1 : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => KpS h0 z.1 z.2)
      (eval.steps_lists.step_keyed_loop0 p a t r heap memo i index p1 v n i1) := by
  unfold eval.steps_lists.step_keyed_loop0
  refine okP_loop (I := fun s => Kp h0 s.1) ?_ hk
  rintro ⟨s0, s1⟩ hs
  dsimp only at hs ⊢
  exact kp_steps_lists_step_keyed_loop0_body hs


theorem kp_steps_lists_step_keyed {h0 : eval.heap.Heap} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {l : Std.Usize}
    {index : Bool} {cursor : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => KpS h0 z.1 z.2)
      (eval.steps_lists.step_keyed ctx heap memo place l index cursor) := by
  unfold eval.steps_lists.step_keyed
  kp_run


theorem kp_steps_lists_step_lookup {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {t : Std.Usize} {ks : Slice Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps_lists.step_lookup ctx heap memo place t ks) := by
  unfold eval.steps_lists.step_lookup
  kp_run


/-! ## The rule of a place -/

theorem kp_steps_lists_step_list_operator {h0 : eval.heap.Heap} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place}
    {cursor : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => KpS h0 z.1 z.2)
      (eval.steps_lists.step_list_operator ctx heap memo place cursor) := by
  unfold eval.steps_lists.step_list_operator
  kp_run


theorem kp_units_size_out {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {frame : Std.Usize} {measure : Std.Usize} {unit : Std.Usize} {outcome : eval.outcome.Outcome} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.units.size_out ctx heap frame measure unit outcome) := by
  unfold eval.units.size_out
  kp_run


theorem kp_steps_step_size_of {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place} {m : Std.Usize} {u : Std.Usize} (hk : Kp h0 heap) :
    OkP (fun z => Kp h0 z.2)
      (eval.steps.step_size_of ctx heap memo place m u) := by
  unfold eval.steps.step_size_of
  kp_run


theorem kp_steps_step {h0 : eval.heap.Heap} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {place : eval.outcome.Place} {cursor : Std.Usize}
    (hk : Kp h0 heap) :
    OkP (fun z => KpS h0 z.1 z.2) (eval.steps.step ctx heap memo place cursor) := by
  unfold eval.steps.step eval.steps.step_with_reads
  kp_run

/-- THE INDEXES THAT A RULE ADDS: the rule of a place leaves `lookups` as it is, unless it is done
with a table that is a cell not in the heap it was given. -/
theorem step_lookups {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap}
    {memo : eval.outcome.Memo} {place : eval.outcome.Place} {cursor : Std.Usize}
    {s : eval.outcome.Stepped}
    (H : eval.steps.step ctx heap memo place cursor = ok (s, heap')) :
    heap'.lookups = heap.lookups ∨ ∃ (rs : alloc.vec.Vec eval.outcome.Place) (v : Usize),
      s = .Done rs (.Val v) ∧ heap.cells.val.length ≤ v.val := by
  rcases kp_steps_step (Kp.refl heap) _ H with h | h
  · exact Or.inl h.1
  · exact Or.inr h


end Lemma.Bytes.Lk
