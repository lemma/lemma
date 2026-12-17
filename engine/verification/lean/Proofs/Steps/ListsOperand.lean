module
public import Proofs.Steps.ListsMemo
public import Proofs.Steps.ListsElement

/-! The room that the rules of the list operators need, and the list operand of a rule. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir


/-- The scan allowance includes the second traversal that recovers a find's reads. -/
structure ListRoom (heap : eval.heap.Heap) : Prop where
  slack : heap.cells.val.length + 3 * 2 ^ 30 + 64 ≤ Usize.max
  small : CellsSmall heap
  traversal : ∀ {nodes : List ir.program.Node} {v : Nat} {x : Value} {ts : List Ir.Thunk},
    ValueRep nodes heap v x → x.asList? = some ts →
    heap.cells.val.length + 6 * ts.length + 16 ≤ Usize.max

theorem small_keyed_len {heap : eval.heap.Heap} (h : CellsSmall heap) {i : Nat}
    {s : eval.heap.Span} {v : eval.heap.Span} (hi : heap.cells.val[i]? = some (.Keyed s v)) :
    s.len.val ≤ 2 ^ 30 :=
  (h _ (List.mem_of_getElem? hi)).1

theorem small_list_len {heap : eval.heap.Heap} (h : CellsSmall heap) {i : Nat}
    {s : eval.heap.Span} (hi : heap.cells.val[i]? = some (.List s)) :
    s.len.val ≤ 2 ^ 30 :=
  h _ (List.mem_of_getElem? hi)

/-- List and table lengths are the lengths of their represented spans. -/
theorem asList_len_of_spans {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {n : Nat}
    (lists : ∀ (i : Nat) s, heap.cells.val[i]? = some (.List s) → SpanIn heap.ids.val s → s.len.val ≤ n)
    (tables : ∀ (i : Nat) s v, heap.cells.val[i]? = some (.Keyed s v) → SpanIn heap.rows.val s → s.len.val ≤ n)
    {v : Nat} {x : Value} (hx : ValueRep nodes heap v x)
    {ts : List Ir.Thunk} (hts : x.asList? = some ts) : ts.length ≤ n := by
  cases hx
  case bool => simp [Value.asList?] at hts
  case num | radical | pair => simp [Value.asList?] at hts
  case amt => simp [Value.asList?] at hts
  case text => simp [Value.asList?] at hts
  case range => simp [Value.asList?] at hts
  case inst => simp [Value.asList?] at hts
  case list s ts' hs ht hc =>
    simp only [Value.asList?, Option.some.injEq] at hts
    subst hts
    have := ht.length_eq
    rw [HeapSpec.spanIds_length hs] at this
    have := lists _ _ hc hs
    omega
  case keyed s v rl hs hv hr hc =>
    simp only [Value.asList?, Option.some.injEq] at hts
    subst hts
    have := rowsRep_length _ rl hr
    rw [HeapSpec.spanOf_length hs] at this
    have := tables _ _ _ hc hs
    simp only [List.length_map]
    omega

theorem asList_len_of_small {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (h : CellsSmall heap) {v : Nat} {x : Value} (hx : ValueRep nodes heap v x)
    {ts : List Ir.Thunk} (hts : x.asList? = some ts) : ts.length ≤ 2 ^ 30 :=
  asList_len_of_spans (fun _ _ hc _ => small_list_len h hc)
    (fun _ _ _ hc _ => small_keyed_len h hc) hx hts

theorem ListRoom.asList_len {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (h : ListRoom heap) {v : Nat} {x : Value} (hx : ValueRep nodes heap v x)
    {ts : List Ir.Thunk} (hts : x.asList? = some ts) : ts.length ≤ 2 ^ 30 :=
  asList_len_of_small h.small hx hts

theorem ListRoom.of_limit {heap : eval.heap.Heap} {n : Nat} (small : CellsSmall heap)
    (limit : ∀ {nodes : List ir.program.Node} {v : Nat} {x : Value} {ts : List Ir.Thunk},
      ValueRep nodes heap v x → x.asList? = some ts → ts.length ≤ n)
    (room : heap.cells.val.length + max (3 * 2 ^ 30 + 64) (6 * n + 16) ≤ Usize.max) :
    ListRoom heap := by
  refine ⟨by omega, small, ?_⟩
  intro nodes v x ts hx hts
  have := limit hx hts
  omega

/-- Even a four-byte item has fewer than 2^28 slots under the 32-bit growth bound. -/
theorem span_len_of_chunks {α : Type} {chunks : List (alloc.vec.Vec α)}
    (fit : ∀ chunk ∈ chunks, (2 * chunk.val.length + 4) * 4 ≤ 2 ^ 31 - 1)
    {s : eval.heap.Span} (hs : SpanIn chunks s) : s.len.val ≤ 2 ^ 28 := by
  obtain ⟨chunk, hc, hlen⟩ := hs
  have := fit chunk (List.mem_of_getElem? hc)
  omega

theorem ListRoom.of_chunks {heap : eval.heap.Heap}
    (room : heap.cells.val.length + 3 * 2 ^ 30 + 64 ≤ Usize.max) (small : CellsSmall heap)
    (ids : ∀ c ∈ heap.ids.val, (2 * c.val.length + 4) * 4 ≤ 2 ^ 31 - 1)
    (rows : ∀ c ∈ heap.rows.val, (2 * c.val.length + 4) * 4 ≤ 2 ^ 31 - 1) :
    ListRoom heap := by
  apply ListRoom.of_limit (n := 2 ^ 28) small _ (by omega)
  intro nodes v x ts hx hts
  exact asList_len_of_spans (fun _ _ _ hs => span_len_of_chunks ids hs)
    (fun _ _ _ _ hs => span_len_of_chunks rows hs) hx hts

theorem ListRoom.of_room {heap : eval.heap.Heap} (room : HeapRoom heap) (small : CellsSmall heap) :
    ListRoom heap :=
  .of_limit (n := 2 ^ 30) small (fun hx hts => asList_len_of_small small hx hts)
    (by unfold HeapRoom at room; omega)

theorem ListRoom.of_stepRoom {heap : eval.heap.Heap} (room : HeapStepRoom heap)
    (small : CellsSmall heap) : ListRoom heap := by
  rcases room with wide | ⟨slack, ids, rows, -⟩
  · exact .of_room wide small
  · exact .of_chunks slack small ids rows

theorem listRoom_of_env {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (h : StepEnv ctx heap c L memo es) :
    ListRoom heap := by
  have h1 : HeapStepRoom heap := h.2.2.2.2.2.2.2.1
  have h2 : CellsSmall heap := h.2.2.2.2.2.2.2.2
  exact .of_stepRoom h1 h2

theorem ListRoom.len {heap : eval.heap.Heap} (h : ListRoom heap) (k : Nat) (hk : k ≤ 3 * 2 ^ 30 + 63) :
    heap.cells.val.length + k < Usize.max := by
  have := h.1
  omega

theorem list_operand_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (memo : eval.outcome.Memo) (es : List Entry) (frame l : Usize) (Φ : Frame) (le : Expr)
    (hmemo : MemoReads nodes heap memo es) (hwf : WfHeap nodes heap)
    (hprog : WfExprs nodes) (hΦ : FrameRep nodes heap frame.val Φ)
    (hl : ExprRep nodes l.val le) (hroom : ListRoom heap) :
    (∃ v, Memo.ofEntries es ⟨Φ, le⟩ = some (.val v) ∧ v.asList? = none ∧
      ∃ e, eval.steps_lists.list_operand heap memo frame l = .fail e) ∨
    eval.steps_lists.list_operand heap memo frame l ⦃ r =>
      r.2 = heap ∧
      match Memo.ofEntries es ⟨Φ, le⟩, r.1 with
      | none, .Need p => PlaceRep nodes heap p ⟨Φ, le⟩
      | some (.violation ss hs), .Pass p o =>
        PlaceRep nodes heap p ⟨Φ, le⟩ ∧ OutcomeRep nodes heap o (.violation ss hs)
      | some (.val x), .Elements p v n =>
        PlaceRep nodes heap p ⟨Φ, le⟩ ∧ ValueRep nodes heap v.val x ∧
          ∃ ts, x.asList? = some ts ∧ n.val = ts.length ∧ ts.length ≤ 2 ^ 30
      | _, _ => False ⦄ := by
  have hp : PlaceRep nodes heap ⟨frame, l⟩ ⟨Φ, le⟩ := ⟨hΦ, hl⟩
  unfold eval.steps_lists.list_operand
  have hget := get_spec memo es hmemo hwf hprog ⟨frame, l⟩ ⟨Φ, le⟩ hp
  obtain ⟨o, ho, hpost⟩ := spec_imp_exists hget
  rw [ho]
  simp only [Std.bind_ok]
  cases o with
  | none =>
    right
    refine (spec_ok _).mpr ⟨rfl, ?_⟩
    cases hm : Memo.ofEntries es ⟨Φ, le⟩ with
    | none => exact hp
    | some _ => rw [hm] at hpost; exact absurd hpost id
  | some o1 =>
    cases o1 with
    | Val v =>
      cases hm : Memo.ofEntries es ⟨Φ, le⟩ with
      | none => rw [hm] at hpost; exact absurd hpost id
      | some om =>
        cases om with
        | violation ss hs => rw [hm] at hpost; cases hpost
        | val x =>
          rw [hm] at hpost
          cases hpost with
          | val hx =>
            have hlen := list_len_spec heap v x hx
            obtain ⟨o2, hr, hlm⟩ := spec_imp_exists hlen
            dsimp only
            rw [hr]
            simp only [Std.bind_ok]
            cases o2 with
            | none =>
              left
              cases hx' : x.asList? with
              | none => exact ⟨x, rfl, hx', .panic, by simp⟩
              | some _ => rw [hx'] at hlm; exact absurd hlm id
            | some n =>
              right
              refine (spec_ok _).mpr ⟨rfl, ?_⟩
              cases hx' : x.asList? with
              | none => rw [hx'] at hlm; exact absurd hlm id
              | some ts' =>
                rw [hx'] at hlm
                exact ⟨hp, hx, ts', hx', hlm, hroom.asList_len hx hx'⟩
    | Violation sources =>
      right
      dsimp only
      cases hm : Memo.ofEntries es ⟨Φ, le⟩ with
      | none => rw [hm] at hpost; exact absurd hpost id
      | some om =>
        cases om with
        | val x => rw [hm] at hpost; cases hpost
        | violation ss hs =>
          rw [hm] at hpost
          cases hpost with
          | violation hne hsr =>
            exact (spec_ok _).mpr ⟨rfl, hp, .violation hs hsr⟩


end Lemma.Link.Lists
