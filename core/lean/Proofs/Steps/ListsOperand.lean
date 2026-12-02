module
public import Proofs.Steps.ListsMemo
public import Proofs.Steps.ListsElement

/-! Package S3: the room that the rules of the list operators need, and the list operand of a rule. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir


/-- The room that a rule of a list operator uses: `HeapRoom` (at least `2^40`, as `Usize.max` is) and
`CellsSmall`. -/
def ListRoom (heap : eval.heap.Heap) : Prop :=
  heap.cells.val.length + 2 ^ 40 ≤ Usize.max ∧ CellsSmall heap

theorem listRoom_of_env {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (h : StepEnv ctx heap c L memo es) :
    ListRoom heap := by
  have h1 : HeapRoom heap := h.2.2.2.2.2.2.2.1
  have h2 : CellsSmall heap := h.2.2.2.2.2.2.2.2
  exact ⟨by unfold HeapRoom at h1; omega, h2⟩

theorem ListRoom.len {heap : eval.heap.Heap} (h : ListRoom heap) (k : Nat) (hk : k ≤ 2 ^ 39) :
    heap.cells.val.length + k < Usize.max := by
  have := h.1
  omega

theorem ListRoom.keyed {heap : eval.heap.Heap} (h : ListRoom heap) {i : Nat}
    {rows : alloc.vec.Vec eval.heap.Row} (hi : heap.cells.val[i]? = some (.Keyed rows)) :
    rows.val.length ≤ 2 ^ 30 :=
  h.2 _ (List.mem_of_getElem? hi)

theorem ListRoom.list {heap : eval.heap.Heap} (h : ListRoom heap) {i : Nat}
    {v : alloc.vec.Vec Usize} (hi : heap.cells.val[i]? = some (.List v)) :
    v.val.length ≤ 2 ^ 30 :=
  h.2 _ (List.mem_of_getElem? hi)

theorem ListRoom.frame {heap : eval.heap.Heap} (h : ListRoom heap) {i : Nat} {j : Usize}
    {bs : alloc.vec.Vec eval.heap.Bind} {o : Option Usize}
    (hi : heap.cells.val[i]? = some (.Frame j bs o)) : bs.val.length ≤ heap.cells.val.length :=
  h.2 _ (List.mem_of_getElem? hi)

theorem outcome_copy {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    {v : alloc.vec.Vec Usize} {ss : List Source} (hs : ss ≠ [])
    (h : List.Forall₂ (SourceRep nodes cs) (ids v) ss) (w : alloc.vec.Vec Usize)
    (hw : w.val = v.val) : OutcomeRep nodes cs (.Violation w) (.violation ss hs) := by
  refine .violation hs ?_
  have : ids w = ids v := by simp [ids, hw]
  rw [this]; exact h

/-- A list or a table of a heap with room has at most `2^30` elements. -/
theorem ListRoom.asList_len {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (h : ListRoom heap) {v : Nat} {x : Value} (hx : ValueRep nodes heap.cells.val v x)
    {ts : List Ir.Thunk} (hts : x.asList? = some ts) : ts.length ≤ 2 ^ 30 := by
  cases hx
  case bool => simp [Value.asList?] at hts
  case num => simp [Value.asList?] at hts
  case amt => simp [Value.asList?] at hts
  case text => simp [Value.asList?] at hts
  case range => simp [Value.asList?] at hts
  case inst => simp [Value.asList?] at hts
  case list tv ts' ht hc =>
    simp only [Value.asList?, Option.some.injEq] at hts
    subst hts
    have := ht.length_eq
    simp only [ids, List.length_map] at this
    have := h.list hc
    omega
  case keyed rows rl hr hc =>
    simp only [Value.asList?, Option.some.injEq] at hts
    subst hts
    have := rowsRep_length rows.val rl hr
    have := h.keyed hc
    simp only [List.length_map]
    omega

theorem list_operand_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (memo : eval.outcome.Memo) (es : List Entry) (frame l : Usize) (Φ : Frame) (le : Expr)
    (hmemo : MemoRep nodes heap.cells.val memo es) (hwf : WfHeap nodes heap.cells.val)
    (hprog : WfExprs nodes) (hΦ : FrameRep nodes heap.cells.val frame.val Φ)
    (hl : ExprRep nodes l.val le) (hroom : ListRoom heap) :
    (∃ v, Memo.ofEntries es ⟨Φ, le⟩ = some (.val v) ∧ v.asList? = none ∧
      ∃ e, eval.steps_lists.list_operand heap memo frame l = .fail e) ∨
    eval.steps_lists.list_operand heap memo frame l ⦃ r =>
      r.2 = heap ∧
      match Memo.ofEntries es ⟨Φ, le⟩, r.1 with
      | none, .Need p => PlaceRep nodes heap.cells.val p ⟨Φ, le⟩
      | some (.violation ss hs), .Pass p o =>
        PlaceRep nodes heap.cells.val p ⟨Φ, le⟩ ∧ OutcomeRep nodes heap.cells.val o (.violation ss hs)
      | some (.val x), .Elements p v n =>
        PlaceRep nodes heap.cells.val p ⟨Φ, le⟩ ∧ ValueRep nodes heap.cells.val v.val x ∧
          ∃ ts, x.asList? = some ts ∧ n.val = ts.length ∧ ts.length ≤ 2 ^ 30
      | _, _ => False ⦄ := by
  have hp : PlaceRep nodes heap.cells.val ⟨frame, l⟩ ⟨Φ, le⟩ := ⟨hΦ, hl⟩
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
            step with copy_ids_spec as ⟨v, hv⟩
            exact ⟨hp, outcome_copy hs hsr v (by simpa [deref_val] using hv)⟩


end Lemma.Link.Lists
