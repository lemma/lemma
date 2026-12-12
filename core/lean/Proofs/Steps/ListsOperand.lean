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
    {s : eval.heap.Span} {v : eval.heap.Span} (hi : heap.cells.val[i]? = some (.Keyed s v)) :
    s.len.val ≤ 2 ^ 30 :=
  (h.2 _ (List.mem_of_getElem? hi)).1

theorem ListRoom.list {heap : eval.heap.Heap} (h : ListRoom heap) {i : Nat}
    {s : eval.heap.Span} (hi : heap.cells.val[i]? = some (.List s)) :
    s.len.val ≤ 2 ^ 30 :=
  h.2 _ (List.mem_of_getElem? hi)

/-- A list or a table of a heap with room has at most `2^30` elements. -/
theorem ListRoom.asList_len {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (h : ListRoom heap) {v : Nat} {x : Value} (hx : ValueRep nodes heap v x)
    {ts : List Ir.Thunk} (hts : x.asList? = some ts) : ts.length ≤ 2 ^ 30 := by
  cases hx
  case bool => simp [Value.asList?] at hts
  case num => simp [Value.asList?] at hts
  case amt => simp [Value.asList?] at hts
  case text => simp [Value.asList?] at hts
  case range => simp [Value.asList?] at hts
  case inst => simp [Value.asList?] at hts
  case list s ts' hs ht hc =>
    simp only [Value.asList?, Option.some.injEq] at hts
    subst hts
    have := ht.length_eq
    rw [HeapSpec.spanIds_length hs] at this
    have := h.list hc
    omega
  case keyed s v rl hs hv hr hc =>
    simp only [Value.asList?, Option.some.injEq] at hts
    subst hts
    have := rowsRep_length _ rl hr
    rw [HeapSpec.spanOf_length hs] at this
    have := h.keyed hc
    simp only [List.length_map]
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
