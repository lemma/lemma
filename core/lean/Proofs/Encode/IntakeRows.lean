module
public import Proofs.Encode.IntakeKey

/-! `rows_made` against the clauses of `Ctx.Intake`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- Every row that a key passes through is of a list for which the request gives that many rows
(the second clause of `Ctx.Intake`, for one key). -/
def RowsMade (req : Key → Option ReqVal) (k : Key) : Prop :=
  ∀ q l j rest, k = q ++ [.label l, .position j] ++ rest →
    ∃ n, req (q ++ [.label l]) = some (.rows n) ∧ 1 ≤ j ∧ j ≤ n

/-- Extending a key adds only the row check at the new final pair. -/
theorem rowsMade_push (req : Key → Option ReqVal) (k : Key) (g : Segment) :
    RowsMade req (k ++ [g]) ↔ RowsMade req k ∧
      (∀ q l j, k = q ++ [.label l] → g = .position j →
        ∃ n, req k = some (.rows n) ∧ 1 ≤ j ∧ j ≤ n) := by
  constructor
  · intro h
    constructor
    · intro q l j rest eq
      exact h q l j (rest ++ [g]) (by rw [eq, List.append_assoc])
    · rintro q l j rfl rfl
      exact h q l j [] (by simp)
  · rintro ⟨prior, last⟩ q l j rest eq
    rcases List.eq_nil_or_concat' rest with rfl | ⟨r, x, rfl⟩
    · have h : k ++ [g] = (q ++ [.label l]) ++ [.position j] := by simpa using eq
      obtain ⟨hk, hg⟩ := List.append_inj' h (by simp)
      rw [← hk]
      exact last q l j hk (by simpa using hg)
    · rw [← List.append_assoc] at eq
      exact prior q l j r (List.append_inj' eq (by simp)).1

theorem rows_loop_spec {nodes : List ir.program.Node} (rq : eval.request.Request)
    (heap : eval.heap.Heap) (hw : WfHeap nodes heap) {req : Key → Option ReqVal}
    (hr : RequestRep heap rq req) (key : Usize) (k : Key) (hp : PathRep heap key.val k) :
    eval.intake.rows_made_loop key rq heap ⦃ r =>
      r.2 = (heap.cells, heap.ids, heap.words, heap.dims, heap.rows, heap.args, heap.enclosings,
        heap.types, heap.index, heap.lookups, heap.lookup_of) ∧ (r.1 = true ↔ RowsMade req k) ⦄ := by
  unfold eval.intake.rows_made_loop
  rw [loop.eq_1]
  cases hp with
  | nil he =>
    simp [eval.intake.rows_made_loop.body, given_index_cell heap key _ he, RowsMade]
  | @push _ before part baseKey g he hbefore hs =>
    have prev := rows_loop_spec rq heap hw hr before baseKey hbefore
    unfold eval.intake.rows_made_loop at prev
    rw [rowsMade_push]
    unfold eval.intake.rows_made_loop.body at prev ⊢
    rw [given_index_cell heap key _ he, bind_ok]
    cases part with
    | Application n | Label n =>
      cases g <;> simp [SegRep] at hs
      simpa using prev
    | Position j =>
      have hg : g = .position j.val := by
        cases g <;> simp [SegRep, NatRep] at hs ⊢
        exact hs.1.symm
      subst hg
      dsimp only
      cases hbefore with
      | nil hnil =>
        rw [given_index_cell heap before _ hnil, bind_ok]
        simpa using prev
      | @push _ parent seg k s hcell hparent hseg =>
        rw [given_index_cell heap before _ hcell, bind_ok]
        cases seg with
        | Position n | Application n =>
          have hn : ∀ q l, k ++ [s] ≠ q ++ [.label l] := by
            intro q l heq
            have h : s = .label l := by simpa using (List.append_inj' heq (by simp)).2
            subst h
            cases hseg
          simpa [hn] using prev
        | Label l =>
          have hl : s = .label l.val := by
            cases s <;> simp [SegRep, NatRep] at hseg ⊢
            exact hseg.1.symm
          subst hl
          have iffLast : (∀ q l' i, k ++ [Segment.label l.val] = q ++ [.label l'] →
              Segment.position j.val = .position i →
              ∃ n, req (k ++ [.label l.val]) = some (.rows n) ∧ 1 ≤ i ∧ i ≤ n) ↔
              ∃ n, req (k ++ [.label l.val]) = some (.rows n) ∧ 1 ≤ j.val ∧ j.val ≤ n := by
            exact ⟨fun h => h k l.val j.val rfl rfl, fun h _ _ _ _ e => Segment.position.inj e ▸ h⟩
          rw [iffLast]
          dsimp only
          have hp : PathRep heap before.val (k ++ [.label l.val]) := .push hcell hparent hseg
          obtain ⟨o, ho, hv⟩ := spec_imp_exists (given_request_lookup hw hr hp)
          rw [ho, bind_ok]
          rcases hv with ⟨rfl, hnone⟩ | ⟨id, x, rfl, hx, hsome⟩
          · simp [hnone]
          cases hx with
          | bool h | num h _ _ | text h _ | amount h _ _ _ | ratio h _ _ | range h _ _ | list h _ =>
            simp [HeapSpec.vec_index_ok (v := rq.values) (u := id) h, hsome]
          | rows h hn =>
            dsimp only
            rw [HeapSpec.vec_index_ok (v := rq.values) (u := id) h, bind_ok]
            rename_i n nl
            have hn' := hn.1
            by_cases hz : j = 0#usize
            · subst hz; simp [hsome]
            have hj : 1 ≤ j.val := by scalar_tac
            by_cases hlt : j > n
            · have hlt' : nl < j.val := by scalar_tac
              simp [hz, hlt, hsome, Nat.not_le.mpr hlt']
            · have hle : j.val ≤ nl := by scalar_tac
              simpa [hz, hlt, hsome, hj, hle] using prev
termination_by k.length
decreasing_by subst k; simp

theorem rows_made_agree {nodes : List ir.program.Node} (ctx : eval.context.Ctx)
    (heap : eval.heap.Heap) (hw : WfHeap nodes heap) (key : Usize) (k : Key)
    {req : Key → Option ReqVal} (hr : RequestRep heap ctx.request req)
    (hp : PathRep heap key.val k) :
    eval.intake.rows_made ctx heap key ⦃ r => r.2 = heap ∧ (r.1 = true ↔ RowsMade req k) ⦄ := by
  unfold eval.intake.rows_made
  refine spec_bind (rows_loop_spec ctx.request heap hw hr key k hp) ?_
  rintro ⟨b, parts⟩ ⟨he, hb⟩
  dsimp only at he hb
  subst parts
  exact (spec_ok _).mpr ⟨rfl, hb⟩

end Lemma.Link.Encode
