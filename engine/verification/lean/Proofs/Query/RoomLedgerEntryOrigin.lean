module
public import Proofs.Query.RoomCountEntEntry
public import Proofs.Query.RustCloseVisitLoop

/-! Provenance of entries created by the deeper branch of a route. -/

@[expose] public section

namespace Lemma.Link.QueryClose

open Lemma.Ir Lemma.Ir.Demand Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.RoomCount

abbrev EntryOrigins (w : World) (T : List Key) (a : AClosed) : Prop :=
  ThunkProv.EntryOrigin w T a.base a.entry a.nodes (fun n π => π ∈ a.places n)

/-- An old entry keeps its source, its raw depth and its canonical result. -/
theorem entryOrigins_extend {w : World} {T T' : List Key} {a a' : AClosed}
    (h : EntryOrigins w T a) (hp : T <+: T') (ha : AExt a a')
    (fresh : ∀ n c, a.nodes ≤ n → n < a'.nodes → a'.entry n = some c →
      ∃ src π ρ j, src < a'.nodes ∧ π ∈ a'.places src ∧ MayReadOwn w π ρ ∧ Done w T' ρ c ∧
        Innermost (Place.path π) (a'.base src).length ∧ Innermost (Place.path ρ) j ∧
        (a'.base src).length < j ∧ InOwn (a'.base n) c.frame.instance) :
    EntryOrigins w T' a' := by
  intro n c hn he
  by_cases hold : n < a.nodes
  · rw [(ha.old n hold).2.1] at he
    obtain ⟨src, π, ρ, j, hs, hm, hr, hd, hb, hj, hlt, ho⟩ := h n c hold he
    rw [(ha.old n hold).1]
    refine ⟨src, π, ρ, j, hs.trans_le ha.nodes, (ha.old src hs).2.2.subset hm, hr,
      done_prefix hp hd, ?_, hj, ?_, ho⟩ <;> rwa [(ha.old src hs).1]
  · exact fresh n c (by omega) hn he

theorem entryOrigins_noNew {w : World} {T T' : List Key} {a a' : AClosed}
    (h : EntryOrigins w T a) (hp : T <+: T') (ha : AExt a a')
    (fresh : ∀ n, a.nodes ≤ n → n < a'.nodes → a'.entry n = none) : EntryOrigins w T' a' :=
  entryOrigins_extend h hp ha fun n _ hlo hhi he => by rw [fresh n hlo hhi] at he; cases he

theorem entryOrigins_route {w : World} {T T' : List Key} {a a' : AClosed}
    {src : Nat} {π ρ c : Place} (h : EntryOrigins w T a) (hp : T <+: T') (ha : AExt a a')
    (hs : src < a.nodes) (hm : π ∈ a.places src) (hb : Innermost (Place.path π) (a.base src).length)
    (hr : MayReadOwn w π ρ) (hd : Done w T' ρ c) (he : EntryBase a') (step : RouteStep a src ρ c a') :
    EntryOrigins w T' a' := by
  apply entryOrigins_extend h hp ha
  intro n c' hlo hhi hen
  rcases step with ⟨-, -, rfl⟩ | ⟨j, a1, t, hlt, hj, hnode, -, -, rfl⟩
  · change n < a.nodes at hhi
    omega
  · change n < a1.nodes at hhi
    change a1.entry n = some c' at hen
    rcases hnode with heq | heq
    · rw [heq] at hhi
      omega
    · have hindex : n = a.nodes := by rw [heq] at hhi; simp only [cNode] at hhi; omega
      have hentry := hen
      rw [heq, hindex] at hentry
      simp only [cNode, Function.update_self, Option.some.injEq] at hentry
      cases hentry
      obtain ⟨hi, -, heqbase⟩ := he n c hhi hen
      refine ⟨src, π, ρ, j, hs.trans_le ha.nodes, (ha.old src hs).2.2.subset hm, hr, hd,
        ?_, hj, ?_, ?_⟩
      · rwa [(ha.old src hs).1]
      · rwa [(ha.old src hs).1]
      · exact ⟨by rw [heqbase]; exact List.take_prefix _ _, hi⟩

end Lemma.Link.QueryClose
