module
public import Proofs.Query.RoomCountS

/-! Layer 9 of the room (route B), lc-run-21: **the planner's terms of the closure and the musts**
(`Program.queryRoom`, `Specification/Ir/Room.lean`) and the sums the machine's rooms ask.

- `queryRoom_close_terms`: the entries of `queryRoom` for the closure, the musts and the global
  sets, each times its byte weight; `close_terms_lt` divides them out;
- `sw_le_dc`: the swaps `Sw` (one per root met) are at most the canonical places `Dc`, so the
  nodes `1 + Dc + Sw` (node 0, one node per entry, one per class) are at most `1 + 2 Dc`
  (`nodes_term_le`);
- `close_sums_lt`, `groom_sums_lt`: the sums of `VRoomL` and `GRoomL` below `Usize.max` from the
  counts in the planner's terms. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std

namespace Lemma.Link.RoomCount

open Lemma.Ir Lemma.Ir.Room

/-! ## The entries of `queryRoom` -/

section Terms

variable (P : Program) (A : Annotations) (N : Nat)

/-- **The entries of `queryRoom` of the closure, the musts and the global sets**, each times its
byte weight: the contexts (`nodes = 1 + 2 Dc`), the index of the entries (`Dc`), the givens and the
work (`meets`), the edges and their index (`edgesC`), the stack of `must` (`Dc + Cm * rrSum`), the
class edges (`Sw`), the places met of the global sets (`Dc`), and the sets of a record (`recSet`,
at least `rrmax`). -/
theorem queryRoom_close_terms :
    (1 + 2 * Dc P A N) * bContext ≤ P.queryRoom A N ∧
    Dc P A N * bKeyEntry ≤ P.queryRoom A N ∧
    meets P A N * bGivenAt ≤ P.queryRoom A N ∧
    meets P A N * bPlace ≤ P.queryRoom A N ∧
    edgesC P A N * bEdge ≤ P.queryRoom A N ∧
    edgesC P A N * bKeyEntry ≤ P.queryRoom A N ∧
    (Dc P A N + Cm * rrSum P A N) * bPlace ≤ P.queryRoom A N ∧
    Sw P A N * bClassEdge ≤ P.queryRoom A N ∧
    Dc P A N * bPlace ≤ P.queryRoom A N ∧
    tableBytes (max (max (rrmax P A N) (elmax P A N)) (max (famax P A N) (vmax P A N))) ≤
      P.queryRoom A N := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold Program.queryRoom; apply le_foldr_max; simp)

variable {P A N}

/-- **The counts of the closure fit `2^61`** under the planner's acceptance: `nodes`, `meets`,
`edgesC`, `Dc + Cm * rrSum`, `Sw`, `Dc` and `rrmax`. -/
theorem close_terms_lt (h : P.queryRoom A N ≤ roomCap) :
    1 + 2 * Dc P A N ≤ 2 ^ 61 / 48 ∧ meets P A N ≤ 2 ^ 61 / 64 ∧ edgesC P A N ≤ 2 ^ 61 / 32 ∧
    Dc P A N + Cm * rrSum P A N ≤ 2 ^ 61 / 16 ∧ Sw P A N ≤ 2 ^ 61 / 24 ∧ Dc P A N ≤ 2 ^ 61 / 32 ∧
    rrmax P A N ≤ 2 ^ 61 / 32 := by
  obtain ⟨h1, h2, h3, -, -, h6, h7, h8, -, h10⟩ := queryRoom_close_terms P A N
  have hr : rrmax P A N ≤ max (max (rrmax P A N) (elmax P A N)) (max (famax P A N) (vmax P A N)) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  simp only [bContext, bKeyEntry, bGivenAt, bPlace, bClassEdge, tableBytes, bUsize] at h1 h2 h3 h6 h7 h8 h10
  unfold roomCap at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end Terms

/-! ## The swaps are at most the canonical places -/

section Sw

/-- A member is a given list of rows or of instances of at most one definition. -/
theorem rowPred_unique (m : MemberDecl) {dd dd' : Nat}
    (h : m.expr.IsGiven ∧ (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)))
    (h' : m.expr.IsGiven ∧ (m.ty = .list (.inst {dd'}) ∨ m.ty = .list (.row dd'))) : dd = dd' := by
  rcases h.2 with h1 | h1 <;> rcases h'.2 with h2 | h2 <;> rw [h1] at h2 <;>
    simp_all [Finset.singleton_inj]

/-- **The rows members of a list of members over the definitions are at most its members.** -/
theorem sum_rowMembers_le (n : Nat) :
    ∀ ms : List MemberDecl,
      ((List.range n).map fun dd => (ms.filter fun m =>
        decide (m.expr.IsGiven ∧ (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)))).length).sum ≤
        ms.length
  | [] => by simp
  | m :: ms => by
    have ih := sum_rowMembers_le n ms
    have hsplit : ((List.range n).map fun dd => ((m :: ms).filter fun m =>
        decide (m.expr.IsGiven ∧ (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)))).length).sum =
        ((List.range n).map fun dd =>
          if m.expr.IsGiven ∧ (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) then 1 else 0).sum +
        ((List.range n).map fun dd => (ms.filter fun m =>
          decide (m.expr.IsGiven ∧ (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)))).length).sum := by
      rw [← List.sum_map_add]
      congr 1
      refine List.map_congr_left fun dd _ => ?_
      rw [List.filter_cons]
      split
      · simp_all
        omega
      · simp_all
    have hone : ((List.range n).map fun dd =>
        if m.expr.IsGiven ∧ (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) then 1 else 0).sum ≤
        1 := by
      rw [← List.sum_toFinset _ List.nodup_range, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
        mul_one]
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      exact rowPred_unique m (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    rw [hsplit, List.length_cons]
    omega

/-- The row members of a definition over the definitions are at most its members. -/
theorem sum_rowMembers_def_le (P : Program) (q : Nat) (D : Definition)
    (hD : P.definitions[q]? = some D) :
    ((List.range P.definitions.length).map fun dd => rowMembers P q dd).sum ≤ D.members.length := by
  simp only [rowMembers, hD]
  exact sum_rowMembers_le _ D.members

/-- The occurrences of an expression begin with the expression itself, in all of its frames. -/
theorem occ_head_le (F : Nat) (a : Ann) (e : Expr) : F ≤ ((Expr.occ F a e).map (·.2.1)).sum := by
  unfold Expr.occ Expr.occFuel
  simp only [List.map_cons, List.sum_cons]
  omega

/-- The frames of a definition times its members are at most its part of the bound. -/
theorem members_le_roots (P : Program) (A : Annotations) (N d : Nat) (D : Definition) :
    P.framesOf A N d * D.members.length ≤
      ((D.roots A d).map fun r => ((Expr.occ (P.framesOf A N d) r.2 r.1).map (·.2.1)).sum).sum := by
  have hle : ∀ (l : List (Expr × Ann)), P.framesOf A N d * l.length ≤
      (l.map fun r => ((Expr.occ (P.framesOf A N d) r.2 r.1).map (·.2.1)).sum).sum := by
    intro l
    induction l with
    | nil => simp
    | cons r l ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
      have := occ_head_le (P.framesOf A N d) r.2 r.1
      omega
  have hlen : D.members.length ≤ (D.roots A d).length := by
    simp [Definition.roots, Definition.rootsOf]
  exact le_trans (Nat.mul_le_mul_left _ hlen) (hle _)

/-- The frames of the definitions times their members are at most the bound. -/
theorem members_le_bound (P : Program) (A : Annotations) (N : Nat) :
    ((P.definitions.zipIdx).map fun p => P.framesOf A N p.2 * p.1.members.length).sum ≤
      P.bound A N := by
  unfold Program.bound
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine List.sum_le_sum fun p _ => ?_
  exact members_le_roots P A N p.2 p.1

/-- Two finite sums of naturals commute. -/
theorem list_sum_map_comm {α β : Type} (f : α → β → Nat) (l₂ : List β) :
    ∀ l₁ : List α, (l₁.map fun a => (l₂.map (f a)).sum).sum =
      (l₂.map fun b => (l₁.map fun a => f a b).sum).sum
  | [] => by simp
  | a :: l₁ => by
    simp only [List.map_cons, List.sum_cons, list_sum_map_comm f l₂ l₁]
    rw [← List.sum_map_add]

/-- **The swaps are at most the canonical places: `Sw ≤ Dc`.** A root met is the row member of an
instance in one of the frames of its definition, and a member is a list of rows of at most one
definition; the bound counts every member in every frame of its definition. -/
theorem sw_le_dc (P : Program) (A : Annotations) (N : Nat) : Sw P A N ≤ Dc P A N := by
  unfold Sw Dc rootsMet
  rw [List.sum_map_mul_left]
  refine Nat.mul_le_mul_left _ ?_
  refine le_trans ?_ (members_le_bound P A N)
  have hswap : ((List.range P.definitions.length).map fun dd =>
      ((P.definitions.zipIdx).map fun p => P.framesOf A N p.2 * rowMembers P p.2 dd).sum).sum =
      ((P.definitions.zipIdx).map fun p => P.framesOf A N p.2 *
        ((List.range P.definitions.length).map fun dd => rowMembers P p.2 dd).sum).sum := by
    rw [list_sum_map_comm (fun (dd : Nat) (p : Definition × Nat) => P.framesOf A N p.2 * rowMembers P p.2 dd)]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    rw [List.sum_map_mul_left]
  rw [hswap]
  refine List.sum_le_sum fun p hp => Nat.mul_le_mul_left _ ?_
  exact sum_rowMembers_def_le P p.2 p.1 (List.mem_zipIdx_iff_getElem?.mp hp)

/-- **The nodes in the planner's terms**: node 0, one per entry (at most `Dc`) and one per class (at
most `Sw`) are at most `1 + 2 Dc`. -/
theorem nodes_term_le (P : Program) (A : Annotations) (N : Nat) {e k : Nat} (he : e ≤ Dc P A N)
    (hk : k ≤ Sw P A N) : 1 + e + k ≤ 1 + 2 * Dc P A N := by
  have := sw_le_dc P A N
  omega

end Sw

/-! ## The sums of `VRoomL` and `GRoomL` -/

section Sums

variable {P : Program} {A : Annotations} {N : Nat}

/-- **The sums of `VRoomL` are below `Usize.max`** from the counts of a state of the loop in the
planner's terms: the nodes (`1 + 2 Dc`), the reads of the record visited (`rrmax`), the givens
and the work (`meets`) and the edges (`edgesC`); the indexes of the entries and of the edges follow
(`nodes_entries_le`, `edge_index_entries_le` of RoomCountCloseRoom). -/
theorem close_sums_lt (h64 : Usize.max = 2 ^ 64 - 1) (hq : P.queryRoom A N ≤ roomCap)
    {nodes nR givens ient iedge edges work : Nat} (hN : nodes ≤ 1 + 2 * Dc P A N)
    (hR : nR ≤ rrmax P A N) (hG : givens ≤ meets P A N) (hIN : ient ≤ nodes)
    (hIE : iedge ≤ edges) (hE : edges ≤ edgesC P A N) (hW : work ≤ meets P A N) :
    givens < Usize.max ∧ nodes + nR + 1 < Usize.max ∧ ient + nR + 2 ≤ Usize.max ∧
      iedge + nR + 2 ≤ Usize.max ∧ edges + nR < Usize.max ∧ work + nR < Usize.max := by
  obtain ⟨t1, t2, t3, -, -, -, t7⟩ := close_terms_lt hq
  rw [h64]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **The sums of `GRoomL` are below `Usize.max`** for a machine after a visit (its nodes, the
index of its edges, its edges and its work at most `nR` above those of a state of the loop, its
classes those of the state), from the counts of `close_sums_lt`, the classes of the state
(`classes_entries_le` of RoomCountCloseRoom), and a `Globals` with at most `Sw` edges and `Dc` places. -/
theorem groom_sums_lt (h64 : Usize.max = 2 ^ 64 - 1) (hq : P.queryRoom A N ≤ roomCap)
    {nodes nodes' nR cls iedge iedge' edges edges' work work' es pl : Nat}
    (hN : nodes ≤ 1 + 2 * Dc P A N) (hR : nR ≤ rrmax P A N) (hIE : iedge ≤ edges)
    (hE : edges ≤ edgesC P A N) (hW : work ≤ meets P A N) (hcls : cls ≤ nodes)
    (hN' : nodes' ≤ nodes + nR) (hIE' : iedge' ≤ iedge + nR) (hE' : edges' ≤ edges + nR)
    (hW' : work' ≤ work + nR) (hes : es ≤ Sw P A N) (hpl : pl ≤ Dc P A N) :
    nodes' + 2 * es + pl + 2 < Usize.max ∧ cls + 2 * es + pl + 3 ≤ Usize.max ∧
      iedge' + es + 2 ≤ Usize.max ∧ edges' + es < Usize.max ∧ work' + pl < Usize.max := by
  obtain ⟨t1, t2, t3, -, t5, t6, t7⟩ := close_terms_lt hq
  rw [h64]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

end Sums

end Lemma.Link.RoomCount
