module
public import Proofs.Query.RustWorldEnsure
public import Proofs.Query.RustLists1ErrRead
public import Proofs.Query.OutcomeDemand

/-! Part C9b of goal 5, run 12: **the list place of a computed unknown element is asked for**, from
the provenance invariant (`ElemProv`).

`compute` of an unknown element `c` (world.rs `element_rules`) recalls the list place
`elemList? c`, and stops with it when it is not finished. `Demands` does not reach that place from
`c` (C9b run 10, `element_demands`), so `ensure` may push it only when it is asked for some other
way: the list operator `⟨Ψ, op⟩` that binds the binder of `c` at the position `0` reads its list
first, so the list place is asked for when the operator is the canonical place of a place asked for
(`Asked.demand`).

- `ElemAt π k l Ψ op`: the binder `k` of `π` is bound at the position `0` to the list `l` in the
  frame `Ψ`, by the operator `op`.
- Renaming and the loop of `canonicalize` commute with it (`elemAt_rP`, `elemAt_next`,
  `elemAt_next_back`): the operator place has the path of the element when the element is good
  (`elemAt_good`: `GoodB.zero`), and holds only keys of the element, so the loop of the element is
  a loop of the operator, step by step (`loop_elemAt`, `done_elemAt`).
- `op_list_demands`: a reached list operator demands its list (`MayRead'.listOf` when it may
  change, else a step reads it first, `readIf_demands`).
- `ElemProv`: the operator of an unknown element asked for ends, when canonicalizing it ends, at
  the canonical place of a place asked for.
- **`elem_step`**: under `ElemProv`, the list place of the canonical place of an unknown element
  asked for is asked for, and lower in `ν`. -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.OutcomeReach Lemma.Ir.AbsStep

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The operator of an unknown element -/

/-- The binder `k` of the place `π` is bound at the position `0` to the list `l` in the frame `Ψ`,
by the operator `op`. -/
def ElemAt (π : Place) (k : Nat) (l : Expr) (Ψ : Frame) (op : Expr) : Prop :=
  π.expr = .binder k ∧ π.frame.bound[k]? = some ((.pending l Ψ, 0), op)

theorem elemList_elemAt {π σ : Place} (h : RecordJoin.elemList? π = some σ) :
    ∃ k l Ψ op, ElemAt π k l Ψ op ∧ σ = ⟨Ψ, l⟩ := by
  obtain ⟨k, l, Ψ, op, hx, hk, rfl⟩ := RecordJoin.elemList?_spec h
  exact ⟨k, l, Ψ, op, ⟨hx, hk⟩, rfl⟩

theorem elemAt_unique {π : Place} {k k' : Nat} {l l' : Expr} {Ψ Ψ' : Frame} {op op' : Expr}
    (h : ElemAt π k l Ψ op) (h' : ElemAt π k' l' Ψ' op') : k = k' ∧ l = l' ∧ Ψ = Ψ' ∧ op = op' := by
  obtain ⟨hx, hk⟩ := h
  obtain ⟨hx', hk'⟩ := h'
  rw [hx] at hx'
  cases hx'
  rw [hk] at hk'
  cases hk'
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Renaming commutes with the operator of an unknown element.** -/
theorem elemAt_rP (fk : Key → Key) {π : Place} {k : Nat} {l : Expr} {Ψ : Frame} {op : Expr}
    (h : ElemAt π k l Ψ op) : ElemAt (rP fk π) k l (rF fk Ψ) op := by
  obtain ⟨hx, hk⟩ := h
  refine ⟨hx, ?_⟩
  change (rF fk π.frame).bound[k]? = _
  rw [rF_bound, List.getElem?_map, hk]
  rfl

/-- Back along a renaming: the binder of the renamed place is bound at the position `0` when that
of the place is. -/
theorem elemAt_rP_back (fk : Key → Key) {π : Place} {k : Nat} {l : Expr} {Ψ' : Frame} {op : Expr}
    (h : ElemAt (rP fk π) k l Ψ' op) : ∃ Ψ, ElemAt π k l Ψ op ∧ Ψ' = rF fk Ψ := by
  obtain ⟨hx, hk⟩ := h
  change (rF fk π.frame).bound[k]? = _ at hk
  rw [rF_bound, List.getElem?_map] at hk
  cases hb : π.frame.bound[k]? with
  | none => rw [hb] at hk; cases hk
  | some b =>
    rw [hb] at hk
    obtain ⟨⟨t, j⟩, op0⟩ := b
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨⟨ht, rfl⟩, rfl⟩ := hk
    cases t with
    | ready v => cases ht
    | pending e Ψ =>
      simp only [rT_pending, Thunk.pending.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨Ψ, ⟨hx, hb⟩, rfl⟩

theorem next_expr (ch : Key → Key) (R : Key) (π : Place) : (next ch R π).expr = π.expr := by
  unfold next
  split
  · rfl
  · rfl

/-- **The step of the loop commutes with the operator of an unknown element.** -/
theorem elemAt_next (ch : Key → Key) (R : Key) {π : Place} {k : Nat} {l : Expr} {Ψ : Frame}
    {op : Expr} (h : ElemAt π k l Ψ op) :
    ElemAt (next ch R π) k l (next ch R ⟨Ψ, op⟩).frame op := by
  unfold next
  split
  · exact h
  · exact elemAt_rP _ h

theorem elemAt_next_back (ch : Key → Key) (R : Key) {π : Place} {k : Nat} {l : Expr}
    {Ψ' : Frame} {op : Expr} (h : ElemAt (next ch R π) k l Ψ' op) :
    ∃ Ψ, ElemAt π k l Ψ op ∧ Ψ' = (next ch R ⟨Ψ, op⟩).frame := by
  unfold next at h ⊢
  split at h
  · rename_i he
    exact ⟨Ψ', h, by simp [he]⟩
  · rename_i he
    obtain ⟨Ψ, h1, h2⟩ := elemAt_rP_back _ h
    exact ⟨Ψ, h1, by simp [he, h2]⟩

/-- The frame of the operator holds only keys of the place. -/
theorem oP_elemAt {K : Key → Prop} {π : Place} {k : Nat} {l : Expr} {Ψ : Frame} {op : Expr}
    (h : ElemAt π k l Ψ op) (hπ : oP K π) : oP K ⟨Ψ, op⟩ := by
  have hb := ((oF_iff K π.frame).1 hπ).2 _ (List.mem_of_getElem? h.2)
  show oF K Ψ
  simpa using hb

/-- The operator of an unknown element of a good place is in the instance of the place
(`GoodB.zero`: the frame outside the binder), and binds a list operand. -/
theorem elemAt_good {π : Place} {k : Nat} {l : Expr} {Ψ : Frame} {op : Expr}
    (hg : GoodP w A π) (h : ElemAt π k l Ψ op) :
    Ψ.instance = π.frame.instance ∧ ∃ b, op.bodyOp? = some (l, b) := by
  obtain ⟨Φ, e⟩ := π
  obtain ⟨-, hk⟩ := h
  cases hg with
  | mk _ hf =>
    cases hf with
    | mk _ hb =>
      have hB := hb k _ _ _ hk
      cases hB with
      | zero hbo _ => exact ⟨rfl, _, hbo⟩
      | pos _ hj _ => exact absurd rfl hj

/-- **The loop of an unknown element is a loop of its operator**, step by step: the operator has
the path of the element and holds only its keys. -/
theorem loop_elemAt {T : List Key} {s s' : Nat} {ρ π : Place} (h : Loop w T s ρ s' π) :
    ∀ {k : Nat} {l : Expr} {Ψ : Frame} {op : Expr}, ElemAt ρ k l Ψ op →
      Ψ.instance = ρ.frame.instance →
      ∃ Ψ', Loop w T s ⟨Ψ, op⟩ s' ⟨Ψ', op⟩ ∧ ElemAt π k l Ψ' op ∧
        Ψ'.instance = π.frame.instance := by
  induction h with
  | refl => exact fun he hi => ⟨_, .refl, he, hi⟩
  | @step s n s' π π' hf hs hin hb _ ih =>
    intro k l Ψ op he hi
    have hpath : Place.path (⟨Ψ, op⟩ : Place) = Place.path π := by
      show Ψ.instance.path = π.frame.instance.path
      rw [hi]
    have he' := elemAt_next (firstMet w T) ((Place.path π).take n) he
    have hi' : (next (firstMet w T) ((Place.path π).take n) ⟨Ψ, op⟩).frame.instance =
        (next (firstMet w T) ((Place.path π).take n) π).frame.instance := by
      unfold next
      split
      · exact hi
      · show (rF _ Ψ).instance = (rF _ π.frame).instance
        rw [rF_instance, rF_instance, hi]
    obtain ⟨Ψ', hl, h1, h2⟩ := ih he' hi'
    refine ⟨Ψ', ?_, h1, h2⟩
    have hx : next (firstMet w T) ((Place.path π).take n) ⟨Ψ, op⟩ =
        ⟨(next (firstMet w T) ((Place.path π).take n) ⟨Ψ, op⟩).frame, op⟩ := by
      have := next_expr (firstMet w T) ((Place.path π).take n) ⟨Ψ, op⟩
      cases hq : next (firstMet w T) ((Place.path π).take n) ⟨Ψ, op⟩
      rw [hq] at this
      simp only at this
      rw [this]
    refine .step (hpath ▸ hf) (hpath ▸ hs) (hpath ▸ hin)
      (fun hne => hpath ▸ oP_elemAt he (hb (hpath ▸ hne))) ?_
    rw [hpath, hx]
    exact hl

/-- Back along the loop: the canonical place is an unknown element only when the place is. -/
theorem loop_elemAt_back {T : List Key} {s s' : Nat} {ρ π : Place} (h : Loop w T s ρ s' π) :
    ∀ {k : Nat} {l : Expr} {Ψ' : Frame} {op : Expr}, ElemAt π k l Ψ' op →
      ∃ Ψ, ElemAt ρ k l Ψ op := by
  induction h with
  | refl => exact fun he => ⟨_, he⟩
  | step _ _ _ _ _ ih =>
    intro k l Ψ' op he
    obtain ⟨Ψ1, h1⟩ := ih he
    obtain ⟨Ψ, h2, -⟩ := elemAt_next_back _ _ h1
    exact ⟨Ψ, h2⟩

/-- **Canonicalizing an unknown element canonicalizes its operator to the operator of the canonical
place.** -/
theorem done_elemAt {T : List Key} {ρ c : Place} (hd : Done w T ρ c) {k : Nat} {l : Expr}
    {Ψ : Frame} {op : Expr} (he : ElemAt ρ k l Ψ op) (hi : Ψ.instance = ρ.frame.instance) :
    ∃ Ψ', Done w T ⟨Ψ, op⟩ ⟨Ψ', op⟩ ∧ ElemAt c k l Ψ' op := by
  obtain ⟨s, hl, hn⟩ := hd
  obtain ⟨Ψ', hl', h1, h2⟩ := loop_elemAt hl he hi
  refine ⟨Ψ', ⟨s, hl', fun n hr => hn n ?_⟩, h1⟩
  have hp : Place.path (⟨Ψ', op⟩ : Place) = Place.path c := by
    show Ψ'.instance.path = c.frame.instance.path
    rw [h2]
  rw [← hp]
  exact hr

/-! ## A reached list operator demands its list -/

/-- **A reached list operator demands its list**: when the list may change it reads it at once
(`MayRead'.listOf`); else a step of the operator reads it first. -/
theorem op_list_demands {Φ : Frame} {x l b : Expr}
    (hπ : Reached w A ⟨Φ, x⟩) (hb : x.bodyOp? = some (l, b)) : Demands w ⟨Φ, x⟩ ⟨Φ, l⟩ := by
  by_cases hch : w.Changes ⟨Φ, l⟩
  · exact .read (.listOf hb hch)
  · have hx := QueryLists.bodyOp_listOf hb
    refine readIf_demands hπ (listOp_notElement hx) (QueryLists.body_hc hb hch)
      (AStepErrRead.readIf (ps := [])
        (QuerySearch.errRead_head (step_none (M := fun _ => some (finalWitness w.ctx ⟨Φ, l⟩)) hx
          rfl (finalWitness_noValue w.ctx ⟨Φ, l⟩)) rfl))

/-! ## The provenance invariant and the step it gives -/

/-- **The provenance invariant**: the list operator of an unknown element asked for under a table of
`G`, when canonicalizing it ends, ends at the canonical place of a place asked for. In the Rust, an
element frame is made only by computing a list operator (its body at the unknown element), which
reads its list first. -/
def ElemProv (w : World) (G : List Key → Prop) (Ask : List Key → Place → Prop) : Prop :=
  ∀ (T : List Key) (ρ : Place) (k : Nat) (l : Expr) (Ψ : Frame) (op : Expr) (c : Place), G T →
    Ask T ρ → ElemAt ρ k l Ψ op → Done w T ⟨Ψ, op⟩ c → ∃ a, Ask T a ∧ Done w T a c

/-- **The list place of the canonical place of an unknown element asked for is asked for, and lower
in `ν`**, under the provenance invariant: the operator of the element is the canonical place of a
place asked for (`ElemProv`, `done_elemAt`), reached (`hRG`), so it demands its list
(`op_list_demands`), which is then asked for (`hD`). -/
theorem elem_step (E : Demand.Env w A L) {G : List Key → Prop} {Ask : List Key → Place → Prop}
    (hD : ∀ T a c σ, G T → Ask T a → Done w T a c → Demands w c σ → Ask T σ)
    (hP : ElemProv w G Ask)
    (hRG : ∀ T a c, G T → Ask T a → Done w T a c → Reached w A c ∧ GoodP w A c)
    (hgood : ∀ T ρ, G T → Ask T ρ → GoodP w A ρ)
    {T : List Key} {ρ c σ : Place} (hG : G T) (hρ : Ask T ρ) (hd : Done w T ρ c)
    (he : RecordJoin.elemList? c = some σ) : Ask T σ ∧ ν w A σ < ν w A c := by
  obtain ⟨k, l, Ψc, op, hec, rfl⟩ := elemList_elemAt he
  obtain ⟨Ψ, heρ⟩ := loop_elemAt_back hd.choose_spec.1 hec
  have hi := (elemAt_good (hgood T ρ hG hρ) heρ).1
  obtain ⟨Ψ', hdo, hec'⟩ := done_elemAt hd heρ hi
  obtain ⟨-, -, rfl, -⟩ := elemAt_unique hec hec'
  obtain ⟨a, ha, hda⟩ := hP T ρ k l Ψ op _ hG hρ heρ hdo
  have hgc := (hRG T ρ c hG hρ hd).2
  obtain ⟨-, b, hb⟩ := elemAt_good hgc hec
  have hq := op_list_demands (hRG T a _ hG ha hda).1 hb
  exact ⟨hD T a _ _ hG ha hda hq, (lower_elemList E hgc he).2⟩

end Lemma.Link.QueryWorld
