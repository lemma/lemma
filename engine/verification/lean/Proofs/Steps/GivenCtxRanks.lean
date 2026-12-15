module
public import Specification.Link.Steps
public import Proofs.Steps.GivenSpecs
public import Proofs.Steps.GivenContext

/-! The tables and the ranks of `engine/src/core/eval/context.rs` (`size_row`, `unit_rank`,
`member_rank`) against `Definition.size` and the annotations of the evidence (package F2-A). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- Two lists related pointwise have related first matches. -/
def gvOptRel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some x, some y => R x y
  | _, _ => False

theorem gvCtx_forall₂_find {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) (hpq : ∀ x y, R x y → p x = q y) :
    gvOptRel R (l₁.find? p) (l₂.find? q) := by
  induction h with
  | nil => exact trivial
  | @cons x y xs ys hr _ ih =>
    simp only [List.find?_cons, hpq x y hr]
    cases q y
    · exact ih
    · exact hr

theorem gvCtx_usize_beq (a b : Usize) : (a.val == b.val) = decide (a = b) := by
  by_cases h : a = b
  · simp [h]
  · have : a.val ≠ b.val := fun e => h (UScalar.eq_of_val_eq e)
    simp [h, this]

theorem gvCtx_size_row {ctx : eval.context.Ctx}
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (d measure unit : Usize) :
    eval.context.Ctx.size_row ctx d measure unit ⦃ r =>
      match ctx.program.definitions.val[d.val]? with
      | none => r = none
      | some D =>
        r = ((D.tables.val.find? (fun t => decide (t.measure = measure))).bind fun t =>
          (t.rows.val.find? (fun x => decide (x.name = unit))).map (·.size)) ⦄ :=
  TableSpec.size_row_find hT d measure unit

theorem gvSizeRow_proof : GvSizeRow := by
  intro ctx heap c L memo es d m u h
  have hprog := h.1.1
  refine spec_mono (gvCtx_size_row h.2.1.2.2.2.2 d m u) ?_
  intro r hr
  have h1 := given_forall₂_getElem? hprog.1 d.val
  cases hD : ctx.program.definitions.val[d.val]? with
  | none =>
    rw [hD] at hr h1
    cases hP : c.prog.definitions[d.val]? with
    | none => simp [hr]
    | some Dl => rw [hP] at h1; simp at h1
  | some D =>
    rw [hD] at hr h1
    cases hP : c.prog.definitions[d.val]? with
    | none => rw [hP] at h1; simp at h1
    | some Dl =>
      rw [hP] at h1
      have ht := gvCtx_forall₂_find (p := fun t : ir.program.Table => decide (t.measure = m))
        (q := fun t : Table => decide (t.measure = m.val)) h1.2.2 (by
          intro x y hxy
          have := hxy.1.1
          by_cases hx : x.measure = m
          · simp [hx, ← this]
          · have : x.measure.val ≠ m.val := fun e => hx (UScalar.eq_of_val_eq e)
            simp [hx, ← hxy.1.1, this])
      subst hr
      simp only [Definition.size, Option.bind_some]
      cases hl : D.tables.val.find? (fun t => decide (t.measure = m)) with
      | none =>
        rw [hl] at ht
        cases hl' : Dl.tables.find? (fun t => decide (t.measure = m.val)) with
        | none => simp
        | some t => rw [hl'] at ht; exact ht.elim
      | some t1 =>
        rw [hl] at ht
        cases hl' : Dl.tables.find? (fun t => decide (t.measure = m.val)) with
        | none => rw [hl'] at ht; exact ht.elim
        | some t2 =>
          rw [hl'] at ht
          have hr2 := gvCtx_forall₂_find (p := fun x : ir.program.UnitRow => decide (x.name = u))
            (q := fun x : UnitRow => decide (x.name = u.val)) ht.2 (by
              intro x y hxy
              by_cases hx : x.name = u
              · simp [hx, ← hxy.1.1]
              · have : x.name.val ≠ u.val := fun e => hx (UScalar.eq_of_val_eq e)
                simp [hx, ← hxy.1.1, this])
          simp only [Option.bind_some]
          cases hf : t1.rows.val.find? (fun x => decide (x.name = u)) with
          | none =>
            rw [hf] at hr2
            cases hf' : t2.rows.find? (fun x => decide (x.name = u.val)) with
            | none => simp
            | some y => rw [hf'] at hr2; exact hr2.elim
          | some x =>
            rw [hf] at hr2
            cases hf' : t2.rows.find? (fun x => decide (x.name = u.val)) with
            | none => rw [hf'] at hr2; exact hr2.elim
            | some y => simp

/-- The first entry of a unit rank for a unit. -/
def gvUnitPred (d m u : Nat) (x : ir.annotations.UnitRank) : Bool :=
  x.definition.val == d && x.measure.val == m && x.unit.val == u

/-- The first entry of a member rank for a member. -/
def gvMemberPred (d l : Nat) (x : ir.annotations.MemberAnn) : Bool :=
  x.definition.val == d && x.label.val == l

theorem gvUnitRank_proof : GvUnitRank := by
  intro ctx heap c L memo es d m u h hex
  obtain ⟨e, he⟩ := hex
  obtain ⟨D, hD, hsz⟩ := Option.bind_eq_some_iff.mp he
  unfold Definition.size at hsz
  obtain ⟨t, ht, hr⟩ := Option.bind_eq_some_iff.mp hsz
  obtain ⟨row, hrow, _⟩ := Option.map_eq_some_iff.mp hr
  have htm : t ∈ D.tables := List.mem_of_find?_eq_some ht
  have htmeas : t.measure = m.val := by simpa using List.find?_some ht
  have hrm : row ∈ t.rows := List.mem_of_find?_eq_some hrow
  have hrn : row.name = u.val := by simpa using List.find?_some hrow
  have hann := (h.1.2.1 d.val D hD).2 t htm row hrm
  rw [htmeas, hrn] at hann
  obtain ⟨_, hmatch⟩ := hann
  have hu : unitRankOf ctx.annotations d.val m.val u.val =
      (ctx.annotations.unit_ranks.val.find? (gvUnitPred d.val m.val u.val)).map (·.rank) := rfl
  rw [hu] at hmatch
  have hev : c.evidence.unit d.val m.val u.val = c.ann.unitRank d.val m.val u.val := rfl
  refine spec_mono (TableSpec.unit_rank_find h.2.1.2.2.2.2 d m u) ?_
  intro r ⟨h1, h2⟩
  rw [hev]
  cases hf : ctx.annotations.unit_ranks.val.find? (gvUnitPred d.val m.val u.val) with
  | none =>
    rw [hf] at hmatch
    exact (h1 hf).trans hmatch.symm
  | some x =>
    rw [hf] at hmatch
    exact (h2 x hf).trans hmatch.1

theorem gvMemberRank_proof : GvMemberRank := by
  intro ctx heap c L memo es d l h hex
  obtain ⟨D, mm, hD, hm⟩ := hex
  have hmm : mm ∈ D.members := List.mem_of_find?_eq_some hm
  have hml : mm.label = l.val := by simpa using List.find?_some hm
  have hann := (h.1.2.1 d.val D hD).1 mm hmm
  rw [hml] at hann
  have hroots : ∀ x ∈ ctx.annotations.members.val, x.root.val < ctx.annotations.nodes.val.length :=
    h.2.1.2.1.2.1
  have hmr : memberRoot ctx.annotations d.val l.val =
      (ctx.annotations.members.val.find? (gvMemberPred d.val l.val)).map (·.root) := rfl
  have hev : c.evidence.member d.val l.val = (c.ann.member d.val l.val).rank := rfl
  refine spec_mono (TableSpec.member_rank_find h.2.1.2.2.2.2 d l hroots) ?_
  intro r ⟨h1, h2⟩
  rw [hev]
  rw [hmr] at hann
  cases hf : ctx.annotations.members.val.find? (gvMemberPred d.val l.val) with
  | none =>
    rw [hf] at hann
    simp only [Option.map_none, TreeRep] at hann
    rw [hann]
    exact h1 hf
  | some x =>
    rw [hf] at hann
    simp only [Option.map_some, TreeRep] at hann
    obtain ⟨n, hn, hr⟩ := h2 x hf
    generalize c.ann.member d.val l.val = a at hann ⊢
    cases hann with
    | node hnode hrk _ _ _ =>
      rw [hn] at hnode
      cases hnode
      exact hr.trans hrk.1

end Lemma.Link
