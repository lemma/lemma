module
public import Proofs.Room.U9SiteDefs
public import Proofs.Steps.GivenCtxRanks

/-! The size of a unit and the ranks of the evidence of the plan (`Ctx::size_row`,
`Ctx::unit_rank`, `Ctx::member_rank`) for the tables of the input of a plan: the same as
`GvSizeRow`, `GvUnitRank` and `GvMemberRank` of the steps, from `ProgramRep`, `AnnRep`,
`WfAnnotations` and `TablesRep` alone. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link Lemma.Proofs

namespace Lemma.Link.RoomUnit

open Lemma.Link.TableSpec

theorem ofPlan_unit (P : Program) (A : Annotations) (d m u : Nat) :
    (Evidence.ofPlan P A).unit d m u = A.unitRank d m u := rfl

theorem ofPlan_member (P : Program) (A : Annotations) (d l : Nat) :
    (Evidence.ofPlan P A).member d l = (A.member d l).rank := rfl

/-- `Ctx::size_row` has a size exactly for a unit of a table of the definition. -/
theorem size_row_plan {ctx : eval.context.Ctx} {P : Program}
    (hprog : ProgramRep ctx.program P) (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (d m u : Usize) :
    eval.context.Ctx.size_row ctx d m u ⦃ r =>
      (r.isSome = true ↔ ((P.definitions[d.val]?).bind fun D => D.size m.val u.val).isSome) ⦄ := by
  refine spec_mono (gvCtx_size_row hT d m u) ?_
  intro r hr
  have h1 := given_forall₂_getElem? hprog.1 d.val
  cases hD : ctx.program.definitions.val[d.val]? with
  | none =>
    rw [hD] at hr h1
    cases hP : P.definitions[d.val]? with
    | none => simp [hr]
    | some Dl => rw [hP] at h1; simp at h1
  | some D =>
    rw [hD] at hr h1
    cases hP : P.definitions[d.val]? with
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

/-- `Ctx::unit_rank` at a unit of a table of the definition is the rank of the evidence. -/
theorem unit_rank_plan {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (hann : AnnRep ctx.annotations P A) (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (d m u : Usize)
    (hex : ((P.definitions[d.val]?).bind fun D => D.size m.val u.val).isSome) :
    eval.context.Ctx.unit_rank ctx d m u ⦃ r =>
      r.val = (Evidence.ofPlan P A).unit d.val m.val u.val ⦄ := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hex
  obtain ⟨D, hD, hsz⟩ := Option.bind_eq_some_iff.mp he
  unfold Definition.size at hsz
  obtain ⟨t, ht, hr⟩ := Option.bind_eq_some_iff.mp hsz
  obtain ⟨row, hrow, _⟩ := Option.map_eq_some_iff.mp hr
  have htm : t ∈ D.tables := List.mem_of_find?_eq_some ht
  have htmeas : t.measure = m.val := by simpa using List.find?_some ht
  have hrm : row ∈ t.rows := List.mem_of_find?_eq_some hrow
  have hrn : row.name = u.val := by simpa using List.find?_some hrow
  have hA := (hann d.val D hD).2 t htm row hrm
  rw [htmeas, hrn] at hA
  obtain ⟨_, hmatch⟩ := hA
  have hu : unitRankOf ctx.annotations d.val m.val u.val =
      (ctx.annotations.unit_ranks.val.find? (gvUnitPred d.val m.val u.val)).map (·.rank) := rfl
  rw [hu] at hmatch
  refine spec_mono (TableSpec.unit_rank_find hT d m u) ?_
  intro r ⟨h1, h2⟩
  rw [ofPlan_unit]
  cases hf : ctx.annotations.unit_ranks.val.find? (gvUnitPred d.val m.val u.val) with
  | none =>
    rw [hf] at hmatch
    exact (h1 hf).trans hmatch.symm
  | some x =>
    rw [hf] at hmatch
    exact (h2 x hf).trans hmatch.1

/-- `Ctx::member_rank` at a member of the definition is the rank of the evidence. -/
theorem member_rank_plan {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (hann : AnnRep ctx.annotations P A) (hwa : WfAnnotations ctx.annotations)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (d l : Usize)
    (hex : ∃ D m, P.definitions[d.val]? = some D ∧ D.member l.val = some m) :
    eval.context.Ctx.member_rank ctx d l ⦃ r =>
      r.val = (Evidence.ofPlan P A).member d.val l.val ⦄ := by
  obtain ⟨D, mm, hD, hm⟩ := hex
  have hmm : mm ∈ D.members := List.mem_of_find?_eq_some hm
  have hml : mm.label = l.val := by simpa using List.find?_some hm
  have hA := (hann d.val D hD).1 mm hmm
  rw [hml] at hA
  have hmr : memberRoot ctx.annotations d.val l.val =
      (ctx.annotations.members.val.find? (gvMemberPred d.val l.val)).map (·.root) := rfl
  refine spec_mono (TableSpec.member_rank_find hT d l hwa.2.1) ?_
  intro r ⟨h1, h2⟩
  rw [ofPlan_member]
  rw [hmr] at hA
  cases hf : ctx.annotations.members.val.find? (gvMemberPred d.val l.val) with
  | none =>
    rw [hf] at hA
    simp only [Option.map_none, TreeRep] at hA
    rw [hA]
    exact h1 hf
  | some x =>
    rw [hf] at hA
    simp only [Option.map_some, TreeRep] at hA
    obtain ⟨n, hn, hr⟩ := h2 x hf
    generalize A.member d.val l.val = a at hA ⊢
    cases hA with
    | node hnode hrk _ _ _ =>
      rw [hn] at hnode
      cases hnode
      exact hr.trans hrk.1

end Lemma.Link.RoomUnit
