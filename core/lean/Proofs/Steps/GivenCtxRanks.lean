module
public import Specification.Link.Steps
public import Proofs.Steps.GivenSpecs
public import Proofs.Steps.GivenContext

/-! The tables and the ranks of `core/src/eval/context.rs` (`size_row`, `unit_rank`,
`member_rank`) against `Definition.size` and the annotations of the evidence (package F2-A). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- A prefix that has a first match has it in the whole list. -/
theorem gvCtx_find_take_some {α : Type} (l : List α) (p : α → Bool) (j : Nat) {x : α}
    (h : (l.take j).find? p = some x) : l.find? p = some x := by
  rw [← List.take_append_drop j l, List.find?_append, h]
  rfl

/-- The first match of the prefix one longer. -/
theorem gvCtx_find_take_succ {α : Type} (l : List α) (p : α → Bool) (j : Nat) (hj : j < l.length) :
    (l.take (j + 1)).find? p = ((l.take j).find? p).or (if p l[j] = true then some l[j] else none) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.find?_append]
  simp only [Option.toList_some, List.find?_cons, List.find?_nil]
  cases p l[j] <;> rfl

/-- The first table with a measure. -/
theorem gvCtx_size_loop0 (measure : Usize) (definition : ir.program.Definition) :
    eval.context.Ctx.size_row_loop0 measure definition none 0#usize ⦃ r =>
      r = definition.tables.val.find? (fun t => decide (t.measure = measure)) ⦄ := by
  unfold eval.context.Ctx.size_row_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : Option ir.program.Table × Usize) =>
      definition.tables.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ definition.tables.val.length ∧
      q.1 = (definition.tables.val.take q.2.val).find? (fun t => decide (t.measure = measure)))
  · rintro ⟨tb, t⟩ ⟨ht, hq⟩
    simp only at ht hq ⊢
    unfold eval.context.Ctx.size_row_loop0.body
    cases tb with
    | some x =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      exact (gvCtx_find_take_some _ _ _ hq.symm).symm
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      by_cases hc : t < alloc.vec.Vec.len definition.tables
      · have hc' : t.val < definition.tables.val.length := by simpa [alloc.vec.Vec.len] using hc
        simp only [hc, ↓reduceIte]
        step as ⟨t1, ht1⟩
        by_cases hm : t1.measure = measure
        · simp only [hm, ↓reduceIte, Std.bind_ok]
          step as ⟨t2, ht2⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [ht2, gvCtx_find_take_succ _ _ _ hc', ← hq, ← hm]
          subst ht1
          simp [hm]
        · simp only [hm, ↓reduceIte, Std.bind_ok]
          step as ⟨t2, ht2⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [ht2, gvCtx_find_take_succ _ _ _ hc', ← hq]
          subst ht1
          simp [hm]
      · simp only [hc, ↓reduceIte, spec_ok]
        have hc' : definition.tables.val.length ≤ t.val := by simpa [alloc.vec.Vec.len] using hc
        rw [List.take_of_length_le hc'] at hq
        exact hq
  · exact ⟨by simp, by simp⟩

/-- The first row with a name. -/
theorem gvCtx_size_loop1 (unit : Usize) (table : ir.program.Table) :
    eval.context.Ctx.size_row_loop1 unit table none 0#usize ⦃ r =>
      r = (table.rows.val.find? (fun x => decide (x.name = unit))).map (·.size) ⦄ := by
  unfold eval.context.Ctx.size_row_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : Option Usize × Usize) => table.rows.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ table.rows.val.length ∧
      q.1 = ((table.rows.val.take q.2.val).find? (fun x => decide (x.name = unit))).map (·.size))
  · rintro ⟨fd, r⟩ ⟨hr, hq⟩
    simp only at hr hq ⊢
    unfold eval.context.Ctx.size_row_loop1.body
    cases fd with
    | some x =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      obtain ⟨y, hy, _⟩ := Option.map_eq_some_iff.mp hq.symm
      rw [gvCtx_find_take_some _ _ _ hy]
      rw [hy] at hq
      exact hq
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      by_cases hc : r < alloc.vec.Vec.len table.rows
      · have hc' : r.val < table.rows.val.length := by simpa [alloc.vec.Vec.len] using hc
        simp only [hc, ↓reduceIte]
        step as ⟨ur, hur⟩
        have hq' : (table.rows.val.take r.val).find? (fun x => decide (x.name = unit)) = none := by
          cases h : (table.rows.val.take r.val).find? (fun x => decide (x.name = unit)) with
          | none => rfl
          | some y => rw [h] at hq; simp at hq
        by_cases hm : ur.name = unit
        · simp only [hm, ↓reduceIte, Std.bind_ok]
          step as ⟨r1, hr1⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hr1, gvCtx_find_take_succ _ _ _ hc', hq']
          subst hur
          simp [hm]
        · simp only [hm, ↓reduceIte, Std.bind_ok]
          step as ⟨r1, hr1⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hr1, gvCtx_find_take_succ _ _ _ hc', hq']
          subst hur
          simp [hm]
      · simp only [hc, ↓reduceIte, spec_ok]
        have hc' : table.rows.val.length ≤ r.val := by simpa [alloc.vec.Vec.len] using hc
        rw [List.take_of_length_le hc'] at hq
        exact hq
  · exact ⟨by simp, by simp⟩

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

theorem gvCtx_size_row (d measure unit : Usize) (ctx : eval.context.Ctx) :
    eval.context.Ctx.size_row ctx d measure unit ⦃ r =>
      match ctx.program.definitions.val[d.val]? with
      | none => r = none
      | some D =>
        r = ((D.tables.val.find? (fun t => decide (t.measure = measure))).bind fun t =>
          (t.rows.val.find? (fun x => decide (x.name = unit))).map (·.size)) ⦄ := by
  unfold eval.context.Ctx.size_row eval.context.Ctx.definition
  by_cases hc : d < alloc.vec.Vec.len ctx.program.definitions
  · have hc' : d.val < ctx.program.definitions.val.length := by simpa [alloc.vec.Vec.len] using hc
    simp only [hc, ↓reduceIte]
    step as ⟨D, hD⟩
    simp only [List.getElem?_eq_getElem hc']
    simp only [← hD]
    refine spec_bind (gvCtx_size_loop0 measure D) ?_
    intro tb htb
    cases tb with
    | none => rw [← htb]; simp only [spec_ok, Option.bind_none]
    | some t1 =>
      rw [← htb]
      simp only [Option.bind_some]
      exact gvCtx_size_loop1 unit t1
  · simp only [hc, ↓reduceIte]
    have hc' : ctx.program.definitions.val.length ≤ d.val := by simpa [alloc.vec.Vec.len] using hc
    simp [List.getElem?_eq_none hc']

theorem gvSizeRow_proof : GvSizeRow := by
  intro ctx heap c L memo es d m u h
  have hprog := h.1.1
  refine spec_mono (gvCtx_size_row d m u ctx) ?_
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

theorem gvCtx_unit_loop (ctx : eval.context.Ctx) (d measure unit : Usize) :
    eval.context.Ctx.unit_rank_loop ctx d measure unit false 0#usize 0#usize ⦃ r =>
      ((ctx.annotations.unit_ranks.val.find? (gvUnitPred d.val measure.val unit.val)) = none →
        r.val = 0) ∧
      ∀ x, ctx.annotations.unit_ranks.val.find? (gvUnitPred d.val measure.val unit.val) = some x →
        r.val = x.rank.val ⦄ := by
  unfold eval.context.Ctx.unit_rank_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize × Usize) =>
      ctx.annotations.unit_ranks.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ ctx.annotations.unit_ranks.val.length ∧
      ((ctx.annotations.unit_ranks.val.take q.2.2.val).find?
          (gvUnitPred d.val measure.val unit.val) = none → q.1 = false ∧ q.2.1.val = 0) ∧
      ∀ x, (ctx.annotations.unit_ranks.val.take q.2.2.val).find?
          (gvUnitPred d.val measure.val unit.val) = some x → q.1 = true ∧ q.2.1.val = x.rank.val)
  · rintro ⟨fd, rk, i⟩ ⟨hi, hn, hs⟩
    simp only at hi hn hs ⊢
    unfold eval.context.Ctx.unit_rank_loop.body
    cases fd with
    | true =>
      simp only [↓reduceIte, spec_ok]
      cases hf : (ctx.annotations.unit_ranks.val.take i.val).find?
          (gvUnitPred d.val measure.val unit.val) with
      | none => have := (hn hf).1; simp at this
      | some x =>
        refine ⟨fun h => ?_, fun y hy => ?_⟩
        · rw [gvCtx_find_take_some _ _ _ hf] at h; simp at h
        · rw [gvCtx_find_take_some _ _ _ hf] at hy
          cases hy
          exact (hs x hf).2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hn0 : (ctx.annotations.unit_ranks.val.take i.val).find?
          (gvUnitPred d.val measure.val unit.val) = none := by
        cases hf : (ctx.annotations.unit_ranks.val.take i.val).find?
            (gvUnitPred d.val measure.val unit.val) with
        | none => rfl
        | some x => have := (hs x hf).1; simp at this
      have hr0 : rk.val = 0 := (hn hn0).2
      by_cases hc : i < alloc.vec.Vec.len ctx.annotations.unit_ranks
      · have hc' : i.val < ctx.annotations.unit_ranks.val.length := by
          simpa [alloc.vec.Vec.len] using hc
        simp only [hc, ↓reduceIte]
        step as ⟨u, hu⟩
        subst hu
        have hp : gvUnitPred d.val measure.val unit.val ctx.annotations.unit_ranks.val[i.val] =
            decide (ctx.annotations.unit_ranks.val[i.val].definition = d ∧
              ctx.annotations.unit_ranks.val[i.val].measure = measure ∧
              ctx.annotations.unit_ranks.val[i.val].unit = unit) := by
          simp only [gvUnitPred, gvCtx_usize_beq, Bool.decide_and, Bool.and_assoc]
        by_cases h3 : ctx.annotations.unit_ranks.val[i.val].definition = d ∧
              ctx.annotations.unit_ranks.val[i.val].measure = measure ∧
              ctx.annotations.unit_ranks.val[i.val].unit = unit
        · obtain ⟨h1, h2, h3⟩ := h3
          simp only [h1, h2, h3, ↓reduceIte, Std.bind_ok]
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, ?_, by omega⟩
          · rw [hi2]
            intro h
            rw [gvCtx_find_take_succ _ _ _ hc', hn0, hp] at h
            simp [h1, h2, h3] at h
          · rw [hi2]
            intro x hx
            rw [gvCtx_find_take_succ _ _ _ hc', hn0, hp] at hx
            simp [h1, h2, h3] at hx
            subst hx
            rfl
        · have hne : ¬ (ctx.annotations.unit_ranks.val[i.val].definition = d ∧
              ctx.annotations.unit_ranks.val[i.val].measure = measure ∧
              ctx.annotations.unit_ranks.val[i.val].unit = unit) := h3
          have hcase : (if ctx.annotations.unit_ranks.val[i.val].definition = d then
              if ctx.annotations.unit_ranks.val[i.val].measure = measure then
                if ctx.annotations.unit_ranks.val[i.val].unit = unit then
                  (ok (true, ctx.annotations.unit_ranks.val[i.val].rank) : Result (Bool × Usize))
                else ok (false, rk) else ok (false, rk) else ok (false, rk)) = ok (false, rk) := by
            by_cases a1 : ctx.annotations.unit_ranks.val[i.val].definition = d
            · by_cases a2 : ctx.annotations.unit_ranks.val[i.val].measure = measure
              · have a3 : ¬ ctx.annotations.unit_ranks.val[i.val].unit = unit :=
                  fun a3 => hne ⟨a1, a2, a3⟩
                simp [a1, a2, a3]
              · simp [a1, a2]
            · simp [a1]
          simp only [hcase, Std.bind_ok]
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, ?_, by omega⟩
          · rw [hi2]
            exact fun _ => hr0
          · rw [hi2]
            intro x hx
            rw [gvCtx_find_take_succ _ _ _ hc', hn0, hp] at hx
            simp [hne] at hx
      · simp only [hc, ↓reduceIte, spec_ok]
        have hc' : ctx.annotations.unit_ranks.val.length ≤ i.val := by
          simpa [alloc.vec.Vec.len] using hc
        rw [List.take_of_length_le hc'] at hn0
        exact ⟨fun _ => hr0, fun x hx => by rw [hn0] at hx; simp at hx⟩
  · exact ⟨by simp, fun _ => ⟨rfl, rfl⟩, fun x hx => by simp at hx⟩

/-- The first entry of a member rank for a member. -/
def gvMemberPred (d l : Nat) (x : ir.annotations.MemberAnn) : Bool :=
  x.definition.val == d && x.label.val == l

theorem gvCtx_member_loop (ctx : eval.context.Ctx) (d label : Usize)
    (hroots : ∀ m ∈ ctx.annotations.members.val, m.root.val < ctx.annotations.nodes.val.length) :
    eval.context.Ctx.member_rank_loop ctx d label false 0#usize 0#usize ⦃ r =>
      ((ctx.annotations.members.val.find? (gvMemberPred d.val label.val)) = none → r.val = 0) ∧
      ∀ x, ctx.annotations.members.val.find? (gvMemberPred d.val label.val) = some x →
        ∃ n, ctx.annotations.nodes.val[x.root.val]? = some n ∧ r.val = n.rank.val ⦄ := by
  unfold eval.context.Ctx.member_rank_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize × Usize) => ctx.annotations.members.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ ctx.annotations.members.val.length ∧
      ((ctx.annotations.members.val.take q.2.2.val).find? (gvMemberPred d.val label.val) = none →
        q.1 = false ∧ q.2.1.val = 0) ∧
      ∀ x, (ctx.annotations.members.val.take q.2.2.val).find? (gvMemberPred d.val label.val) =
          some x → q.1 = true ∧ ∃ n, ctx.annotations.nodes.val[x.root.val]? = some n ∧
            q.2.1.val = n.rank.val)
  · rintro ⟨fd, rk, i⟩ ⟨hi, hn, hs⟩
    simp only at hi hn hs ⊢
    unfold eval.context.Ctx.member_rank_loop.body
    cases fd with
    | true =>
      simp only [↓reduceIte, spec_ok]
      cases hf : (ctx.annotations.members.val.take i.val).find?
          (gvMemberPred d.val label.val) with
      | none => have := (hn hf).1; simp at this
      | some x =>
        refine ⟨fun h => ?_, fun y hy => ?_⟩
        · rw [gvCtx_find_take_some _ _ _ hf] at h; simp at h
        · rw [gvCtx_find_take_some _ _ _ hf] at hy
          cases hy
          exact (hs x hf).2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hn0 : (ctx.annotations.members.val.take i.val).find?
          (gvMemberPred d.val label.val) = none := by
        cases hf : (ctx.annotations.members.val.take i.val).find?
            (gvMemberPred d.val label.val) with
        | none => rfl
        | some x => have := (hs x hf).1; simp at this
      have hr0 : rk.val = 0 := (hn hn0).2
      by_cases hc : i < alloc.vec.Vec.len ctx.annotations.members
      · have hc' : i.val < ctx.annotations.members.val.length := by
          simpa [alloc.vec.Vec.len] using hc
        simp only [hc, ↓reduceIte]
        step as ⟨u, hu⟩
        subst hu
        have hroot := hroots _ (List.getElem_mem hc')
        have hp : gvMemberPred d.val label.val ctx.annotations.members.val[i.val] =
            decide (ctx.annotations.members.val[i.val].definition = d ∧
              ctx.annotations.members.val[i.val].label = label) := by
          simp only [gvMemberPred, gvCtx_usize_beq, Bool.decide_and]
        by_cases h3 : ctx.annotations.members.val[i.val].definition = d ∧
              ctx.annotations.members.val[i.val].label = label
        · obtain ⟨h1, h2⟩ := h3
          simp only [h1, h2, ↓reduceIte]
          step as ⟨an, han⟩
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, ?_, by omega⟩
          · rw [hi2]
            intro h
            rw [gvCtx_find_take_succ _ _ _ hc', hn0, hp] at h
            simp [h1, h2] at h
          · rw [hi2]
            intro x hx
            rw [gvCtx_find_take_succ _ _ _ hc', hn0, hp] at hx
            simp [h1, h2] at hx
            subst hx
            refine ⟨an, ?_, rfl⟩
            rw [List.getElem?_eq_getElem hroot, han]
        · have hne : ¬ (ctx.annotations.members.val[i.val].definition = d ∧
              ctx.annotations.members.val[i.val].label = label) := h3
          have hcase : (if ctx.annotations.members.val[i.val].definition = d then
              if ctx.annotations.members.val[i.val].label = label then
                (do
                  let an ← ctx.annotations.nodes.index_usize
                    ctx.annotations.members.val[i.val].root
                  ok (true, an.rank) : Result (Bool × Usize))
              else ok (false, rk) else ok (false, rk)) = ok (false, rk) := by
            by_cases a1 : ctx.annotations.members.val[i.val].definition = d
            · have a2 : ¬ ctx.annotations.members.val[i.val].label = label :=
                fun a2 => hne ⟨a1, a2⟩
              simp [a1, a2]
            · simp [a1]
          simp only [hcase, Std.bind_ok]
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, ?_, by omega⟩
          · rw [hi2]
            exact fun _ => hr0
          · rw [hi2]
            intro x hx
            rw [gvCtx_find_take_succ _ _ _ hc', hn0, hp] at hx
            simp [hne] at hx
      · simp only [hc, ↓reduceIte, spec_ok]
        have hc' : ctx.annotations.members.val.length ≤ i.val := by
          simpa [alloc.vec.Vec.len] using hc
        rw [List.take_of_length_le hc'] at hn0
        exact ⟨fun _ => hr0, fun x hx => by rw [hn0] at hx; simp at hx⟩
  · exact ⟨by simp, fun _ => ⟨rfl, rfl⟩, fun x hx => by simp at hx⟩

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
  refine spec_mono (gvCtx_unit_loop ctx d m u) ?_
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
  refine spec_mono (gvCtx_member_loop ctx d l hroots) ?_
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
