module
public import Proofs.Apply.Rule
public import Proofs.F1.Units
public import Proofs.Steps.GivenCtxRanks
public import Proofs.Steps.GivenContext

/-! Package R4: what the rule of `sizeOf` reads: the size frame, the row of the table. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Apply

open Lemma.Ir Lemma.Link Lemma.Link.Lists Lemma.Link.F1

theorem binds_nil_iff {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    {bs : List eval.heap.Bind} {bl : List ((Thunk × Nat) × Expr)}
    (h : BindsRep nodes cells bs bl) : bs = [] ↔ bl = [] := by
  cases h <;> simp

theorem is_size_frame_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} {f : Usize}
    {Φ : Frame} (h : FrameRep nodes heap.cells.val f.val Φ) :
    eval.units.is_size_frame heap f ⦃ b => (b = true ↔ Φ = Φ.instance.sizeFrame) ⦄ := by
  cases h with
  | @mk _ j bs o I bl ol hc hj hb ho =>
    unfold eval.units.is_size_frame eval.cells.frame_is_bare eval.cells.frame_owner
    rw [given_index_cell heap f _ hc]
    simp only [bind_ok]
    have hbn := binds_nil_iff hb
    have hempty : alloc.vec.Vec.is_empty bs = ok (decide (bs.val = [])) := by
      simp [alloc.vec.Vec.is_empty]
    rw [hempty]
    simp only [bind_ok]
    by_cases hb0 : bs.val = []
    · have hbl : bl = [] := hbn.mp hb0
      simp only [hb0, decide_true, ↓reduceIte]
      simp only [spec_ok]
      cases o with
      | none =>
        cases ol with
        | none => simp [Frame.instance, Instance.sizeFrame, hbl, core.option.Option.is_none]
        | some _ => exact absurd ho (by simp [OptNatRep])
      | some _ =>
        cases ol with
        | none => exact absurd ho (by simp [OptNatRep])
        | some _ => simp [Frame.instance, Instance.sizeFrame, core.option.Option.is_none]
    · have hbl : bl ≠ [] := fun e => hb0 (hbn.mpr e)
      simp only [hb0, decide_false, Bool.false_eq_true, ↓reduceIte, spec_ok]
      simp [Frame.instance, Instance.sizeFrame, hbl]


theorem size_row_char {ctx : eval.context.Ctx} {c : Ctx} (hp : ProgramRep ctx.program c.prog)
    (d m u : Usize) :
    eval.context.Ctx.size_row ctx d m u ⦃ r =>
      (∀ i, r = some i → ∃ D e, c.prog.definitions[d.val]? = some D ∧
        D.size m.val u.val = some e ∧ ExprRep ctx.program.exprs.nodes.val i.val e) ∧
      (∀ D e, c.prog.definitions[d.val]? = some D → D.size m.val u.val = some e →
        ∃ i, r = some i) ⦄ := by
  refine spec_mono (gvCtx_size_row d m u ctx) ?_
  intro r hr
  have h1 := given_forall₂_getElem? hp.1 d.val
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
      simp only [Definition.size]
      cases hl : D.tables.val.find? (fun t => decide (t.measure = m)) with
      | none =>
        rw [hl] at ht
        cases hl' : Dl.tables.find? (fun t => decide (t.measure = m.val)) with
        | none =>
          refine ⟨by simp, ?_⟩
          intro D' e hD' he
          cases Option.some.inj hD'
          simp [hl'] at he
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
            | none =>
              refine ⟨by simp, ?_⟩
              intro D' e hD' he
              cases Option.some.inj hD'
              simp [hl', hf'] at he
            | some y => rw [hf'] at hr2; exact hr2.elim
          | some x =>
            rw [hf] at hr2
            cases hf' : t2.rows.find? (fun x => decide (x.name = u.val)) with
            | none => rw [hf'] at hr2; exact hr2.elim
            | some y =>
              rw [hf'] at hr2
              refine ⟨?_, ?_⟩
              · intro i hi
                simp only [Option.map_some, Option.some.injEq] at hi
                subst hi
                exact ⟨Dl, y.size, rfl, by simp [hl', hf'], hr2.2⟩
              · intro D' e hD' he
                exact ⟨x.size, by simp⟩

end Lemma.Link.Apply
