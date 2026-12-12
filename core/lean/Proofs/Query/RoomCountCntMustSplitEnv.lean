module
public import Proofs.Query.RoomCountCntMustSplitOriginal

/-! Lexical and member reads in the two interpretations of a captured application. -/

@[expose] public section

namespace Lemma.Link.RoomCount.MustSplit

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.FrameHold Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo Lemma.Link.QueryTop Lemma.Link.RoomQ CntS

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}

structure BudgetEnv (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) (E : Env) (Φ : Frame) (os : List (Nat × Nat))
    (X : Ann) (ga : Prop) : Prop where
  d : E.d = Φ.instance.definition
  ops : ∀ k t pos op l b, Φ.bound[k]? = some ((t, pos), op) → op.bodyOp? = some (l, b) →
    (∀ r, os[k]? = some r → NotAboveP r X) → ReadBudget (c.accepting A L) es ⟨outF Φ k, l⟩ (E.ops.getD k Cnt.zero)
  nm : ∀ l D m, c.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
    (A.member Φ.instance.definition l).Below X →
    ReadBudget (c.accepting A L) es ⟨Φ.instance.frame l, m.expr⟩ (E.low Φ.instance.definition l)
  low : ∀ j l D m, GoodI (c.accepting A L) A j → InstTyW c.prog A j → HoldI (SelectedBind (c.accepting A L) es) j →
    HoldI (CWM (c.accepting A L) (c.widening A L) A) j →
    c.prog.definitions[j.definition]? = some D → D.member l = some m →
    (A.member j.definition l).rank < X.rank → ReadBudget (c.accepting A L) es ⟨j.frame l, m.expr⟩ (E.low j.definition l)
  row : ∀ j l D m, RowOfW c.prog Φ j → GoodI (c.accepting A L) A j → InstTyW c.prog A j →
    HoldI (SelectedBind (c.accepting A L) es) j →
    HoldI (CWM (c.accepting A L) (c.widening A L) A) j →
    c.prog.definitions[j.definition]? = some D → D.member l = some m →
    (A.member j.definition l).rank ≤ X.rank → ReadBudget (c.accepting A L) es ⟨j.frame l, m.expr⟩ (E.row j.definition l)
  arg : ga → ∀ l x Ψ, Φ.instance.argument l = some (.pending x Ψ) →
    (A.member Φ.instance.definition l).rank ≤ X.rank → ReadBudget (c.accepting A L) es ⟨Ψ, x⟩ (E.arg Φ.instance.definition l)

theorem BudgetEnv.push {E : Env} {Φ : Frame} {os : List (Nat × Nat)} {X : Ann} {ga : Prop}
    (hE : BudgetEnv c A L es E Φ os X ga) {e l b : Expr} (hb : e.bodyOp? = some (l, b)) {cost : Cnt}
    {r₀ : Nat × Nat} (hc : NotAboveP r₀ X → ReadBudget (c.accepting A L) es ⟨Φ, l⟩ cost) (t : Thunk) (pos : Nat) :
    BudgetEnv c A L es (E.push cost) (Φ.extend e t pos) (r₀ :: os) X ga := by
  rcases Φ with ⟨i, bs, ow⟩
  refine ⟨hE.d, ?_, hE.nm, hE.low, fun j l D m hr => hE.row j l D m (rowOfW_extend.mp hr),
    hE.arg⟩
  intro k t' pos' op l' b' hk hb' hg
  cases k with
  | zero =>
    simp only [Frame.extend, Frame.bound, Frame.instance, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk
    rw [hb] at hb'
    simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    simp only [Env.push, List.getD_cons_zero]
    exact hc (hg r₀ rfl)
  | succ k =>
    simp only [Frame.extend, Frame.bound, Frame.instance, List.getElem?_cons_succ] at hk
    have h := hE.ops k t' pos' op l' b' hk hb' (fun r hr => hg r (by simpa using hr))
    simp only [Env.push, List.getD_cons_succ]
    have hout : outF (Frame.extend (.mk i bs ow) e t pos) (k + 1) = outF (.mk i bs ow) k := by
      simp [outF, outside, Frame.extend, Frame.bound, Frame.instance, Frame.owner]
    rw [hout]
    exact h

end Lemma.Link.RoomCount.MustSplit
