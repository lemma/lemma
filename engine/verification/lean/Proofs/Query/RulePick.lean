module
public import Proofs.Query.TopRead

public import Proofs.Query.WorldForce
public import Proofs.Query.WorldStage

/-! **The unknown element of a list and a pick from a list that may be present**: `element_rules` and
`pick_rules` of `world.rs`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open plan.occurrences.Direct.Insts

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-- The list place of an element binder bound to a pending thunk. -/
theorem elemList_of {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} (hpos : Φ.positions[k]? = some 0)
    (hb : Φ.binders[k]? = some (.pending l Ψ)) : elemList? ⟨Φ, .binder k⟩ = some ⟨Ψ, l⟩ := by
  simp only [Frame.positions, Frame.binders, List.getElem?_map] at hpos hb
  simp only [elemList?]
  cases e : Φ.bound[k]? with
  | none => rw [e] at hpos; cases hpos
  | some y =>
    rw [e] at hpos hb
    obtain ⟨⟨t, n⟩, x⟩ := y
    simp only [Option.map_some, Option.some.injEq] at hpos hb
    subst hpos hb
    rfl

/-- No list place for an element binder bound to a ready thunk. -/
theorem elemList_ready {Φ : Frame} {k : Nat} {v : Value}
    (hb : Φ.binders[k]? = some (.ready v)) : elemList? ⟨Φ, .binder k⟩ = none := by
  simp only [Frame.binders, List.getElem?_map] at hb
  simp only [elemList?]
  cases e : Φ.bound[k]? with
  | none => rfl
  | some y =>
    rw [e] at hb
    obtain ⟨⟨t, n⟩, x⟩ := y
    simp only [Option.map_some, Option.some.injEq] at hb
    subst hb
    rfl

/-- **`World::element_rules`**: the unknown element of a list. -/
theorem element_rules_spec (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    (hfit : Fit heap 0) {rep : eval.query.table.Rep} {B : ARep} (hB : RepOf nodes heap rep B)
    {reads : eval.query.table.IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S) :
    eval.query.world.World.element_rules Lemma_irEvalQueryWorldRunBuffer directIds W heap pi rep reads () ⦃ r => r.2.2.1 = heap ∧
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 heap fun _ ps' =>
        RepOf nodes heap r.2.2.2.1 (elementRep R E π B) ∧
        PlacesOf ps' r.2.2.2.2.1 (fun σ => S σ ∨ σ ∈ elemReads w R π) ∧
        (∀ lp, elemList? π = some lp → Late.ARec.Rep w lp (R lp)) ∧
        (¬ w.cut → ∀ lp, elemList? π = some lp → ∀ e Ψ, Thunk.pending e Ψ ∈ (R lp).elems →
          Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩)) ⦄ := by
  have hfit64 : Fit heap 64 := by unfold Fit at hfit ⊢; omega
  have hfit16 : Fit heap 16 := by unfold Fit at hfit ⊢; omega
  have hw := A.known.wf
  have hN := A.known.core.nodesEq
  have H := hS.fam.ranked
  have hp := A.rep
  have hgood := A.good
  obtain ⟨Φ, x⟩ := π
  unfold eval.query.world.World.element_rules
  refine spec_bind (is_element_spec hN hw hp) ?_
  intro b hbi
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    have hne : ¬ (⟨Φ, x⟩ : Place).IsElement := fun h' => by cases hbi.mpr h'
    have hnone : elemList? ⟨Φ, x⟩ = none := by
      cases e : elemList? ⟨Φ, x⟩ with
      | none => rfl
      | some lp => exact absurd (Lemma.Ir.RecordJoin.elemList?_isElement e) hne
    refine ⟨trivial, A.ok ⟨?_, hr.congr fun σ => ?_, ?_, ?_⟩⟩
    · simp only [elementRep, hnone, hne, ↓reduceIte]; exact hB
    · simp [elemReads, hnone]
    · simp [hnone]
    · simp [hnone]
  | true =>
    have hel := hbi.mp rfl
    simp only [↓reduceIte]
    obtain ⟨k, hk, hpos⟩ := _root_.id hel
    dsimp only at hk hpos
    subst hk
    obtain ⟨pp,he,hpp⟩ := spec_imp_exists (parts_empty_spec nodes heap)
    obtain ⟨rep1,hj,hrep1⟩ := spec_imp_exists (hB.join_top hw hfit64 hpp)
    have start := direct_copy_result (call := eval.query.table.Parts.try_empty directIds ()) he
    have join := direct_copy_result (call := eval.query.table.Rep.try_join directIds rep (.Top pp) ()) hj
    simp only [start,join,bind_ok,uncurry,eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨u, hu, hku⟩ := exprRep_binder_node hp.2
    rw [s1_node_index W.ctx pi _ (hN ▸ hu), bind_ok]
    dsimp only
    have hkl : u.val < Φ.binders.length := by
      have := (List.getElem?_eq_some_iff.mp hpos).1
      simp only [Frame.positions, List.length_map] at this
      simp only [Frame.binders, List.length_map]
      rw [hku.1]; exact this
    obtain ⟨t, ht, τ, hτ, htτ⟩ := s1_frame_binder_some heap hw hp.1 u hkl
    rw [ht, bind_ok]
    dsimp only
    rw [hku.1] at hτ
    refine spec_bind (pending_place_spec htτ) ?_
    rintro o ⟨ho1, ho2⟩
    cases τ with
    | ready v =>
      rw [ho1 v rfl]
      simp only [spec_ok]
      have hnone := elemList_ready hτ
      refine ⟨trivial, A.ok ⟨?_, hr.congr fun σ => ?_, ?_, ?_⟩⟩
      · simp only [elementRep, hnone, hel, ↓reduceIte]; exact hrep1
      · simp [elemReads, hnone]
      · simp [hnone]
      · simp [hnone]
    | pending l Ψ =>
      obtain ⟨lp, rfl, hlp⟩ := ho2 l Ψ rfl
      dsimp only
      have hsome := elemList_of hpos hτ
      obtain ⟨op, hop⟩ : ∃ op, Φ.bound[k]? = some ((.pending l Ψ, 0), op) := by
        simp only [Frame.positions, Frame.binders, List.getElem?_map] at hpos hτ
        cases e : Φ.bound[k]? with
        | none => rw [e] at hpos; cases hpos
        | some y =>
          rw [e] at hpos hτ
          obtain ⟨⟨t, n⟩, x⟩ := y
          simp only [Option.map_some, Option.some.injEq] at hpos hτ
          subst hpos hτ
          exact ⟨x, rfl⟩
      simp only [WorldStorage.try_recall_eq,Std.bind_assoc,uncurry,bind_ok]
      refine spec_bind (recall_spec A hlp (below_element H hgood hop)) ?_
      rintro ⟨r, W1⟩ hr1
      cases r with
      | Err h =>
        simp only [bind_ok, from_halt, spec_ok]
        exact ⟨trivial, hr1.err⟩
      | Ok lr =>
        simp only [bind_ok]
        obtain ⟨ps1, n, M, K, hlr⟩ := hr1
        dsimp only at M K hlr
        have A1 := A.next M K
        have hrec := hlr.2.1
        refine spec_mono (by_elements_spec A1 hfit16 hlr
          (fun e Ψ' h => have he := (hrec.elems _).mpr (Or.inl h)
            ⟨(H.elem (H.element hgood hop).1 he).1,
              (Late.within_element hop).trans (Late.within_elem H (H.element hgood hop).1 he)⟩)
          (fun hc e Ψ' h => below_elem H (not_leaf_of (by simp) (by simp)) (H.element hgood hop)
            (Late.within_element hop) (fun h => absurd h hc)
            ((hrec.elems _).mpr (Or.inl h))) hrep1 (hr.mono M.step.places)) ?_
        rintro ⟨r2, W2, heap2, rep2, reads2, ⟨⟩⟩ ⟨hh, h2⟩
        refine ⟨hh, (Post.after M h2).mono ?_⟩
        rintro _ ps2 ⟨h3, h4, h5⟩
        refine ⟨?_, h4.congr fun σ => ?_, ?_, ?_⟩
        · simp only [elementRep, hsome, hel, ↓reduceIte]; exact h3
        · by_cases hc : w.cut <;> simp [elemReads, hsome, hc]
        · intro lp' hl'
          rw [hsome] at hl'; cases hl'
          exact hrec
        · intro hc lp' hl'
          rw [hsome] at hl'; cases hl'
          exact h5 hc

/-- The list an expression picks from (`picks_from`, `Expr.picksFrom?`). -/
def PicksRep (nodes : List ir.program.Node) (o : Option Usize) (y : Option Expr) : Prop :=
  (o = none ∧ y = none) ∨ ∃ u l, o = some u ∧ y = some l ∧ ExprRep nodes u.val l

/-- **`picks_from`** of the node of an expression. -/
theorem picks_from_spec {i : Nat} {x : Expr} (hx : ExprRep nodes i x) :
    ∃ n, nodes[i]? = some n ∧
      eval.query.world.picks_from n ⦃ o => PicksRep nodes o x.picksFrom? ⦄ := by
  cases hx <;> refine ⟨_, by assumption, ?_⟩ <;>
    simp [eval.query.world.picks_from, Expr.picksFrom?, PicksRep] <;> assumption

/-- **`World::pick_rules`**: a pick from a list that may be present. -/
theorem pick_rules_spec (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    (hfit : Fit heap 0) {rep : eval.query.table.Rep} {B : ARep} (hB : RepOf nodes heap rep B)
    {reads : eval.query.table.IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S) :
    eval.query.world.World.pick_rules Lemma_irEvalQueryWorldRunBuffer directIds W heap pi rep reads () ⦃ r => r.2.2.1 = heap ∧
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 heap fun _ ps' =>
        RepOf nodes heap r.2.2.2.1 (pickRep R E π B) ∧
        PlacesOf ps' r.2.2.2.2.1 (fun σ => S σ ∨ σ ∈ pickReads w R π) ∧
        (∀ l, π.expr.picksFrom? = some l →
          Late.ARec.Rep w ⟨π.frame, l⟩ (R ⟨π.frame, l⟩)) ∧
        (¬ w.cut → ∀ l, π.expr.picksFrom? = some l → Late.MayBePresent w ⟨π.frame, l⟩ →
          ∀ e Ψ, Thunk.pending e Ψ ∈ (R ⟨π.frame, l⟩).elems →
            Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩)) ⦄ := by
  have hfit64 : Fit heap 64 := by unfold Fit at hfit ⊢; omega
  have hfit16 : Fit heap 16 := by unfold Fit at hfit ⊢; omega
  have hw := A.known.wf
  have hN := A.known.core.nodesEq
  have H := hS.fam.ranked
  have hp := A.rep
  have hgood := A.good
  obtain ⟨Φ, x⟩ := π
  obtain ⟨n, hn, hpk⟩ := picks_from_spec hp.2
  unfold eval.query.world.World.pick_rules
  rw [s1_node_index W.ctx pi n (hN ▸ hn), bind_ok]
  refine spec_bind hpk ?_
  intro o ho
  rcases ho with ⟨rfl, hnone⟩ | ⟨u, l, rfl, hsome, hl⟩
  · simp only [spec_ok]
    refine ⟨trivial, A.ok ⟨?_, hr.congr fun σ => ?_, ?_, ?_⟩⟩
    · simp only [pickRep]; rw [hnone]; exact hB
    · simp [pickReads, hnone]
    · simp [hnone]
    · simp [hnone]
  · dsimp only at hsome ⊢
    have hlp : PlaceRep nodes heap { pi with expr := u } ⟨Φ, l⟩ := ⟨hp.1, hl⟩
    simp only [top_read A hlp,Std.bind_assoc,uncurry]
    refine spec_bind (recall_spec A hlp (below_operand H hgood (Or.inr (Or.inl hsome)))) ?_
    rintro ⟨r, W1⟩ hr1
    simp only
    cases r with
    | Err h =>
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
      exact ⟨trivial, hr1.err⟩
    | Ok lr =>
      simp only [uncurry, Std.bind_assoc, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨ps1, n, M, K, hlr⟩ := hr1
      dsimp only at M K hlr
      have A1 := A.next M K
      have hrec := hlr.2.1
      refine spec_bind (rep_is_top_spec hlr.1.1) ?_
      intro b hbt
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        have hnt : (R ⟨Φ, l⟩).rep.isTop = false := by
          cases e : (R ⟨Φ, l⟩).rep with
          | top P => cases hbt.mpr ⟨P, e⟩
          | _ => rfl
        refine ⟨trivial, ps1, n, M, K, ?_, (hr.mono M.step.places).congr fun σ => ?_, ?_, ?_⟩
        · simp only [pickRep, hsome, hnt, Bool.false_eq_true, ↓reduceIte]; exact hB
        · simp [pickReads, hsome, hnt]
        · intro l' hl'
          rw [hsome] at hl'; cases hl'
          exact hrec
        · intro _ l' hl' hm
          rw [hsome] at hl'; cases hl'
          rw [(Lemma.Ir.AbsStep.rep_isTop hrec).mpr hm] at hnt
          cases hnt
      | true =>
        obtain ⟨P, hP⟩ := hbt.mp rfl
        have htop : (R ⟨Φ, l⟩).rep.isTop = true := by rw [hP]; rfl
        simp only [↓reduceIte]
        obtain ⟨pp,he,hpp⟩ := spec_imp_exists (parts_empty_spec nodes heap)
        obtain ⟨rep1,hj,hrep1⟩ := spec_imp_exists (hB.join_top hw hfit64 hpp)
        have start := direct_copy_result (call := eval.query.table.Parts.try_empty directIds ()) he
        have join := direct_copy_result (call := eval.query.table.Rep.try_join directIds rep (.Top pp) ()) hj
        simp only [start,join,bind_ok,uncurry,eval.query.astep.lists.allocated]
        have hnl : ¬ LeafW w ⟨Φ, x⟩ := by
          refine not_leaf_of ?_ ?_ <;> intros <;> rintro (rfl : x = _) <;>
            simp [Expr.picksFrom?] at hsome
        refine spec_mono (by_elements_spec A1 hfit16 hlr
          (fun e Ψ' h => have he := (hrec.elems _).mpr (Or.inl h)
            have hl := (H.operand hgood (Or.inr (Or.inl hsome))).1
            ⟨(H.elem hl he).1, Late.Within.same.trans (Late.within_elem H hl he)⟩)
          (fun hc e Ψ' h => below_elem H hnl (H.operand hgood (Or.inr (Or.inl hsome)))
            .same (fun h => absurd h hc)
            ((hrec.elems _).mpr (Or.inl h))) hrep1 (hr.mono M.step.places)) ?_
        rintro ⟨r2, W2, heap2, rep2, reads2, ⟨⟩⟩ ⟨hh, h2⟩
        refine ⟨hh, (Post.after M h2).mono ?_⟩
        rintro _ ps2 ⟨h3, h4, h5⟩
        refine ⟨?_, h4.congr fun σ => ?_, ?_, ?_⟩
        · simp only [pickRep, hsome, htop, ↓reduceIte]; exact h3
        · by_cases hc : w.cut <;> simp [pickReads, hsome, htop, hc]
        · intro l' hl'
          rw [hsome] at hl'; cases hl'
          exact hrec
        · intro hc l' hl' _
          rw [hsome] at hl'; cases hl'
          exact h5 hc

end Lemma.Link.WorldEnsure
