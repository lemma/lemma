module
public import Proofs.Reasons.ScopePos

/-! `expression_reasons` of `engine/src/core/plan/scope_reasons.rs`: the reasons of one expression of a spot,
at every position of the walk of its evidence. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.SC

open Classical

/-- The reasons that hold in the expression `e0` with the evidence `a0`: at a node that the walk of
the evidence reaches. -/
def ExprQ (P : Program) (A : Annotations) (dl : Nat) (e0 : Expr) (a0 : Ann) (fit : Bool)
    (c : Reason) : Prop :=
  ∃ (ns : List Nat) (x : Nd), follow kidsB ns (e0, a0, false) = some x ∧
    PosQ P A dl e0 fit (x, ns) c

theorem expression_loop_spec (hL : Decide.leastType) (hCT : TypesCloneTy)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (sealed : Slice Bool) (hSe : SealedRep sealed.val P A)
    (e0 : Expr) (a0 : Ann) (hHE : P.HasExpr e0) (fit : Bool)
    (hfit : fit = true → Ann.Fits a0 e0) (hsz : Ann.size a0 < nodeLimit) (d expr : Usize)
    (dl : Nat) (hd : NatRep d dl) (hE : ExprRep rp.exprs.nodes.val expr.val e0)
    (hbig : annSize a0 < nodeLimit)
    (positions : alloc.vec.Vec plan.scope_reasons.AnnPos) (L : List (Nd × List Nat))
    (hpos : List.Forall₂ (PosRep rp ra) positions.val L)
    (hL1 : ∀ it ∈ L, follow kidsB it.2 (e0, a0, false) = some it.1)
    (spot : plan.reports.Spot) (start : Usize) (out0 : List plan.reports.Report)
    (Q0 : Reason → Prop) (i : Usize) (hi : i.val ≤ L.length)
    (out : alloc.vec.Vec plan.reports.Report) (new0 : List plan.reports.Report)
    (hout : out.val = out0 ++ new0) (hs : start.val = out0.length) (hnew0 : ScAre spot new0 Q0)
    (hroom : out0.length + new0.length + 6 * (L.length - i.val) ≤ Usize.max) :
    plan.scope_reasons.expression_reasons_loop rp ra sealed (spot, start) fit out d expr positions i ⦃ out' =>
      ∃ new, out'.val = out0 ++ new ∧ new.length ≤ new0.length + 6 * (L.length - i.val) ∧
        ScAre spot new (fun c => Q0 c ∨ ∃ j, i.val ≤ j ∧ ∃ it, L[j]? = some it ∧
          PosQ P A dl e0 fit it c) ⦄ := by
  unfold plan.scope_reasons.expression_reasons_loop plan.scope_reasons.expression_reasons_loop.body
  have hplen := hpos.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.reports.Report × Usize) => L.length - q.2.val)
    (inv := fun q => i.val ≤ q.2.val ∧ q.2.val ≤ L.length ∧ ∃ new, q.1.val = out0 ++ new ∧
      new.length ≤ new0.length + 6 * (q.2.val - i.val) ∧
      ScAre spot new (fun c => Q0 c ∨ ∃ j, i.val ≤ j ∧ j < q.2.val ∧ ∃ it, L[j]? = some it ∧
        PosQ P A dl e0 fit it c))
  · rintro ⟨q, k⟩ ⟨hik, hkL, new, hq, hl, hS⟩
    simp only at hik hkL hq hl hS ⊢
    by_cases hlt : k.val < L.length
    · have hlt' : k < alloc.vec.Vec.len positions := (vec_len_lt positions k).mpr (by omega)
      simp only [hlt', ↓reduceIte]
      obtain ⟨it, hit⟩ : ∃ it, L[k.val]? = some it := ⟨L[k.val], List.getElem?_eq_getElem hlt⟩
      obtain ⟨ap, hap, hreps⟩ := forall₂_getElem?' hpos hit
      simp only [alloc.vec.Vec.index_slice_index]
      rw [vec_idx k hap]
      simp only [bind_ok]
      have hmem := hL1 it (List.mem_of_getElem? hit)
      have hnl : it.2.length < nodeLimit := by
        have := follow_weight weigh_kidsB _ _ _ hmem
        have h2 := (weigh_kidsB).pos it.1
        simp only [wB] at this h2
        have hnr := nodeLimit_room; have hnl := nodeLimit_large; omega
      step with position_reasons_spec hL hCT hin e0 a0 hHE fit hfit hsz d expr dl hd hE ap it hreps
        hmem hnl spot start q out0 new hq hs _ hS (by omega) as ⟨out1, new1, hq1, hl1, hS1⟩
      obtain ⟨⟨x, xa, b⟩, ns⟩ := it
      obtain ⟨hpE, hpA, hpb, hpp⟩ := hreps
      simp only at hpE hpA hpb hpp
      obtain ⟨n, hn⟩ := Lemma.Link.ExprRep.node hpE
      rw [vec_idx ap.expr hn]
      simp only [bind_ok]
      step with open_gate hin.1 sealed hSe ap.in_body hpE hn as ⟨b3, hb3⟩
      step with path_vec_spec ap.path ns hpp as ⟨v3, hv3⟩
      step with add_spec out1 spot start b3 (plan.reports.Reason.ApplicationOpen v3)
        (Reason.applicationOpen ns) hv3 (by simp [IsPathReason]) out0 new1 hq1 hs _ hS1
        (fun _ _ => by rw [hq1]; simp; omega) as ⟨out2, new2, hq2, hl2, hS2⟩
      step as ⟨k1, hk1⟩
      refine ⟨by omega, by omega, ⟨new2, hq2, by omega, hS2.congr (fun c => ?_)⟩, by omega⟩
      constructor
      · rintro (((h | ⟨j, hj1, hj2, it', hit', hP⟩) | hP) | ⟨h3, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, hj1, by omega, it', hit', hP⟩
        · exact Or.inr ⟨k.val, by omega, by omega, _, hit, Or.inl hP⟩
        · obtain ⟨hib, ex⟩ := hb3.mp h3
          exact Or.inr ⟨k.val, by omega, by omega, _, hit,
            Or.inr ⟨by rw [← hpb]; exact hib, rfl, ex⟩⟩
      · rintro (h | ⟨j, hj1, hj2, it', hit', hP⟩)
        · exact Or.inl (Or.inl (Or.inl h))
        · by_cases hjk : j = k.val
          · subst hjk
            rw [hit] at hit'
            cases hit'
            rcases hP with hP | ⟨hbb, rfl, ex⟩
            · exact Or.inl (Or.inr hP)
            · exact Or.inr ⟨hb3.mpr ⟨by rw [hpb]; exact hbb, ex⟩, rfl⟩
          · exact Or.inl (Or.inl (Or.inr ⟨j, hj1, by omega, it', hit', hP⟩))
    · have hlt' : ¬ k < alloc.vec.Vec.len positions := fun h => hlt (by
        have := (vec_len_lt positions k).mp h; omega)
      simp only [hlt', ↓reduceIte, spec_ok]
      have hkL' : k.val = L.length := by omega
      refine ⟨new, hq, by rw [← hkL']; exact hl, hS.congr (fun c => ?_)⟩
      constructor
      · rintro (h | ⟨j, hj1, hj2, it', hit', hP⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, hj1, it', hit', hP⟩
      · rintro (h | ⟨j, hj1, it', hit', hP⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, hj1, (List.getElem?_eq_some_iff.mp hit').1.trans_le (by omega), it', hit', hP⟩
  · refine ⟨le_refl _, hi, new0, hout, by simp, hnew0.congr (fun c => ?_)⟩
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨j, hj1, hj2, -⟩)
      · exact h
      · simp only at hj2
        omega


theorem expression_reasons_spec (hL : Decide.leastType) (hCT : TypesCloneTy)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (sealed : Slice Bool) (hSe : SealedRep sealed.val P A)
    (e0 : Expr) (a0 : Ann) (hHE : P.HasExpr e0) (fit : Bool)
    (hfit : fit = true → Ann.Fits a0 e0) (d expr : Usize) (dl : Nat) (hd : NatRep d dl)
    (hE : ExprRep rp.exprs.nodes.val expr.val e0) (ann : plan.AnnRef) (hA : AnnRefRep ra ann a0)
    (spot : plan.reports.Spot) (start : Usize) (out : alloc.vec.Vec plan.reports.Report)
    (out0 new0 : List plan.reports.Report) (hout : out.val = out0 ++ new0)
    (hs : start.val = out0.length) (Q0 : Reason → Prop) (hnew0 : ScAre spot new0 Q0)
    (hroom : out0.length + new0.length + 6 * nodeLimit ≤ Usize.max) :
    plan.scope_reasons.expression_reasons rp ra sealed (d, expr, ann) (spot, start) fit out ⦃ out' =>
      ∃ new, out'.val = out0 ++ new ∧ new.length ≤ new0.length + 6 * nodeLimit ∧
        ScAre spot new (fun c => Q0 c ∨ ExprQ P A dl e0 a0 fit c) ⦄ := by
  unfold plan.scope_reasons.expression_reasons
  have hsz : Ann.size a0 < nodeLimit := AnnRefRep.size_lt hin.2.2.2.2.2.2 hin.2.2.2.1 hA
  have hbig : annSize a0 < nodeLimit := annSize_ref_lt hin.2.2.2.2.2.2 hin.2.2.2.1 hA
  step with ann_positions_spec hin e0 a0 hHE expr ann hE hA as ⟨positions, L, hpos, hfol, hpaths, hLlen⟩
  have hL1 : ∀ it ∈ L, follow kidsB it.2 (e0, a0, false) = some it.1 :=
    fun it hit => (hfol it.1 it.2).mpr hit
  step with expression_loop_spec hL hCT hin sealed hSe e0 a0 hHE fit hfit hsz d expr dl hd hE hbig positions L
    hpos hL1 spot start out0 Q0 0#usize (by simp) out new0 hout hs hnew0 (by simp; omega)
    as ⟨out', new, hout', hl, hS⟩
  refine ⟨new, hout', by simp at hl; omega, hS.congr (fun c => ?_)⟩
  constructor
  · rintro (h | ⟨j, -, ⟨x, ns⟩, hj, hP⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ns, x, (hfol x ns).mpr (List.mem_of_getElem? hj), hP⟩
  · rintro (h | ⟨ns, x, hx, hP⟩)
    · exact Or.inl h
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ((hfol x ns).mp hx)
      exact Or.inr ⟨j, by simp, (x, ns), hj, hP⟩

end Lemma.Link.SC
