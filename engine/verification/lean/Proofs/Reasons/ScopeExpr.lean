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

variable {R : Reason → Reason → Prop}

theorem expression_loop_spec (hL : Decide.leastType)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (sh : plan.Shared) (indexes : ReportIndexes rp ra P A sh)
    (hSe : SealedRep sh.facts.sealed.val P A)
    (e0 : Expr) (a0 : Ann) (hHE : P.HasExpr e0) (fit : Bool)
    (hfit : fit = true → Ann.Fits a0 e0) (hsz : Ann.size a0 < nodeLimit) (d expr : Usize)
    (dl : Nat) (hd : NatRep d dl) (hE : ExprRep rp.exprs.nodes.val expr.val e0)
    (hbig : annSize a0 < nodeLimit)
    (positions : alloc.vec.Vec plan.scope_reasons.AnnPos) (L : List (Nd × List Nat))
    (hpos : List.Forall₂ (PosRep rp ra) positions.val L)
    (marked : fit = false → MarksAfter positions.val L 0)
    (hL1 : ∀ it ∈ L, follow kidsB it.2 (e0, a0, false) = some it.1)
    (spot : plan.reports.Spot) (start : Usize) (out0 : List plan.reports.Report)
    (Q0 : Reason → Prop) (i : Usize) (hi : i.val ≤ L.length)
    (out : alloc.vec.Vec plan.reports.Report) (new0 : List plan.reports.Report)
    (hout : out.val = out0 ++ new0) (hs : start.val = out0.length) (hnew0 : ScAre R spot new0 Q0)
    (hroom : out0.length + new0.length + 6 * (L.length - i.val) ≤ Usize.max)
    (sorted : L.Pairwise fun a b => PathBefore a.2 b.2)
    (hord : ∀ y c, ExprQ P A dl e0 a0 fit y → ¬ Q0 y →
      (Q0 c ∨ (ExprQ P A dl e0 a0 fit c ∧ SlotBefore c y)) → R c y) :
    plan.scope_reasons.emit_positions_loop directReports rp ra sh d expr fit (spot, start) () out positions i ⦃ r =>
      ∃ out', r = (.Ok out',()) ∧
      ∃ new, out'.val = out0 ++ new ∧ new.length ≤ new0.length + 6 * (L.length - i.val) ∧
        ScAre R spot new (fun c => Q0 c ∨ ∃ j, i.val ≤ j ∧ ∃ it, L[j]? = some it ∧
          PosQ P A dl e0 fit it c) ⦄ := by
  unfold plan.scope_reasons.emit_positions_loop plan.scope_reasons.emit_positions_loop.body
  have hplen := hpos.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : plan.Shared × Unit × alloc.vec.Vec plan.reports.Report × Usize) => L.length - q.2.2.2.val)
    (inv := fun q => q.1 = sh ∧ i.val ≤ q.2.2.2.val ∧ q.2.2.2.val ≤ L.length ∧ ∃ new, q.2.2.1.val = out0 ++ new ∧
      new.length ≤ new0.length + 6 * (q.2.2.2.val - i.val) ∧
      ScAre R spot new (fun c => Q0 c ∨ ∃ j, i.val ≤ j ∧ j < q.2.2.2.val ∧ ∃ it, L[j]? = some it ∧
        PosQ P A dl e0 fit it c))
  · rintro ⟨saved, host, q, k⟩ ⟨hsaved, hik, hkL, new, hq, hl, hS⟩
    change saved = sh at hsaved
    subst saved
    cases host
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
      have ordered : ∀ y c, PosQ P A dl e0 fit it y → ¬ Q0 y →
          (Q0 c ∨ (∃ j, i.val ≤ j ∧ j < k.val ∧ ∃ it', L[j]? = some it' ∧ PosQ P A dl e0 fit it' c) ∨
            (PosQ P A dl e0 fit it c ∧ c.slot.2.2 < y.slot.2.2)) → R c y := by
        intro y c hy fresh hc
        refine hord y c ⟨it.2,it.1,hmem,hy⟩ fresh ?_
        rcases hc with q | ⟨j,-,hj2,it',hit',hP⟩ | ⟨hP,sub⟩
        · exact .inl q
        · refine .inr ⟨⟨it'.2,it'.1,hL1 it' (List.mem_of_getElem? hit'),hP⟩,.inl ?_⟩
          rw [(posQ_slot hP).2,(posQ_slot hy).2]
          obtain ⟨hj',rfl⟩ := List.getElem?_eq_some_iff.mp hit'
          obtain ⟨hk',rfl⟩ := List.getElem?_eq_some_iff.mp hit
          exact List.pairwise_iff_getElem.mp sorted j k.val hj' hk' hj2
        · exact .inr ⟨⟨it.2,it.1,hmem,hP⟩,.inr ⟨(posQ_slot hP).2.trans (posQ_slot hy).2.symm,sub⟩⟩
      obtain ⟨_,call,out1,rfl,new1, hq1, hl1, hS1⟩ := Lemma.Proofs.spec_imp_exists
        (position_reasons_spec hL hin indexes.members e0 a0 hHE fit hfit hsz d expr dl hd hE ap it hreps
        (fun bad => marked bad _ (Nat.zero_le _) ap it hap hit) hmem hnl spot start q out0 new hq hs _ hS (by omega)
        (fun y c hy fresh hc => ordered y c (.inl hy) (fun q => fresh (.inl q)) (by
          rcases hc with (q | ⟨j,hj1,hj2,it',hit',hP⟩) | ⟨hP,sub⟩
          · exact .inl q
          · exact .inr (.inl ⟨j,hj1,hj2,it',hit',hP⟩)
          · exact .inr (.inr ⟨.inl hP,sub⟩))))
      rw [call]
      simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨⟨x, xa, b⟩, ns⟩ := it
      obtain ⟨hpE, hpA, hpb, hpp⟩ := hreps
      simp only at hpE hpA hpb hpp
      obtain ⟨n, hn⟩ := Lemma.Link.ExprRep.node hpE
      rw [vec_idx ap.expr hn]
      simp only [bind_ok]
      step with open_gate hin.1 sh hSe ap.in_body hpE hn as ⟨f, b3, hf, hb3⟩
      subst f
      obtain ⟨_,call,out2,rfl,new2, hq2, hl2, hS2⟩ := Lemma.Proofs.spec_imp_exists
        (add_spec out1 spot start b3 .ApplicationOpen ap.path (.ApplicationOpen ap.path) rfl
        (Reason.applicationOpen ns) hpp (by simp [IsPathReason]) out0 new1 hq1 hs _ hS1
        (fun _ _ => by rw [hq1]; simp; omega)
        (fun h fresh c hc => by
          obtain ⟨hib,ex⟩ := hb3.mp h
          refine ordered _ c (.inr ⟨by rw [← hpb]; exact hib,rfl,ex⟩) (fun q => fresh (.inl (.inl q))) ?_
          rcases hc with (q | earlier) | hP
          · exact .inl q
          · exact .inr (.inl earlier)
          · exact .inr (.inr ⟨.inl hP,(posN_slot hP).2.2⟩)))
      rw [call]
      simp only [bind_ok,uncurry]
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
      refine ⟨q,rfl,new, hq, by rw [← hkL']; exact hl, hS.congr (fun c => ?_)⟩
      constructor
      · rintro (h | ⟨j, hj1, hj2, it', hit', hP⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, hj1, it', hit', hP⟩
      · rintro (h | ⟨j, hj1, it', hit', hP⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, hj1, (List.getElem?_eq_some_iff.mp hit').1.trans_le (by omega), it', hit', hP⟩
  · refine ⟨rfl, le_refl _, hi, new0, hout, by simp, hnew0.congr (fun c => ?_)⟩
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨j, hj1, hj2, -⟩)
      · exact h
      · simp only at hj2
        omega


theorem expression_reasons_spec (hL : Decide.leastType)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (sh : plan.Shared) (indexes : ReportIndexes rp ra P A sh)
    (hSe : SealedRep sh.facts.sealed.val P A)
    (e0 : Expr) (a0 : Ann) (hHE : P.HasExpr e0) (fit : Bool)
    (hfit : fit = true → Ann.Fits a0 e0) (d expr : Usize) (dl : Nat) (hd : NatRep d dl)
    (hE : ExprRep rp.exprs.nodes.val expr.val e0) (ann : plan.AnnRef) (hA : AnnRefRep ra ann a0)
    (spot : plan.reports.Spot) (start : Usize) (out : alloc.vec.Vec plan.reports.Report)
    (out0 new0 : List plan.reports.Report) (hout : out.val = out0 ++ new0)
    (hs : start.val = out0.length) (Q0 : Reason → Prop) (hnew0 : ScAre R spot new0 Q0)
    (hroom : out0.length + new0.length + 6 * nodeLimit ≤ Usize.max)
    (hord : ∀ y c, ExprQ P A dl e0 a0 fit y → ¬ Q0 y →
      (Q0 c ∨ (ExprQ P A dl e0 a0 fit c ∧ SlotBefore c y)) → R c y) :
    plan.scope_reasons.expression_reasons directReports rp ra sh (d, expr, ann) (spot, start) fit ((),out) ⦃ r =>
      ∃ out', r = (.Ok out',()) ∧
      ∃ new, out'.val = out0 ++ new ∧ new.length ≤ new0.length + 6 * nodeLimit ∧
        ScAre R spot new (fun c => Q0 c ∨ ExprQ P A dl e0 a0 fit c) ⦄ := by
  unfold plan.scope_reasons.expression_reasons
  have hsz : Ann.size a0 < nodeLimit := AnnRefRep.size_lt hA
  have hbig : annSize a0 < nodeLimit := annSize_ref_lt hA
  step with ann_positions_spec hin e0 a0 hHE expr ann hE hA as ⟨result,positions,eq,L,hpos,hfol,hpaths,walk,hLlen⟩
  simp only [eq,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,plan.scope_reasons.emit_positions]
  have hL1 : ∀ it ∈ L, follow kidsB it.2 (e0, a0, false) = some it.1 :=
    fun it hit => (hfol it.1 it.2).mpr hit
  have prepare : ∃ v, (if fit = true then ok positions else
      plan.scope_reasons.mark_children rp ra positions) = ok v ∧
      List.Forall₂ (PosRep rp ra) v.val L ∧ (fit = false → MarksAfter v.val L 0) := by
    cases fit
    · simp only [Bool.false_eq_true,ite_false]
      obtain ⟨v,run,rep,marked⟩ := Lemma.Proofs.spec_imp_exists (mark_children_spec hin hHE walk hpos)
      exact ⟨v,run,rep,fun _ => marked⟩
    · exact ⟨positions,rfl,hpos,by simp⟩
  obtain ⟨prepared,run,related,marked⟩ := prepare
  simp only [run,bind_ok]
  step with expression_loop_spec hL hin sh indexes hSe e0 a0 hHE fit hfit hsz d expr dl hd hE hbig prepared L
    related marked hL1 spot start out0 Q0 0#usize (by simp) out new0 hout hs hnew0 (by simp; omega)
    walk.paths hord as ⟨result, out', eq, new, hout', hl, hS⟩
  refine ⟨out',eq,new, hout', by simp at hl; omega, hS.congr (fun c => ?_)⟩
  constructor
  · rintro (h | ⟨j, -, ⟨x, ns⟩, hj, hP⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ns, x, (hfol x ns).mpr (List.mem_of_getElem? hj), hP⟩
  · rintro (h | ⟨ns, x, hx, hP⟩)
    · exact Or.inl h
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ((hfol x ns).mp hx)
      exact Or.inr ⟨j, by simp, (x, ns), hj, hP⟩

end Lemma.Link.SC
