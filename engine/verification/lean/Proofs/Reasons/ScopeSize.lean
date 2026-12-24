module
public import Proofs.Reasons.ScopeRows

/-! `size_reasons_of` of `engine/src/core/plan/scope_reasons.rs`: the reasons of the rows of the tables of the
spot of a size, each once. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.SC

open Classical

variable {R : Reason → Reason → Prop}

/-- Every reason of `Q` is at a path of the evidence `a`. -/
def PathsIn (a : Ann) (Q : Reason → Prop) : Prop :=
  ∀ c, Q c → (follow annKids (pth c) a).isSome

theorem exprQ_pathsIn (P : Program) (A : Annotations) (dl : Nat) (e0 : Expr) (a0 : Ann) (fit : Bool) :
    PathsIn a0 (ExprQ P A dl e0 a0 fit) := by
  rintro c ⟨ns, ⟨x, xa, b⟩, hf, h⟩
  have hpath := follow_annKids ns (e0, a0, false) (x, xa, b) hf
  simp only at hpath
  rcases posQ_cases h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, Γ, x', -, hcs⟩
  · simp [pth, hpath]
  · simp [pth, hpath]
  · simp [pth, hpath]
  · rcases hcs with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [pth, hpath]

theorem PathsIn.or {a : Ann} {Q Q' : Reason → Prop} (h : PathsIn a Q) (h' : PathsIn a Q') :
    PathsIn a (fun c => Q c ∨ Q' c) := by
  intro c hc
  rcases hc with hc | hc
  · exact h c hc
  · exact h' c hc


/-- The reasons of the rows of one table of the spot. -/
theorem size_rows_spec (hL : Decide.leastType) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (sh : plan.Shared) (indexes : ReportIndexes rp ra P A sh)
    (hSe : SealedRep sh.facts.sealed.val P A)
    (d u t : Usize) (dl ml ul : Nat) (hd : NatRep d dl)
    (hu : NatRep u ul) (rd : ir.program.Definition) (hrd : rp.definitions.val[d.val]? = some rd)
    (D : Definition) (hDl : P.definitions[dl]? = some D) (tb : Table) (htb : tb ∈ D.tables)
    (rt : ir.program.Table) (hrt : rd.tables.val[t.val]? = some rt) (hmt : tb.measure = ml)
    (hrep : TableRep rp.exprs.nodes.val rt tb) (ann : plan.AnnRef) (a : Ann)
    (hA : (∃ rw ∈ tb.rows, rw.name = ul) → AnnRefRep ra ann a) (fit : Bool)
    (hfit : fit = true → ∀ tb' ∈ D.tables, tb'.measure = ml → ∀ rw ∈ tb'.rows, rw.name = ul →
      Ann.Fits a rw.size)
    (spot : plan.reports.Spot) (start : Usize) (out0 : List plan.reports.Report)
    (hout0 : out0.length ≤ Usize.max / 2)
    (Q0 : Reason → Prop) (hQ0 : PathsIn a Q0)
    (hsz : (∃ rw ∈ tb.rows, rw.name = ul) → annSize a < nodeLimit) (r0 : Usize)
    (hr0 : r0.val ≤ tb.rows.length) (out : alloc.vec.Vec plan.reports.Report)
    (new0 : List plan.reports.Report) (hout : out.val = out0 ++ new0)
    (hs : start.val = out0.length) (hnew0 : ScAre R spot new0 Q0)
    (irrefl : ∀ c, ¬ R c c)
    (hord : ∀ j rw, tb.rows[j]? = some rw → rw.name = ul → ∀ y c, ExprQ P A dl rw.size a fit y →
      ¬ (Q0 y ∨ ∃ j', r0.val ≤ j' ∧ j' < j ∧ ∃ rw', tb.rows[j']? = some rw' ∧ rw'.name = ul ∧
        ExprQ P A dl rw'.size a fit y) →
      ((Q0 c ∨ ∃ j', r0.val ≤ j' ∧ j' < j ∧ ∃ rw', tb.rows[j']? = some rw' ∧ rw'.name = ul ∧
        ExprQ P A dl rw'.size a fit c) ∨ (ExprQ P A dl rw.size a fit c ∧ SlotBefore c y)) → R c y) :
    plan.scope_reasons.row_reasons_loop directReports rp ra sh
      (spot, start) () out d t u ann fit r0 ⦃ result =>
      ∃ out', result = (.Ok out',()) ∧
      ∃ new, out'.val = out0 ++ new ∧
        ScAre R spot new (fun c => Q0 c ∨ ∃ j, r0.val ≤ j ∧ ∃ rw, tb.rows[j]? = some rw ∧
          rw.name = ul ∧ ExprQ P A dl rw.size a fit c) ⦄ := by
  unfold plan.scope_reasons.row_reasons_loop
  have hlen : rt.rows.val.length = tb.rows.length := hrep.2.length_eq
  have hDmem : D ∈ P.definitions := List.mem_of_getElem? hDl
  apply loop.spec_decr_nat
    (measure := fun (q : Unit × alloc.vec.Vec plan.reports.Report × Usize) => tb.rows.length - q.2.2.val)
    (inv := fun q => r0.val ≤ q.2.2.val ∧ q.2.2.val ≤ tb.rows.length ∧ ∃ new, q.2.1.val = out0 ++ new ∧
      ScAre R spot new (fun c => Q0 c ∨ ∃ j, r0.val ≤ j ∧ j < q.2.2.val ∧ ∃ rw, tb.rows[j]? = some rw ∧
        rw.name = ul ∧ ExprQ P A dl rw.size a fit c))
  · rintro ⟨host, q, r⟩ ⟨hr1, hr2, new, hq, hS⟩
    cases host
    simp only at hr1 hr2 hq hS ⊢
    unfold plan.scope_reasons.row_reasons_loop.body
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    rw [vec_idx t hrt]
    simp only [bind_ok]
    by_cases hlt : r.val < tb.rows.length
    · have hlt' : r < alloc.vec.Vec.len rt.rows := (vec_len_lt rt.rows r).mpr (by omega)
      simp only [hlt', ↓reduceIte]
      obtain ⟨rw, hrw⟩ : ∃ rw, tb.rows[r.val]? = some rw :=
        ⟨tb.rows[r.val], List.getElem?_eq_getElem hlt⟩
      obtain ⟨rr, hrr, hrow⟩ := PremRow_of_rep hrep hrw
      rw [vec_idx r hrr]
      simp only [bind_ok]
      have hrmem : rw ∈ tb.rows := List.mem_of_getElem? hrw
      have hHE := hasExpr_row hDmem htb hrmem
      have hnm : rr.name = u ↔ rw.name = ul := by
        constructor
        · intro h; have := hrow.1.1; have := hu.1; rw [h] at *; omega
        · intro h; apply UScalar.eq_of_val_eq; have := hrow.1.1; have := hu.1; omega
      have advance (tail : List plan.reports.Report) (hS1 : ScAre R spot tail (fun c =>
          (Q0 c ∨ ∃ j, r0.val ≤ j ∧ j < r.val ∧ ∃ rw, tb.rows[j]? = some rw ∧
            rw.name = ul ∧ ExprQ P A dl rw.size a fit c) ∨
          (rr.name = u ∧ ExprQ P A dl rw.size a fit c))) :
          ScAre R spot tail (fun c => Q0 c ∨ ∃ j, r0.val ≤ j ∧ j < r.val + 1 ∧ ∃ rw,
            tb.rows[j]? = some rw ∧ rw.name = ul ∧ ExprQ P A dl rw.size a fit c) := by
        refine hS1.congr (fun c => ?_)
        constructor
        · rintro ((h | ⟨j, hj1, hj2, rw', hrw', hn', hE⟩) | ⟨hname, hE⟩)
          · exact Or.inl h
          · exact Or.inr ⟨j, hj1, by omega, rw', hrw', hn', hE⟩
          · exact Or.inr ⟨r.val, hr1, by omega, rw, hrw, hnm.mp hname, hE⟩
        · rintro (h | ⟨j, hj1, hj2, rw', hrw', hn', hE⟩)
          · exact Or.inl (Or.inl h)
          · by_cases hjr : j = r.val
            · subst hjr
              rw [hrw] at hrw'
              cases hrw'
              exact Or.inr ⟨hnm.mpr hn', hE⟩
            · exact Or.inl (Or.inr ⟨j, hj1, by omega, rw', hrw', hn', hE⟩)
      by_cases hname : rr.name = u
      · simp only [hname, ↓reduceIte]
        have hQcur : PathsIn a (fun c => Q0 c ∨ ∃ j, r0.val ≤ j ∧ j < r.val ∧ ∃ rw, tb.rows[j]? = some rw ∧
            rw.name = ul ∧ ExprQ P A dl rw.size a fit c) := by
          refine hQ0.or ?_
          rintro c ⟨j, -, -, rw', -, -, hE⟩
          exact exprQ_pathsIn P A dl rw'.size a fit c hE
        have hlq := scAre_length_le irrefl hS a hQcur
        have hsz' := hsz ⟨rw, hrmem, hnm.mp hname⟩
        have space := nodeLimit_room.1
        have hroom : out0.length + new.length + 6 * nodeLimit ≤ Usize.max := by omega
        obtain ⟨_,call,out1,rfl,new1,hq1,_,hS1⟩ := Lemma.Proofs.spec_imp_exists
          (expression_reasons_spec hL hin sh indexes hSe rw.size a hHE fit
          (fun h => hfit h tb htb hmt rw hrmem (hnm.mp hname)) d rr.size dl hd hrow.2 ann
          (hA ⟨rw, hrmem, hnm.mp hname⟩) spot start q out0 new hq hs _ hS hroom
          (hord r.val rw hrw (hnm.mp hname)))
        rw [call]
        simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        step as ⟨r1, hr1'⟩
        refine ⟨by omega, by omega, ⟨new1, hq1, ?_⟩, by omega⟩
        rw [hr1']
        apply advance
        simpa only [hname, true_and] using hS1
      · simp only [hname, ↓reduceIte]
        step as ⟨r1, hr1'⟩
        refine ⟨by omega, by omega, ⟨new, hq, ?_⟩, by omega⟩
        rw [hr1']
        apply advance
        simpa only [hname, false_and, or_false] using hS
    · have hlt' : ¬ r < alloc.vec.Vec.len rt.rows := fun h => hlt (by
        have := (vec_len_lt rt.rows r).mp h; omega)
      simp only [hlt', ↓reduceIte, spec_ok]
      have hrl : r.val = tb.rows.length := by omega
      refine ⟨q,rfl,new, hq, hS.congr (fun c => ?_)⟩
      constructor
      · rintro (h | ⟨j, hj1, hj2, rw', hrw', hn', hE⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, hj1, rw', hrw', hn', hE⟩
      · rintro (h | ⟨j, hj1, rw', hrw', hn', hE⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, hj1, by rw [hrl]; exact (List.getElem?_eq_some_iff.mp hrw').1, rw', hrw', hn', hE⟩
  · refine ⟨le_refl _, hr0, new0, hout, hnew0.congr (fun c => ?_)⟩
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨j, hj1, hj2, -⟩)
      · exact h
      · simp only at hj2
        omega


/-- The reasons of the rows of the tables of the spot, from the table `t0` on. -/
theorem size_tables_spec (hL : Decide.leastType) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (sh : plan.Shared) (indexes : ReportIndexes rp ra P A sh)
    (hSe : SealedRep sh.facts.sealed.val P A)
    (d m u : Usize) (dl ml ul : Nat) (hd : NatRep d dl)
    (hm : NatRep m ml) (hu : NatRep u ul) (rd : ir.program.Definition)
    (hrd : rp.definitions.val[d.val]? = some rd) (D : Definition)
    (hDl : P.definitions[dl]? = some D) (hdr : DefRep rp.exprs.nodes.val rd D)
    (ann : plan.AnnRef) (a : Ann)
    (hA : (∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul) → AnnRefRep ra ann a)
    (fit : Bool)
    (hfit : fit = true → ∀ tb' ∈ D.tables, tb'.measure = ml → ∀ rw ∈ tb'.rows, rw.name = ul →
      Ann.Fits a rw.size)
    (spot : plan.reports.Spot) (start : Usize) (out0 : List plan.reports.Report)
    (hout0 : out0.length ≤ Usize.max / 2)
    (Q0 : Reason → Prop) (hQ0 : PathsIn a Q0)
    (hsz : (∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul) → annSize a < nodeLimit)
    (t0 : Usize) (ht0 : t0.val ≤ D.tables.length) (out : alloc.vec.Vec plan.reports.Report)
    (new0 : List plan.reports.Report) (hout : out.val = out0 ++ new0)
    (hs : start.val = out0.length) (hnew0 : ScAre R spot new0 Q0)
    (irrefl : ∀ c, ¬ R c c)
    (hord : ∀ i tb j rw, D.tables[i]? = some tb → tb.measure = ml → tb.rows[j]? = some rw →
      rw.name = ul → ∀ y c, ExprQ P A dl rw.size a fit y →
      ¬ ((Q0 y ∨ ∃ i', t0.val ≤ i' ∧ i' < i ∧ ∃ tb', D.tables[i']? = some tb' ∧ tb'.measure = ml ∧
          ∃ rw' ∈ tb'.rows, rw'.name = ul ∧ ExprQ P A dl rw'.size a fit y) ∨
        ∃ j', 0 ≤ j' ∧ j' < j ∧ ∃ rw', tb.rows[j']? = some rw' ∧ rw'.name = ul ∧
          ExprQ P A dl rw'.size a fit y) →
      (((Q0 c ∨ ∃ i', t0.val ≤ i' ∧ i' < i ∧ ∃ tb', D.tables[i']? = some tb' ∧ tb'.measure = ml ∧
          ∃ rw' ∈ tb'.rows, rw'.name = ul ∧ ExprQ P A dl rw'.size a fit c) ∨
        ∃ j', 0 ≤ j' ∧ j' < j ∧ ∃ rw', tb.rows[j']? = some rw' ∧ rw'.name = ul ∧
          ExprQ P A dl rw'.size a fit c) ∨ (ExprQ P A dl rw.size a fit c ∧ SlotBefore c y)) → R c y) :
    plan.scope_reasons.size_reasons_of_loop directReports rp ra sh (spot, start) () out d m u ann fit t0 ⦃ result =>
      ∃ out', result = (.Ok out',()) ∧
      ∃ new, out'.val = out0 ++ new ∧
        ScAre R spot new (fun c => Q0 c ∨ ∃ i, t0.val ≤ i ∧ ∃ tb, D.tables[i]? = some tb ∧
          tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul ∧ ExprQ P A dl rw.size a fit c) ⦄ := by
  unfold plan.scope_reasons.size_reasons_of_loop
  have hlen : rd.tables.val.length = D.tables.length := hdr.2.2.length_eq
  have hDmem : D ∈ P.definitions := List.mem_of_getElem? hDl
  apply loop.spec_decr_nat
    (measure := fun (q : Unit × alloc.vec.Vec plan.reports.Report × Usize) => D.tables.length - q.2.2.val)
    (inv := fun q => t0.val ≤ q.2.2.val ∧ q.2.2.val ≤ D.tables.length ∧ ∃ new, q.2.1.val = out0 ++ new ∧
      ScAre R spot new (fun c => Q0 c ∨ ∃ i, t0.val ≤ i ∧ i < q.2.2.val ∧ ∃ tb, D.tables[i]? = some tb ∧
        tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul ∧ ExprQ P A dl rw.size a fit c))
  · rintro ⟨host, q, t⟩ ⟨ht1, ht2, new, hq, hS⟩
    cases host
    simp only at ht1 ht2 hq hS ⊢
    unfold plan.scope_reasons.size_reasons_of_loop.body
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    by_cases hlt : t.val < D.tables.length
    · have hlt' : t < alloc.vec.Vec.len rd.tables := (vec_len_lt rd.tables t).mpr (by omega)
      simp only [hlt', ↓reduceIte]
      obtain ⟨tb, htb⟩ : ∃ tb, D.tables[t.val]? = some tb :=
        ⟨D.tables[t.val], List.getElem?_eq_getElem hlt⟩
      obtain ⟨rt, hrt, hrep⟩ := PremTable_of_rep hdr htb
      rw [vec_idx t hrt]
      simp only [bind_ok]
      have htmem : tb ∈ D.tables := List.mem_of_getElem? htb
      have hmeq : rt.measure = m ↔ tb.measure = ml := by
        constructor
        · intro h; have := hrep.1.1; have := hm.1; rw [h] at *; omega
        · intro h; apply UScalar.eq_of_val_eq; have := hrep.1.1; have := hm.1; omega
      by_cases hmm : rt.measure = m
      · simp only [hmm, ↓reduceIte]
        have hQcur : PathsIn a (fun c => Q0 c ∨ ∃ i, t0.val ≤ i ∧ i < t.val ∧ ∃ tb, D.tables[i]? = some tb ∧
            tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul ∧ ExprQ P A dl rw.size a fit c) := by
          refine hQ0.or ?_
          rintro c ⟨i, -, -, tb', -, -, rw', -, -, hE⟩
          exact exprQ_pathsIn P A dl rw'.size a fit c hE
        unfold plan.scope_reasons.row_reasons
        obtain ⟨_,call,out1,rfl,new1,hq1,hS1⟩ := Lemma.Proofs.spec_imp_exists
          (size_rows_spec hL hin sh indexes hSe d u t dl ml ul hd hu rd hrd D hDl tb htmem rt hrt
          (hmeq.mp hmm) hrep ann a (fun h => hA ⟨tb, htmem, hmeq.mp hmm, h⟩) fit hfit spot start
          out0 hout0 _ hQcur (fun h => hsz ⟨tb, htmem, hmeq.mp hmm, h⟩) 0#usize (by simp) q new hq hs hS irrefl
          (fun j rw hj hn => hord t.val tb j rw htb (hmeq.mp hmm) hj hn))
        dsimp only [uncurry]
        rw [call]
        simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        step as ⟨t1, ht1'⟩
        refine ⟨by omega, by omega, ⟨new1, hq1, hS1.congr (fun c => ?_)⟩, by omega⟩
        constructor
        · rintro ((h | ⟨i, hi1, hi2, tb', hb', hm', rw', hrw', hn', hE⟩) | ⟨j, -, rw', hrw', hn', hE⟩)
          · exact Or.inl h
          · exact Or.inr ⟨i, hi1, by omega, tb', hb', hm', rw', hrw', hn', hE⟩
          · exact Or.inr ⟨t.val, ht1, by omega, tb, htb, hmeq.mp hmm, rw',
              List.mem_of_getElem? hrw', hn', hE⟩
        · rintro (h | ⟨i, hi1, hi2, tb', hb', hm', rw', hrw', hn', hE⟩)
          · exact Or.inl (Or.inl h)
          · by_cases hit : i = t.val
            · subst hit
              rw [htb] at hb'
              cases hb'
              obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hrw'
              exact Or.inr ⟨j, by simp, rw', hj, hn', hE⟩
            · exact Or.inl (Or.inr ⟨i, hi1, by omega, tb', hb', hm', rw', hrw', hn', hE⟩)
      · simp only [hmm, ↓reduceIte]
        step as ⟨t1, ht1'⟩
        refine ⟨by omega, by omega, ⟨new, hq, hS.congr (fun c => ?_)⟩, by omega⟩
        constructor
        · rintro (h | ⟨i, hi1, hi2, tb', hb', hm', rw', hrw', hn', hE⟩)
          · exact Or.inl h
          · exact Or.inr ⟨i, hi1, by omega, tb', hb', hm', rw', hrw', hn', hE⟩
        · rintro (h | ⟨i, hi1, hi2, tb', hb', hm', rw', hrw', hn', hE⟩)
          · exact Or.inl h
          · by_cases hit : i = t.val
            · subst hit
              rw [htb] at hb'
              cases hb'
              exact absurd (hmeq.mpr hm') hmm
            · exact Or.inr ⟨i, hi1, by omega, tb', hb', hm', rw', hrw', hn', hE⟩
    · have hlt' : ¬ t < alloc.vec.Vec.len rd.tables := fun h => hlt (by
        have := (vec_len_lt rd.tables t).mp h; omega)
      simp only [hlt', ↓reduceIte, spec_ok]
      have htl : t.val = D.tables.length := by omega
      refine ⟨q,rfl,new, hq, hS.congr (fun c => ?_)⟩
      constructor
      · rintro (h | ⟨i, hi1, hi2, tb', hb', hm', rw', hrw', hn', hE⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, hi1, tb', hb', hm', rw', hrw', hn', hE⟩
      · rintro (h | ⟨i, hi1, tb', hb', hm', rw', hrw', hn', hE⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, hi1, by rw [htl]; exact (List.getElem?_eq_some_iff.mp hb').1, tb', hb',
            hm', rw', hrw', hn', hE⟩
  · refine ⟨le_refl _, ht0, new0, hout, hnew0.congr (fun c => ?_)⟩
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨i, hi1, hi2, -⟩)
      · exact h
      · simp only at hi2
        omega


/-- Every row of the spot of a size is fitted by the evidence of the spot. -/
def FitAll (D : Definition) (ml ul : Nat) (a : Ann) : Prop :=
  ∀ tb ∈ D.tables, tb.measure = ml → ∀ rw ∈ tb.rows, rw.name = ul → Ann.Fits a rw.size

theorem size_reasons_of_spec (hL : Decide.leastType)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (sh : plan.Shared) (indexes : ReportIndexes rp ra P A sh)
    (hSe : SealedRep sh.facts.sealed.val P A)
    (d m u : Usize) (dl ml ul : Nat) (hd : NatRep d dl)
    (hm : NatRep m ml) (hu : NatRep u ul) (D : Definition)
    (hDl : P.definitions[dl]? = some D) (spot : plan.reports.Spot) (start : Usize)
    (out : alloc.vec.Vec plan.reports.Report) (out0 : List plan.reports.Report)
    (hout0 : out0.length ≤ Usize.max / 2) (hout : out.val = out0) (hs : start.val = out0.length) :
    plan.scope_reasons.size_reasons_of directReports rp ra sh (spot, start) (d, m, u) ((),out) ⦃ result =>
      ∃ out', result = (.Ok out',()) ∧
      ∃ new, out'.val = out0 ++ new ∧
        ScAre (RLt (rowAt P A .scope (.size dl ml ul))) spot new (fun c => (∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows,
          rw.name = ul ∧ P.ScopeFails A dl rw.size (A.size dl ml ul) c) ∧
          (c.WalksExpression → FitAll D ml ul (A.size dl ml ul))) ⦄ := by
  unfold plan.scope_reasons.size_reasons_of
  obtain ⟨rd, hrd, hdr⟩ := forall₂_getElem?' hin.1.1 hDl
  have hrd' : rp.definitions.val[d.val]? = some rd := by rw [hd.1]; exact hrd
  have hDmem : D ∈ P.definitions := List.mem_of_getElem? hDl
  have hmain : ∀ (ann : plan.AnnRef) (fit : Bool),
      ((∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul) →
        AnnRefRep ra ann (A.size dl ml ul)) →
      (fit = true ↔ FitAll D ml ul (A.size dl ml ul)) →
      ((∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul) →
        annSize (A.size dl ml ul) < nodeLimit) →
      plan.scope_reasons.size_reasons_of_loop directReports rp ra sh (spot, start) () out d m u ann fit 0#usize ⦃ result =>
      ∃ out', result = (.Ok out',()) ∧
        ∃ new, out'.val = out0 ++ new ∧
          ScAre (RLt (rowAt P A .scope (.size dl ml ul))) spot new (fun c => (∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows,
            rw.name = ul ∧ P.ScopeFails A dl rw.size (A.size dl ml ul) c) ∧
            (c.WalksExpression → FitAll D ml ul (A.size dl ml ul))) ⦄ := by
    intro ann fit hA hfit hsz
    have row {tb : Table} {rw' : UnitRow} (htb : tb ∈ D.tables) (hm' : tb.measure = ml)
        (hrw' : rw' ∈ tb.rows) (hn' : rw'.name = ul) (c : Reason) :
        ExprQ P A dl rw'.size (A.size dl ml ul) fit c ↔
          P.ScopeFails A dl rw'.size (A.size dl ml ul) c ∧
            (c.WalksExpression → FitAll D ml ul (A.size dl ml ul)) :=
      exprQ_iff P A dl rw'.size (A.size dl ml ul) fit _ hfit (fun hF => hF tb htb hm' rw' hrw' hn') c
    have clause {e : Expr} {c : Reason} (h : ExprQ P A dl e (A.size dl ml ul) fit c) : c.slot.1 = 0 := by
      obtain ⟨_,_,_,h⟩ := h
      exact (posQ_slot h).1
    have ordered : ∀ i tb j rw, D.tables[i]? = some tb → tb.measure = ml → tb.rows[j]? = some rw →
        rw.name = ul → ∀ y c, ExprQ P A dl rw.size (A.size dl ml ul) fit y →
        ¬ ((False ∨ ∃ i', (0#usize).val ≤ i' ∧ i' < i ∧ ∃ tb', D.tables[i']? = some tb' ∧
            tb'.measure = ml ∧ ∃ rw' ∈ tb'.rows, rw'.name = ul ∧
              ExprQ P A dl rw'.size (A.size dl ml ul) fit y) ∨
          ∃ j', 0 ≤ j' ∧ j' < j ∧ ∃ rw', tb.rows[j']? = some rw' ∧ rw'.name = ul ∧
            ExprQ P A dl rw'.size (A.size dl ml ul) fit y) →
        (((False ∨ ∃ i', (0#usize).val ≤ i' ∧ i' < i ∧ ∃ tb', D.tables[i']? = some tb' ∧
            tb'.measure = ml ∧ ∃ rw' ∈ tb'.rows, rw'.name = ul ∧
              ExprQ P A dl rw'.size (A.size dl ml ul) fit c) ∨
          ∃ j', 0 ≤ j' ∧ j' < j ∧ ∃ rw', tb.rows[j']? = some rw' ∧ rw'.name = ul ∧
            ExprQ P A dl rw'.size (A.size dl ml ul) fit c) ∨
          (ExprQ P A dl rw.size (A.size dl ml ul) fit c ∧ SlotBefore c y)) →
        RLt (rowAt P A .scope (.size dl ml ul)) c y := by
      intro i tb j rw hi hm' hj hn' y c hy fresh hc
      have tmem := List.mem_of_getElem? hi
      have walks := ((row tmem hm' (List.mem_of_getElem? hj) hn' y).mp hy).2
      refine rLt_size hDl hi hm' hj hn' ?_ (fun before => fresh ?_) ?_
      · rw [clause hy]
        rcases hc with ((h | ⟨_,_,_,_,_,_,_,_,_,h⟩) | ⟨_,_,_,_,_,_,h⟩) | ⟨h,_⟩
        · exact h.elim
        all_goals exact clause h
      · rcases before with ⟨i',lt,tb',get,measure,rw',mem,named,h⟩ | ⟨j',lt,rw',get,named,h⟩
        · exact .inl (.inr ⟨i',by simp,lt,tb',get,measure,rw',mem,named,
            (row (List.mem_of_getElem? get) measure mem named y).mpr ⟨h,walks⟩⟩)
        · exact .inr ⟨j',by simp,lt,rw',get,named,
            (row tmem hm' (List.mem_of_getElem? get) named y).mpr ⟨h,walks⟩⟩
      · rcases hc with ((h | ⟨i',_,lt,tb',get,measure,rw',mem,named,h⟩) | ⟨j',_,lt,rw',get,named,h⟩) | ⟨h,slot⟩
        · exact h.elim
        · exact .inl (.inl ⟨i',lt,tb',get,measure,rw',mem,named,
            ((row (List.mem_of_getElem? get) measure mem named c).mp h).1⟩)
        · exact .inl (.inr ⟨j',lt,rw',get,named,
            ((row tmem hm' (List.mem_of_getElem? get) named c).mp h).1⟩)
        · exact .inr ⟨((row tmem hm' (List.mem_of_getElem? hj) hn' c).mp h).1,slot⟩
    refine spec_mono (size_tables_spec hL hin sh indexes hSe d m u dl ml ul hd hm hu rd hrd' D hDl hdr ann
      (A.size dl ml ul) hA fit (fun h => hfit.mp h) spot start out0 hout0 (fun _ => False)
      (fun c h => h.elim) hsz 0#usize (by simp) out [] (by simp [hout]) hs
      (by simpa using ScAre.nil _ spot) (RLt.irrefl _) ordered) ?_
    rintro result ⟨out',same,new, hq, hS⟩
    refine ⟨out',same,new, hq, hS.congr (fun c => ?_)⟩
    constructor
    · rintro (h | ⟨i, -, tb, hb, hm', rw', hrw', hn', hE⟩)
      · exact h.elim
      · have hrow : FitAll D ml ul (A.size dl ml ul) → Ann.Fits (A.size dl ml ul) rw'.size :=
          fun hF => hF tb (List.mem_of_getElem? hb) hm' rw' hrw' hn'
        obtain ⟨hsf, hw⟩ := (exprQ_iff P A dl rw'.size (A.size dl ml ul) fit _ hfit hrow c).mp hE
        exact ⟨⟨tb, List.mem_of_getElem? hb, hm', rw', hrw', hn', hsf⟩, hw⟩
    · rintro ⟨⟨tb, htb, hm', rw', hrw', hn', hsf⟩, hw⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp htb
      have hrow : FitAll D ml ul (A.size dl ml ul) → Ann.Fits (A.size dl ml ul) rw'.size :=
        fun hF => hF tb htb hm' rw' hrw' hn'
      exact Or.inr ⟨i, by simp, tb, hi, hm', rw', hrw', hn',
        (exprQ_iff P A dl rw'.size (A.size dl ml ul) fit _ hfit hrow c).mpr ⟨hsf, hw⟩⟩
  step with size_evidence hin d m u dl ml ul hd hm hu D hDl as ⟨ann, evidence⟩
  have hA : (∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul) →
      AnnRefRep ra ann (A.size dl ml ul) := fun ⟨tb, htb, hmt, row, hrw, hn⟩ =>
    evidence tb htb hmt row hrw hn
  step with sizes_fit_spec hin d m u dl ml ul hd hm hu D hDl indexes as ⟨fit, hfit⟩
  exact hmain ann fit hA hfit (fun present => annSize_ref_lt (hA present))

end Lemma.Link.SC
