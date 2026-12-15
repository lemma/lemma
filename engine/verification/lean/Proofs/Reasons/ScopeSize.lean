module
public import Proofs.Reasons.ScopeRows

/-! `size_reasons_of` of `engine/src/core/plan/scope_reasons.rs`: the reasons of the rows of the tables of the
spot of a size, each once. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.SC

open Classical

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

theorem PathsIn.mono {a : Ann} {Q Q' : Reason → Prop} (h : PathsIn a Q) (hs : ∀ c, Q' c → Q c) :
    PathsIn a Q' := fun c hc => h c (hs c hc)


/-- The reasons of the rows of one table of the spot. -/
theorem size_rows_spec (hL : Decide.leastType) (hCT : TypesCloneTy) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (sealed : Slice Bool) (hSe : SealedRep sealed.val P A)
    (d u t : Usize) (dl ml ul : Nat) (hd : NatRep d dl)
    (hu : NatRep u ul) (rd : ir.program.Definition) (hrd : rp.definitions.val[d.val]? = some rd)
    (D : Definition) (hDl : P.definitions[dl]? = some D) (tb : Table) (htb : tb ∈ D.tables)
    (rt : ir.program.Table) (hrt : rd.tables.val[t.val]? = some rt) (hmt : tb.measure = ml)
    (hrep : TableRep rp.exprs.nodes.val rt tb) (ann : plan.AnnRef) (a : Ann)
    (hA : (∃ rw ∈ tb.rows, rw.name = ul) → AnnRefRep ra ann a) (fit : Bool)
    (hfit : fit = true → ∀ tb' ∈ D.tables, tb'.measure = ml → ∀ rw ∈ tb'.rows, rw.name = ul →
      Ann.Fits a rw.size)
    (spot : plan.reports.Spot) (start : Usize) (out0 : List plan.reports.Report)
    (hout0 : out0.length ≤ 2 ^ 62) (hmax : Usize.max = 2 ^ 64 - 1)
    (Q0 : Reason → Prop) (hQ0 : PathsIn a Q0)
    (hsz : (∃ rw ∈ tb.rows, rw.name = ul) → annSize a ≤ 4294967295) (r0 : Usize)
    (hr0 : r0.val ≤ tb.rows.length) (out : alloc.vec.Vec plan.reports.Report)
    (new0 : List plan.reports.Report) (hout : out.val = out0 ++ new0)
    (hs : start.val = out0.length) (hnew0 : ScAre spot new0 Q0) :
    plan.scope_reasons.size_reasons_of_loop0_loop0 rp.exprs rp.definitions rp.measures rp.root ra sealed
      (spot, start) out d u ann fit t r0 ⦃ out' =>
      ∃ new, out'.val = out0 ++ new ∧
        ScAre spot new (fun c => Q0 c ∨ ∃ j, r0.val ≤ j ∧ ∃ rw, tb.rows[j]? = some rw ∧
          rw.name = ul ∧ ExprQ P A dl rw.size a fit c) ⦄ := by
  unfold plan.scope_reasons.size_reasons_of_loop0_loop0
  have hlen : rt.rows.val.length = tb.rows.length := hrep.2.length_eq
  have hDmem : D ∈ P.definitions := List.mem_of_getElem? hDl
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.reports.Report × Usize) => tb.rows.length - q.2.val)
    (inv := fun q => r0.val ≤ q.2.val ∧ q.2.val ≤ tb.rows.length ∧ ∃ new, q.1.val = out0 ++ new ∧
      ScAre spot new (fun c => Q0 c ∨ ∃ j, r0.val ≤ j ∧ j < q.2.val ∧ ∃ rw, tb.rows[j]? = some rw ∧
        rw.name = ul ∧ ExprQ P A dl rw.size a fit c))
  · rintro ⟨q, r⟩ ⟨hr1, hr2, new, hq, hS⟩
    simp only at hr1 hr2 hq hS ⊢
    unfold plan.scope_reasons.size_reasons_of_loop0_loop0.body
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
      refine spec_bind (Pₘ := fun out1 : alloc.vec.Vec plan.reports.Report =>
        ∃ new', out1.val = out0 ++ new' ∧ ScAre spot new' (fun c =>
          (Q0 c ∨ ∃ j, r0.val ≤ j ∧ j < r.val ∧ ∃ rw, tb.rows[j]? = some rw ∧
            rw.name = ul ∧ ExprQ P A dl rw.size a fit c) ∨
          (rr.name = u ∧ ExprQ P A dl rw.size a fit c))) ?_ ?_
      · by_cases hname : rr.name = u
        · simp only [hname, ↓reduceIte]
          have hQcur : PathsIn a (fun c => Q0 c ∨ ∃ j, r0.val ≤ j ∧ j < r.val ∧ ∃ rw, tb.rows[j]? = some rw ∧
              rw.name = ul ∧ ExprQ P A dl rw.size a fit c) := by
            refine hQ0.or ?_
            rintro c ⟨j, -, -, rw', -, -, hE⟩
            exact exprQ_pathsIn P A dl rw'.size a fit c hE
          have hlq := scAre_length_le hS a hQcur
          have hsz' := hsz ⟨rw, hrmem, hnm.mp hname⟩
          have hroom : out0.length + new.length + 6 * 4294967296 ≤ Usize.max := by omega
          step with expression_reasons_spec hL hCT hin sealed hSe rw.size a hHE fit
            (fun h => hfit h tb htb hmt rw hrmem (hnm.mp hname)) d rr.size dl hd hrow.2 ann
            (hA ⟨rw, hrmem, hnm.mp hname⟩) spot start q out0 new hq hs _ hS hroom
            as ⟨out1, new1, hq1, hl1, hS1⟩
          refine ⟨new1, hq1, hS1.congr (fun c => ?_)⟩
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr h
        · simp only [hname, ↓reduceIte, spec_ok]
          refine ⟨new, hq, hS.congr (fun c => ?_)⟩
          constructor
          · intro h; exact Or.inl h
          · rintro (h | ⟨h, -⟩)
            · exact h
            · exact h.elim
      · intro out1 ⟨new1, hq1, hS1⟩
        step as ⟨r1, hr1'⟩
        refine ⟨by omega, by omega, ⟨new1, hq1, hS1.congr (fun c => ?_)⟩, by omega⟩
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
    · have hlt' : ¬ r < alloc.vec.Vec.len rt.rows := fun h => hlt (by
        have := (vec_len_lt rt.rows r).mp h; omega)
      simp only [hlt', ↓reduceIte, spec_ok]
      have hrl : r.val = tb.rows.length := by omega
      refine ⟨new, hq, hS.congr (fun c => ?_)⟩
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
theorem size_tables_spec (hL : Decide.leastType) (hCT : TypesCloneTy) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (sealed : Slice Bool) (hSe : SealedRep sealed.val P A)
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
    (hout0 : out0.length ≤ 2 ^ 62) (hmax : Usize.max = 2 ^ 64 - 1)
    (Q0 : Reason → Prop) (hQ0 : PathsIn a Q0)
    (hsz : (∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul) → annSize a ≤ 4294967295)
    (t0 : Usize) (ht0 : t0.val ≤ D.tables.length) (out : alloc.vec.Vec plan.reports.Report)
    (new0 : List plan.reports.Report) (hout : out.val = out0 ++ new0)
    (hs : start.val = out0.length) (hnew0 : ScAre spot new0 Q0) :
    plan.scope_reasons.size_reasons_of_loop0 rp ra sealed (spot, start) out d m u ann fit t0 ⦃ out' =>
      ∃ new, out'.val = out0 ++ new ∧
        ScAre spot new (fun c => Q0 c ∨ ∃ i, t0.val ≤ i ∧ ∃ tb, D.tables[i]? = some tb ∧
          tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul ∧ ExprQ P A dl rw.size a fit c) ⦄ := by
  unfold plan.scope_reasons.size_reasons_of_loop0
  have hlen : rd.tables.val.length = D.tables.length := hdr.2.2.length_eq
  have hDmem : D ∈ P.definitions := List.mem_of_getElem? hDl
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.reports.Report × Usize) => D.tables.length - q.2.val)
    (inv := fun q => t0.val ≤ q.2.val ∧ q.2.val ≤ D.tables.length ∧ ∃ new, q.1.val = out0 ++ new ∧
      ScAre spot new (fun c => Q0 c ∨ ∃ i, t0.val ≤ i ∧ i < q.2.val ∧ ∃ tb, D.tables[i]? = some tb ∧
        tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul ∧ ExprQ P A dl rw.size a fit c))
  · rintro ⟨q, t⟩ ⟨ht1, ht2, new, hq, hS⟩
    simp only at ht1 ht2 hq hS ⊢
    unfold plan.scope_reasons.size_reasons_of_loop0.body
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
        step with size_rows_spec hL hCT hin sealed hSe d u t dl ml ul hd hu rd hrd D hDl tb htmem rt hrt
          (hmeq.mp hmm) hrep ann a (fun h => hA ⟨tb, htmem, hmeq.mp hmm, h⟩) fit hfit spot start
          out0 hout0 hmax _ hQcur (fun h => hsz ⟨tb, htmem, hmeq.mp hmm, h⟩) 0#usize (by simp) q new hq hs hS
          as ⟨out1, new1, hq1, hS1⟩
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
      refine ⟨new, hq, hS.congr (fun c => ?_)⟩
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

theorem size_reasons_of_spec (hL : Decide.leastType) (hCT : TypesCloneTy)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (sealed : Slice Bool) (hSe : SealedRep sealed.val P A)
    (d m u : Usize) (dl ml ul : Nat) (hd : NatRep d dl)
    (hm : NatRep m ml) (hu : NatRep u ul) (D : Definition)
    (hDl : P.definitions[dl]? = some D) (spot : plan.reports.Spot) (start : Usize)
    (out : alloc.vec.Vec plan.reports.Report) (out0 : List plan.reports.Report)
    (hout0 : out0.length ≤ 2 ^ 62) (hout : out.val = out0) (hs : start.val = out0.length) :
    plan.scope_reasons.size_reasons_of rp ra sealed (spot, start) (d, m, u) out ⦃ out' =>
      ∃ new, out'.val = out0 ++ new ∧
        ScAre spot new (fun c => (∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows,
          rw.name = ul ∧ P.ScopeFails A dl rw.size (A.size dl ml ul) c) ∧
          (c.WalksExpression → FitAll D ml ul (A.size dl ml ul))) ⦄ := by
  unfold plan.scope_reasons.size_reasons_of
  have hmax := pl2_usize_max_64 hin.2.2.2.2.1.1
  obtain ⟨rd, hrd, hdr⟩ := forall₂_getElem?' hin.1.1 hDl
  have hrd' : rp.definitions.val[d.val]? = some rd := by rw [hd.1]; exact hrd
  have hDmem : D ∈ P.definitions := List.mem_of_getElem? hDl
  have hmain : ∀ (ann : plan.AnnRef) (fit : Bool),
      ((∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul) →
        AnnRefRep ra ann (A.size dl ml ul)) →
      (fit = true ↔ FitAll D ml ul (A.size dl ml ul)) →
      ((∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul) →
        annSize (A.size dl ml ul) ≤ 4294967295) →
      plan.scope_reasons.size_reasons_of_loop0 rp ra sealed (spot, start) out d m u ann fit 0#usize ⦃ out' =>
        ∃ new, out'.val = out0 ++ new ∧
          ScAre spot new (fun c => (∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows,
            rw.name = ul ∧ P.ScopeFails A dl rw.size (A.size dl ml ul) c) ∧
            (c.WalksExpression → FitAll D ml ul (A.size dl ml ul))) ⦄ := by
    intro ann fit hA hfit hsz
    refine spec_mono (size_tables_spec hL hCT hin sealed hSe d m u dl ml ul hd hm hu rd hrd' D hDl hdr ann
      (A.size dl ml ul) hA fit (fun h => hfit.mp h) spot start out0 hout0 hmax (fun _ => False)
      (fun c h => h.elim) hsz 0#usize (by simp) out [] (by simp [hout]) hs
      (by simpa using ScAre.nil spot)) ?_
    rintro out' ⟨new, hq, hS⟩
    refine ⟨new, hq, hS.congr (fun c => ?_)⟩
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
  by_cases hex : ∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul
  · obtain ⟨tb, htb, hmt, rw', hrw', hn⟩ := hex
    step with size_ann_rep hin hDl htb hrw' d m u hd.1 (by rw [hm.1, hmt]) (by rw [hu.1, hn])
      as ⟨ann, hann⟩
    rw [hmt, hn] at hann
    step with sizes_fit_spec hin d m u dl ml ul hd hm hu D hDl as ⟨fit, hfit⟩
    exact hmain ann fit (fun _ => hann) hfit (fun _ => annSize_ref_le hin.2.2.2.1 hann)
  · step with PremSizeAnn_spec ra d m u as ⟨ann, hann⟩
    step with sizes_fit_spec hin d m u dl ml ul hd hm hu D hDl as ⟨fit, hfit⟩
    exact hmain ann fit (fun h => absurd h hex) hfit (fun h => absurd h hex)

end Lemma.Link.SC
