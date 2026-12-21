module
public import Proofs.Reasons.TypingSizeAdd
public import Proofs.Reasons.TypingSizeBools
public import Proofs.Plan.ReportsSizes
public import Proofs.Common

/-! `size_no_type`: the reasons `SizeNoType` of every row of the spot, each once, with the or of the
flags of the rows. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

theorem ty_annSize_eq (n : Nat) : ∀ a : Ann, sizeOf a ≤ n → annSize a = a.size := by
  induction n with
  | zero => intro a h; cases a; simp at h
  | succ n ih =>
    intro a h
    cases a with
    | node r l ps =>
      rw [annSize_eq, Lemma.Ir.Typing.Ann.size_node]
      congr 2
      apply List.map_congr_left
      intro q hq
      apply ih q
      have h1 : sizeOf q < sizeOf ps := List.sizeOf_lt_of_mem hq
      have h2 : sizeOf (Ann.node r l ps) = 1 + sizeOf r + sizeOf l + sizeOf ps :=
        Ann.node.sizeOf_spec r l ps
      omega

/-- The paths of `Ls` are no more than the nodes of the evidence. -/
theorem snrep_length_le {a : Ann} {Ls : List (List Nat × Bool)} (hnd : (Ls.map Prod.fst).Nodup)
    (hf : ∀ q ∈ Ls, (SC.follow SC.annKids q.1 a).isSome) : Ls.length ≤ a.size := by
  have := SC.paths_le a (Ls.map Prod.fst) hnd (by
    intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    exact hf q' hq')
  rw [ty_annSize_eq _ a le_rfl] at this
  simpa using this

/-- Some row among the first `k` of the rows of the spot has a property. -/
def RowsEx (D : Definition) (rows : Slice (Usize × Usize)) (k : Nat) (Φ : Table → UnitRow → Prop) :
    Prop :=
  ∃ j, j < k ∧ ∃ (i1 i2 : Usize) (t : Table) (r : UnitRow),
    rows.val[j]? = some (i1, i2) ∧ D.tables[i1.val]? = some t ∧ t.rows[i2.val]? = some r ∧ Φ t r

theorem rowsEx_succ {D : Definition} {rows : Slice (Usize × Usize)} {k : Nat} {i1 i2 : Usize}
    {t : Table} {r : UnitRow} (hkr : rows.val[k]? = some (i1, i2)) (ht : D.tables[i1.val]? = some t)
    (hr : t.rows[i2.val]? = some r) (Φ : Table → UnitRow → Prop) :
    RowsEx D rows (k + 1) Φ ↔ RowsEx D rows k Φ ∨ Φ t r := by
  constructor
  · rintro ⟨j, hj, a1, a2, t', r', h1, h2, h3, h4⟩
    by_cases hjk : j = k
    · subst hjk
      rw [hkr] at h1
      cases h1
      rw [ht] at h2; cases h2
      rw [hr] at h3; cases h3
      exact Or.inr h4
    · exact Or.inl ⟨j, by omega, a1, a2, t', r', h1, h2, h3, h4⟩
  · rintro (⟨j, hj, h⟩ | h)
    · exact ⟨j, by omega, h⟩
    · exact ⟨k, by omega, i1, i2, t, r, hkr, ht, hr, h⟩

theorem size_outer_spec (hNT : NoTypeSpec) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A)
    {members : eval.table.KeyTable} (hidx : KeyTableRep members (onTwo (memberAt rp)))
    (sp : plan.reports.Spot) (d : Usize) (dl ml ul : Nat)
    (hd : NatRep d dl) (D : Definition) (hD : P.definitions[dl]? = some D)
    (rd : ir.program.Definition) (hrd : rp.definitions.val[d.val]? = some rd)
    (hdr : DefRep rp.exprs.nodes.val rd D) (rows : Slice (Usize × Usize))
    (hrows : rows.val.map (fun p => (p.1.val, p.2.val)) = rowPairsIn D ml ul)
    {key : RowCursor} (scan : RowsRead rp d key D ml ul)
    (hfit : ∀ t ∈ D.tables, t.measure = ml → ∀ r ∈ t.rows, r.name = ul →
      Ann.Fits (A.size dl ml ul) r.size)
    (pre skip : List plan.reports.Report)
    (hskip : ∀ r ∈ skip, ∀ p, r.reason ≠ plan.reports.Reason.SizeNoType p)
    (out : alloc.vec.Vec plan.reports.Report) (hout : out.val = pre ++ skip) (start : Usize)
    (hstart : start.val = pre.length) (hroom : out.val.length + 2 * nodeLimit < Usize.max) :
    Spec' (SC.delivered (plan.typing_reasons.size_no_type SC.directReports members rp sp d key start ((),out))) (fun out' =>
      ∃ rest Ls, out'.val = pre ++ (skip ++ rest) ∧ SNRep sp rest Ls ∧ (Ls.map Prod.fst).Nodup ∧
        Ls.length ≤ (A.size dl ml ul).size ∧
        SemOk (fun x => ∃ t ∈ D.tables, t.measure = ml ∧
            ∃ r ∈ t.rows, r.name = ul ∧ Typed.NoTypeAt P ⟨dl, []⟩ r.size x)
          (fun x => ∃ t ∈ D.tables, t.measure = ml ∧
            ∃ r ∈ t.rows, r.name = ul ∧ Typed.SecondaryAt P ⟨dl, []⟩ r.size x) Ls) := by
  have hdl : dl < P.definitions.length := (List.getElem?_eq_some_iff.mp hD).1
  unfold plan.typing_reasons.size_no_type plan.typing_reasons.size_no_type_loop
  apply SC.delivered_spec.mpr
  let pos := rowIndex D ml ul
  apply loop_spec' (measure := fun (q : Unit × alloc.vec.Vec plan.reports.Report × RowCursor) =>
      rows.val.length - (pos q.2.2))
    (inv := fun q => RowCursorAt D ml ul q.2.2 (pos q.2.2) ∧ pos q.2.2 ≤ rows.val.length ∧ ∃ rest Ls, q.2.1.val = pre ++ (skip ++ rest) ∧
      SNRep sp rest Ls ∧ (Ls.map Prod.fst).Nodup ∧
      (∀ q ∈ Ls, (SC.follow SC.annKids q.1 (A.size dl ml ul)).isSome) ∧
      SemOk (fun x => RowsEx D rows (pos q.2.2) (fun t r =>
          Typed.NoTypeAt P ⟨dl, []⟩ r.size x))
        (fun x => RowsEx D rows (pos q.2.2) (fun t r =>
          Typed.SecondaryAt P ⟨dl, []⟩ r.size x)) Ls)
    (post := SC.Delivered (fun out' : alloc.vec.Vec plan.reports.Report =>
      ∃ rest Ls, out'.val = pre ++ (skip ++ rest) ∧ SNRep sp rest Ls ∧ (Ls.map Prod.fst).Nodup ∧
        Ls.length ≤ (A.size dl ml ul).size ∧
        SemOk (fun x => ∃ t ∈ D.tables, t.measure = ml ∧
            ∃ r ∈ t.rows, r.name = ul ∧ Typed.NoTypeAt P ⟨dl, []⟩ r.size x)
          (fun x => ∃ t ∈ D.tables, t.measure = ml ∧
            ∃ r ∈ t.rows, r.name = ul ∧ Typed.SecondaryAt P ⟨dl, []⟩ r.size x) Ls))
  · rintro ⟨⟨⟩, o, k⟩ ⟨valid,hk, rest, Ls, hoe, hrep, hnd, hfol, hsem⟩
    simp only at hk hoe hsem ⊢
    unfold plan.typing_reasons.size_no_type_loop.body
    obtain ⟨result,call,post⟩ := scan k _ valid
    by_cases hc' : pos k < rows.val.length
    ·
      obtain ⟨i1, i2, t, r, rt, rr, hkr, ht, hr, hm, hn, hrt, hrr, htr, hrrp⟩ := row_get hdr hrows hc'
      obtain ⟨rfl,k1,hk1,after⟩ := post.next hrows hkr
      simp only [call,bind_ok,uncurry_apply_pair,vecIndexOk _ _ hrd]
      simp only [vecIndexOk _ _ hrt,vecIndexOk _ _ hrr,bind_ok]
      have hA : Annotations.Fits P A := hI.2.2.2.2.2.1
      have hE : ExprRep rp.exprs.nodes.val rr.size.val r.size := hrrp.2
      have hmem1 : t ∈ D.tables := List.mem_of_getElem? ht
      have hmem2 : r ∈ t.rows := List.mem_of_getElem? hr
      have hfitr := hfit t hmem1 hm r hmem2 hn
      have hszr : (A.size dl ml ul).size < nodeLimit := by
        have := size_tree_lt hA hD hmem1 hmem2
        rw [hm, hn] at this; exact this
      have hwf0 : Scope.WF P ⟨dl, []⟩ := fun T hT => nomatch hT
      have hs0 : ScopeRep { definition := d, binders := alloc.vec.Vec.new ir.syntax.Ty } ⟨dl, []⟩ :=
        ⟨hd, by simp [alloc.vec.Vec.new]⟩
      have hsucc := rowsEx_succ (D := D) hkr ht hr
      have hk1v : pos (i1,k1) = pos k + 1 := after.2.2
      have validNext : RowCursorAt D ml ul (i1,k1) (pos (i1,k1)) := ⟨after.1,after.2.1,rfl⟩
      have hmeas : rows.val.length - pos (i1,k1) < rows.val.length - pos k := by omega
      obtain ⟨o1,call,hnone,hsome⟩ := least_type_none hI (index := some members) (by rintro t ht; cases ht; exact hidx) _ _ hwf0 hs0 hE ⟨_, hfitr, hszr⟩
        (by have hnl := nodeLimit_large; simp; omega)
      change plan.typing.least_in (some members) rp _ none rr.size = ok o1 at call
      simp only [uncurry,SC.directReports,plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.infer,
        call,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      by_cases hnn : core.option.Option.is_none o1 = true
      · simp only [hnn, ↓reduceIte]
        have hnot : ¬ Typed.Has P ⟨dl, []⟩ r.size := hnone.mp hnn
        · obtain ⟨found, hfound1, Lr, hforall, hLr1, hLr2, hLr3, hLr4, hLr5⟩ :=
            hNT rp ra P A d rr.size dl r.size (A.size dl ml ul) hI members hidx hd hdl hE hfitr
              hszr hnot
          rw [hfound1]
          simp only [bind_ok,uncurry]
          have hLsl : Ls.length ≤ (A.size dl ml ul).size := snrep_length_le hnd hfol
          have hrestl : rest.length = Ls.length := hrep.length_eq
          have hroomI : o.val.length + Lr.length < Usize.max := by
            rw [hoe]
            simp only [List.length_append]
            rw [hout] at hroom
            simp only [List.length_append] at hroom
            have hnr := nodeLimit_room
            have hnl := nodeLimit_large
            omega
          obtain ⟨out1,call,rest', Ls', ho1, hrep', hnd', hsem'⟩ :=
            size_inner_spec sp start found Lr hforall pre skip rest Ls hrep hnd hskip
            o hoe hstart _ _ hsem hroomI
          rw [SC.delivered_ok.mp call]
          simp only [bind_ok,uncurry]
          rw [hk1]
          simp only [bind_ok]
          have hfol' : ∀ q ∈ Ls', (SC.follow SC.annKids q.1 (A.size dl ml ul)).isSome := by
            intro q hq
            have h1 := (hsem'.1 q.1).mp ⟨q, hq, rfl⟩
            rcases h1 with h1 | ⟨q', hq', hq'1⟩
            · obtain ⟨q'', hq'', hq''1⟩ := (hsem.1 q.1).mpr h1
              rw [← hq''1]; exact hfol q'' hq''
            · rw [← hq'1]; exact hLr5 q' hq'
          refine Spec'.of_ok ⟨⟨validNext,by show pos (i1,k1) ≤ rows.val.length; omega, rest', Ls', ho1, hrep', hnd',
            hfol', ?_⟩, hmeas⟩
          refine hsem'.congr (fun x => ?_) (fun x => ?_)
          · show _ ↔ RowsEx D rows (pos (i1,k1)) _
            rw [hk1v, hsucc]
            constructor
            · rintro (h2 | ⟨q, hq, rfl⟩)
              · exact Or.inl h2
              · exact Or.inr ((hLr1 q hq).1)
            · rintro (h2 | h2)
              · exact Or.inl h2
              · obtain ⟨q, hq, hqx⟩ := hLr2 x h2
                exact Or.inr ⟨q, hq, hqx⟩
          · show _ ↔ RowsEx D rows (pos (i1,k1)) _
            rw [hk1v, hsucc]
            constructor
            · rintro (h2 | ⟨q, hq, rfl, hq2⟩)
              · exact Or.inl h2
              · exact Or.inr (((hLr1 q hq).2).mp hq2)
            · rintro (h2 | h2)
              · exact Or.inl h2
              · obtain ⟨q, hq, hqx⟩ := hLr2 x h2.1
                subst hqx
                exact Or.inr ⟨q, hq, rfl, ((hLr1 q hq).2).mpr h2⟩
      · simp only [hnn, Bool.false_eq_true, ↓reduceIte]
        have hhas : Typed.Has P ⟨dl, []⟩ r.size := by
          by_contra hh; exact hnn (hnone.mpr hh)
        rw [hk1]
        simp only [bind_ok]
        refine Spec'.of_ok ⟨⟨validNext,by show pos (i1,k1) ≤ rows.val.length; omega, rest, Ls, hoe, hrep, hnd, hfol, ?_⟩, hmeas⟩
        refine hsem.congr (fun x => ?_) (fun x => ?_)
        · show _ ↔ RowsEx D rows (pos (i1,k1)) _
          rw [hk1v, hsucc]
          constructor
          · intro h2; exact Or.inl h2
          · rintro (h2 | h2)
            · exact h2
            · exact absurd hhas h2.1
        · show _ ↔ RowsEx D rows (pos (i1,k1)) _
          rw [hk1v, hsucc]
          constructor
          · intro h2; exact Or.inl h2
          · rintro (h2 | h2)
            · exact h2
            · exact absurd hhas h2.1.1
    · have hkl : pos k = rows.val.length := by omega
      rw [post.finished hrows hkl] at call
      simp only [call,bind_ok]
      have hLsl : Ls.length ≤ (A.size dl ml ul).size := snrep_length_le hnd hfol
      refine Spec'.of_ok ⟨rest, Ls, hoe, hrep, hnd, hLsl, ?_⟩
      rw [hkl] at hsem
      refine hsem.congr (fun x => ?_) (fun x => ?_)
      · exact (rows_exists_iff hrows _).symm
      · exact (rows_exists_iff hrows _).symm
  · have zero : pos (0#usize,0#usize) = 0 := (RowCursorAt.start D ml ul).2.2
    simp only [zero]
    refine ⟨RowCursorAt.start D ml ul,by simp, [], [], by simpa using hout, List.Forall₂.nil, by simp, by simp, ?_⟩
    refine ⟨fun x => ?_, by simp, fun x hx => ?_⟩
    · simp [RowsEx]
    · exfalso
      obtain ⟨j, hj, -⟩ := hx
      simp at hj

end Lemma.Link
