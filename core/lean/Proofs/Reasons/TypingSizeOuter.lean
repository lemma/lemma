module
public import Proofs.Reasons.TypingSizeAdd
public import Proofs.Reasons.TypingSizeBools
public import Proofs.Plan.ReportsSizes

/-! `size_no_type`: the reasons `SizeNoType` of every row of the spot, each once, with the or of the
flags of the rows. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

theorem ty_ann_size_node (r l n t : Nat) (ps : List Ann) :
    (Ann.node r l n t ps).size = 1 + (ps.map Ann.size).sum := by
  rw [Ann.size]
  congr 2
  exact List.attach_map_val (l := ps) (f := Ann.size)

theorem ty_annSize_eq (n : Nat) : ∀ a : Ann, sizeOf a ≤ n → annSize a = a.size := by
  induction n with
  | zero => intro a h; cases a; simp at h
  | succ n ih =>
    intro a h
    cases a with
    | node r l n' t ps =>
      rw [annSize_eq, ty_ann_size_node]
      congr 2
      apply List.map_congr_left
      intro q hq
      apply ih q
      have h1 : sizeOf q < sizeOf ps := List.sizeOf_lt_of_mem hq
      have h2 : sizeOf (Ann.node r l n' t ps) = 1 + sizeOf r + sizeOf l + sizeOf n' + sizeOf t + sizeOf ps :=
        Ann.node.sizeOf_spec r l n' t ps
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

/-- What `size_no_type_loop0.body` does after it has read the row `(i1, i2)`. -/
def sizeRowStep (program : ir.program.Program) (shared : plan.Shared) (spot : plan.reports.Spot)
    (d : Usize) (start : Usize) (d1 : Usize) (v : alloc.vec.Vec ir.syntax.Ty)
    (out : alloc.vec.Vec plan.reports.Report) (k : Usize) (d2 : ir.program.Definition)
    (i1 i2 : Usize) :
    Result (ControlFlow (alloc.vec.Vec plan.reports.Report × Usize)
      (alloc.vec.Vec plan.reports.Report)) := do
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      ir.program.Table) d2.tables i1
  let ur ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      ir.program.UnitRow) t.rows i2
  let o ←
    plan.typing.least_type program { definition := d1, binders := v } ur.size
  let b := core.option.Option.is_none o
  if b
  then
    let b1 ← plan.typing_reasons.too_many_occurrences program shared
    if b1
    then let k1 ← k + 1#usize
         ok (cont (out, k1))
    else
      let found ← plan.typing_reasons.no_type_paths program d ur.size
      let out1 ←
        plan.typing_reasons.size_no_type_loop0_loop0 spot start out found
          0#usize
      let k1 ← k + 1#usize
      ok (cont (out1, k1))
  else let k1 ← k + 1#usize
       ok (cont (out, k1))

theorem size_outer_spec (hNT : NoTypeSpec) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A) (sh : plan.Shared)
    (hsh : TypingShared rp ra P A sh) (sp : plan.reports.Spot) (d : Usize) (dl ml ul : Nat)
    (hd : NatRep d dl) (D : Definition) (hD : P.definitions[dl]? = some D)
    (rd : ir.program.Definition) (hrd : rp.definitions.val[d.val]? = some rd)
    (hdr : DefRep rp.exprs.nodes.val rd D) (rows : Slice (Usize × Usize))
    (hrows : rows.val.map (fun p => (p.1.val, p.2.val)) = rowPairsIn D ml ul)
    (hfit : ∀ t ∈ D.tables, t.measure = ml → ∀ r ∈ t.rows, r.name = ul →
      Ann.Fits (A.size dl ml ul) r.size)
    (pre skip : List plan.reports.Report)
    (hskip : ∀ r ∈ skip, ∀ p, r.reason ≠ plan.reports.Reason.SizeNoType p)
    (out : alloc.vec.Vec plan.reports.Report) (hout : out.val = pre ++ skip) (start : Usize)
    (hstart : start.val = pre.length) (hroom : out.val.length + 2 * nameLimit < Usize.max) :
    Spec' (plan.typing_reasons.size_no_type rp sh sp d rows start out) (fun out' =>
      ∃ rest Ls, out'.val = pre ++ (skip ++ rest) ∧ SNRep sp rest Ls ∧ (Ls.map Prod.fst).Nodup ∧
        Ls.length ≤ (A.size dl ml ul).size ∧
        SemOk (fun x => ¬ P.TooManyOccurrences A ∧ ∃ t ∈ D.tables, t.measure = ml ∧
            ∃ r ∈ t.rows, r.name = ul ∧ Typed.NoTypeAt P ⟨dl, []⟩ r.size x)
          (fun x => ¬ P.TooManyOccurrences A ∧ ∃ t ∈ D.tables, t.measure = ml ∧
            ∃ r ∈ t.rows, r.name = ul ∧ Typed.SecondaryAt P ⟨dl, []⟩ r.size x) Ls) := by
  have hp64 : Platform64 := hI.2.2.2.2.1.1
  have hmax := usize_max_64 hp64
  have hdl : dl < P.definitions.length := (List.getElem?_eq_some_iff.mp hD).1
  obtain ⟨tm, htm1, htmi⟩ := spec_imp_exists (typing_too_many_spec rp ra P A hI.1 sh hsh.occs)
  unfold plan.typing_reasons.size_no_type plan.typing_reasons.size_no_type_loop0
  apply loop_spec' (measure := fun (q : alloc.vec.Vec plan.reports.Report × Usize) =>
      rows.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rows.val.length ∧ ∃ rest Ls, q.1.val = pre ++ (skip ++ rest) ∧
      SNRep sp rest Ls ∧ (Ls.map Prod.fst).Nodup ∧
      (∀ q ∈ Ls, (SC.follow SC.annKids q.1 (A.size dl ml ul)).isSome) ∧
      SemOk (fun x => ¬ P.TooManyOccurrences A ∧ RowsEx D rows q.2.val (fun t r =>
          Typed.NoTypeAt P ⟨dl, []⟩ r.size x))
        (fun x => ¬ P.TooManyOccurrences A ∧ RowsEx D rows q.2.val (fun t r =>
          Typed.SecondaryAt P ⟨dl, []⟩ r.size x)) Ls)
    (post := fun out' : alloc.vec.Vec plan.reports.Report =>
      ∃ rest Ls, out'.val = pre ++ (skip ++ rest) ∧ SNRep sp rest Ls ∧ (Ls.map Prod.fst).Nodup ∧
        Ls.length ≤ (A.size dl ml ul).size ∧
        SemOk (fun x => ¬ P.TooManyOccurrences A ∧ ∃ t ∈ D.tables, t.measure = ml ∧
            ∃ r ∈ t.rows, r.name = ul ∧ Typed.NoTypeAt P ⟨dl, []⟩ r.size x)
          (fun x => ¬ P.TooManyOccurrences A ∧ ∃ t ∈ D.tables, t.measure = ml ∧
            ∃ r ∈ t.rows, r.name = ul ∧ Typed.SecondaryAt P ⟨dl, []⟩ r.size x) Ls)
  · rintro ⟨o, k⟩ ⟨hk, rest, Ls, hoe, hrep, hnd, hfol, hsem⟩
    simp only at hk hoe hsem ⊢
    unfold plan.typing_reasons.size_no_type_loop0.body
    by_cases hc : k < Slice.len rows
    · simp only [hc, ↓reduceIte]
      have hc' : k.val < rows.val.length := (slice_len_lt rows k).mp hc
      obtain ⟨i1, i2, t, r, rt, rr, hkr, ht, hr, hm, hn, hrt, hrr, htr, hrrp⟩ := row_get hdr hrows hc'
      rw [vecIndexOk _ _ hrd]
      simp only [bind_ok]
      rw [slice_at k hkr]
      simp only [bind_ok]
      show Spec' (sizeRowStep rp sh sp d start d (alloc.vec.Vec.new ir.syntax.Ty) o k rd i1 i2) _
      unfold sizeRowStep
      rw [vecIndexOk _ _ hrt]
      simp only [bind_ok]
      rw [vecIndexOk _ _ hrr]
      simp only [bind_ok]
      have hA : Annotations.Representable P A := hI.2.2.2.2.2
      have hE : ExprRep rp.exprs.nodes.val rr.size.val r.size := hrrp.2
      have hmem1 : t ∈ D.tables := List.mem_of_getElem? ht
      have hmem2 : r ∈ t.rows := List.mem_of_getElem? hr
      have hfitr := hfit t hmem1 hm r hmem2 hn
      have hszr : (A.size dl ml ul).size < nameLimit := by
        have := size_tree_lt hA hD hmem1 hmem2
        rw [hm, hn] at this; exact this
      have hwf0 : Scope.WF P ⟨dl, []⟩ := fun T hT => nomatch hT
      have hs0 : ScopeRep { definition := d, binders := alloc.vec.Vec.new ir.syntax.Ty } ⟨dl, []⟩ :=
        ⟨hd, by simp [alloc.vec.Vec.new]⟩
      have hsucc := rowsEx_succ (D := D) hkr ht hr
      obtain ⟨k1, hk1, hk1v⟩ := usize_succ k rows.val.length hc' (by
        have := rows.property; omega)
      have hmeas : rows.val.length - k1.val < rows.val.length - k.val := by omega
      refine Spec'.bind (least_type_none hI _ _ hwf0 hs0 hE ⟨_, hfitr, hszr⟩
        (by unfold nameLimit; simp)) ?_
      rintro o1 ⟨hnone, hsome⟩
      by_cases hnn : core.option.Option.is_none o1 = true
      · simp only [hnn, ↓reduceIte]
        have hnot : ¬ Typed.Has P ⟨dl, []⟩ r.size := hnone.mp hnn
        rw [htm1]
        simp only [bind_ok]
        by_cases htmT : tm = true
        · have hT : P.TooManyOccurrences A := htmi.mp htmT
          simp only [htmT, ↓reduceIte]
          rw [hk1]
          simp only [bind_ok]
          refine Spec'.of_ok ⟨⟨by show k1.val ≤ rows.val.length; omega, rest, Ls, hoe, hrep, hnd, hfol, ?_⟩, hmeas⟩
          refine hsem.congr (fun x => ?_) (fun x => ?_) <;> simp [hT]
        · have hT : ¬ P.TooManyOccurrences A := fun h => htmT (htmi.mpr h)
          have htmF : tm = false := Bool.eq_false_iff.mpr htmT
          simp only [htmF, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨found, hfound1, Lr, hforall, hLr1, hLr2, hLr3, hLr4, hLr5⟩ :=
            hNT rp ra P A d rr.size dl r.size (A.size dl ml ul) hI hd hdl hE hfitr
              hszr hnot
          rw [hfound1]
          simp only [bind_ok]
          have hLsl : Ls.length ≤ (A.size dl ml ul).size := snrep_length_le hnd hfol
          have hrestl : rest.length = Ls.length := hrep.length_eq
          have hroomI : o.val.length + Lr.length < Usize.max := by
            rw [hoe]
            simp only [List.length_append]
            rw [hout] at hroom
            simp only [List.length_append] at hroom
            unfold nameLimit at hszr hroom
            omega
          refine Spec'.bind (size_inner_spec sp start found Lr hforall pre skip rest Ls hrep hnd hskip
            o hoe hstart _ _ hsem hroomI) ?_
          rintro out1 ⟨rest', Ls', ho1, hrep', hnd', hsem'⟩
          rw [hk1]
          simp only [bind_ok]
          have hfol' : ∀ q ∈ Ls', (SC.follow SC.annKids q.1 (A.size dl ml ul)).isSome := by
            intro q hq
            have h1 := (hsem'.1 q.1).mp ⟨q, hq, rfl⟩
            rcases h1 with h1 | ⟨q', hq', hq'1⟩
            · obtain ⟨q'', hq'', hq''1⟩ := (hsem.1 q.1).mpr h1
              rw [← hq''1]; exact hfol q'' hq''
            · rw [← hq'1]; exact hLr5 q' hq'
          refine Spec'.of_ok ⟨⟨by show k1.val ≤ rows.val.length; omega, rest', Ls', ho1, hrep', hnd',
            hfol', ?_⟩, hmeas⟩
          refine hsem'.congr (fun x => ?_) (fun x => ?_)
          · show _ ↔ ¬ P.TooManyOccurrences A ∧ RowsEx D rows k1.val _
            rw [hk1v, hsucc]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨q, hq, rfl⟩)
              · exact ⟨h1, Or.inl h2⟩
              · exact ⟨hT, Or.inr ((hLr1 q hq).1)⟩
            · rintro ⟨h1, h2 | h2⟩
              · exact Or.inl ⟨h1, h2⟩
              · obtain ⟨q, hq, hqx⟩ := hLr2 x h2
                exact Or.inr ⟨q, hq, hqx⟩
          · show _ ↔ ¬ P.TooManyOccurrences A ∧ RowsEx D rows k1.val _
            rw [hk1v, hsucc]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨q, hq, rfl, hq2⟩)
              · exact ⟨h1, Or.inl h2⟩
              · exact ⟨hT, Or.inr (((hLr1 q hq).2).mp hq2)⟩
            · rintro ⟨h1, h2 | h2⟩
              · exact Or.inl ⟨h1, h2⟩
              · obtain ⟨q, hq, hqx⟩ := hLr2 x h2.1
                subst hqx
                exact Or.inr ⟨q, hq, rfl, ((hLr1 q hq).2).mpr h2⟩
      · simp only [hnn, Bool.false_eq_true, ↓reduceIte]
        have hhas : Typed.Has P ⟨dl, []⟩ r.size := by
          by_contra hh; exact hnn (hnone.mpr hh)
        rw [hk1]
        simp only [bind_ok]
        refine Spec'.of_ok ⟨⟨by show k1.val ≤ rows.val.length; omega, rest, Ls, hoe, hrep, hnd, hfol, ?_⟩, hmeas⟩
        refine hsem.congr (fun x => ?_) (fun x => ?_)
        · show _ ↔ ¬ P.TooManyOccurrences A ∧ RowsEx D rows k1.val _
          rw [hk1v, hsucc]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inl h2⟩
          · rintro ⟨h1, h2 | h2⟩
            · exact ⟨h1, h2⟩
            · exact absurd hhas h2.1
        · show _ ↔ ¬ P.TooManyOccurrences A ∧ RowsEx D rows k1.val _
          rw [hk1v, hsucc]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inl h2⟩
          · rintro ⟨h1, h2 | h2⟩
            · exact ⟨h1, h2⟩
            · exact absurd hhas h2.1.1
    · simp only [hc, ↓reduceIte]
      have hc' : ¬ k.val < rows.val.length := fun h => hc ((slice_len_lt rows k).mpr h)
      have hkl : k.val = rows.val.length := by omega
      have hLsl : Ls.length ≤ (A.size dl ml ul).size := snrep_length_le hnd hfol
      refine Spec'.of_ok ⟨rest, Ls, hoe, hrep, hnd, hLsl, ?_⟩
      rw [hkl] at hsem
      refine hsem.congr (fun x => ?_) (fun x => ?_)
      · exact and_congr_right (fun _ => (rows_exists_iff hrows _).symm)
      · exact and_congr_right (fun _ => (rows_exists_iff hrows _).symm)
  · refine ⟨by simp, [], [], by simpa using hout, List.Forall₂.nil, by simp, by simp, ?_⟩
    refine ⟨fun x => ?_, by simp, fun x hx => ?_⟩
    · simp [RowsEx]
    · exfalso
      obtain ⟨-, j, hj, -⟩ := hx
      simp at hj

end Lemma.Link
