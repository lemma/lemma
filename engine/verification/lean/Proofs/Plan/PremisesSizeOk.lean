module
public import Proofs.Plan.PremisesSizeTy

/-! `size_ok`: `Program.SizeOk`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

theorem PremOccAny_iff {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {v : List plan.occurrences.Occurrence} {L : List (Expr × Bool × Ann)}
    (hv : List.Forall₂ (OccurrenceRep rp ra) v L) :
    (∀ (k : Nat) (o : plan.occurrences.Occurrence), v[k]? = some o → ¬ PremGivenAt rp o.expr.val) ↔
      ¬ L.any (fun x => decide x.1.IsGiven) = true := by
  constructor
  · intro h hany
    obtain ⟨x, hx, hxg⟩ := List.any_eq_true.mp hany
    simp only [decide_eq_true_eq] at hxg
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨o, ho, hor⟩ := Lemma.Machine.scan_forall₂_get? hv k x hk
    exact h k o ho ((PremGiven_of_rep hor.1).mpr hxg)
  · intro h k o ho hg
    obtain ⟨x, hx, hor⟩ := Tt_F2_get' hv k o ho
    apply h
    exact List.any_eq_true.mpr ⟨x, List.mem_of_getElem? hx, by
      simp only [decide_eq_true_eq]; exact (PremGiven_of_rep hor.1).mp hg⟩


theorem PremSizeTyped_spec (hDim : Decide.dim) (hTyped : Decide.typedAs) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (source : MemberSource rp index) (d table row : Usize) (dl : Nat)
    (D : Definition) (t : Table) (r : UnitRow)
    (hfit : ∃ a : Ann, Ann.Fits a r.size ∧ a.size < nodeLimit) (hd : NatRep d dl)
    (hD : P.definitions[dl]? = some D) (ht : D.tables[table.val]? = some t)
    (hr : t.rows[row.val]? = some r) :
    plan.premises.size_typed index rp d table row ⦃ b =>
      b = true ↔ Typed P ⟨dl, []⟩ r.size (P.sizeTy t.measure) ⦄ := by
  obtain ⟨hP, hW, hA, _, _, _⟩ := id hI
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hP hd hD
  obtain ⟨rt, hrt, htr⟩ := PremTable_of_rep hdr ht
  obtain ⟨rr, hrr, hrr'⟩ := PremRow_of_rep htr hr
  unfold plan.premises.size_typed
  have hdb := (PremIndex_of_getElem? hrd).1
  have htb : table.val < rd.tables.val.length := (PremIndex_of_getElem? hrt).1
  have hrb : row.val < rt.rows.val.length := (PremIndex_of_getElem? hrr).1
  step as ⟨d1, hd1⟩
  have e1 : d1 = rd := by rw [hd1]; exact (PremIndex_of_getElem? hrd).2
  subst e1
  have hidx : alloc.vec.Vec.index_usize d1.tables table = ok rt := by
    obtain ⟨x, hx, hx2⟩ := Lemma.Proofs.spec_imp_exists (alloc.vec.Vec.index_usize_spec d1.tables table htb)
    rw [hx, hx2]
    exact congrArg ok (PremIndex_of_getElem? hrt).2
  simp only [hidx, Std.bind_ok]
  have hidx2 : alloc.vec.Vec.index_usize rt.rows row = ok rr := by
    obtain ⟨x, hx, hx2⟩ := Lemma.Proofs.spec_imp_exists (alloc.vec.Vec.index_usize_spec rt.rows row hrb)
    rw [hx, hx2]
    exact congrArg ok (PremIndex_of_getElem? hrr).2
  simp only [hidx2, Std.bind_ok]
  step with PremSizeTy_spec hDim hI rt.measure t.measure htr.1 as ⟨o, ty, ho, hty⟩
  subst ho
  have hTy : Decides (plan.typing.typed_with index rp ⟨d, alloc.vec.Vec.new ir.syntax.Ty⟩ rr.size ty)
      (Typed P ⟨dl, []⟩ r.size (P.sizeTy t.measure)) :=
    hTyped rp ra P A index source ⟨d, alloc.vec.Vec.new ir.syntax.Ty⟩ rr.size ty ⟨dl, []⟩ r.size _ hI
      (by intro T hT; simp at hT) ⟨hd, by simp [alloc.vec.Vec.new]⟩ hrr'.2 hty
      hfit
      (by have := nodeLimit_large; simp; omega)
  exact PremSpec_of_decides hTy


theorem PremReadsNoGiven_spec (hOcc : Produce.occurrences) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hI : PlanInputs rp ra P A) (d table row : Usize) (dl : Nat) (D : Definition) (t : Table)
    (r : UnitRow) (hd : NatRep d dl) (hD : P.definitions[dl]? = some D)
    (ht : D.tables[table.val]? = some t) (hr : t.rows[row.val]? = some r) :
    plan.premises.reads_no_given rp ra d table row ⦃ b =>
      b = true ↔ ¬ (Expr.occ (A.size dl t.measure r.name) r.size).any
        (fun x => decide x.1.IsGiven) = true ⦄ := by
  obtain ⟨hP, hW, hA, _, _, _⟩ := id hI
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hP hd hD
  obtain ⟨rt, hrt, htr⟩ := PremTable_of_rep hdr ht
  obtain ⟨rr, hrr, hrr'⟩ := PremRow_of_rep htr hr
  unfold plan.premises.reads_no_given
  have hdb := (PremIndex_of_getElem? hrd).1
  have htb : table.val < rd.tables.val.length := (PremIndex_of_getElem? hrt).1
  have hrb : row.val < rt.rows.val.length := (PremIndex_of_getElem? hrr).1
  step as ⟨d1, hd1⟩
  have e1 : d1 = rd := by rw [hd1]; exact (PremIndex_of_getElem? hrd).2
  subst e1
  have hidx : alloc.vec.Vec.index_usize d1.tables table = ok rt := by
    obtain ⟨x, hx, hx2⟩ := Lemma.Proofs.spec_imp_exists (alloc.vec.Vec.index_usize_spec d1.tables table htb)
    rw [hx, hx2]
    exact congrArg ok (PremIndex_of_getElem? hrt).2
  have hidx2 : alloc.vec.Vec.index_usize rt.rows row = ok rr := by
    obtain ⟨x, hx, hx2⟩ := Lemma.Proofs.spec_imp_exists (alloc.vec.Vec.index_usize_spec rt.rows row hrb)
    rw [hx, hx2]
    exact congrArg ok (PremIndex_of_getElem? hrr).2
  simp only [hidx, hidx2, Std.bind_ok]
  step with PremSizeAnn_rep hA hI.2.2.2.2.2.1 d rt.measure rr.name dl D t r hd hD (List.mem_of_getElem? ht)
    (List.mem_of_getElem? hr) htr.1 hrr'.1 as ⟨ar, har⟩
  have hocc : plan.occurrences.occurrences rp ra rr.size ar ⦃ v =>
      List.Forall₂ (OccurrenceRep rp ra) v.val (Expr.occ (A.size dl t.measure r.name) r.size) ⦄ := by
    obtain ⟨v, hv, hf⟩ := hOcc rp ra P A rr.size ar r.size (A.size dl t.measure r.name) hI
      ⟨D, List.mem_of_getElem? hD, Or.inr ⟨t, List.mem_of_getElem? ht, r, List.mem_of_getElem? hr,
        Or.inl Relation.ReflTransGen.refl⟩⟩ hrr'.2 har
    rw [hv]; exact (spec_ok v).mpr hf
  step with hocc as ⟨occ, hoc⟩
  have hocc' : ∀ (k : Nat) (o : plan.occurrences.Occurrence), occ.val[k]? = some o →
      ∃ n, rp.exprs.nodes.val[o.expr.val]? = some n := by
    intro k o ho
    obtain ⟨x, _, hx⟩ := Tt_F2_get' hoc k o ho
    exact Lemma.Link.ExprRep.node hx.1
  unfold plan.premises.no_given
  step with PremReadsLoop_spec rp (alloc.vec.Vec.deref occ) (by simpa using hocc') as ⟨b, hb⟩
  simp only [deref_val] at hb
  exact hb.trans (PremOccAny_iff hoc)


theorem PremSizeOkWith_spec (hDim : Decide.dim) (hTyped : Decide.typedAs)
    (hOcc : Produce.occurrences) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (source : MemberSource rp index)
    (d table row : Usize) (dl : Nat) (D : Definition) (t : Table) (r : UnitRow)
    (hfit : ∃ a : Ann, Ann.Fits a r.size ∧ a.size < nodeLimit) (hd : NatRep d dl) (hD : P.definitions[dl]? = some D) (ht : D.tables[table.val]? = some t)
    (hr : t.rows[row.val]? = some r) :
    plan.premises.size_ok_with index rp ra d table row ⦃ b => b = true ↔ P.SizeOk A dl t r ⦄ := by
  obtain ⟨hP, hW, hA, _, _, _⟩ := id hI
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hP hd hD
  obtain ⟨rt, hrt, htr⟩ := PremTable_of_rep hdr ht
  obtain ⟨rr, hrr, hrr'⟩ := PremRow_of_rep htr hr
  unfold plan.premises.size_ok_with
  have hdb := (PremIndex_of_getElem? hrd).1
  have htb : table.val < rd.tables.val.length := (PremIndex_of_getElem? hrt).1
  have hrb : row.val < rt.rows.val.length := (PremIndex_of_getElem? hrr).1
  step as ⟨d1, hd1⟩
  have e1 : d1 = rd := by rw [hd1]; exact (PremIndex_of_getElem? hrd).2
  subst e1
  have hidx : alloc.vec.Vec.index_usize d1.tables table = ok rt := by
    obtain ⟨x, hx, hx2⟩ := Lemma.Proofs.spec_imp_exists (alloc.vec.Vec.index_usize_spec d1.tables table htb)
    rw [hx, hx2]
    exact congrArg ok (PremIndex_of_getElem? hrt).2
  have hidx2 : alloc.vec.Vec.index_usize rt.rows row = ok rr := by
    obtain ⟨x, hx, hx2⟩ := Lemma.Proofs.spec_imp_exists (alloc.vec.Vec.index_usize_spec rt.rows row hrb)
    rw [hx, hx2]
    exact congrArg ok (PremIndex_of_getElem? hrr).2
  simp only [hidx, hidx2, Std.bind_ok]
  apply PremSpec_of_decides
  refine PremDecBind (PremDecides_of_spec (PremSizeTyped_spec hDim hTyped hI source d table row dl D t r hfit
    hd hD ht hr)) (fun ok1 h1 => ?_)
  refine PremDecBind (PremDecIf h1 (PremDecides_of_spec
    (PremLiteralPositive_spec rr.size r.size hrr'.2))) (fun ok2 h2 => ?_)
  refine PremDecBind (PremDecIf h2 (PremDecides_of_spec
    (PremReadsNoGiven_spec hOcc hI d table row dl D t r hd hD ht hr))) (fun ok3 h3 => ?_)
  have hlenm : rp.measures.val.length = P.measures.length := hP.2.1.length_eq
  have hmeas : rt.measure.val = t.measure := htr.1.1
  have hSO : P.SizeOk A dl t r ↔ ((Typed P ⟨dl, []⟩ r.size (P.sizeTy t.measure) ∧
        ∀ (q : ℚ), r.size = Expr.number q → 0 < q) ∧
      ¬((Expr.occ (A.size dl t.measure r.name) r.size).any fun x => decide x.1.IsGiven) = true) ∧
      ∀ fs, P.measures[t.measure]? = some (.derived fs) → Program.FactorSize fs r.size := by
    unfold Program.SizeOk
    simp only [and_assoc]
  obtain ⟨n0, hn0⟩ := Lemma.Link.ExprRep.node hrr'.2
  by_cases hlt : rt.measure < alloc.vec.Vec.len rp.measures
  · have hs : rt.measure.val < rp.measures.val.length := hlt
    simp only [hlt, ↓reduceIte]
    obtain ⟨md, hmd⟩ : ∃ md, rp.measures.val[rt.measure.val]? = some md :=
      ⟨_, List.getElem?_eq_getElem hs⟩
    obtain ⟨dd, hdd, hdr'⟩ := Tt_F2_get' hP.2.1 t.measure md
      (by rw [← hmeas]; exact hmd)
    have hidxm : alloc.vec.Vec.index_usize rp.measures rt.measure = ok md := by
      obtain ⟨x, hx, hx2⟩ := Lemma.Proofs.spec_imp_exists (alloc.vec.Vec.index_usize_spec rp.measures rt.measure hs)
      rw [hx, hx2]
      exact congrArg ok (by rw [List.getElem?_eq_getElem hs] at hmd; exact Option.some.inj hmd)
    simp only [hidxm, Std.bind_ok]
    cases md with
    | Own =>
      cases dd with
      | own =>
        simp only
        refine ⟨ok3, rfl, ?_⟩
        rw [hSO, h3]
        constructor
        · intro h; exact ⟨h, fun fs hfs => by rw [hdd] at hfs; simp at hfs⟩
        · rintro ⟨h, _⟩; exact h
      | derived _ => simp [MeasureDeclRep] at hdr'
    | Derived fs =>
      cases dd with
      | own => simp [MeasureDeclRep] at hdr'
      | derived fl =>
        simp only
        have hfsl : List.Forall₂ (fun (p : Usize × I64) (q : Nat × Int) =>
            NatRep p.1 q.1 ∧ IntRep p.2 q.2) fs.val fl := hdr'
        have hFS : Decides (plan.premises.factor_size rp (alloc.vec.Vec.deref fs) rr.size)
            (Program.FactorSize fl r.size) := by
          refine PremDecides_of_spec (spec_mono (PremFactorSize_spec rp hW.1.1 (alloc.vec.Vec.deref fs)
            rr.size (Lemma.Link.ExprRep.node hrr'.2)) ?_)
          intro b hb
          rw [hb]
          exact PremFactorSize_lean (alloc.vec.Vec.deref fs) fl (by simpa [alloc.vec.Vec.deref] using hfsl)
            hrr'.2
        have := PremDecIf h3 hFS
        convert this using 1
        rw [hSO]
        constructor
        · rintro ⟨h, hF⟩; exact ⟨h, hF fl hdd⟩
        · rintro ⟨h, hF⟩
          refine ⟨h, fun fs' hfs' => ?_⟩
          rw [hdd] at hfs'
          have := Option.some.inj hfs'
          injection this with h1
          subst h1
          exact hF
  · have hno : P.measures[t.measure]? = none := by
      apply List.getElem?_eq_none
      have : ¬ rt.measure.val < rp.measures.val.length := hlt
      omega
    simp only [hlt, ↓reduceIte]
    refine ⟨ok3, rfl, ?_⟩
    rw [hSO, h3]
    constructor
    · intro h; exact ⟨h, fun fs hfs => by rw [hno] at hfs; simp at hfs⟩
    · rintro ⟨h, _⟩; exact h


/-- `plan.premises.size_ok_with` decides `Program.SizeOk`, for a unit whose evidence of the size fits it
within `nodeLimit` (`Decide.typedAs` asks it). -/
theorem sizeOk_proof : Decide.typedAs → Decide.dim → Produce.occurrences → Decide.sizeOk := by
  intro hTyped hDim hOcc rp ra P A index source d table row dl D t r hI hd hD ht hr hfit
  exact PremDecides_of_spec
    (PremSizeOkWith_spec hDim hTyped hOcc hI source d table row dl D t r hfit hd hD ht hr)

end Lemma.Link
