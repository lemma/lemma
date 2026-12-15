module
public import Proofs.Reasons.SizeReports
public import Proofs.Plan.PremisesBasic

/-! The roots of a definition, as `root_candidates` lists them, each with its key. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RS

/-- The roots that some members are, with their keys. -/
def memberCands (A : Annotations) (dl : Nat) (ms : List MemberDecl) : List (Root × Expr × Ann) :=
  ms.map (fun m => (Root.member m.label, m.expr, A.member dl m.label))

/-- The roots that the sizes of the units of a table are, with their keys. -/
def tableCands (A : Annotations) (dl : Nat) (t : Table) : List (Root × Expr × Ann) :=
  t.rows.map fun r => (Root.size t.measure r.name, r.size, A.size dl t.measure r.name)

theorem rootCands_eq (A : Annotations) (d : Nat) (D : Definition) :
    rootCands A d D = memberCands A d D.members ++ D.tables.flatMap (tableCands A d) := rfl

theorem tableCands_length (A : Annotations) (dl : Nat) (t : Table) :
    (tableCands A dl t).length = t.rows.length := by simp [tableCands]

/-- The loop over the rows of a table. -/
theorem cands_rows_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hann : AnnRep ra P A)
    (d t measure : Usize) (dl : Nat) (D : Definition) (rd : ir.program.Definition)
    (rt : ir.program.Table) (tl : Table)
    (hd : NatRep d dl) (hD : P.definitions[dl]? = some D)
    (hrd : rp.definitions.val[d.val]? = some rd) (hrt : rd.tables.val[t.val]? = some rt)
    (htl : tl ∈ D.tables) (hrep : TableRep rp.exprs.nodes.val rt tl) (hm : NatRep measure tl.measure)
    (out : alloc.vec.Vec plan.size_reasons.Candidate) (C0 : List (Root × Expr × Ann))
    (hout : List.Forall₂ (CandRep rp ra) out.val C0)
    (hb : out.val.length + tl.rows.length ≤ Usize.max) :
    plan.size_reasons.root_candidates_loop1_loop0 rp.definitions ra d out t measure 0#usize ⦃ r =>
      List.Forall₂ (CandRep rp ra) r.val (C0 ++ tableCands A dl tl) ⦄ := by
  unfold plan.size_reasons.root_candidates_loop1_loop0 plan.size_reasons.root_candidates_loop1_loop0.body
  have hrlen : rt.rows.val.length = tl.rows.length := hrep.2.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.size_reasons.Candidate × Usize) => tl.rows.length - q.2.val)
    (inv := fun q => q.2.val ≤ tl.rows.length ∧ q.1.val.length = out.val.length + q.2.val ∧
      List.Forall₂ (CandRep rp ra) q.1.val (C0 ++ tableCands A dl { tl with rows := tl.rows.take q.2.val }))
  · rintro ⟨cur, r⟩ ⟨hr, hl, hcur⟩
    simp only at hr hl hcur ⊢
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    rw [vec_idx t hrt]
    simp only [bind_ok]
    by_cases hlt : r < alloc.vec.Vec.len rt.rows
    · simp only [hlt, ↓reduceIte]
      have hr' : r.val < tl.rows.length := by
        have := (vec_len_lt rt.rows r).mp hlt; omega
      obtain ⟨ur, hur⟩ : ∃ ur, tl.rows[r.val]? = some ur := ⟨tl.rows[r.val], by simp [hr']⟩
      obtain ⟨rr, hrr, hrrep⟩ := PremRow_of_rep hrep hur
      rw [vec_idx r hrr]
      simp only [bind_ok]
      have hmem : ur ∈ tl.rows := List.mem_of_getElem? hur
      step with PremSizeAnn_rep hann d measure rr.name dl D tl ur hd hD htl hmem hm hrrep.1
        as ⟨ar, har⟩
      have hpush : cur.val.length < Usize.max := by omega
      step with alloc.vec.Vec.push_spec cur
        ({ key := plan.reports.Root.Size measure rr.name, expr := rr.size, ann := ar } :
          plan.size_reasons.Candidate) hpush as ⟨cur1, hcur1⟩
      step as ⟨r1, hr1⟩
      refine ⟨by omega, by rw [hcur1, hr1]; simp [hl]; omega, ?_, by omega⟩
      rw [hcur1, hr1, List.take_add_one, hur]
      simp only [Option.toList_some, tableCands, List.map_append, List.map_cons, List.map_nil]
      rw [← List.append_assoc]
      exact List.rel_append hcur (List.Forall₂.cons ⟨⟨hm, hrrep.1⟩, hrrep.2, har⟩ List.Forall₂.nil)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : r.val = tl.rows.length := by
        have : ¬ r.val < rt.rows.val.length := fun h => hlt ((vec_len_lt rt.rows r).mpr h)
        omega
      rw [this, List.take_length] at hcur
      simpa [tableCands] using hcur
  · refine ⟨by simp, by simp, ?_⟩
    simpa [tableCands] using hout


theorem flatMap_take_len' (A : Annotations) (dl : Nat) (ts : List Table) (k : Nat) :
    ((ts.take k).flatMap (tableCands A dl)).length ≤ (ts.flatMap (tableCands A dl)).length := by
  have h := congrArg (fun l => (l.flatMap (tableCands A dl)).length) (List.take_append_drop k ts)
  simp only [List.flatMap_append, List.length_append] at h
  omega

/-- The loop over the tables. -/
theorem cands_tables_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hann : AnnRep ra P A)
    (d : Usize) (dl : Nat) (D : Definition) (rd : ir.program.Definition)
    (hd : NatRep d dl) (hD : P.definitions[dl]? = some D)
    (hrd : rp.definitions.val[d.val]? = some rd) (hdr : DefRep rp.exprs.nodes.val rd D)
    (out : alloc.vec.Vec plan.size_reasons.Candidate) (C0 : List (Root × Expr × Ann))
    (hout : List.Forall₂ (CandRep rp ra) out.val C0)
    (hb : out.val.length + (D.tables.flatMap (tableCands A dl)).length ≤ Usize.max) :
    plan.size_reasons.root_candidates_loop1 rp.definitions ra d out 0#usize ⦃ r =>
      List.Forall₂ (CandRep rp ra) r.val (C0 ++ D.tables.flatMap (tableCands A dl)) ⦄ := by
  unfold plan.size_reasons.root_candidates_loop1 plan.size_reasons.root_candidates_loop1.body
  have htlen : rd.tables.val.length = D.tables.length := hdr.2.2.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.size_reasons.Candidate × Usize) =>
      D.tables.length - q.2.val)
    (inv := fun q => q.2.val ≤ D.tables.length ∧
      List.Forall₂ (CandRep rp ra) q.1.val (C0 ++ (D.tables.take q.2.val).flatMap (tableCands A dl)))
  · rintro ⟨cur, t⟩ ⟨ht, hcur⟩
    simp only at ht hcur ⊢
    have hl : cur.val.length = out.val.length +
        ((D.tables.take t.val).flatMap (tableCands A dl)).length := by
      rw [hcur.length_eq, List.length_append, hout.length_eq]
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    by_cases hlt : t < alloc.vec.Vec.len rd.tables
    · simp only [hlt, ↓reduceIte]
      have ht' : t.val < D.tables.length := by
        have := (vec_len_lt rd.tables t).mp hlt; omega
      obtain ⟨tl, htl⟩ : ∃ tl, D.tables[t.val]? = some tl := ⟨D.tables[t.val], by simp [ht']⟩
      obtain ⟨rt, hrt, hrep⟩ := PremTable_of_rep hdr htl
      rw [vec_idx t hrt]
      simp only [bind_ok]
      have hmem : tl ∈ D.tables := List.mem_of_getElem? htl
      have hsub : (D.tables.take (t.val + 1)).flatMap (tableCands A dl) =
          (D.tables.take t.val).flatMap (tableCands A dl) ++ tableCands A dl tl := by
        rw [List.take_add_one, htl]; simp [List.flatMap_append]
      have hle := flatMap_take_len' A dl D.tables (t.val + 1)
      rw [hsub, List.length_append, tableCands_length] at hle
      step with cands_rows_spec rp ra P A hann d t rt.measure dl D rd rt tl hd hD hrd hrt hmem hrep
        hrep.1 cur (C0 ++ (D.tables.take t.val).flatMap (tableCands A dl)) hcur
        (by omega) as ⟨cur1, hcur1⟩
      step as ⟨t1, ht1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ht1, hsub, ← List.append_assoc]; exact hcur1
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : t.val = D.tables.length := by
        have : ¬ t.val < rd.tables.val.length := fun h => hlt ((vec_len_lt rd.tables t).mpr h)
        omega
      rw [this, List.take_length] at hcur
      exact hcur
  · refine ⟨by simp, ?_⟩
    simpa using hout


/-- The loop over the members. -/
theorem cands_members_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hann : AnnRep ra P A)
    (d : Usize) (dl : Nat) (D : Definition) (rd : ir.program.Definition)
    (hd : NatRep d dl) (hD : P.definitions[dl]? = some D)
    (hrd : rp.definitions.val[d.val]? = some rd) (hdr : DefRep rp.exprs.nodes.val rd D)
    (out : alloc.vec.Vec plan.size_reasons.Candidate) (C0 : List (Root × Expr × Ann))
    (hout : List.Forall₂ (CandRep rp ra) out.val C0)
    (hb : out.val.length + D.members.length ≤ Usize.max) :
    plan.size_reasons.root_candidates_loop0 rp ra d out 0#usize ⦃ r =>
      r.1 = rp.definitions ∧
        List.Forall₂ (CandRep rp ra) r.2.val (C0 ++ memberCands A dl D.members) ⦄ := by
  unfold plan.size_reasons.root_candidates_loop0 plan.size_reasons.root_candidates_loop0.body
  have hmlen : rd.members.val.length = D.members.length := hdr.1.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.size_reasons.Candidate × Usize) =>
      D.members.length - q.2.val)
    (inv := fun q => q.2.val ≤ D.members.length ∧ q.1.val.length = out.val.length + q.2.val ∧
      List.Forall₂ (CandRep rp ra) q.1.val (C0 ++ memberCands A dl (D.members.take q.2.val)))
  · rintro ⟨cur, i⟩ ⟨hi, hl, hcur⟩
    simp only at hi hl hcur ⊢
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    by_cases hlt : i < alloc.vec.Vec.len rd.members
    · simp only [hlt, ↓reduceIte]
      have hi' : i.val < D.members.length := by
        have := (vec_len_lt rd.members i).mp hlt; omega
      obtain ⟨mm, hmm⟩ : ∃ mm, D.members[i.val]? = some mm := ⟨D.members[i.val], by simp [hi']⟩
      obtain ⟨m, hm, hmrep⟩ := PremMember_of_rep hdr hmm
      rw [vec_idx i hm]
      simp only [bind_ok]
      have hmem : mm ∈ D.members := List.mem_of_getElem? hmm
      step with PremMemberAnn_rep hann d m.label dl D mm hd hD hmem hmrep.1 as ⟨ar, har⟩
      have hpush : cur.val.length < Usize.max := by omega
      step with alloc.vec.Vec.push_spec cur
        ({ key := plan.reports.Root.Member m.label, expr := m.expr, ann := ar } :
          plan.size_reasons.Candidate) hpush as ⟨cur1, hcur1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, by rw [hcur1, hi1]; simp [hl]; omega, ?_, by omega⟩
      rw [hcur1, hi1, List.take_add_one, hmm]
      simp only [Option.toList_some, memberCands, List.map_append, List.map_cons, List.map_nil]
      rw [← List.append_assoc]
      exact List.rel_append hcur (List.Forall₂.cons ⟨hmrep.1, hmrep.2.2.2, har⟩ List.Forall₂.nil)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = D.members.length := by
        have : ¬ i.val < rd.members.val.length := fun h => hlt ((vec_len_lt rd.members i).mpr h)
        omega
      refine ⟨trivial, ?_⟩
      rw [this, List.take_length] at hcur
      exact hcur
  · refine ⟨by simp, by simp, ?_⟩
    simpa [memberCands] using hout

/-- The roots of a definition of a representable program are fewer than a `usize` counts. -/
theorem cands_count_le (A : Annotations) (dl : Nat) (P : Program) (hrep : P.Representable)
    (D : Definition) (hD : D ∈ P.definitions) :
    D.members.length + (D.tables.flatMap (tableCands A dl)).length ≤ Usize.max := by
  rw [pl2_usize_max_64 hrep.1]
  obtain ⟨_, _, _, hall, _⟩ := hrep.2.2.1
  obtain ⟨hml, _, htl, _, htr⟩ := hall D hD
  have h1 : ∀ x ∈ D.tables.map (fun t => (tableCands A dl t).length), x ≤ nameLimit - 1 := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have := htr t ht
    rw [tableCands_length]
    omega
  have h2 := List.sum_le_length_nsmul _ _ h1
  simp only [List.length_map, smul_eq_mul] at h2
  rw [List.length_flatMap]
  unfold nameLimit at hml htl h2
  have h3 : D.tables.length * (4294967296 - 1) ≤ (4294967296 - 1) * (4294967296 - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- `root_candidates` gives the roots of the definition, each with its key. -/
theorem root_candidates_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hin : PlanInputs rp ra P A) (d : Usize) (dl : Nat)
    (D : Definition) (hd : NatRep d dl) (hD : P.definitions[dl]? = some D) :
    plan.size_reasons.root_candidates rp ra d ⦃ r =>
      List.Forall₂ (CandRep rp ra) r.val (rootCands A dl D) ⦄ := by
  obtain ⟨hprog, hwp, hann, hwa, hrep, harep⟩ := hin
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hprog hd hD
  have hcount := cands_count_le A dl P hrep D (List.mem_of_getElem? hD)
  unfold plan.size_reasons.root_candidates
  have hm := cands_members_spec rp ra P A hann d dl D rd hd hD hrd hdr
    (alloc.vec.Vec.new plan.size_reasons.Candidate) [] List.Forall₂.nil (by simp; omega)
  obtain ⟨res, hres0, h⟩ := Lemma.Proofs.spec_imp_exists hm
  rw [hres0]
  simp only [bind_ok]
  obtain ⟨v, out⟩ := res
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2 ⊢
  subst h1
  have hl : out.val.length = D.members.length := by
    rw [h2.length_eq]; simp [memberCands]
  step with cands_tables_spec rp ra P A hann d dl D rd hd hD hrd hdr out
    (memberCands A dl D.members) (by simpa using h2) (by omega) as ⟨res, hres⟩
  rw [rootCands_eq]
  simpa using hres

end Lemma.Link.RS
