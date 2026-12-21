module
public import Proofs.Plan.MeasuresLookupBase
public import Proofs.Table.Access
public import Proofs.Plan.ScopeBase

/-! The lookups of members and sizes (`find_member`, `member_ty`, `find_size`), as far as the scope
premises need them: whether there is one, and the first member. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- Where a member of the Rust definition has the label. -/
def scopeA_GM (d : ir.program.Definition) (label : Usize) : Usize → Option Usize := fun j =>
  match d.members.val[j.val]? with
  | some m => if m.label = label then some j else none
  | none => none

theorem scopeA_member_first {nodes : List ir.program.Node} {d : ir.program.Definition}
    {D : Definition} (hD : DefRep nodes d D) (label : Usize) {found : Option Usize}
    (h : scopeA_First (scopeA_GM d label) d.members.val.length found) :
    match found with
    | none => D.member label.val = none
    | some k => ∃ m, D.members[k.val]? = some m ∧ D.member label.val = some m := by
  have hF := hD.1
  have hlen := hF.length_eq
  have key : ∀ (j : Nat) (hj : j < d.members.val.length),
      (d.members.val[j]'hj).label = label ↔ (D.members[j]'(by omega)).label = label.val := by
    intro j hj
    have := forall₂_getElem hF hj (by omega)
    obtain ⟨hl, -⟩ := this
    constructor
    · intro e; rw [← hl.1, e]
    · intro e; apply UScalar.eq_of_val_eq; rw [hl.1]; exact e
  rcases h with ⟨rfl, hnone⟩ | ⟨k, x, hk, hgk, rfl, hbef⟩
  · simp only [Definition.member, List.find?_eq_none]
    intro m hm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have hj' : j < d.members.val.length := by omega
    have := hnone (UScalar.ofNatCore j (by have := d.members.property; scalar_tac)) (by simpa using hj')
    simp only [scopeA_GM, UScalar.ofNatCore_val_eq, List.getElem?_eq_getElem hj'] at this
    intro h
    have hl : (D.members[j]).label = label.val := of_decide_eq_true h
    by_cases he : (d.members.val[j]'hj').label = label
    · simp [he] at this
    · exact he ((key j hj').mpr hl)
  · have hk1 : k.val < d.members.val.length := hk
    have hkD : k.val < D.members.length := by omega
    simp only [scopeA_GM, List.getElem?_eq_getElem hk1] at hgk
    by_cases he : (d.members.val[k.val]'hk1).label = label
    · obtain rfl : k = x := by simpa [he] using hgk
      refine ⟨D.members[k.val], List.getElem?_eq_getElem hkD, ?_⟩
      simp only [Definition.member]
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨by simp [(key k.val hk1).mp he], k.val, hkD, rfl, fun j hj => ?_⟩
      have hj1 : j < d.members.val.length := by omega
      have := hbef (UScalar.ofNatCore j (by have := d.members.property; scalar_tac))
        (by simpa using hj)
      simp only [scopeA_GM, UScalar.ofNatCore_val_eq, List.getElem?_eq_getElem hj1] at this
      by_cases he' : (d.members.val[j]'hj1).label = label
      · simp [he'] at this
      · have := (not_congr (key j hj1)).mp he'
        simpa using this
    · simp [he] at hgk

theorem scopeA_find_member {nodes : List ir.program.Node} {d : ir.program.Definition}
    {D : Definition} (hD : DefRep nodes d D) (label : Usize) :
    plan.measures.find_member d label ⦃ r => match r with
      | none => D.member label.val = none
      | some k => ∃ m, D.members[k.val]? = some m ∧ D.member label.val = some m ⦄ := by
  unfold plan.measures.find_member plan.measures.find_member_loop
  have h := scopeA_first_loop (n := d.members.val.length)
    (fun found i => plan.measures.find_member_loop.body d label found i) (scopeA_GM d label)
    (fun y found => y = found) ?_
  · refine spec_mono h ?_
    intro r hr
    obtain ⟨found, hy, hF⟩ := hr
    subst hy
    revert hF
    cases r with
    | none => intro hF; exact scopeA_member_first hD label hF
    | some k => intro hF; exact scopeA_member_first hD label hF
  · intro found i hi
    unfold plan.measures.find_member_loop.body
    cases found with
    | some x => simp [core.option.Option.is_none]
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ite_true]
      by_cases hlt : i.val < d.members.val.length
      · have hlt' : i < alloc.vec.Vec.len d.members := by simpa [UScalar.lt_equiv] using hlt
        simp only [hlt', ite_true]
        step as ⟨m, hm⟩
        have hi1 : i.val + 1 ≤ Usize.max := by
          have := d.members.property; omega
        have hG : scopeA_GM d label i = if m.label = label then some i else none := by
          simp [scopeA_GM, List.getElem?_eq_getElem hlt, hm]
        split_ifs with he
        · step as ⟨i2, hi2⟩
          exact ⟨hlt, hi2, by rw [hG]; simp [he]⟩
        · step as ⟨i2, hi2⟩
          exact ⟨hlt, hi2, by rw [hG]; simp [he]⟩
      · have hlt' : ¬ i < alloc.vec.Vec.len d.members := by simpa [UScalar.lt_equiv] using hlt
        simp only [hlt', ite_false]
        simp only [spec_ok]
        exact ⟨Or.inr (by omega), trivial⟩

/-- Where a table of the Rust definition is of the measure. -/
def scopeA_GT (d : ir.program.Definition) (m : Usize) : Usize → Option Usize := fun j =>
  match d.tables.val[j.val]? with
  | some t => if t.measure = m then some j else none
  | none => none

/-- Where a row of the Rust table has the name. -/
def scopeA_GR (t : ir.program.Table) (u : Usize) : Usize → Option Usize := fun j =>
  match t.rows.val[j.val]? with
  | some ur => if ur.name = u then some ur.size else none
  | none => none

theorem scopeA_table_first {nodes : List ir.program.Node} {d : ir.program.Definition}
    {D : Definition} (hD : DefRep nodes d D) (m : Usize) {found : Option Usize}
    (h : scopeA_First (scopeA_GT d m) d.tables.val.length found) :
    match found with
    | none => D.tables.find? (·.measure = m.val) = none
    | some k => ∃ tb, D.tables[k.val]? = some tb ∧ D.tables.find? (·.measure = m.val) = some tb ∧
        ∃ rt, d.tables.val[k.val]? = some rt ∧ TableRep nodes rt tb := by
  have hF := hD.2.2
  have hlen := hF.length_eq
  have key : ∀ (j : Nat) (hj : j < d.tables.val.length),
      (d.tables.val[j]'hj).measure = m ↔ (D.tables[j]'(by omega)).measure = m.val := by
    intro j hj
    obtain ⟨hl, -⟩ := forall₂_getElem hF hj (by omega)
    constructor
    · intro e; rw [← hl.1, e]
    · intro e; apply UScalar.eq_of_val_eq; rw [hl.1]; exact e
  rcases h with ⟨rfl, hnone⟩ | ⟨k, x, hk, hgk, rfl, hbef⟩
  · simp only [List.find?_eq_none]
    intro tb htb
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem htb
    have hj' : j < d.tables.val.length := by omega
    have := hnone (UScalar.ofNatCore j (by have := d.tables.property; scalar_tac)) (by simpa using hj')
    simp only [scopeA_GT, UScalar.ofNatCore_val_eq, List.getElem?_eq_getElem hj'] at this
    intro h
    have hl : (D.tables[j]).measure = m.val := of_decide_eq_true h
    by_cases he : (d.tables.val[j]'hj').measure = m
    · simp [he] at this
    · exact he ((key j hj').mpr hl)
  · have hk1 : k.val < d.tables.val.length := hk
    have hkD : k.val < D.tables.length := by omega
    simp only [scopeA_GT, List.getElem?_eq_getElem hk1] at hgk
    by_cases he : (d.tables.val[k.val]'hk1).measure = m
    · obtain rfl : k = x := by simpa [he] using hgk
      refine ⟨D.tables[k.val], List.getElem?_eq_getElem hkD, ?_, d.tables.val[k.val],
        List.getElem?_eq_getElem hk1, (forall₂_getElem hF hk1 hkD)⟩
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨by simp [(key k.val hk1).mp he], k.val, hkD, rfl, fun j hj => ?_⟩
      have hj1 : j < d.tables.val.length := by omega
      have := hbef (UScalar.ofNatCore j (by have := d.tables.property; scalar_tac))
        (by simpa using hj)
      simp only [scopeA_GT, UScalar.ofNatCore_val_eq, List.getElem?_eq_getElem hj1] at this
      by_cases he' : (d.tables.val[j]'hj1).measure = m
      · simp [he'] at this
      · have := (not_congr (key j hj1)).mp he'
        simpa using this
    · simp [he] at hgk

theorem scopeA_row_first {nodes : List ir.program.Node} {rt : ir.program.Table} {tb : Table}
    (hT : TableRep nodes rt tb) (u : Usize) {found : Option Usize}
    (h : scopeA_First (scopeA_GR rt u) rt.rows.val.length found) :
    found.isSome = true ↔ (tb.rows.find? (·.name = u.val)).isSome = true := by
  have hF := hT.2
  have hlen := hF.length_eq
  have key : ∀ (j : Nat) (hj : j < rt.rows.val.length),
      (rt.rows.val[j]'hj).name = u ↔ (tb.rows[j]'(by omega)).name = u.val := by
    intro j hj
    obtain ⟨hl, -⟩ := forall₂_getElem hF hj (by omega)
    constructor
    · intro e; rw [← hl.1, e]
    · intro e; apply UScalar.eq_of_val_eq; rw [hl.1]; exact e
  rcases h with ⟨rfl, hnone⟩ | ⟨k, x, hk, hgk, rfl, hbef⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hs
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
    have hm := List.mem_of_find?_eq_some hr
    have hp := List.find?_some hr
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have hj' : j < rt.rows.val.length := by omega
    have := hnone (UScalar.ofNatCore j (by have := rt.rows.property; scalar_tac)) (by simpa using hj')
    simp only [scopeA_GR, UScalar.ofNatCore_val_eq, List.getElem?_eq_getElem hj'] at this
    have hl : (tb.rows[j]).name = u.val := of_decide_eq_true hp
    by_cases he : (rt.rows.val[j]'hj').name = u
    · simp [he] at this
    · exact he ((key j hj').mpr hl)
  · have hk1 : k.val < rt.rows.val.length := hk
    have hkD : k.val < tb.rows.length := by omega
    simp only [scopeA_GR, List.getElem?_eq_getElem hk1] at hgk
    by_cases he : (rt.rows.val[k.val]'hk1).name = u
    · have hp : decide ((tb.rows[k.val]'hkD).name = u.val) = true := by
        simp [(key k.val hk1).mp he]
      have : (tb.rows.find? (·.name = u.val)).isSome = true :=
        List.find?_isSome.mpr ⟨_, List.getElem_mem hkD, hp⟩
      simp [this]
    · simp [he] at hgk

theorem scopeA_find_size {nodes : List ir.program.Node} {d : ir.program.Definition}
    {D : Definition} (hD : DefRep nodes d D) (m u : Usize) :
    plan.measures.find_size d m u ⦃ r =>
      r.isSome = true ↔ (D.size m.val u.val).isSome = true ⦄ := by
  unfold plan.measures.find_size plan.measures.find_size_loop0
  have h0 := scopeA_first_loop (n := d.tables.val.length)
    (fun t i => plan.measures.find_size_loop0.body d m t i) (scopeA_GT d m)
    (fun y found => y = (d, found)) ?_
  · refine spec_bind h0 ?_
    rintro ⟨def1, table⟩ ⟨found, hy, hF⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hy
    subst h2
    rw [h1]
    have hT := scopeA_table_first hD m hF
    cases table with
    | none =>
      simp [Definition.size, hT]
    | some t =>
      obtain ⟨tb, htb, hfind, rt, hrt, hTR⟩ := hT
      have h1 := scopeA_first_loop (n := rt.rows.val.length)
        (fun found j => plan.measures.find_size_loop1.body d u t found j) (scopeA_GR rt u)
        (fun y found => y = found) ?_
      · refine spec_mono h1 ?_
        rintro r ⟨found, rfl, hF1⟩
        have := scopeA_row_first hTR u hF1
        simp [Definition.size, hfind, this]
      · intro found i hi
        unfold plan.measures.find_size_loop1.body
        have htlt : t.val < d.tables.val.length := (List.getElem?_eq_some_iff.mp hrt).1
        cases found with
        | some x => simp [core.option.Option.is_none]
        | none =>
          simp only [core.option.Option.is_none, Option.isNone_none, ite_true]
          step as ⟨t1, ht1⟩
          have ht1' : t1 = rt := by
            rw [ht1]; exact Option.some.inj ((List.getElem?_eq_getElem htlt).symm.trans hrt)
          subst ht1'
          by_cases hlt : i.val < t1.rows.val.length
          · have hlt' : i < alloc.vec.Vec.len t1.rows := by simpa [UScalar.lt_equiv] using hlt
            simp only [hlt', ite_true]
            step as ⟨ur, hur⟩
            have hi1 : i.val + 1 ≤ Usize.max := by
              have := t1.rows.property; omega
            have hG : scopeA_GR t1 u i = if ur.name = u then some ur.size else none := by
              simp [scopeA_GR, List.getElem?_eq_getElem hlt, hur]
            split_ifs with he
            · step as ⟨ur1, hur1⟩
              step as ⟨j1, hj1⟩
              have : ur1 = ur := by rw [hur1, hur]
              subst this
              exact ⟨hlt, hj1, by rw [hG]; simp [he]⟩
            · step as ⟨j1, hj1⟩
              exact ⟨hlt, hj1, by rw [hG]; simp [he]⟩
          · have hlt' : ¬ i < alloc.vec.Vec.len t1.rows := by simpa [UScalar.lt_equiv] using hlt
            simp only [hlt', ite_false]
            simp only [spec_ok]
            exact ⟨Or.inr (by omega), trivial⟩
  · intro found i hi
    unfold plan.measures.find_size_loop0.body
    cases found with
    | some x => simp [core.option.Option.is_none]
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ite_true]
      by_cases hlt : i.val < d.tables.val.length
      · have hlt' : i < alloc.vec.Vec.len d.tables := by simpa [UScalar.lt_equiv] using hlt
        simp only [hlt', ite_true]
        step as ⟨t, ht⟩
        have hi1 : i.val + 1 ≤ Usize.max := by
          have := d.tables.property; omega
        have hG : scopeA_GT d m i = if t.measure = m then some i else none := by
          simp [scopeA_GT, List.getElem?_eq_getElem hlt, ht]
        split_ifs with he
        · step as ⟨i2, hi2⟩
          exact ⟨hlt, hi2, by rw [hG]; simp [he]⟩
        · step as ⟨i2, hi2⟩
          exact ⟨hlt, hi2, by rw [hG]; simp [he]⟩
      · have hlt' : ¬ i < alloc.vec.Vec.len d.tables := by simpa [UScalar.lt_equiv] using hlt
        simp only [hlt', ite_false]
        simp only [spec_ok]
        exact ⟨Or.inr (by omega), trivial⟩

theorem scopeA_member_ty {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P)
    (d label : Usize) :
    plan.measures.member_ty rp d label ⦃ r =>
      r.isSome = true ↔ (P.memberTy d.val label.val).isSome = true ⦄ := by
  unfold plan.measures.member_ty
  have hlen := hP.1.length_eq
  by_cases hlt : d.val < rp.definitions.val.length
  · have hlt' : d < alloc.vec.Vec.len rp.definitions := by simpa [UScalar.lt_equiv] using hlt
    simp only [hlt', ite_true]
    step as ⟨d1, hd1⟩
    have hD : DefRep rp.exprs.nodes.val d1 (P.definitions[d.val]'(by omega)) := by
      rw [hd1]; exact forall₂_getElem hP.1 hlt (by omega)
    have hf := scopeA_find_member hD label
    step with hf as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [spec_ok]
      simp [Program.memberTy, List.getElem?_eq_getElem (show d.val < P.definitions.length by omega),
        ho]
    | some i1 =>
      obtain ⟨mm, hmm, hfm⟩ := ho
      have hi1 : i1.val < d1.members.val.length := by
        have := (List.getElem?_eq_some_iff.mp hmm).1
        have := hD.1.length_eq
        omega
      step as ⟨m, hm⟩
      simp [Program.memberTy, List.getElem?_eq_getElem (show d.val < P.definitions.length by omega),
        hfm]
  · have hlt' : ¬ d < alloc.vec.Vec.len rp.definitions := by simpa [UScalar.lt_equiv] using hlt
    simp only [hlt', ite_false, spec_ok]
    simp [Program.memberTy, List.getElem?_eq_none (show P.definitions.length ≤ d.val by omega)]

/-- Report checks observe exactly the same first declaration on a hit and the same
absence on a miss, including for programs with duplicate member labels. -/
theorem declaration_lookup_eq {rp : ir.program.Program} {members : eval.table.KeyTable}
    (ht : KeyTableRep members (onTwo (memberAt rp))) (d label : Usize)
    {rd : ir.program.Definition} (hrd : rp.definitions.val[d.val]? = some rd) :
    eval.table.KeyTable.get members (d, label, 0#usize) =
      plan.measures.find_member rd label := by
  obtain ⟨hit, get, indexed⟩ := Lemma.Proofs.spec_imp_exists (TableSpec.get_rep ht d label 0#usize)
  obtain ⟨pos, scan, first⟩ := Lemma.Proofs.spec_imp_exists (Meas.find_member_spec rd label)
  simp only [TableSpec.onTwo_zero, memberAt, hrd, Option.bind_some, TableSpec.beq_val] at indexed
  rw [get, scan]
  have same := indexed.trans first.symm
  cases hit <;> cases pos <;> simp only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at same
  · rfl
  · rw [UScalar.eq_of_val_eq same]

/-- The same index answers existence checks even when the definition number
is outside the program. No declaration in a different definition can supply it. -/
theorem scopeA_member_index {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P)
    {members : eval.table.KeyTable} (ht : KeyTableRep members (onTwo (memberAt rp)))
    (d label : Usize) :
    eval.table.KeyTable.get members (d,label,0#usize) ⦃ r =>
      r.isSome = true ↔ (P.memberTy d.val label.val).isSome = true ⦄ := by
  have hlen := hP.1.length_eq
  by_cases lt : d.val < rp.definitions.val.length
  · have inP : d.val < P.definitions.length := by omega
    rw [declaration_lookup_eq ht d label (List.getElem?_eq_getElem lt)]
    refine spec_mono (scopeA_find_member (forall₂_getElem hP.1 lt inP) label) ?_
    intro r hr
    cases r with
    | none =>
      change P.definitions[d.val].member label.val = none at hr
      simp [Program.memberTy,List.getElem?_eq_getElem inP,hr]
    | some k =>
      obtain ⟨m,_,found⟩ := hr
      simp [Program.memberTy,List.getElem?_eq_getElem inP,found]
  · refine spec_mono (TableSpec.get_rep ht d label 0#usize) ?_
    intro r hr
    simp only [TableSpec.onTwo_zero,memberAt,List.getElem?_eq_none (Nat.le_of_not_gt lt),
      Option.bind_none] at hr
    cases r <;> simp_all [Program.memberTy]

end Lemma.Link
