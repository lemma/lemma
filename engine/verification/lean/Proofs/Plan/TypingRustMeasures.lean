module
public import Proofs.Plan.ScopeLookup
public import Proofs.Plan.TypingRustBasic
public import Proofs.Plan.PremisesBasic
public import Proofs.CommonRust

/-! The lookups of `engine/src/core/plan/measures.rs` that the typer uses: `find_member`,
`indexed_member_ty`, `find_size`, against `Definition.member`, `Program.memberTy`,
`Definition.size`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

/-- `find?` of two lists related item by item. -/
theorem typ_find_rel {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) (pa : α → Bool) (pb : β → Bool)
    (hp : ∀ a b, R a b → pa a = pb b) : OptRep R (l.find? pa) (m.find? pb) := by
  induction h with
  | nil => simp [OptRep]
  | @cons a b l m hr _ ih =>
    simp only [List.find?_cons, hp a b hr]
    cases hpb : pb b
    · exact ih
    · simpa [OptRep] using hr

/-- `find_member`: the index of the first member with the label, and that member is the first one
that `find?` finds. -/
theorem typ_find_member (d : ir.program.Definition) (label : Usize) :
    plan.measures.find_member d label ⦃ r =>
      match r with
      | none => d.members.val.find? (fun m => decide (m.label = label)) = none
      | some i => ∃ m, d.members.val[i.val]? = some m ∧
          d.members.val.find? (fun m => decide (m.label = label)) = some m ⦄ := by
  unfold plan.measures.find_member plan.measures.find_member_loop
    plan.measures.find_member_loop.body
  apply loop.spec_decr_nat (measure := fun (q : Option Usize × Usize) => d.members.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ d.members.val.length ∧
      ((q.1 = none ∧ ∀ j, j < q.2.val → ∀ x, d.members.val[j]? = some x →
          decide (x.label = label) = false) ∨
        ∃ j m, q.1 = some j ∧ d.members.val[j.val]? = some m ∧
          d.members.val.find? (fun m => decide (m.label = label)) = some m))
  · rintro ⟨found, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    rcases h with ⟨rfl, h⟩ | ⟨j, m, rfl, hm, hf⟩
    · simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      split_ifs with hl
      · have hs : i.val < d.members.val.length := hl
        step as ⟨m, hm⟩
        by_cases hlab : m.label = label
        · simp only [hlab, ↓reduceIte, bind_ok]
          step as ⟨i', hi'⟩
          refine ⟨by scalar_tac, Or.inr ⟨i, m, rfl, by rw [hm, List.getElem?_eq_getElem hs], ?_⟩,
            by scalar_tac⟩
          exact PremFind_some _ _ i.val m (by rw [hm, List.getElem?_eq_getElem hs]) (by simp [hlab]) h
        · simp only [hlab, ↓reduceIte, bind_ok]
          step as ⟨i', hi'⟩
          refine ⟨by scalar_tac, Or.inl ?_, by scalar_tac⟩
          intro j hj x hx
          rw [hi'] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact h j hlt x hx
          · subst heq
            rw [List.getElem?_eq_getElem hs] at hx
            have : m = x := by rw [hm]; exact Option.some.inj hx
            subst this
            simpa using hlab
      · simp only [spec_ok]
        have : i.val = d.members.val.length := by scalar_tac
        exact PremFind_none _ _ i.val this h
    · simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      exact ⟨m, hm, hf⟩
  · exact ⟨by simp, Or.inl ⟨rfl, fun j hj => by simp at hj⟩⟩

/-- The first table of a definition with the measure. -/
theorem typ_find_size_tables (d : ir.program.Definition) (m : Usize) :
    plan.measures.find_size_loop0 d m none 0#usize ⦃ r =>
      r.1 = d ∧
      match r.2 with
      | none => d.tables.val.find? (fun t => decide (t.measure = m)) = none
      | some i => ∃ t, d.tables.val[i.val]? = some t ∧
          d.tables.val.find? (fun t => decide (t.measure = m)) = some t ⦄ := by
  unfold plan.measures.find_size_loop0 plan.measures.find_size_loop0.body
  apply loop.spec_decr_nat (measure := fun (q : Option Usize × Usize) => d.tables.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ d.tables.val.length ∧
      ((q.1 = none ∧ ∀ j, j < q.2.val → ∀ x, d.tables.val[j]? = some x →
          decide (x.measure = m) = false) ∨
        ∃ j t, q.1 = some j ∧ d.tables.val[j.val]? = some t ∧
          d.tables.val.find? (fun t => decide (t.measure = m)) = some t))
  · rintro ⟨found, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    rcases h with ⟨rfl, h⟩ | ⟨j, t, rfl, ht, hf⟩
    · simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      split_ifs with hl
      · have hs : i.val < d.tables.val.length := hl
        step as ⟨t, ht⟩
        by_cases hm : t.measure = m
        · simp only [hm, ↓reduceIte, bind_ok]
          step as ⟨i', hi'⟩
          refine ⟨by scalar_tac, Or.inr ⟨i, t, rfl, by rw [ht, List.getElem?_eq_getElem hs], ?_⟩,
            by scalar_tac⟩
          exact PremFind_some _ _ i.val t (by rw [ht, List.getElem?_eq_getElem hs]) (by simp [hm]) h
        · simp only [hm, ↓reduceIte, bind_ok]
          step as ⟨i', hi'⟩
          refine ⟨by scalar_tac, Or.inl ?_, by scalar_tac⟩
          intro j hj x hx
          rw [hi'] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact h j hlt x hx
          · subst heq
            rw [List.getElem?_eq_getElem hs] at hx
            have : t = x := by rw [ht]; exact Option.some.inj hx
            subst this
            simpa using hm
      · simp only [spec_ok]
        have : i.val = d.tables.val.length := by scalar_tac
        exact ⟨trivial, PremFind_none _ _ i.val this h⟩
    · simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      exact ⟨trivial, t, ht, hf⟩
  · exact ⟨by simp, Or.inl ⟨rfl, fun j hj => by simp at hj⟩⟩

/-- The first row of the table `t` with the name. -/
theorem typ_find_size_rows (d : ir.program.Definition) (u : Usize) (t : Usize) (tb : ir.program.Table)
    (ht : d.tables.val[t.val]? = some tb) :
    plan.measures.find_size_loop1 d u t none 0#usize ⦃ r =>
      match r with
      | none => tb.rows.val.find? (fun x => decide (x.name = u)) = none
      | some e => ∃ x, tb.rows.val.find? (fun x => decide (x.name = u)) = some x ∧ x.size = e ⦄ := by
  unfold plan.measures.find_size_loop1 plan.measures.find_size_loop1.body
  apply loop.spec_decr_nat (measure := fun (q : Option Usize × Usize) => tb.rows.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ tb.rows.val.length ∧
      ((q.1 = none ∧ ∀ j, j < q.2.val → ∀ x, tb.rows.val[j]? = some x →
          decide (x.name = u) = false) ∨
        ∃ e x, q.1 = some e ∧ tb.rows.val.find? (fun x => decide (x.name = u)) = some x ∧
          x.size = e))
  · rintro ⟨found, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    rcases h with ⟨rfl, h⟩ | ⟨e, x, rfl, hf, hx⟩
    · simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Table)
          d.tables t = ok tb := by
        simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, ht]
      rw [hidx]
      simp only [bind_ok]
      split_ifs with hl
      · have hs : i.val < tb.rows.val.length := hl
        step as ⟨ur, hur⟩
        by_cases hm : ur.name = u
        · simp only [hm, ↓reduceIte]
          step as ⟨ur1, hur1⟩
          step as ⟨i', hi'⟩
          have : ur1 = ur := by rw [hur1, hur]
          subst this
          refine ⟨by scalar_tac, Or.inr ⟨ur1.size, ur1, rfl, ?_, rfl⟩, by scalar_tac⟩
          exact PremFind_some _ _ i.val ur1 (by rw [hur, List.getElem?_eq_getElem hs]) (by simp [hm]) h
        · simp only [hm, ↓reduceIte, bind_ok]
          step as ⟨i', hi'⟩
          refine ⟨by scalar_tac, Or.inl ?_, by scalar_tac⟩
          intro j hj x hx
          rw [hi'] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact h j hlt x hx
          · subst heq
            rw [List.getElem?_eq_getElem hs] at hx
            have : ur = x := by rw [hur]; exact Option.some.inj hx
            subst this
            simpa using hm
      · simp only [spec_ok]
        have : i.val = tb.rows.val.length := by scalar_tac
        exact PremFind_none _ _ i.val this h
    · simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      exact ⟨x, hf, hx⟩
  · exact ⟨by simp, Or.inl ⟨rfl, fun j hj => by simp at hj⟩⟩

/-- `find_size`: the size of the first row with the name in the first table with the measure. -/
theorem typ_find_size (d : ir.program.Definition) (m u : Usize) :
    plan.measures.find_size d m u ⦃ r =>
      match r with
      | none => ∀ tb, d.tables.val.find? (fun t => decide (t.measure = m)) = some tb →
          tb.rows.val.find? (fun x => decide (x.name = u)) = none
      | some e => ∃ tb x, d.tables.val.find? (fun t => decide (t.measure = m)) = some tb ∧
          tb.rows.val.find? (fun x => decide (x.name = u)) = some x ∧ x.size = e ⦄ := by
  unfold plan.measures.find_size
  have h0 := typ_find_size_tables d m
  refine spec_bind h0 ?_
  rintro ⟨d1, table⟩ ⟨hd1, hq⟩
  simp only at hd1 hq ⊢
  subst hd1
  cases table with
  | none => exact (spec_ok none).mpr (by intro tb htb; simp only at hq; rw [hq] at htb; cases htb)
  | some t =>
    obtain ⟨tb, htb, hf⟩ := hq
    have h1 := typ_find_size_rows d1 u t tb htb
    refine spec_mono h1 ?_
    intro r hr
    cases r with
    | none => intro tb' htb'; rw [hf] at htb'; cases htb'; exact hr
    | some e =>
      obtain ⟨x, hx, hxe⟩ := hr
      exact ⟨tb, x, hf, hx, hxe⟩

theorem typ_forall₂_nth {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) (i : Nat) (hi : i < l.length) :
    ∃ a b, l[i]? = some a ∧ m[i]? = some b ∧ R a b := by
  have hm : i < m.length := h.length_eq ▸ hi
  obtain ⟨b, hb, hr⟩ := Tt_F2_get' h i l[i] (by simp)
  exact ⟨l[i], b, by simp, hb, hr⟩

/-- A definition of the Rust program, if it is in the program. -/
theorem typ_def_of {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P) {d : Usize}
    {dl : Nat} (hd : NatRep d dl) :
    (∀ D, P.definitions[dl]? = some D → ∃ rd, rp.definitions.val[d.val]? = some rd ∧
      DefRep rp.exprs.nodes.val rd D) ∧
    (P.definitions[dl]? = none → rp.definitions.val[d.val]? = none) := by
  refine ⟨fun D hD => PremDef_of_rep hP hd hD, fun hn => ?_⟩
  rw [hd.1]
  have h1 := hP.1.length_eq
  rw [List.getElem?_eq_none_iff] at hn ⊢
  omega

theorem typ_optRep_some {α β : Type} {R : α → β → Prop} {a : α} {o : Option β}
    (h : OptRep R (some a) o) : ∃ b, o = some b ∧ R a b := by
  cases o <;> simp_all [OptRep]

theorem typ_optRep_none {α β : Type} {R : α → β → Prop} {o : Option β}
    (h : OptRep R none o) : o = none := by
  cases o <;> simp_all [OptRep]

theorem typ_optRep_none_r {α β : Type} {R : α → β → Prop} {a : Option α}
    (h : OptRep R a none) : a = none := by
  cases a <;> simp_all [OptRep]

theorem typ_optRep_some' {α β : Type} {R : α → β → Prop} {a : Option α} {b : β}
    (h : OptRep R a (some b)) : ∃ x, a = some x ∧ R x b := by
  cases a <;> simp_all [OptRep]

theorem typ_declaration {rp : ir.program.Program} {index : Option eval.table.KeyTable}
    (hxidx : MemberSource rp index) {d : Usize} {rd : ir.program.Definition}
    (hrd : rp.definitions.val[d.val]? = some rd) (label : Usize) :
    plan.measures.declaration index rp d label = plan.measures.find_member rd label := by
  cases index with
  | none => simp [plan.measures.declaration, Lemma.Machine.scan_vec_index_ok _ _ _ hrd]
  | some table => exact declaration_lookup_eq (hxidx table rfl) d label hrd

/-- `indexed_member_ty` gives the declared type of the first member with the label (`memberTy`). -/
theorem typ_indexed_member_ty {rp : ir.program.Program} {P : Program}
    (hP : ProgramRep rp P)
    {index : Option eval.table.KeyTable} (hxidx : MemberSource rp index) {d label : Usize} {dl l : Nat} (hd : NatRep d dl) (hl : NatRep label l) :
    ∃ r, plan.measures.indexed_member_ty index rp d label = .ok r ∧ OptRep TyRep r (P.memberTy dl l) := by
  unfold plan.measures.indexed_member_ty
  obtain ⟨hD1, hD2⟩ := typ_def_of hP hd
  cases hD : P.definitions[dl]? with
  | none =>
    have hn := hD2 hD
    have : ¬ d < alloc.vec.Vec.len rp.definitions := by
      intro hlt
      have : d.val < rp.definitions.val.length := hlt
      have := List.getElem?_eq_none_iff.mp hn
      omega
    simp [this, Program.memberTy, hD, OptRep]
  | some D =>
    obtain ⟨rd, hrd, hdef⟩ := hD1 D hD
    have hlt : d < alloc.vec.Vec.len rp.definitions := by
      have : d.val < rp.definitions.val.length := by
        by_contra hc; rw [List.getElem?_eq_none_iff.mpr (by omega)] at hrd; simp at hrd
      exact this
    simp only [hlt, ↓reduceIte, typ_declaration hxidx hrd, Lemma.Machine.scan_vec_index_ok _ _ _ hrd, bind_ok]
    obtain ⟨o, ho, hq⟩ := Lemma.Proofs.spec_imp_exists (typ_find_member rd label)
    rw [ho]
    simp only [bind_ok]
    have hrel := typ_find_rel hdef.1 (fun m => decide (m.label = label))
      (fun m => decide (m.label = l)) (fun a b hr => by
        have := (typ_natrep_eq hr.1 hl).symm
        simp only [decide_eq_decide]; exact (typ_natrep_eq hr.1 hl))
    cases o with
    | none =>
      rw [hq] at hrel
      have := typ_optRep_none hrel
      exact ⟨none, by simp, by simp [Program.memberTy, hD, Definition.member, this, OptRep]⟩
    | some i =>
      obtain ⟨m, hm, hf⟩ := hq
      rw [hf] at hrel
      obtain ⟨M, hM, hmr⟩ := typ_optRep_some hrel
      simp only [Lemma.Machine.scan_vec_index_ok _ _ _ hm, bind_ok]
      refine ⟨some m.ty, rfl, ?_⟩
      simp [Program.memberTy, hD, Definition.member, hM, OptRep, hmr.2.1]

theorem typ_mapM_take_succ {α β : Type} (f : α → Option β) (l : List α) (i : Nat)
    (hi : i < l.length) :
    (l.take (i+1)).mapM f = ((l.take i).mapM f).bind (fun ps => (f l[i]).map (ps ++ [·])) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.mapM_append]
  cases h : (l.take i).mapM f <;> cases h2 : f l[i] <;> simp [h2]

theorem typ_mapM_none_of_take {α β : Type} (f : α → Option β) (l : List α) (i : Nat)
    (h : (l.take i).mapM f = none) : l.mapM f = none := by
  rw [← List.take_append_drop i l, List.mapM_append, h]
  simp

end Lemma.Link
