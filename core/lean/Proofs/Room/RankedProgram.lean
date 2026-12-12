module
public import Proofs.Plan.DecisionsOnly
public import Proofs.Plan.RankingBase
public import Proofs.Room.RankedFits

/-! `plan::ranked_program` decides `RankedProgram`: it checks every root of every definition, the
expression of each member with the evidence of its label and the size of each unit with its own,
with `fits` and then `ranked` (`Decide.fits`, `Decide.ranked`), and that each unit has a higher rank
than its size. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RankedProg

/-- A member is ranked with the evidence of its label. -/
def MemGood (P : Program) (A : Annotations) (d : Nat) (m : MemberDecl) : Prop :=
  Ranked P A ⟨d, []⟩ [] m.expr (A.member d m.label)

/-- A unit's size is ranked with its evidence, which has a lower rank than the unit. -/
def RowGood (P : Program) (A : Annotations) (d : Nat) (t : Table) (r : UnitRow) : Prop :=
  Ranked P A ⟨d, []⟩ [] r.size (A.size d t.measure r.name) ∧
    (A.size d t.measure r.name).rank < A.unitRank d t.measure r.name

/-- Every root of a definition is ranked and every unit is above its size. -/
def DefGood (P : Program) (A : Annotations) (d : Nat) (D : Definition) : Prop :=
  (∀ m ∈ D.members, MemGood P A d m) ∧ ∀ t ∈ D.tables, ∀ r ∈ t.rows, RowGood P A d t r

theorem rankedProgram_iff (P : Program) (A : Annotations) :
    RankedProgram P A ↔ ∀ d D, P.definitions[d]? = some D → DefGood P A d D := by
  unfold RankedProgram DefGood MemGood RowGood Definition.roots Definition.rootsOf
  constructor
  · intro h d D hD
    obtain ⟨hr, hu⟩ := h d D hD
    refine ⟨fun m hm => hr _ (List.mem_map.mpr ⟨_, List.mem_append_left _
      (List.mem_map.mpr ⟨m, hm, rfl⟩), rfl⟩), fun t ht r hr' => ⟨hr _ (List.mem_map.mpr ⟨_,
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨r, hr', rfl⟩⟩), rfl⟩),
      hu t ht r hr'⟩⟩
  · intro h d D hD
    obtain ⟨hm, ht⟩ := h d D hD
    refine ⟨fun x hx => ?_, fun t ht' r hr => (ht t ht' r hr).2⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hy
      exact hm m hm'
    · obtain ⟨t, ht', hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      exact (ht t ht' r hr).1

/-- `fits` and then `ranked` of a root: `fits` decides that the evidence is of the shape of the
expression, and `ranked` the ranking where it is. -/
theorem root_ok (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A) (d : Usize) (dl : Nat)
    (hd : NatRep d dl) (expr : Usize) (e : Expr) (he : ExprRep rp.exprs.nodes.val expr.val e)
    (hhas : P.HasExpr e) (a : plan.AnnRef) (x : Ann) (ha : AnnRefRep ra a x) :
    ∃ b, plan.scope.fits rp ra expr a = ok b ∧
      (b = true → ∃ b1, plan.ranking.ranked rp ra d expr a = ok b1 ∧
        (b1 = true ↔ Ranked P A ⟨dl, []⟩ [] e x)) ∧
      (b = false → ¬ Ranked P A ⟨dl, []⟩ [] e x) := by
  obtain ⟨b, hb, hbi⟩ := Decide.fits_proof rp ra P A expr a e x hin hhas he ha
  refine ⟨b, hb, fun hbt => ?_, fun hbf h => ?_⟩
  · have hsz : x.size < nameLimit := by
      have := AnnRefRep.size_lt hin.2.2.2.1 ha
      unfold nameLimit; omega
    exact ranked_final rp ra P A d expr a dl e x hin hAll hd he ha ⟨x, hbi.mp hbt, hsz⟩
  · have := hbi.mpr (Ranked.fits h)
    rw [hbf] at this
    cases this

/-- The loop over the members of `d`. -/
theorem members_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A) (d : Usize)
    (D : Definition) (hD : P.definitions[d.val]? = some D) (ok1 : Bool) :
    plan.ranked_program_loop0_loop0 rp.exprs rp.definitions rp.measures rp.root ra ok1 d 0#usize
      ⦃ r => r = true ↔ ok1 = true ∧ ∀ m ∈ D.members, MemGood P A d.val m ⦄ := by
  have hrep : P.Representable := hin.2.2.2.2.1
  have hpd : d.val < P.definitions.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hD; cases hD
  have hplt : d.val < nameLimit := by have := hrep.2.2.1.1; omega
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hin.1 ⟨rfl, hplt⟩ hD
  have hml : rd.members.val.length = D.members.length := hdr.1.length_eq
  have hrp : ir.program.Program.mk rp.exprs rp.definitions rp.measures rp.root = rp := rfl
  unfold plan.ranked_program_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (s : Bool × Usize) => D.members.length + 1 - s.2.val - (if s.1 then 0 else 1))
    (inv := fun s => s.2.val ≤ D.members.length ∧
      (s.1 = true ↔ ok1 = true ∧ ∀ j (hj : j < s.2.val) (hjm : j < D.members.length),
        MemGood P A d.val D.members[j]))
  · rintro ⟨ok, i⟩ ⟨hi, hok⟩
    dsimp only at hi hok ⊢
    unfold plan.ranked_program_loop0_loop0.body
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine (iff_of_false (by simp) fun h => ?_)
      have := hok.mpr ⟨h.1, fun j _ hjm => h.2 _ (List.getElem_mem hjm)⟩
      cases this
    · simp only [↓reduceIte, alloc.vec.Vec.index_slice_index]
      rw [vec_idx d hrd]
      simp only [bind_ok]
      by_cases hlt : i < alloc.vec.Vec.len rd.members
      · have hlt' : i.val < D.members.length := by
          have := (vec_len_lt _ i).mp hlt; omega
        simp only [hlt, ↓reduceIte]
        obtain ⟨rm, hrm, hmrep⟩ := PremMember_of_rep hdr (List.getElem?_eq_getElem hlt')
        rw [vec_idx i hrm]
        simp only [bind_ok]
        have hmem : D.members[i.val] ∈ D.members := List.getElem_mem hlt'
        step with PremMemberAnn_rep hin.2.2.1 d rm.label d.val D D.members[i.val] ⟨rfl, hplt⟩ hD
          hmem hmrep.1 as ⟨a, ha⟩
        rw [hrp]
        obtain ⟨b, hb, h1, h2⟩ := root_ok rp ra P A hin hAll d d.val ⟨rfl, hplt⟩ rm.expr
          D.members[i.val].expr hmrep.2.2.2
          ⟨D, List.mem_of_getElem? hD, Or.inl ⟨_, hmem, Relation.ReflTransGen.refl⟩⟩ a _ ha
        rw [hb]
        have hi1 : i.val + 1 ≤ Usize.max := by have := rd.members.property; scalar_tac
        have hstep : ∀ ok2 : Bool, (ok2 = true ↔ MemGood P A d.val D.members[i.val]) →
            ∀ i3 : Usize, i3.val = i.val + 1 →
            (i3.val ≤ D.members.length ∧ (ok2 = true ↔ ok1 = true ∧
              ∀ j (hj : j < i3.val) (hjm : j < D.members.length), MemGood P A d.val D.members[j])) ∧
            D.members.length + 1 - i3.val - (if ok2 then 0 else 1) <
              D.members.length + 1 - i.val - (if true then 0 else 1) := by
          intro ok2 hok2 i3 hi3
          have hprev := hok.mp rfl
          refine ⟨⟨by omega, ?_⟩, ?_⟩
          · rw [hok2]
            constructor
            · intro hg
              refine ⟨hprev.1, fun j hj hjm => ?_⟩
              by_cases hji : j = i.val
              · subst hji; exact hg
              · exact hprev.2 j (by omega) hjm
            · intro h; exact h.2 i.val (by omega) hlt'
          · cases ok2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
          step as ⟨i3, hi3⟩
          obtain ⟨⟨h1, h2⟩, h3⟩ := hstep false (iff_of_false (by simp) (h2 rfl)) i3 hi3
          exact ⟨h1, h2, h3⟩
        · obtain ⟨b1, hb1, hb1i⟩ := h1 rfl
          simp only [↓reduceIte, bind_ok]
          rw [hb1]
          simp only [bind_ok]
          step as ⟨i3, hi3⟩
          obtain ⟨⟨h1, h2⟩, h3⟩ := hstep b1 (by rw [hb1i]; rfl) i3 hi3
          exact ⟨h1, h2, h3⟩
      · have hge : i.val = D.members.length := by
          have : ¬ i.val < rd.members.val.length := fun h => hlt ((vec_len_lt _ i).mpr h)
          omega
        simp only [hlt, ↓reduceIte, spec_ok]
        obtain ⟨h1, h2⟩ := hok.mp rfl
        refine iff_of_true trivial ⟨h1, fun m hm => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
        exact h2 j (by omega) hj
  · exact ⟨by simp, by simp⟩

/-- The loop over the units of the table `ti` of `d`. -/
theorem rows_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A) (d : Usize)
    (D : Definition) (hD : P.definitions[d.val]? = some D) (ti : Usize) (T : Table)
    (hT : D.tables[ti.val]? = some T) (m : Usize) (hm : NatRep m T.measure) (ok1 : Bool) :
    plan.ranked_program_loop0_loop1_loop0 rp.exprs rp.definitions rp.measures rp.root ra ok1 d ti
      m 0#usize ⦃ r => r = true ↔ ok1 = true ∧ ∀ u ∈ T.rows, RowGood P A d.val T u ⦄ := by
  have hrep : P.Representable := hin.2.2.2.2.1
  have hpd : d.val < P.definitions.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hD; cases hD
  have hplt : d.val < nameLimit := by have := hrep.2.2.1.1; omega
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hin.1 ⟨rfl, hplt⟩ hD
  obtain ⟨rt, hrt, htr⟩ := PremTable_of_rep hdr hT
  have hTm : T ∈ D.tables := List.mem_of_getElem? hT
  have hrl : rt.rows.val.length = T.rows.length := htr.2.length_eq
  have hrp : ir.program.Program.mk rp.exprs rp.definitions rp.measures rp.root = rp := rfl
  unfold plan.ranked_program_loop0_loop1_loop0
  apply loop.spec_decr_nat
    (measure := fun (s : Bool × Usize) => T.rows.length + 1 - s.2.val - (if s.1 then 0 else 1))
    (inv := fun s => s.2.val ≤ T.rows.length ∧
      (s.1 = true ↔ ok1 = true ∧ ∀ j (hj : j < s.2.val) (hjm : j < T.rows.length),
        RowGood P A d.val T T.rows[j]))
  · rintro ⟨ok, i⟩ ⟨hi, hok⟩
    dsimp only at hi hok ⊢
    unfold plan.ranked_program_loop0_loop1_loop0.body
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine (iff_of_false (by simp) fun h => ?_)
      have := hok.mpr ⟨h.1, fun j _ hjm => h.2 _ (List.getElem_mem hjm)⟩
      cases this
    · simp only [↓reduceIte, alloc.vec.Vec.index_slice_index]
      rw [vec_idx d hrd]
      simp only [bind_ok]
      rw [vec_idx ti hrt]
      simp only [bind_ok]
      by_cases hlt : i < alloc.vec.Vec.len rt.rows
      · have hlt' : i.val < T.rows.length := by
          have := (vec_len_lt _ i).mp hlt; omega
        simp only [hlt, ↓reduceIte]
        obtain ⟨ru, hru, hurep⟩ := PremRow_of_rep htr (List.getElem?_eq_getElem hlt')
        rw [vec_idx i hru]
        simp only [bind_ok]
        have hmem : T.rows[i.val] ∈ T.rows := List.getElem_mem hlt'
        step with PremSizeAnn_rep hin.2.2.1 d m ru.name d.val D T T.rows[i.val] ⟨rfl, hplt⟩ hD hTm
          hmem hm hurep.1 as ⟨a, ha⟩
        rw [hrp]
        obtain ⟨b, hb, h1, h2⟩ := root_ok rp ra P A hin hAll d d.val ⟨rfl, hplt⟩ ru.size
          T.rows[i.val].size hurep.2
          ⟨D, List.mem_of_getElem? hD, Or.inr ⟨T, hTm, _, hmem, Or.inl Relation.ReflTransGen.refl⟩⟩
          a _ ha
        rw [hb]
        have hi1 : i.val + 1 ≤ Usize.max := by have := rt.rows.property; scalar_tac
        have hstep : ∀ ok2 : Bool, (ok2 = true ↔ RowGood P A d.val T T.rows[i.val]) →
            ∀ i3 : Usize, i3.val = i.val + 1 →
            (i3.val ≤ T.rows.length ∧ (ok2 = true ↔ ok1 = true ∧
              ∀ j (hj : j < i3.val) (hjm : j < T.rows.length), RowGood P A d.val T T.rows[j])) ∧
            T.rows.length + 1 - i3.val - (if ok2 then 0 else 1) <
              T.rows.length + 1 - i.val - (if true then 0 else 1) := by
          intro ok2 hok2 i3 hi3
          have hprev := hok.mp rfl
          refine ⟨⟨by omega, ?_⟩, ?_⟩
          · rw [hok2]
            constructor
            · intro hg
              refine ⟨hprev.1, fun j hj hjm => ?_⟩
              by_cases hji : j = i.val
              · subst hji; exact hg
              · exact hprev.2 j (by omega) hjm
            · intro h; exact h.2 i.val (by omega) hlt'
          · cases ok2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
          step as ⟨i3, hi3⟩
          obtain ⟨⟨h1, h2⟩, h3⟩ := hstep false (iff_of_false (by simp)
            fun h => h2 rfl h.1) i3 hi3
          exact ⟨h1, h2, h3⟩
        · obtain ⟨b1, hb1, hb1i⟩ := h1 rfl
          simp only [↓reduceIte, bind_ok]
          rw [hb1]
          simp only [bind_ok]
          cases b1
          · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
            step as ⟨i3, hi3⟩
            obtain ⟨⟨h1, h2⟩, h3⟩ := hstep false (iff_of_false (by simp)
              fun h => absurd (hb1i.mpr h.1) (by simp)) i3 hi3
            exact ⟨h1, h2, h3⟩
          · simp only [↓reduceIte]
            obtain ⟨rk, hrk, hrkv⟩ := AnnRefRep.rank ha
            rw [hrk]
            simp only [bind_ok]
            step with rk_unit_rank hAll d m ru.name as ⟨ur, hur⟩
            step as ⟨i3, hi3⟩
            have hlab : ru.name.val = T.rows[i.val].name := hurep.1.1
            have hcmp : (rk < ur) ↔ (A.size d.val T.measure T.rows[i.val].name).rank <
                A.unitRank d.val T.measure T.rows[i.val].name := by
              rw [← hrkv, ← hm.1, ← hlab, ← hur]
              exact Iff.rfl
            obtain ⟨⟨h1, h2⟩, h3⟩ := hstep (decide (rk < ur)) (by
              rw [decide_eq_true_iff, hcmp]
              exact ⟨fun h => ⟨hb1i.mp rfl, h⟩, fun h => h.2⟩) i3 hi3
            exact ⟨h1, h2, h3⟩
      · have hge : i.val = T.rows.length := by
          have : ¬ i.val < rt.rows.val.length := fun h => hlt ((vec_len_lt _ i).mpr h)
          omega
        simp only [hlt, ↓reduceIte, spec_ok]
        obtain ⟨h1, h2⟩ := hok.mp rfl
        refine iff_of_true trivial ⟨h1, fun u hu => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
        exact h2 j (by omega) hj
  · exact ⟨by simp, by simp⟩

/-- The loop over the tables of `d`. -/
theorem tables_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A) (d : Usize)
    (D : Definition) (hD : P.definitions[d.val]? = some D) (ok1 : Bool) :
    plan.ranked_program_loop0_loop1 rp.exprs rp.definitions rp.measures rp.root ra ok1 d 0#usize
      ⦃ r => r = true ↔ ok1 = true ∧ ∀ t ∈ D.tables, ∀ u ∈ t.rows, RowGood P A d.val t u ⦄ := by
  have hrep : P.Representable := hin.2.2.2.2.1
  have hpd : d.val < P.definitions.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hD; cases hD
  have hplt : d.val < nameLimit := by have := hrep.2.2.1.1; omega
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hin.1 ⟨rfl, hplt⟩ hD
  have htl : rd.tables.val.length = D.tables.length := hdr.2.2.length_eq
  unfold plan.ranked_program_loop0_loop1
  apply loop.spec_decr_nat
    (measure := fun (s : Bool × Usize) => D.tables.length + 1 - s.2.val - (if s.1 then 0 else 1))
    (inv := fun s => s.2.val ≤ D.tables.length ∧
      (s.1 = true ↔ ok1 = true ∧ ∀ j (hj : j < s.2.val) (hjm : j < D.tables.length),
        ∀ u ∈ D.tables[j].rows, RowGood P A d.val D.tables[j] u))
  · rintro ⟨ok, i⟩ ⟨hi, hok⟩
    dsimp only at hi hok ⊢
    unfold plan.ranked_program_loop0_loop1.body
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine (iff_of_false (by simp) fun h => ?_)
      have := hok.mpr ⟨h.1, fun j _ hjm => h.2 _ (List.getElem_mem hjm)⟩
      cases this
    · simp only [↓reduceIte, alloc.vec.Vec.index_slice_index]
      rw [vec_idx d hrd]
      simp only [bind_ok]
      by_cases hlt : i < alloc.vec.Vec.len rd.tables
      · have hlt' : i.val < D.tables.length := by
          have := (vec_len_lt _ i).mp hlt; omega
        simp only [hlt, ↓reduceIte]
        have hT : D.tables[i.val]? = some D.tables[i.val] := List.getElem?_eq_getElem hlt'
        obtain ⟨rt, hrt, htr⟩ := PremTable_of_rep hdr hT
        rw [vec_idx i hrt]
        simp only [bind_ok]
        have hmn : D.tables[i.val].measure < nameLimit :=
          ((hrep.2.1.2.2.1 D (List.mem_of_getElem? hD)).2.2 _ (List.getElem_mem hlt')).1
        have hm : NatRep rt.measure D.tables[i.val].measure := ⟨htr.1.1, hmn⟩
        step with rows_spec rp ra P A hin hAll d D hD i D.tables[i.val] hT rt.measure hm true
          as ⟨ok2, hok2⟩
        have hi1 : i.val + 1 ≤ Usize.max := by have := rd.tables.property; scalar_tac
        step as ⟨i3, hi3⟩
        have hprev := hok.mp rfl
        refine ⟨by omega, ?_, ?_⟩
        · rw [hok2]
          constructor
          · intro hg
            refine ⟨hprev.1, fun j hj hjm => ?_⟩
            by_cases hji : j = i.val
            · subst hji; exact hg
            · exact hprev.2 j (by omega) hjm
          · intro h; exact h.2 i.val (by omega) hlt'
        · cases ok2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · have hge : i.val = D.tables.length := by
          have : ¬ i.val < rd.tables.val.length := fun h => hlt ((vec_len_lt _ i).mpr h)
          omega
        simp only [hlt, ↓reduceIte, spec_ok]
        obtain ⟨h1, h2⟩ := hok.mp rfl
        refine iff_of_true trivial ⟨h1, fun t ht => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
        exact h2 j (by omega) hj
  · exact ⟨by simp, by simp⟩

/-- `ranked_program` decides `RankedProgram`. -/
theorem ranked_program_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A) :
    plan.ranked_program rp ra ⦃ r => r = true ↔ RankedProgram P A ⦄ := by
  have hdl : rp.definitions.val.length = P.definitions.length := hin.1.1.length_eq
  rw [rankedProgram_iff]
  unfold plan.ranked_program plan.ranked_program_loop0
  apply loop.spec_decr_nat
    (measure := fun (s : Bool × Usize) =>
      P.definitions.length + 1 - s.2.val - (if s.1 then 0 else 1))
    (inv := fun s => s.2.val ≤ P.definitions.length ∧
      (s.1 = true ↔ ∀ j < s.2.val, ∀ D, P.definitions[j]? = some D → DefGood P A j D))
  · rintro ⟨ok, d⟩ ⟨hd, hok⟩
    dsimp only at hd hok ⊢
    unfold plan.ranked_program_loop0.body
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine (iff_of_false (by simp) fun h => ?_)
      have := hok.mpr fun j _ D hD => h j D hD
      cases this
    · simp only [↓reduceIte]
      by_cases hlt : d < alloc.vec.Vec.len rp.definitions
      · have hlt' : d.val < P.definitions.length := by
          have := (vec_len_lt _ d).mp hlt; omega
        simp only [hlt, ↓reduceIte]
        have hD : P.definitions[d.val]? = some P.definitions[d.val] :=
          List.getElem?_eq_getElem hlt'
        step with members_spec rp ra P A hin hAll d _ hD true as ⟨ok2, hok2⟩
        step with tables_spec rp ra P A hin hAll d _ hD ok2 as ⟨ok3, hok3⟩
        have hd1 : d.val + 1 ≤ Usize.max := by have := rp.definitions.property; scalar_tac
        step as ⟨d1, hd1'⟩
        have hprev := hok.mp rfl
        refine ⟨by omega, ?_, ?_⟩
        · rw [hok3, hok2]
          constructor
          · rintro ⟨hm, ht⟩ j hj D hD'
            by_cases hjd : j = d.val
            · subst hjd
              rw [hD] at hD'
              cases hD'
              exact ⟨hm, ht⟩
            · exact hprev j (by omega) D hD'
          · intro h
            have := h d.val (by omega) _ hD
            exact ⟨this.1, this.2⟩
        · cases ok3 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · have hge : d.val = P.definitions.length := by
          have : ¬ d.val < rp.definitions.val.length := fun h => hlt ((vec_len_lt _ d).mpr h)
          omega
        simp only [hlt, ↓reduceIte, spec_ok]
        have h1 := hok.mp rfl
        refine iff_of_true trivial fun j D hD => ?_
        have hj : j < P.definitions.length := (List.getElem?_eq_some_iff.mp hD).1
        exact h1 j (by omega) D hD
  · exact ⟨by simp, by simp⟩

end Lemma.Link.RankedProg
