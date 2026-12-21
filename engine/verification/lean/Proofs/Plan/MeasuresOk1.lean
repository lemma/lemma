module
public import Proofs.Plan.MeasureBuffers
public import Proofs.Plan.MeasuresDimDecide
public import Proofs.Plan.MeasuresLookupSpec
public import Proofs.CommonRust

/-! The tables of the definitions that hold a measure (`holders`), and the constant
units (`has_constant_unit`, `defines_constant_unit`) of `engine/src/core/plan/measures.rs`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

theorem mo_def {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P) {d : Nat}
    (hd : d < P.definitions.length) :
    ∃ rd D, rp.definitions.val[d]? = some rd ∧ P.definitions[d]? = some D ∧
      DefRep rp.exprs.nodes.val rd D := by
  have hf := h.1
  rw [List.forall₂_iff_get] at hf
  obtain ⟨hl, hr⟩ := hf
  have hlt : d < rp.definitions.val.length := by omega
  exact ⟨rp.definitions.val[d], P.definitions[d], by simp, by simp, by simpa using hr d hlt hd⟩

theorem mo_tables_len {nodes : List ir.program.Node} {rd : ir.program.Definition} {D : Definition}
    (h : DefRep nodes rd D) : rd.tables.val.length = D.tables.length := h.2.2.length_eq

theorem mo_table {nodes : List ir.program.Node} {rd : ir.program.Definition} {D : Definition}
    (h : DefRep nodes rd D) {t : Nat} (ht : t < D.tables.length) :
    ∃ rt T, rd.tables.val[t]? = some rt ∧ D.tables[t]? = some T ∧ TableRep nodes rt T := by
  have hf := h.2.2
  rw [List.forall₂_iff_get] at hf
  obtain ⟨hl, hr⟩ := hf
  have hlt : t < rd.tables.val.length := by omega
  exact ⟨rd.tables.val[t], D.tables[t], by simp, by simp, by simpa using hr t hlt ht⟩

theorem mo_held_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P) (m d : Usize)
    (hd : d.val < P.definitions.length) :
    plan.measures.holders_loop0_loop0 rp.definitions m d false 0#usize ⦃ b =>
      b = true ↔ d.val ∈ P.holders m.val ⦄ := by
  obtain ⟨rd, D, hrd, hD, hdef⟩ := mo_def h hd
  have hn : rd.tables.val.length ≤ Usize.max := rd.tables.property
  have hscan := scan_any_spec (n := rd.tables.val.length) hn
    (fun found i => plan.measures.holders_loop0_loop0.body rp.definitions m d found i)
    (fun t => do
      let t1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Table) rd.tables t
      ok (decide (t1.measure = m)))
    (P := fun t => ∃ T, D.tables[t]? = some T ∧ T.measure = m.val) ?_ ?_ false 0#usize (by simp)
  · refine spec_mono hscan ?_
    intro r hr
    rw [hr]
    simp only [Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨j, -, hj, T, hT, hm⟩
      exact ⟨D, hD, T, List.mem_of_getElem? hT, hm⟩
    · rintro ⟨D', hD', T, hT, hm⟩
      have : D' = D := by rw [hD] at hD'; exact (Option.some.inj hD').symm
      subst this
      obtain ⟨j, hj, hjT⟩ := List.getElem_of_mem hT
      refine ⟨j, by simp, ?_, T, by rw [List.getElem?_eq_getElem hj, hjT], hm⟩
      have := mo_tables_len hdef
      omega
  · intro found i hi
    unfold plan.measures.holders_loop0_loop0.body
    cases found with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Lemma.Link.vec_at d hrd]
      simp only [bind_ok]
      by_cases hlt : i.val < rd.tables.val.length
      · have : i < alloc.vec.Vec.len rd.tables := by scalar_tac
        simp only [this, hlt, ↓reduceIte]
        simp
      · have : ¬ i < alloc.vec.Vec.len rd.tables := by scalar_tac
        simp only [this, hlt, ↓reduceIte]
  · intro i hi
    obtain ⟨rt, T, hrt, hT, hrep⟩ := mo_table hdef (t := i.val) (by have := mo_tables_len hdef; omega)
    rw [Lemma.Link.vec_at i hrt]
    simp only [bind_ok, spec_ok]
    constructor
    · intro hb
      refine ⟨T, hT, ?_⟩
      have := hrep.1.1
      simp only [decide_eq_true_eq] at hb
      have := congrArg UScalar.val hb
      omega
    · rintro ⟨T', hT', hm⟩
      rw [hT] at hT'
      have : T' = T := (Option.some.inj hT').symm
      subst this
      simp only [decide_eq_true_eq]
      have := hrep.1.1
      exact UScalar.eq_of_val_eq (by omega)

theorem mo_holders_lt {P : Program} {m d : Nat} (h : d ∈ P.holders m) : d < P.definitions.length := by
  obtain ⟨D, hD, -⟩ := h
  exact (List.getElem?_eq_some_iff.mp hD).1

open SC.DiscoveryWriter

/-- After visiting the first d definitions, the list contains exactly
their holders in declaration order. There is at most one entry per
definition even when the measure occurs in several of its tables. -/
theorem holders_loop {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (bound : P.definitions.length ≤ nodeLimit) (m : Usize)
    (out : alloc.vec.Vec Usize) (d : Usize)
    (hd : d.val ≤ P.definitions.length)
    (hs : (out.val.map (·.val)).Pairwise (· < ·))
    (hmem : ∀ x, x ∈ out.val.map (·.val) ↔ x < d.val ∧ x ∈ P.holders m.val) :
    ∃ v, LocalRead (fun inst state => plan.measures.holders_loop0 inst state rp m out d) v ∧
      (v.val.map (·.val)).Pairwise (· < ·) ∧ v.val.length ≤ P.definitions.length ∧
      ∀ x, x ∈ v.val.map (·.val) ↔ x ∈ P.holders m.val := by
  have hlen : out.val.length ≤ d.val := by
    refine nd_len hs.nodup ?_
    intro x hx
    exact ((hmem x.val).mp (List.mem_map.mpr ⟨x,hx,rfl⟩)).1
  by_cases hlt : d.val < P.definitions.length
  · have more : d < rp.definitions.len := by
      have := Lemma.Link.Tt_defs_len h; scalar_tac
    obtain ⟨held,scan,hh⟩ := spec_imp_exists (mo_held_spec h m d hlt)
    obtain ⟨j,inc,eq⟩ := spec_imp_exists (Usize.add_spec (x := d) (y := 1#usize)
      (by have := nodeLimit_room.1; scalar_tac))
    have step : j.val = d.val + 1 := by rw [eq]; simp
    cases held with
    | true =>
      obtain ⟨next,push,contents⟩ := Checks.word out d (by omega)
      have order : (next.val.map (·.val)).Pairwise (· < ·) := by
        rw [contents,List.map_append,List.pairwise_append]
        refine ⟨hs,by simp,?_⟩
        intro a ha b hb
        simp at hb
        subst b
        exact ((hmem a).mp ha).1
      have members : ∀ x, x ∈ next.val.map (·.val) ↔ x < j.val ∧ x ∈ P.holders m.val := by
        intro x
        simp only [contents,List.map_append,List.map_cons,List.map_nil,List.mem_append,
          List.mem_singleton,hmem,step]
        have current := hh.mp rfl
        by_cases same : x = d.val
        · subst x; simp [current]
        · constructor
          · rintro (hx|hx)
            · exact ⟨by omega,hx.2⟩
            · exact absurd hx same
          · exact fun hx => Or.inl ⟨by omega,hx.2⟩
      obtain ⟨v,tail,post⟩ := holders_loop h bound m next j (by omega) order members
      refine ⟨v,push.thenCall tail ?_ ?_,post⟩
      · intro M inst state mid call
        unfold plan.measures.holders_loop0
        rw [loop.eq_def]
        simp only [plan.measures.holders_loop0.body,more,ite_true,scan,bind_ok,call,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,inc]
      · intro M inst state reason mid call
        unfold plan.measures.holders_loop0
        rw [loop.eq_def]
        simp [plan.measures.holders_loop0.body,more,scan,call,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    | false =>
      have members : ∀ x, x ∈ out.val.map (·.val) ↔ x < j.val ∧ x ∈ P.holders m.val := by
        intro x
        rw [hmem,step]
        by_cases same : x = d.val
        · subst x; simp [← hh]
        · exact and_congr_left (fun _ => by omega)
      have tail := holders_loop h bound m out j (by omega) hs members
      have eqRun : (fun {M : Type} (inst : plan.reports.ReportBuffer M) (state : M) =>
          plan.measures.holders_loop0 inst state rp m out d) =
          (fun {M : Type} (inst : plan.reports.ReportBuffer M) (state : M) =>
          plan.measures.holders_loop0 inst state rp m out j) := by
        funext M inst state
        unfold plan.measures.holders_loop0
        rw [loop.eq_def]
        simp [plan.measures.holders_loop0.body,more,scan,inc]
      exact eqRun.symm ▸ tail
  · have last : ¬ d < rp.definitions.len := by
      have := Lemma.Link.Tt_defs_len h; scalar_tac
    refine ⟨out,Checks.constant _ ?_,hs,by omega,?_⟩
    · intro M inst state
      unfold plan.measures.holders_loop0
      rw [loop.eq_def]
      simp [plan.measures.holders_loop0.body,last]
    intro x
    rw [hmem]
    exact ⟨And.right,fun hx => ⟨by have := mo_holders_lt hx; omega,hx⟩⟩
termination_by P.definitions.length - d.val

theorem holders_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (fit : P.Fits) (m : Usize) :
    ∃ v, LocalRead (fun inst state => plan.measures.holders inst state rp m) v ∧
      (v.val.map (·.val)).Pairwise (· < ·) ∧ v.val.length ≤ P.definitions.length ∧
      ∀ x, x ∈ v.val.map (·.val) ↔ x ∈ P.holders m.val := by
  have bound : P.definitions.length ≤ nodeLimit := by
    have size := fit.1
    unfold Program.size at size
    exact le_min (Nat.le_of_lt fit.2.2.1.1) (by omega)
  exact holders_loop h bound m (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) (by simp)

end Lemma.Link.Meas
