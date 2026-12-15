module
public import Proofs.Apply.Depth
public import Proofs.F1.Answer
public import Proofs.F1.UnitOut
public import Proofs.Steps.PureGets

/-! Package R4: what an answer says of a unit that a rule reads: its dimension is within the bound
(the type of the unit is well formed), and the unit that a factor names for an instance operand
is a unit of a table, so that the node of its size is in the table of the program. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Apply

open Lemma.Ir Lemma.Link Classical

/-- The dimension of the factors of a typed unit fits an `i64`: the type of the unit is well formed
(exponents from -1,024 to 1,024). -/
theorem unit_fits_of_typed {P : Program} {Γ : Scope} {fl : List (Expr × Nat × Nat × Int)} {T0 : Ty}
    (hT0 : Typed P Γ (.unit fl) T0) :
    (P.factorsDim (fl.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2))).Fits64 := by
  obtain ⟨T', -, hT⟩ := hT0.principal
  cases hT with
  | @unit fs ss hne hf hss hi ht hone hd hw =>
    have hdim : P.factorsDim (fl.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2)) =
        P.combDim (fl.map fun f => (f.2.1, f.2.2.2)) := by
      simp [Program.factorsDim, Program.combDim, Function.comp_def]
    rw [hdim]
    simp only [Ty.WF, Elem.WF, Meas.WF] at hw
    intro m
    by_cases hm : m ∈ (P.combDim (fl.map fun f => (f.2.1, f.2.2.2))).support
    · have := (hw.2 m hm).2
      have h1 := this.1
      have h2 := this.2
      constructor
      · have : (-1024 : Int) ≥ -(2 ^ 63 : Int) := by norm_num
        omega
      · have : (1024 : Int) < 2 ^ 63 := by norm_num
        omega
    · have : P.combDim (fl.map fun f => (f.2.1, f.2.2.2)) m = 0 := by simpa using hm
      rw [this]
      constructor <;> norm_num

/-- The dimension of the factors of a unit that has an entry in an answer fits an `i64`. -/
theorem unit_fits64 {c : Ctx} {L : Limits} {E : List Entry} {Φ : Frame}
    {fl : List (Expr × Nat × Nat × Int)}
    (hS : Setup c c.ann L) (hA : IsAnswer c E)
    (hall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hent : HasEntry E ⟨Φ, .unit fl⟩) :
    (c.prog.factorsDim (fl.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2))).Fits64 := by
  obtain ⟨d', Γ', a', ns', hF, hO, T0, hT0⟩ := framed_place hS hA hall hent (by intro m u h; cases h)
  exact unit_fits_of_typed hT0

theorem size_mem' {D : Definition} {m u : Nat} {e : Expr} (h : D.size m u = some e) :
    ∃ t ∈ D.tables, t.measure = m ∧ ∃ rw ∈ t.rows, rw.name = u ∧ rw.size = e := by
  obtain ⟨t, ht, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rw, hrw, rfl⟩ := Option.map_eq_some_iff.mp h2
  exact ⟨t, List.mem_of_find?_eq_some ht, by simpa using List.find?_some ht, rw,
    List.mem_of_find?_eq_some hrw, by simpa using List.find?_some hrw, rfl⟩

theorem mem_sizePlaces_of_index {nl : List (Nat × Nat)} {os : List Outcome} {j : Nat}
    {q : Nat × Nat} {I : Instance} (hq : nl[j]? = some q) (ho : os[j]? = some (.val (.inst I))) :
    (⟨I.sizeFrame, .sizeOf q.1 q.2⟩ : Place) ∈ sizePlaces nl os := by
  unfold sizePlaces
  refine List.mem_filterMap.mpr ⟨(q, .val (.inst I)), ?_, rfl⟩
  exact List.mem_of_getElem? (i := j) (by simp [List.getElem?_zip_eq_some, hq, ho])

/-- For a unit that has an entry in an answer, the unit of a factor whose operand is an instance
is a unit of a table of a definition. -/
theorem unit_size_table {c : Ctx} {L : Limits} {es E : List Entry}
    {Φ : Frame} {fl : List (Expr × Nat × Nat × Int)} {os' : List Outcome}
    (hS : Setup c c.ann L) (hA : IsAnswer c es) (hEa : IsAnswer c E)
    (hall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hent : HasEntry E ⟨Φ, .unit fl⟩)
    (hg : Gets (Memo.ofEntries es) (fl.map fun f => (⟨Φ, f.1⟩ : Place)) os') :
    ∀ (j : Nat) (q : Nat × Nat) (I : Instance),
      (fl.map fun f => (f.2.1, f.2.2.1))[j]? = some q → os'[j]? = some (.val (.inst I)) →
      ∃ D ∈ c.prog.definitions, ∃ t ∈ D.tables, t.measure = q.1 ∧ ∃ r ∈ t.rows, r.name = q.2 := by
  intro j q I hq ho
  obtain ⟨e, he, hpl⟩ := hent
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hstep := hEa.2 i E[i] (List.getElem?_eq_getElem hi)
  rw [hpl] at hstep
  generalize E[i].reads = rs at hstep
  generalize E[i].outcome = ou at hstep
  cases hstep with
  | @unit _ _ os osS _ hgE hsE hoE =>
    have heq := F1.gets_agree (Lemma.Ir.determinism c) hA hEa hg hgE
    subst heq
    have hmem := mem_sizePlaces_of_index hq ho
    have hne := s1_gets_mem hsE hmem
    obtain ⟨o1, ho1⟩ : ∃ o1, Memo.ofEntries (E.take i) ⟨I.sizeFrame, .sizeOf q.1 q.2⟩ = some o1 := by
      cases hh : Memo.ofEntries (E.take i) ⟨I.sizeFrame, .sizeOf q.1 q.2⟩ with
      | none => exact absurd hh hne
      | some o1 => exact ⟨o1, rfl⟩
    obtain ⟨e', he', hpe', -⟩ := F1.ofEntries_mem ho1
    have hfr := framed_all' hS hEa hall e' (List.mem_of_mem_take he')
    rw [hpe'] at hfr
    rcases hfr with ⟨d', Γ', a', ns', hF, hO, T0, hT0⟩ | ⟨m', u', j', hr, hinst, D, e0, hD, hsz⟩
    · exact absurd trivial hT0.not_sizeOf
    · have h1 := (Place.mk.inj hr)
      obtain ⟨h2, h3⟩ := h1
      have h4 : I = j' := by
        simp only [Instance.sizeFrame, Frame.mk.injEq, and_true] at h2
        exact h2
      have h5 : q.1 = m' ∧ q.2 = u' := by
        simp only [Expr.sizeOf.injEq] at h3
        exact h3
      subst h4
      obtain ⟨t, ht, hmeas, rw, hrw, hname, -⟩ := size_mem' hsz
      exact ⟨D, List.mem_of_getElem? hD, t, ht, by rw [hmeas, h5.1], rw, hrw, by rw [hname, h5.2]⟩

/-- The unit of a factor whose operand is an instance is a unit of a table of a definition
(`StepSide.unitSizes`), so the table of the program has the node of its size. -/
theorem unit_size_nodes {c : Ctx} {rp : ir.program.Program}
    {fl : List (Expr × Nat × Nat × Int)} {os' : List Outcome}
    (hP : ProgramRep rp c.prog)
    (hside : ∀ (j : Nat) (q : Nat × Nat) (I : Instance),
      (fl.map fun f => (f.2.1, f.2.2.1))[j]? = some q → os'[j]? = some (.val (.inst I)) →
      ∃ D ∈ c.prog.definitions, ∃ t ∈ D.tables, t.measure = q.1 ∧ ∃ r ∈ t.rows, r.name = q.2) :
    ∀ (j : Nat) (q : Nat × Nat) (o : Outcome),
      (fl.map fun f => (f.2.1, f.2.2.1))[j]? = some q → os'[j]? = some o →
      (∃ I, o = .val (.inst I)) → ∃ i, ExprRep rp.exprs.nodes.val i (.sizeOf q.1 q.2) := by
  intro j q o hq ho ⟨I, hI⟩
  subst hI
  obtain ⟨D, hD, t, ht, hmeas, rw, hrw, hname⟩ := hside j q I hq ho
  obtain ⟨i2, hi2⟩ := hP.2.2.2 D hD t ht rw hrw
  refine ⟨i2, ?_⟩
  rw [hmeas, hname] at hi2
  exact hi2

end Lemma.Link.Apply
