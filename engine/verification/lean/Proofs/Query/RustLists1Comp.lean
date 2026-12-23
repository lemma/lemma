module

public import Proofs.Query.RustLists1Junction

/-! Item 1: `junction` of `astep/lists.rs` at the
rules that call it, composed with the abstract step.

- `jscan_read_iff`, `jscan_run_iff`: the places below `junctionReads` of the places looked at are the
  places read by the runs of the junction; a run exists unless some place is there and none is read.
- `andOr_read_iff`, `anyAll_read_iff`: the reads of `AStep` at `and`/`or` and at `any`/`all` (over
  the one list of a place with one outcome) are the reads of the runs of the junction.
- `andOr_junction_spec` (`abstract_step` at `and` and `or`, over `distinct` of the operand places,
  from a fresh `Gathered`) and `anyAll_junction_spec` (`over_list` at `any` and `all` over the
  element places of the list, into any `Gathered`): the rep is exact for the closure of `StepOut`,
  the reads are exactly those of `AStep`, each once. -/

@[expose] public section

namespace Lemma.Ir

namespace AbsStep

open Classical
open QueryDepthW Family Decide RecordJoin

variable {w : Late.World} {b : Bool}

/-! ## The places read, by the places looked at -/

theorem take_scan {R : Place → ARec} {ps : List Place} :
    ps.take (junctionReads b ((jScan b R ps).map fun ρ => (R ρ).rep)) =
      (jScan b R ps).take (junctionReads b ((jScan b R ps).map fun ρ => (R ρ).rep)) := by
  obtain ⟨t, ht⟩ := jScan_prefix b R ps
  have hm := junctionReads_le (b := b) ((jScan b R ps).map fun ρ => (R ρ).rep)
  rw [List.length_map] at hm
  generalize junctionReads b ((jScan b R ps).map fun ρ => (R ρ).rep) = m at hm ⊢
  generalize jScan b R ps = sc at ht hm ⊢
  subst ht
  exact List.take_append_of_le_length hm

/-- **The places below `junctionReads`** of the places looked at are the places that the runs of
the junction over `ps` read. -/
theorem jscan_read_iff {R : Place → ARec} {ps : List Place} (hnd : ps.Nodup)
    (hA : ∀ ρ ∈ jScan b R ps, Late.ARec.Rep w ρ (R ρ)) (ρ : Place) :
    ρ ∈ ps.take (junctionReads b ((jScan b R ps).map fun ρ => (R ρ).rep)) ↔
      ∃ M rs os, GetJunction M b ps rs os ∧ Valid w M rs ∧ ρ ∈ rs := by
  rw [jread_scan hA, take_scan]
  have hk := junctionReads_iff (w := w) b (jScan_nodup hnd) (f2_of_mem hA)
  rw [map_rep] at hk
  constructor
  · intro h
    obtain ⟨k, hk'⟩ := List.mem_iff_getElem?.mp h
    have hkm : k < junctionReads b ((jScan b R ps).map fun ρ => (R ρ).rep) := by
      have := (List.getElem?_eq_some_iff.mp hk').1
      simp only [List.length_take] at this
      omega
    rw [List.getElem?_take_of_lt hkm] at hk'
    obtain ⟨M, rs, os, ρ', hj, hv, hk2, hm⟩ := (hk k).mp hkm
    rw [hk'] at hk2
    cases hk2
    exact ⟨M, rs, os, hj, hv, hm⟩
  · rintro ⟨M, rs, os, hj, hv, hm⟩
    obtain ⟨k, hk'⟩ := List.mem_iff_getElem?.mp (gj_sub hj ρ hm)
    have hkm := (hk k).mpr ⟨M, rs, os, ρ, hj, hv, hk', hm⟩
    exact List.mem_iff_getElem?.mpr ⟨k, by rw [List.getElem?_take_of_lt hkm]; exact hk'⟩

theorem junctionReads_pos_iff : ∀ {rs : List ARep}, rs ≠ [] →
    (0 < junctionReads b rs ↔ junctionCompletes b rs = true)
  | [], h => absurd rfl h
  | r :: rs, _ => by
    by_cases h1 : junctionCompletes b (r :: rs) = true
    · simp only [junctionReads, h1, ↓reduceIte, iff_true]
      omega
    · simp [junctionReads, h1]

/-- **A run of the junction exists** unless there is a place and none is read. -/
theorem jscan_run_iff {R : Place → ARec} {ps : List Place} (hnd : ps.Nodup)
    (hA : ∀ ρ ∈ jScan b R ps, Late.ARec.Rep w ρ (R ρ)) :
    ¬ (0 < ps.length ∧ junctionReads b ((jScan b R ps).map fun ρ => (R ρ).rep) = 0) ↔
      ∃ M rs os, GetJunction M b ps rs os ∧ Valid w M rs := by
  have hc := junctionCompletes_iff (w := w) b (jScan_nodup hnd) (f2_of_mem hA)
  rw [map_rep] at hc
  have hrun : (∃ M rs os, GetJunction M b ps rs os ∧ Valid w M rs) ↔
      ∃ M rs os, GetJunction M b (jScan b R ps) rs os ∧ Valid w M rs :=
    ⟨fun ⟨M, rs, os, hj, hv⟩ => ⟨M, rs, os, gj_scan hj hv hA, hv⟩,
     fun ⟨M, rs, os, hj, hv⟩ => ⟨M, rs, os, gj_unscan hj hv hA, hv⟩⟩
  rw [hrun, ← hc]
  cases ps with
  | nil => simp [jScan, junctionCompletes]
  | cons π ps' =>
    have hne : ((jScan b R (π :: ps')).map fun ρ => (R ρ).rep) ≠ [] := by simp [jScan]
    rw [← junctionReads_pos_iff hne]
    simp only [List.length_cons, Nat.zero_lt_succ, true_and]
    omega

/-! ## The reads of the rules -/

/-- The reads of `and` and `or` are the reads of the runs of the junction over the distinct places
of their operands. -/
theorem andOr_read_iff {Φ : Ir.Frame} {x : Expr} {es : List Expr}
    (hx : (x = .and es ∧ b = false) ∨ (x = .or es ∧ b = true)) (ρ : Place) :
    (∃ M rs o, Late.AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ↔
      ∃ M rs os, GetJunction M b (andOrPlaces Φ es) rs os ∧ Valid w M rs ∧ ρ ∈ rs := by
  unfold andOrPlaces
  constructor
  · rintro ⟨M, rs, o, hA, hV, hρ⟩
    have run : ∃ os, GetJunction M b (es.map fun e => (⟨Φ, e⟩ : Place)) rs os := by
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hA with
        | step hs _ _ =>
          cases hs with
          | and hj _ => exact ⟨_, hj⟩
        | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
      · cases hA with
        | step hs _ _ =>
          cases hs with
          | or hj _ => exact ⟨_, hj⟩
        | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
    obtain ⟨os, hj⟩ := run
    obtain ⟨rs2, os2, hj2, hm2, -⟩ := getJunction_eraseDups hj
    exact ⟨M, rs2, os2, hj2, valid_of_mem hm2 hV, (hm2 ρ).mp hρ⟩
  · rintro ⟨M, rs', os', hj', hV', hm'⟩
    obtain ⟨o, ho⟩ := Lemma.Ir.QueryDepthW.QueryTwo.junction_some b os'
    obtain ⟨rs1, os1, hj1, hm1, hS⟩ := getJunction_of_eraseDups hj'
    have ho1 : junction b os1 = some o := by rw [junction_srcEq hS]; exact ho
    refine ⟨M, rs1, o, ?_, valid_of_mem (fun r => (hm1 r).symm) hV', (hm1 ρ).mpr hm'⟩
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Late.AStep.step (Step.and hj1 ho1) (Lemma.Ir.QueryDepthW.QueryTwo.not_element (by intro k h; cases h)) (no_bodyOp rfl)
    · exact Late.AStep.step (Step.or hj1 ho1) (Lemma.Ir.QueryDepthW.QueryTwo.not_element (by intro k h; cases h)) (no_bodyOp rfl)

/-- The reads of `any` and `all` over the one list `v` of their list place: when a run of the
junction over the conditions exists, the list and the reads of the runs. -/
theorem anyAll_read_iff {Φ : Ir.Frame} {l cond x : Expr} {v : Value} {ts : List Thunk}
    (hx : (x = .any l cond ∧ b = true) ∨ (x = .all l cond ∧ b = false))
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
    (hch : ¬ w.Changes ⟨Φ, l⟩) (ρ : Place) :
    (∃ M rs o, Late.AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ↔
      (∃ M rs os, GetJunction M b (elementPlaces x Φ ts cond) rs os ∧ Valid w M rs) ∧
      (ρ = ⟨Φ, l⟩ ∨
        ∃ M rs os, GetJunction M b (elementPlaces x Φ ts cond) rs os ∧ Valid w M rs ∧ ρ ∈ rs) := by
  have hinv : ∀ M rs o, Late.AStep w M ⟨Φ, x⟩ rs o → Valid w M rs →
      ∃ rs' os, GetJunction M b (elementPlaces x Φ ts cond) rs' os ∧ rs = ⟨Φ, l⟩ :: rs' := by
    intro M rs o hA hV
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact any_inv hpin hv hA hV
    · exact all_inv hpin hv hA hV
  constructor
  · rintro ⟨M, rs, o, hA, hV, hρ⟩
    obtain ⟨rs', os, hj, rfl⟩ := hinv M rs o hA hV
    refine ⟨⟨M, rs', os, hj, valid_tail hV⟩, ?_⟩
    rcases List.mem_cons.mp hρ with h | h
    · exact Or.inl h
    · exact Or.inr ⟨M, rs', os, hj, valid_tail hV, h⟩
  · rintro ⟨⟨M, rs, os, hj, hV⟩, h | ⟨M', rs', os', hj', hV', hm⟩⟩
    · obtain ⟨M'', o, hA, hV''⟩ := junction_run hx hpin hv hch hj hV
      exact ⟨M'', _, o, hA, hV'', h ▸ List.mem_cons_self⟩
    · obtain ⟨M'', o, hA, hV''⟩ := junction_run hx hpin hv hch hj' hV'
      exact ⟨M'', _, o, hA, hV'', List.mem_cons_of_mem _ hm⟩

end AbsStep

end Lemma.Ir

/-! ## The Rust `junction` at its callers -/

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Decide

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem aRep_empty_size0 : ARep.empty.size = 0 := by
  simp [ARep.empty, ARep.size, ARep.parts, AParts.size, AParts.empty]

/-- **`and` and `or`** (`abstract_step`: `junction` with no list over `distinct` of the places of
the operands, from `Gathered::new`): when every place that the scan looks at is given, the rep is
exact for the closure of the outcomes of the abstract step, the reads (each once) are its reads, and
`any` says whether it has an outcome. -/
theorem andOr_junction_spec {w : Late.World} (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {look : eval.query.astep.Look} {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap look.reps gv R) (hE : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ))
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {Φ : Ir.Frame} {op : Expr} {es : List Expr} {b : Bool}
    (hx : (op = .and es ∧ b = false) ∨ (op = .or es ∧ b = true))
    {ps : Slice eval.outcome.Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val (andOrPlaces Φ es))
    {g : eval.query.astep.Gathered} (hg : GatheredRep nodes heap g ARep.empty [] false)
    (hroomH : heap.cells.val.length + (andOrPlaces Φ es).length + 3 ≤ Usize.max)
    (hroomR : (andOrPlaces Φ es).length + 3 ≤ Usize.max) :
    Lemma.Link.QueryLists.directJunction heap look none ps b g ⦃ x =>
      (∀ e, x.1 = .Err e → x.2.1 = heap ∧ x.2.2 = g ∧ ∃ q k π, e = .Need q ∧
        (jScan b R (andOrPlaces Φ es))[k]? = some π ∧ π ∉ gv ∧
        (∀ ρ ∈ (jScan b R (andOrPlaces Φ es)).take k, ρ ∈ gv) ∧ ps.val[k]? = some q) ∧
      (∀ u, x.1 = .Ok u → (∀ ρ ∈ jScan b R (andOrPlaces Φ es), ρ ∈ gv) ∧
        Grew nodes heap x.2.1 ((andOrPlaces Φ es).length + 1) ∧
        ∃ C rs', GatheredRep nodes x.2.1 x.2.2 C rs' x.2.2.any ∧
          Exact (Clo (StepOut w ⟨Φ, op⟩)) C ∧ rs'.Nodup ∧
          (∀ ρ, ρ ∈ rs' ↔ ∃ M rs o, Late.AStep w M ⟨Φ, op⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ∧
          (x.2.2.any = true ↔ ∃ o, StepOut w ⟨Φ, op⟩ o)) ⦄ := by
  have hnd : (andOrPlaces Φ es).Nodup := nodup_eraseDups _
  apply spec_mono (junction_exact_spec (w := w) hn hw hrr hE hsz (list := none) (lam := none) trivial hp hnd b hg
    exact_empty hroomH (by simpa using hroomR) (by rw [aRep_empty_size0]; omega))
  rintro x ⟨herr, hok⟩
  refine ⟨herr, fun u hu => ?_⟩
  obtain ⟨hgv, hG, C, rs', hgC, hC, -, hrs', hany⟩ := hok u hu
  have hA' : ∀ ρ ∈ jScan b R (andOrPlaces Φ es), Late.ARec.Rep w ρ (R ρ) := fun ρ h => hE ρ (hgv ρ h)
  have hS : RecordJoin.Union (fun _ => False) (AbsStep.JOut w b (andOrPlaces Φ es)) = StepOut w ⟨Φ, op⟩ := by
    funext o
    apply propext
    exact ⟨fun h => h.elim False.elim (andOr_step_iff hx o).mpr,
      fun h => Or.inr ((andOr_step_iff hx o).mp h)⟩
  rw [hS] at hC
  have hmem : ∀ ρ, ρ ∈ rs' ↔ ρ ∈ (andOrPlaces Φ es).take
      (junctionReads b ((jScan b R (andOrPlaces Φ es)).map fun ρ => (R ρ).rep)) := by
    intro ρ
    rw [hrs']
    split
    · rename_i h
      rw [h.2]
      simp
    · simp [mem_readsAdd]
  refine ⟨hgv, hG, C, rs', hgC, hC, ?_, fun ρ => ?_, ?_⟩
  · rw [hrs']
    split
    · exact List.nodup_nil
    · exact nodup_readsAdd List.nodup_nil _
  · rw [hmem, jscan_read_iff hnd hA', andOr_read_iff hx]
  · rw [hany]
    simp only [Bool.false_eq_true, false_or]
    exact ⟨fun ⟨o, ho⟩ => ⟨o, (andOr_step_iff hx o).mpr ho⟩,
      fun ⟨o, ho⟩ => ⟨o, (andOr_step_iff hx o).mp ho⟩⟩

/-- **`any` and `all`** (`over_list`: `junction` with the list place over the element places of
the one list `v` of the list place, into any `Gathered`): when every place that the scan looks at
is given, the rep is exact for the closure of what it had joined with the outcomes of the abstract
step, the reads are those it had and the reads of the abstract step, and `any` is set exactly when
it was or the step has an outcome. -/
theorem anyAll_junction_spec {w : Late.World} (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {look : eval.query.astep.Look} {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap look.reps gv R) (hE : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ))
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {Φ : Ir.Frame} {l cond op : Expr} {v : Value} {ts : List Thunk} {b : Bool}
    (hx : (op = .any l cond ∧ b = true) ∨ (op = .all l cond ∧ b = false))
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
    (hch : ¬ w.Changes ⟨Φ, l⟩)
    {rho : eval.outcome.Place} (hl : PlaceRep nodes heap rho ⟨Φ, l⟩)
    {ps : Slice eval.outcome.Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val (elementPlaces op Φ ts cond))
    {g : eval.query.astep.Gathered} {A : ARep} {rs : List Place} {any : Bool}
    (hg : GatheredRep nodes heap g A rs any) {T : Outcome → Prop} (hA : Exact (Clo T) A)
    (hroomH : heap.cells.val.length + ts.length + 3 ≤ Usize.max)
    (hroomR : rs.length + ts.length + 3 ≤ Usize.max) (hroomA : A.size + 2 ≤ Usize.max) :
    Lemma.Link.QueryLists.directJunction heap look (some rho) ps b g ⦃ x =>
      (∀ e, x.1 = .Err e → x.2.1 = heap ∧ x.2.2 = g ∧ ∃ q k π, e = .Need q ∧
        (jScan b R (elementPlaces op Φ ts cond))[k]? = some π ∧ π ∉ gv ∧
        (∀ ρ ∈ (jScan b R (elementPlaces op Φ ts cond)).take k, ρ ∈ gv) ∧ ps.val[k]? = some q) ∧
      (∀ u, x.1 = .Ok u → (∀ ρ ∈ jScan b R (elementPlaces op Φ ts cond), ρ ∈ gv) ∧
        Grew nodes heap x.2.1 (ts.length + 1) ∧
        ∃ C rs', GatheredRep nodes x.2.1 x.2.2 C rs' x.2.2.any ∧
          Exact (Clo (Union T (StepOut w ⟨Φ, op⟩))) C ∧ C.size ≤ A.size ∧
          (rs.Nodup → rs'.Nodup) ∧
          (∀ ρ, ρ ∈ rs' ↔ ρ ∈ rs ∨ ∃ M rs o, Late.AStep w M ⟨Φ, op⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ∧
          (x.2.2.any = true ↔ any = true ∨ ∃ o, StepOut w ⟨Φ, op⟩ o)) ⦄ := by
  have hnd := Lemma.Link.Lists.lb_elementPlaces_nodup op Φ ts cond
  have hlen : (elementPlaces op Φ ts cond).length = ts.length := by simp [elementPlaces]
  apply spec_mono (junction_exact_spec (w := w) hn hw hrr hE hsz (list := some rho) (lam := some ⟨Φ, l⟩) hl hp hnd b
    hg hA (by rw [hlen]; exact hroomH) (by rw [hlen]; exact hroomR) hroomA)
  rintro x ⟨herr, hok⟩
  refine ⟨herr, fun u hu => ?_⟩
  obtain ⟨hgv, hG, C, rs', hgC, hC, hCs, hrs', hany⟩ := hok u hu
  have hA' : ∀ ρ ∈ jScan b R (elementPlaces op Φ ts cond), Late.ARec.Rep w ρ (R ρ) :=
    fun ρ h => hE ρ (hgv ρ h)
  have hJ : AbsStep.JOut w b (elementPlaces op Φ ts cond) = StepOut w ⟨Φ, op⟩ := by
    funext o
    exact propext (junction_step_iff hx hpin hv hch o).symm
  rw [hJ] at hC
  rw [hlen] at hG
  refine ⟨hgv, hG, C, rs', hgC, hC, hCs, fun hnd0 => ?_, fun ρ => ?_, ?_⟩
  · rw [hrs']
    split
    · exact hnd0
    · exact nodup_readsAdd hnd0 _
  · rw [hrs', anyAll_read_iff hx hpin hv hch ρ]
    split
    · rename_i h
      have hno : ¬ ∃ M rs os, GetJunction M b (elementPlaces op Φ ts cond) rs os ∧ Valid w M rs :=
        fun hr => (jscan_run_iff hnd hA').mpr hr h
      simp only [hno, false_and, or_false]
    · rename_i h
      have hyes := (jscan_run_iff hnd hA').mp h
      simp only [hyes, true_and, mem_readsAdd, Option.toList_some, List.cons_append,
        List.nil_append, List.mem_cons]
      rw [jscan_read_iff hnd hA']
  · rw [hany, hJ]
