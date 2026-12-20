module

public import Proofs.Query.RustLists1FindSpec

/-! Item 1: **`find_spec`**, the whole `find` of
`astep/lists.rs` over one list `v` of its list place, a place with the one outcome `v` (`hpin`).

The element places (`element_places_spec`), the scan (`find_loop0_spec`), the forced elements
(`find_loop1_spec`), `find_reads` over the conditions looked at (`find_reads_prefix_spec`), then:
when there is a condition and none is read, nothing (and the abstract step has no run); else the
tail (`find_tail_spec`). An error is the first place the scan or the forcing needs that is not given
(`FindErr`); the gathered set is then unchanged. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-- The sizes of the reps given are bounded by the cells of the heap. -/
theorem given_size {rr : eval.query.astep.ReadReps} {gv : List Place} {R : Place → ARec}
    (h : ReadRepsRep nodes heap rr gv R) :
    ∀ ρ ∈ gv, (R ρ).rep.size ≤ 3 * heap.cells.val.length := fun _ hρ =>
  let ⟨_, _, hr⟩ := Lemma.Ir.FFold.forall₂_right_mem h.2 hρ
  Lemma.Link.WorldEnsure.repRep_size hr

/-- **`find`** of `astep/lists.rs` over the one list `v` of its list place: an error is a place
that the scan or the forcing needs and that is not given (`FindErr`), with the gathered set
unchanged; otherwise `FindOk`: the rep is exact for the closure of what it had joined with the
outcomes of the abstract step at `find`, and the reads are those it had and the reads of the
abstract step. The heap grows by at most three cells per element and three more. -/
theorem find_spec {w : Late.World} {«at» : eval.query.astep.lists.At}
    (hN : nodes = «at».ctx.program.exprs.nodes.val)
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) (hroom : ListRoom heap)
    (hE : RaiseEnv «at».ctx w.ctx) {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap «at».look.reps gv R) (hEx : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ))
    {Φ : Ir.Frame} {l cond : Expr} {vI ce : Usize} {v : Value} {ts : List Thunk}
    (hΦ : FrameRep nodes heap «at».place.frame.val Φ)
    (hop : ExprRep nodes «at».place.expr.val (.find l cond)) (hce : ExprRep nodes ce.val cond)
    (hrho : PlaceRep nodes heap «at».rho ⟨Φ, l⟩)
    (hx : ValueRep nodes heap vI.val v) (hv : v.asList? = some ts)
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hch : ¬ w.Changes ⟨Φ, l⟩)
    {g : eval.query.astep.Gathered} {Ag : ARep} {rs : List Place} {any : Bool}
    {T : Outcome → Prop} (hg : GatheredRep nodes heap g Ag rs any) (hAg : Exact (Clo T) Ag)
    (hroomR : rs.length + 2 * ts.length + 3 ≤ Usize.max) :
    eval.query.astep.lists.find heap «at» vI ce g ⦃ r =>
      (∀ e, r.1 = .Err e → ∃ q, e = .Need q ∧ r.2.2 = g ∧ Grew nodes heap r.2.1 (3 * ts.length) ∧
        FindErr nodes r.2.1 gv R (elementPlaces (.find l cond) Φ ts cond) ts q) ∧
      (∀ u, r.1 = .Ok u → Grew nodes heap r.2.1 (3 * ts.length + 3) ∧
        FindOk nodes w R Φ l cond ts Ag rs T r.2.1 r.2.2) ∧
      (∀ u, r.1 = .Ok u → FindDone gv R (elementPlaces (.find l cond) Φ ts cond) ts) ⦄ := by
  classical
  set πs := elementPlaces (.find l cond) Φ ts cond with hπs
  set A := πs.map fun ρ => (R ρ).rep with hAdef
  set F := ts.map (forcesB R) with hFdef
  have hπl : πs.length = ts.length := by rw [hπs, elementPlaces_length]
  have hlen : A.length = F.length := by simp [hAdef, hFdef, hπl]
  have hAl : A.length = ts.length := by simp [hAdef, hπl]
  have hn30 : ts.length ≤ stepRoom := hroom.asList_len hx hv
  have hr40 : heap.cells.val.length ≤ heapRoom := hroom.1
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  have hszC : ∀ ρ ∈ gv, (R ρ).rep.size ≤ 3 * heap.cells.val.length := given_size hrr
  have hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max := fun ρ h => by
    have := hszC ρ h; omega
  unfold eval.query.astep.lists.find
  obtain ⟨⟨⟨tv, pv⟩, heap1⟩, hep, hG1, htv, hpv⟩ := spec_imp_exists
    (element_places_spec hw hn hroom «at».place vI ce hx hv hΦ hop hce)
  rw [hep, bind_ok]
  dsimp only at hG1 htv hpv
  simp only [Std.uncurry_apply_pair]
  have hx1 := hG1.1
  have hw1 := hG1.2.1
  have hsm1 : CellsSmall heap1 := hG1.2.2.2 hroom.2
  have hl1 : heap1.cells.val.length ≤ heap.cells.val.length + 3 * ts.length := hG1.2.2.1
  have hrr1 := readRepsRep_mono hx1 hrr
  have hg1 := gatheredRep_mono hx1 hg
  have hrho1 := placeRep_mono (nodesMono_refl _) hx1 hrho
  have hΦ1 := heapExtends_frame hx1 hΦ
  -- the scan
  obtain ⟨⟨reps, need⟩, h0, hp0⟩ := spec_imp_exists
    (find_loop0_spec (look := «at».look) hn hw1 hrr1 hsz hpv)
  rw [h0, bind_ok]
  simp only [Std.uncurry_apply_pair]
  cases need with
  | some q =>
    refine (spec_ok _).mpr ⟨fun q' hq' => ?_, fun u hu => (by cases hu), fun u hu => (by cases hu)⟩
    cases hq'
    obtain ⟨p, k, π, rfl, hk, hπg, htk, hq⟩ := hp0.1 q rfl
    have hkl : k < (fScan R πs).length := (List.getElem?_eq_some_iff.mp hk).1
    have hπ : πs[k]? = some π := by rw [← fScan_get hkl]; exact hk
    obtain ⟨q', hq', hqr⟩ := Lemma.Link.forall₂_getElem?' hpv hπ
    rw [hq] at hq'
    cases hq'
    exact ⟨p, rfl, rfl, hG1, π, hqr, hπg, Or.inl ⟨k, hk, htk⟩⟩
  | none =>
    obtain ⟨hgv0, hrep0⟩ := hp0.2 rfl
    rw [fScan_map] at hrep0
    have hAx : ∀ ρ ∈ fScan R πs, Late.ARec.Rep w ρ (R ρ) := fun ρ h => hEx ρ (hgv0 ρ h)
    have hPl : (findPrefix A).length = (fScan R πs).length := by
      rw [← fScan_map, List.length_map]
    have hAt : (findPrefix A).length ≤ ts.length := by
      have := findPrefix_length_le A; omega
    -- the forced elements
    obtain ⟨⟨heap2, need1, forced, found⟩, h1, hp1⟩ := spec_imp_exists
      (find_loop1_spec (look := «at».look) hn hw1 hrr1 hsz htv hrep0 hAt)
    rw [h1, bind_ok]
    simp only [Std.uncurry_apply_pair]
    obtain ⟨hh2, herr1, hok1⟩ := hp1
    have hh2' : heap2 = heap1 := hh2
    subst heap2
    cases need1 with
    | some q =>
      refine (spec_ok _).mpr ⟨fun q' hq' => ?_, fun u hu => (by cases hu), fun u hu => (by cases hu)⟩
      cases hq'
      obtain ⟨p, k, ρ, rfl, -, hpend, hρg, hq, hprev⟩ := herr1 q rfl
      exact ⟨p, rfl, rfl, hG1, ρ, hq, hρg, Or.inr ⟨hgv0, k, hpend, hprev⟩⟩
    | none =>
      obtain ⟨hpg, hfv, hdl, hdr⟩ := hok1 rfl
      have hdone : FindDone gv R πs ts := ⟨hgv0, fun j ρ hp => hpg j ρ (by
        obtain ⟨a, -, -, ha, -⟩ := hp
        exact (List.getElem?_eq_some_iff.mp ha).1) hp⟩
      have hF : ∀ j t e Ψ, j < (fScan R πs).length → ts[j]? = some t → t = .pending e Ψ →
          (R ⟨Φ.extend (.find l cond) t (j + 1), cond⟩).rep.mayBool true = true →
          Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩) := by
        intro j t e Ψ hj ht he hb
        subst he
        have hρ : πs[j]? = some ⟨Φ.extend (.find l cond) (.pending e Ψ) (j + 1), cond⟩ := by
          rw [hπs, elementPlaces_get, ht]; rfl
        have ha : (findPrefix A)[j]? =
            some (R ⟨Φ.extend (.find l cond) (.pending e Ψ) (j + 1), cond⟩).rep := by
          rw [← fScan_map, List.getElem?_map, fScan_get hj, hρ]; rfl
        exact hEx _ (hpg j _ (by rw [hPl]; exact hj) ⟨_, e, Ψ, ha, hb, ht, rfl⟩)
      have hfK : ∀ (j : Nat) t, foundAt (findPrefix A) forced.val j = true → ts[j]? = some t →
          fSize R t ≤ 3 * heap.cells.val.length + 1 := by
        intro j t hj ht
        cases t with
        | ready u =>
          have := ofOutcome_size (.val u)
          simp only [fSize]
          omega
        | pending e Ψ =>
          rw [hfv] at hj
          obtain ⟨a, f, ha, -, hb, -⟩ := foundAt_findForced _ _ j hj
          have := hszC _ (hdone.2 j ⟨Ψ, e⟩ ⟨a, e, Ψ, ha, hb, ht, rfl⟩)
          simp only [fSize]
          omega
      -- `find_reads`
      obtain ⟨m, hm, hmv⟩ := spec_imp_exists (find_reads_prefix_spec
        (heap := heap1) (alloc.vec.Vec.deref reps) (alloc.vec.Vec.deref forced) hlen
        (by rw [Lemma.Proofs.deref_val]; exact hrep0) (by rw [Lemma.Proofs.deref_val]; exact hfv) (by omega))
      rw [hm, bind_ok]
      have hnl : (alloc.vec.Vec.len pv).val = ts.length := by
        show pv.val.length = ts.length
        rw [hpv.length_eq, hπl]
      have hroomH1 : heap1.cells.val.length + 3 < Usize.max := by omega
      have htail : ¬ (0 < ts.length ∧ m.val = 0) → findTail heap1 «at» pv reps forced found m g
          ⦃ r => (∀ e, r.1 = .Err e → ∃ q, e = .Need q ∧ r.2.2 = g ∧ Grew nodes heap r.2.1 (3 * ts.length) ∧
              FindErr nodes r.2.1 gv R πs ts q) ∧
            (∀ u, r.1 = .Ok u → Grew nodes heap r.2.1 (3 * ts.length + 3) ∧
              FindOk nodes w R Φ l cond ts Ag rs T r.2.1 r.2.2) ∧
            (∀ u, r.1 = .Ok u → FindDone gv R πs ts) ⦄ := by
        intro hrun
        refine spec_mono (find_tail_spec (w := w) hN hn hw1 hsm1 hroomH1 hE hpin hv hch hΦ1 hrho1
          hAx hF hpv hrep0 hfv hdr hdl hmv hrun hg1 hAg hroomR
          (K := 3 * heap.cells.val.length + 1) hfK (by omega)) ?_
        intro r hr
        obtain ⟨hr1, hr2, hr3⟩ := hr
        refine ⟨fun q hq => (by rw [hr1] at hq; cases hq), fun u _ => ⟨hG1.trans hr2, hr3⟩,
          fun _ _ => hdone⟩
      by_cases hn0 : alloc.vec.Vec.len pv > 0#usize
      · simp only [hn0, ↓reduceIte]
        have hn0' : 0 < ts.length := by
          have h1 : (0#usize).val < (alloc.vec.Vec.len pv).val := hn0
          rw [hnl] at h1; simpa using h1
        by_cases hm0 : m = 0#usize
        · have hm0' : m.val = 0 := by rw [hm0]; rfl
          simp only [hm0, ↓reduceIte]
          refine (spec_ok _).mpr ⟨fun q h => (by cases h), fun u _ => ?_, fun _ _ => hdone⟩
          have hno : ∀ o, ¬ StepOut w ⟨Φ, .find l cond⟩ o := by
            intro o ho
            unfold StepOut at ho
            rw [frust_iff hpin hv hch hAx hF o, frust_join hπl hAx o, ← hmv, hm0'] at ho
            unfold FFound FViol at ho
            rcases ho with ⟨j, t, hj, -⟩ | ⟨j, ρ, hj, -⟩ | ⟨-, hnm⟩
            · omega
            · omega
            · unfold noneMatches at hnm
              rw [findReads_prefix A F hlen, ← hmv, hm0', hAl] at hnm
              simp only [Bool.and_eq_true, beq_iff_eq] at hnm
              omega
          refine ⟨(hG1.mono (by omega)), Ag, rs, gatheredRep_any hg1, ?_, by omega, id, ?_⟩
          · refine exact_congr (fun o => clo_congr (fun o => ?_) o) hAg
            simp only [RecordJoin.Union, hno o, or_false]
          · intro ρ
            rw [find_read_scan hpin hv hch hAx hF ρ, ← hmv, hm0']
            simp [hn0']
        · simp only [hm0, ↓reduceIte]
          exact htail (fun ⟨_, h⟩ => hm0 (UScalar.eq_of_val_eq (by rw [h]; rfl)))
      · simp only [hn0, ↓reduceIte, find_loop3_eq]
        have hz : ts.length = 0 := by
          have h1 : ¬ (0#usize).val < (alloc.vec.Vec.len pv).val := hn0
          rw [hnl] at h1
          have h0 : (0#usize).val = 0 := rfl
          omega
        exact htail (fun ⟨h, _⟩ => by omega)

end Lemma.Link.QueryLists
