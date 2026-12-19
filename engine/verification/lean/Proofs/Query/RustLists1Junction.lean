module

public import Proofs.Query.RustLists1Join
public import Proofs.Query.RuleTry

/-! **`junction`** of `astep/lists.rs` (the scan of `and`, `or`,
`any` and `all`).

- `jrust_iff`: what the Rust joins after the scan (`JRust`) is the hits (`JHit`) and, when every place
  may be another outcome than the absorbing boolean, the other boolean when every place may be a value
  other than it and the violations (`VSet`).
- `junction_spec`: when a place that the scan looks at (`jScan`) is not given, the first such place
  is the error and nothing changed; otherwise the rep is exact for the closure of the union of the
  set it was exact for and `JRust`, the reads are the list (when given) and the first
  `junctionReads` places added (none when a place is looked at and no run reads one), and `any` says
  whether something was joined.
- `junction_exact`: the same for the outcomes of the junction (`JOut`) over distinct places, with
  `jrust_exact`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Link.WorldMono (repRep_mono)
open Lemma.Link.WorldEnsure (from_halt)

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-! ## What the Rust joins -/

theorem jrust_iff {w : Late.World} {b : Bool} {R : Place → ARec} {sc : List Place} {n : Nat}
    (hl : sc.length ≤ n) (o : Outcome) :
    JRust w b R sc n o ↔
      JHit b (sc.map fun ρ => (R ρ).rep) (junctionReads b (sc.map fun ρ => (R ρ).rep)) o ∨
      ((junctionReads b (sc.map fun ρ => (R ρ).rep) = n ∧
          ∀ ρ ∈ sc.take n, (R ρ).rep.mayNot b = true) ∧
        (((∀ ρ ∈ sc.take n, otherValue b (R ρ).rep = true) ∧ o = .val (.bool (!b))) ∨
          VSet w sc n o)) := by
  have hH : JHit b (sc.map fun ρ => (R ρ).rep) (junctionReads b (sc.map fun ρ => (R ρ).rep)) o ↔
      (o = .val (.bool b) ∧ ∃ k ρ, k < junctionReads b (sc.map fun ρ => (R ρ).rep) ∧
        sc[k]? = some ρ ∧ (R ρ).rep.mayBool b = true) := by
    unfold JHit
    constructor
    · rintro ⟨ho, k, a, hk, ha, hb⟩
      rw [List.getElem?_map] at ha
      obtain ⟨ρ, hρ, rfl⟩ := Option.map_eq_some_iff.mp ha
      exact ⟨ho, k, ρ, hk, hρ, hb⟩
    · rintro ⟨ho, k, ρ, hk, hρ, hb⟩
      exact ⟨ho, k, _, hk, by rw [List.getElem?_map, hρ]; rfl, hb⟩
  have hE : (junctionReads b (sc.map fun ρ => (R ρ).rep) = n ∧
        ∀ ρ ∈ sc.take n, (R ρ).rep.mayNot b = true) ↔
      (sc.length = n ∧ ∀ ρ ∈ sc, (R ρ).rep.mayNot b = true) := by
    constructor
    · rintro ⟨hm, hall⟩
      have h1 := junctionReads_le (b := b) (sc.map fun ρ => (R ρ).rep)
      rw [List.length_map] at h1
      rw [List.take_of_length_le hl] at hall
      exact ⟨by omega, hall⟩
    · rintro ⟨hs, hall⟩
      refine ⟨?_, by rw [List.take_of_length_le hl]; exact hall⟩
      rw [junctionReads_all _ (fun r hr => by
        obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hr
        exact hall ρ hρ), List.length_map, hs]
  rw [hH]
  unfold JRust
  constructor
  · rintro (h | ⟨hs, hall, h⟩)
    · exact Or.inl h
    · refine Or.inr ⟨hE.mpr ⟨hs, hall⟩, ?_⟩
      rw [List.take_of_length_le hl]
      rcases h with ⟨ho, hv⟩ | ⟨ρ, hρ, hm, hnv⟩
      · exact Or.inl ⟨hv, ho⟩
      · exact Or.inr ⟨ρ, by rw [List.take_of_length_le hl]; exact hρ, hm, hnv⟩
  · rintro (h | ⟨hEm, h⟩)
    · exact Or.inl h
    · obtain ⟨hs, hall⟩ := hE.mp hEm
      refine Or.inr ⟨hs, hall, ?_⟩
      rw [List.take_of_length_le hl] at h
      rcases h with ⟨hv, ho⟩ | ⟨ρ, hρ, hm, hnv⟩
      · exact Or.inl ⟨ho, hv⟩
      · exact Or.inr ⟨ρ, by rw [List.take_of_length_le hl] at hρ; exact hρ, hm, hnv⟩

/-! ## The copies of the loops -/

theorem jloop2_eq :
    eval.query.astep.lists.junction_loop0_loop2 = eval.query.astep.lists.junction_loop0_loop0 := by
  funext heap ps b g reps m k
  unfold eval.query.astep.lists.junction_loop0_loop2 eval.query.astep.lists.junction_loop0_loop0
  rfl

theorem jloop4_eq :
    eval.query.astep.lists.junction_loop0_loop4 = eval.query.astep.lists.junction_loop0_loop0 := by
  funext heap ps b g reps m k
  unfold eval.query.astep.lists.junction_loop0_loop4 eval.query.astep.lists.junction_loop0_loop0
  rfl

theorem jloop6_eq :
    eval.query.astep.lists.junction_loop0_loop6 = eval.query.astep.lists.junction_loop0_loop0 := by
  funext heap ps b g reps m k
  unfold eval.query.astep.lists.junction_loop0_loop6 eval.query.astep.lists.junction_loop0_loop0
  rfl

theorem jloop3_eq :
    eval.query.astep.lists.junction_loop0_loop3 = eval.query.astep.lists.junction_loop0_loop1 := by
  funext heap b n reps e v vi k
  unfold eval.query.astep.lists.junction_loop0_loop3 eval.query.astep.lists.junction_loop0_loop1
  rfl

theorem jloop5_eq :
    eval.query.astep.lists.junction_loop0_loop5 = eval.query.astep.lists.junction_loop0_loop1 := by
  funext heap b n reps e v vi k
  unfold eval.query.astep.lists.junction_loop0_loop5 eval.query.astep.lists.junction_loop0_loop1
  rfl

theorem jloop7_eq :
    eval.query.astep.lists.junction_loop0_loop7 = eval.query.astep.lists.junction_loop0_loop1 := by
  funext heap b n reps e v vi k
  unfold eval.query.astep.lists.junction_loop0_loop7 eval.query.astep.lists.junction_loop0_loop1
  rfl

/-! ## The scan -/

theorem jScan_drop {b : Bool} {R : Place → ARec} {πs : List Place} {L : Nat} {π : Place}
    (h : πs[L]? = some π) : jScan b R (πs.drop L) =
      π :: (if (R π).rep.mayNot b then jScan b R (πs.drop (L + 1)) else []) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hlt]
  rfl

/-- The list place and its place, when there is one. -/
def OptPlaceRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    Option eval.outcome.Place → Option Place → Prop
  | none, none => True
  | some q, some π => PlaceRep nodes heap q π
  | _, _ => False

theorem readsAdd_append_list (rs l1 l2 : List Place) :
    readsAdd rs (l1 ++ l2) = readsAdd (readsAdd rs l1) l2 := by
  induction l1 generalizing rs with
  | nil => rfl
  | cons x l ih => exact ih _

/-- What `junction` gives when every place the scan looks at is given: the heap grew, the rep is
exact for the closure of `T` joined with `JRust`, the reads, and `any`. -/
abbrev JTail (nodes : List ir.program.Node) (heap : eval.heap.Heap) (w : Late.World) (b : Bool)
    (R : Place → ARec) (πs : List Place) (lam : Option Place) (A : ARep) (rs : List Place)
    (any : Bool) (T : Outcome → Prop) (heap' : eval.heap.Heap) (g' : eval.query.astep.Gathered) :
    Prop :=
  Grew nodes heap heap' (πs.length + 1) ∧ ∃ C rs', GatheredRep nodes heap' g' C rs' g'.any ∧
    Exact (Clo (Union T (JRust w b R (jScan b R πs) πs.length))) C ∧ C.size ≤ A.size ∧
    rs' = (if 0 < πs.length ∧ junctionReads b ((jScan b R πs).map fun ρ => (R ρ).rep) = 0 then rs
      else readsAdd rs (lam.toList ++
        πs.take (junctionReads b ((jScan b R πs).map fun ρ => (R ρ).rep)))) ∧
    (g'.any = true ↔ any = true ∨ ∃ o, JRust w b R (jScan b R πs) πs.length o)


/-! ## The sets of the cases of the tail -/

section Cases

variable {w : Late.World} {b : Bool} {R : Place → ARec} {sc : List Place} {n mv : Nat}
  {T : Outcome → Prop}

theorem jset (hl : sc.length ≤ n) (hm : junctionReads b (sc.map fun ρ => (R ρ).rep) = mv)
    (o : Outcome) :
    RecordJoin.Union T (JRust w b R sc n) o ↔ T o ∨ JHit b (sc.map fun ρ => (R ρ).rep) mv o ∨
      ((mv = n ∧ ∀ ρ ∈ sc.take n, (R ρ).rep.mayNot b = true) ∧
        (((∀ ρ ∈ sc.take n, otherValue b (R ρ).rep = true) ∧ o = .val (.bool (!b))) ∨
          VSet w sc n o)) := by
  unfold RecordJoin.Union
  rw [jrust_iff hl, hm]

theorem jcase_F (hl : sc.length ≤ n) (hm : junctionReads b (sc.map fun ρ => (R ρ).rep) = mv)
    (hE : ¬ (mv = n ∧ ∀ ρ ∈ sc.take n, (R ρ).rep.mayNot b = true)) (o : Outcome) :
    RecordJoin.Union T (JHit b (sc.map fun ρ => (R ρ).rep) mv) o ↔
      RecordJoin.Union T (JRust w b R sc n) o := by
  rw [jset hl hm]
  unfold RecordJoin.Union
  tauto

theorem jcase_TTN (hl : sc.length ≤ n) (hm : junctionReads b (sc.map fun ρ => (R ρ).rep) = mv)
    (hE : mv = n ∧ ∀ ρ ∈ sc.take n, (R ρ).rep.mayNot b = true)
    (hV : ∀ ρ ∈ sc.take n, otherValue b (R ρ).rep = true) (hVn : ∀ o, ¬ VSet w sc n o)
    (o : Outcome) :
    RecordJoin.Union (RecordJoin.Union T (JHit b (sc.map fun ρ => (R ρ).rep) mv))
      (· = Outcome.val (.bool (!b))) o ↔ RecordJoin.Union T (JRust w b R sc n) o := by
  rw [jset hl hm]
  unfold RecordJoin.Union
  have := hVn o
  tauto

theorem jcase_TTS (hl : sc.length ≤ n) (hm : junctionReads b (sc.map fun ρ => (R ρ).rep) = mv)
    (hE : mv = n ∧ ∀ ρ ∈ sc.take n, (R ρ).rep.mayNot b = true)
    (hV : ∀ ρ ∈ sc.take n, otherValue b (R ρ).rep = true) (o : Outcome) :
    RecordJoin.Union (RecordJoin.Union (RecordJoin.Union T (JHit b (sc.map fun ρ => (R ρ).rep) mv))
      (· = Outcome.val (.bool (!b)))) (VSet w sc n) o ↔
      RecordJoin.Union T (JRust w b R sc n) o := by
  rw [jset hl hm]
  unfold RecordJoin.Union
  tauto

theorem jcase_TFN (hl : sc.length ≤ n) (hm : junctionReads b (sc.map fun ρ => (R ρ).rep) = mv)
    (hE : mv = n ∧ ∀ ρ ∈ sc.take n, (R ρ).rep.mayNot b = true)
    (hV : ¬ ∀ ρ ∈ sc.take n, otherValue b (R ρ).rep = true) (hVn : ∀ o, ¬ VSet w sc n o)
    (o : Outcome) :
    RecordJoin.Union T (JHit b (sc.map fun ρ => (R ρ).rep) mv) o ↔
      RecordJoin.Union T (JRust w b R sc n) o := by
  rw [jset hl hm]
  unfold RecordJoin.Union
  have := hVn o
  tauto

theorem jcase_TFS (hl : sc.length ≤ n) (hm : junctionReads b (sc.map fun ρ => (R ρ).rep) = mv)
    (hE : mv = n ∧ ∀ ρ ∈ sc.take n, (R ρ).rep.mayNot b = true)
    (hV : ¬ ∀ ρ ∈ sc.take n, otherValue b (R ρ).rep = true) (o : Outcome) :
    RecordJoin.Union (RecordJoin.Union T (JHit b (sc.map fun ρ => (R ρ).rep) mv)) (VSet w sc n) o ↔
      RecordJoin.Union T (JRust w b R sc n) o := by
  rw [jset hl hm]
  unfold RecordJoin.Union
  tauto

end Cases

/-- What `junction` gives (`junction_spec`). -/
abbrev JPost (nodes : List ir.program.Node) (heap : eval.heap.Heap) (w : Late.World) (b : Bool)
    (R : Place → ARec) (gv πs : List Place) (ps : Slice eval.outcome.Place) (lam : Option Place)
    (A : ARep) (rs : List Place) (any : Bool) (T : Outcome → Prop) (g : eval.query.astep.Gathered)
    (y : core.result.Result Unit eval.query.table.Halt × eval.heap.Heap × eval.query.astep.Gathered) :
    Prop :=
  (∀ e, y.1 = .Err e → y.2.1 = heap ∧ y.2.2 = g ∧ ∃ q k π, e = .Need q ∧ (jScan b R πs)[k]? = some π ∧
    π ∉ gv ∧ (∀ ρ ∈ (jScan b R πs).take k, ρ ∈ gv) ∧ ps.val[k]? = some q) ∧
  (∀ u, y.1 = .Ok u → (∀ ρ ∈ jScan b R πs, ρ ∈ gv) ∧
    JTail nodes heap w b R πs lam A rs any T y.2.1 y.2.2)

/-- After the scan, the body of the loop is the tail whether it stopped by `go` or by the end. -/
theorem body_true_eq (heap : eval.heap.Heap) (p : ir.program.Program)
    (a : ir.annotations.Annotations) (t : eval.context.Tables) (r : eval.request.Request)
    (rr : eval.query.astep.ReadReps) (list : Option eval.outcome.Place)
    (ps : Slice eval.outcome.Place) (b : Bool) (g : eval.query.astep.Gathered) (n : Usize)
    (reps : alloc.vec.Vec eval.query.table.Rep) (hge : ¬ (alloc.vec.Vec.len reps < n)) :
    eval.query.astep.lists.junction_loop0.body heap p a t r rr list ps b g n reps true =
      eval.query.astep.lists.junction_loop0.body heap p a t r rr list ps b g n reps false := by
  unfold eval.query.astep.lists.junction_loop0.body
  simp only [↓reduceIte, hge, Bool.false_eq_true]
  rw [jloop2_eq, jloop3_eq, jloop4_eq, jloop5_eq, jloop6_eq, jloop7_eq]

/-- **The tail of `junction`** (lines 335 to 376), after a scan whose places are all given. -/
theorem junction_tail_spec {w : Late.World} (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {look : eval.query.astep.Look} {gv : List Place} {R : Place → ARec}
    (hE : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ))
    {list : Option eval.outcome.Place} {lam : Option Place} (hl : OptPlaceRep nodes heap list lam)
    {ps : Slice eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs) (b : Bool)
    {g : eval.query.astep.Gathered} {A : ARep} {rs : List Place} {any : Bool}
    (hg : GatheredRep nodes heap g A rs any) {T : Outcome → Prop} (hA : Exact (Clo T) A)
    (hroomH : heap.cells.val.length + πs.length + 3 ≤ Usize.max)
    (hroomR : rs.length + πs.length + 3 ≤ Usize.max) (hroomA : A.size + 2 ≤ Usize.max)
    {reps : alloc.vec.Vec eval.query.table.Rep}
    (hrsc : List.Forall₂ (RepRep nodes heap) reps.val ((jScan b R πs).map fun ρ => (R ρ).rep))
    (hgvsc : ∀ ρ ∈ jScan b R πs, ρ ∈ gv) :
    eval.query.astep.lists.junction_loop0.body heap look.ctx.program look.ctx.annotations
      look.ctx.tables look.ctx.request look.reps list ps b g (Slice.len ps) reps false
      ⦃ fun r => match r with
        | done y => JPost nodes heap w b R gv πs ps lam A rs any T g y
        | cont _ => False ⦄ := by
  have hlen : ps.val.length = πs.length := hp.length_eq
  have hEsc : ∀ ρ ∈ jScan b R πs, Late.ARec.Rep w ρ (R ρ) := fun ρ h => hE ρ (hgvsc ρ h)
  have hlsc : (jScan b R πs).length ≤ πs.length := jScan_length_le b R πs
  have hnv : (Slice.len ps).val = πs.length := (Slice.len_val ps).trans hlen
  unfold eval.query.astep.lists.junction_loop0.body
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [jloop6_eq, jloop7_eq, jloop4_eq, jloop5_eq]
  obtain ⟨m, hm, hmv⟩ := spec_imp_exists (junction_reads_spec b (alloc.vec.Vec.deref reps)
    (nodes := nodes) (heap := heap) (ar := (jScan b R πs).map fun ρ => (R ρ).rep)
    (by unfold alloc.vec.Vec.deref; rw [Slice.from_val]; exact hrsc) (by rw [List.length_map]; omega))
  simp only [hm, bind_ok]
  have hmle : m.val ≤ (jScan b R πs).length := by
    have := junctionReads_le (b := b) ((jScan b R πs).map fun ρ => (R ρ).rep)
    rw [List.length_map] at this
    omega
  by_cases hn0 : 0 < πs.length
  · have hn0c : Slice.len ps > 0#usize := by scalar_tac
    simp only [hn0c, ↓reduceIte]
    by_cases hm0 : m = 0#usize
    · simp only [hm0, ↓reduceIte]
      have hm0' : junctionReads b ((jScan b R πs).map fun ρ => (R ρ).rep) = 0 := by
        rw [← hmv, hm0]; rfl
      refine (spec_ok _).mpr (And.intro (fun q hq => by cases hq) (fun u _ => ⟨hgvsc,
        (Grew.refl hw).mono (by omega), A, rs, ?_, ?_, le_refl _, by simp [hn0, hm0'], ?_⟩))
      · exact hg.2.2 ▸ hg
      · refine union_none hA (fun o ho => ?_)
        rw [jrust_iff hlsc, hm0'] at ho
        rcases ho with ho | ⟨⟨h0, -⟩, -⟩
        · exact jHit_zero _ _ _ ho
        · omega
      · rw [hg.2.2]
        constructor
        · exact Or.inl
        · rintro (h | ⟨o, ho⟩)
          · exact h
          · rw [jrust_iff hlsc, hm0'] at ho
            rcases ho with ho | ⟨⟨h0, -⟩, -⟩
            · exact absurd ho (jHit_zero _ _ _)
            · omega
    · simp only [hm0, ↓reduceIte]
      have hnot : ¬ (0 < πs.length ∧
          junctionReads b ((jScan b R πs).map fun ρ => (R ρ).rep) = 0) := by
        rintro ⟨-, h⟩
        exact hm0 (by scalar_tac)
      refine spec_bind (Pₘ := fun g1 => GatheredRep nodes heap g1 A (readsAdd rs lam.toList) any) ?_ ?_
      · cases list <;> cases lam <;> simp only [OptPlaceRep] at hl
        · simp only [spec_ok, Option.toList, readsAdd]
          exact hg
        · apply spec_mono (gathered_read_spec hn hw hg hl (by omega))
          rintro g' ⟨h, -⟩
          simpa [readsAdd] using h
      rintro g1 hg1
      have hl1 : (readsAdd rs lam.toList).length ≤ rs.length + 1 := by
        cases lam with
        | none => simp [readsAdd]
        | some x =>
          have := length_readsAdd rs [x]
          simpa using this
      refine spec_bind (hits_loop_spec hn hw hp b hg1 hA hrsc (m := m) (by rw [List.length_map]; omega)
        (by omega) (by omega) (by omega) hroomA) ?_
      rintro ⟨heap1, g2⟩ ⟨hG1, C1, hgC1, hC1, hC1s⟩
      dsimp only at hG1 hgC1 hC1 hC1s
      simp only [Std.uncurry_apply_pair]
      have hw1 := hG1.2.1
      have hl1h := hG1.2.2.1
      have hrs1 : List.Forall₂ (RepRep nodes heap1) reps.val ((jScan b R πs).map fun ρ => (R ρ).rep) :=
        hrsc.imp fun _ _ h => repRep_mono hG1.1 h
      refine spec_bind (flags_loop_spec (w := w) hw1 hrs1 hEsc b _ _ ?_) ?_
      · intro h
        have h' : m = Slice.len ps := of_decide_eq_true h
        have : m.val = (Slice.len ps).val := by rw [h']
        omega
      rintro ⟨every, values, violation⟩ ⟨hev, hF⟩
      simp only [Std.uncurry_apply_pair]
      have hreads : readsAdd (readsAdd rs lam.toList) (πs.take m.val) =
          (if 0 < πs.length ∧ junctionReads b ((jScan b R πs).map fun ρ => (R ρ).rep) = 0 then rs
            else readsAdd rs (lam.toList ++
              πs.take (junctionReads b ((jScan b R πs).map fun ρ => (R ρ).rep)))) := by
        simp only [hnot, ↓reduceIte]
        rw [readsAdd_append_list, hmv]
      have hEiff : every = true ↔ (m.val = πs.length ∧
          ∀ ρ ∈ (jScan b R πs).take πs.length, (R ρ).rep.mayNot b = true) := by
        rw [hev, decide_eq_true_iff, hnv]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by rw [h1, hnv], h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by scalar_tac, h2⟩
      have hg2any := hgC1.2.2
      cases every with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hEf : ¬ (m.val = πs.length ∧
            ∀ ρ ∈ (jScan b R πs).take πs.length, (R ρ).rep.mayNot b = true) :=
          fun h => absurd (hEiff.mpr h) (by simp)
        refine (spec_ok _).mpr (And.intro (fun q hq => by cases hq) (fun u _ => ⟨hgvsc, hG1.mono (by omega), C1, _,
          ⟨hgC1.1, hgC1.2.1, rfl⟩, ?_, hC1s, hreads, ?_⟩))
        · exact exact_congr (fun o => clo_congr (jcase_F hlsc hmv.symm hEf) o) hC1
        · rw [hg2any, Bool.or_eq_true, ← jHit_any]
          constructor
          · rintro (h | ⟨o, ho⟩)
            · exact Or.inl h
            · exact Or.inr ⟨o, by rw [jrust_iff hlsc, ← hmv]; exact Or.inl ho⟩
          · rintro (h | ⟨o, ho⟩)
            · exact Or.inl h
            · rw [jrust_iff hlsc, ← hmv] at ho
              rcases ho with ho | ⟨hE', -⟩
              · exact Or.inr ⟨o, ho⟩
              · exact absurd hE' hEf
      | true =>
        have hEt := hEiff.mp rfl
        obtain ⟨hv, hvn, hvs, hvo⟩ := hF rfl
        rw [hnv] at hv hvn hvs hvo
        simp only [↓reduceIte]
        cases values with
        | true =>
          have hV' := hv.mp rfl
          simp only [↓reduceIte]
          obtain ⟨⟨bv, heap3⟩, hbv, hG3, hbvr⟩ := spec_imp_exists (value_bool_spec heap1 (decide ¬b = true) hw1
            (by omega))
          simp only [hbv, bind_ok, Std.uncurry_apply_pair]
          dsimp only at hG3 hbvr
          rw [show (decide ¬b = true) = !b by cases b <;> rfl] at hbvr
          obtain ⟨g4, hg4, C4, hgC4, hC4, hC4s⟩ := spec_imp_exists (gathered_join_rep_spec hG3.2.1
            (gatheredRep_mono hG3.1 hgC1) (r := .Single bv) (B := .single (.bool (!b))) hbvr
            (by rw [single_size]; omega) hC1 (single_bool_exact (!b)))
          simp only [hg4, bind_ok, Std.uncurry_apply_pair]
          have hJ : ∃ o, JRust w b R (jScan b R πs) πs.length o :=
            ⟨_, by rw [jrust_iff hlsc, ← hmv]; exact Or.inr ⟨hEt, Or.inl ⟨hV', rfl⟩⟩⟩
          cases violation with
          | none =>
            have hVn := hvn rfl
            refine (spec_ok _).mpr (And.intro (fun q hq => by cases hq) (fun u _ => ⟨hgvsc, (hG1.trans hG3).mono (by omega), C4, _,
              ⟨hgC4.1, hgC4.2.1, rfl⟩, ?_, by rw [single_size] at hC4s; omega, hreads, ?_⟩))
            · exact exact_congr (fun o => clo_congr (jcase_TTN hlsc hmv.symm hEt hV' hVn) o) hC4
            · rw [hgC4.2.2]
              exact ⟨fun _ => Or.inr hJ, fun _ => rfl⟩
          | some r1 =>
            obtain ⟨V, hV, hVe, hVs⟩ := hvs r1 rfl
            obtain ⟨g5, hg5, C5, hgC5, hC5, hC5s⟩ := spec_imp_exists (gathered_join_rep_spec hG3.2.1
              hgC4 (repRep_mono hG3.1 hV) (by rw [hVs]; rw [single_size] at hC4s; omega) hC4 hVe)
            simp only [hg5, bind_ok]
            refine (spec_ok _).mpr (And.intro (fun q hq => by cases hq) (fun u _ => ⟨hgvsc, (hG1.trans hG3).mono (by omega), C5, _,
              ⟨hgC5.1, hgC5.2.1, rfl⟩, ?_, by rw [single_size] at hC4s; rw [hVs] at hC5s; omega,
              hreads, ?_⟩))
            · exact exact_congr (fun o => clo_congr (jcase_TTS hlsc hmv.symm hEt hV') o) hC5
            · rw [hgC5.2.2]
              exact ⟨fun _ => Or.inr hJ, fun _ => rfl⟩
        | false =>
          have hV' : ¬ ∀ ρ ∈ (jScan b R πs).take πs.length, otherValue b (R ρ).rep = true :=
            fun h => absurd (hv.mpr h) (by simp)
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Std.uncurry_apply_pair]
          cases violation with
          | none =>
            have hVn := hvn rfl
            refine (spec_ok _).mpr (And.intro (fun q hq => by cases hq) (fun u _ => ⟨hgvsc, hG1.mono (by omega), C1, _,
              ⟨hgC1.1, hgC1.2.1, rfl⟩, ?_, hC1s, hreads, ?_⟩))
            · exact exact_congr (fun o => clo_congr (jcase_TFN hlsc hmv.symm hEt hV' hVn) o) hC1
            · rw [hg2any, Bool.or_eq_true, ← jHit_any]
              constructor
              · rintro (h | ⟨o, ho⟩)
                · exact Or.inl h
                · exact Or.inr ⟨o, by rw [jrust_iff hlsc, ← hmv]; exact Or.inl ho⟩
              · rintro (h | ⟨o, ho⟩)
                · exact Or.inl h
                · rw [jrust_iff hlsc, ← hmv] at ho
                  rcases ho with ho | ⟨-, ⟨hv2, -⟩ | hv2⟩
                  · exact Or.inr ⟨o, ho⟩
                  · exact absurd hv2 hV'
                  · exact absurd hv2 (hVn o)
          | some r1 =>
            obtain ⟨V, hV, hVe, hVs⟩ := hvs r1 rfl
            obtain ⟨o1, ho1⟩ := hvo r1 rfl
            obtain ⟨g5, hg5, C5, hgC5, hC5, hC5s⟩ := spec_imp_exists (gathered_join_rep_spec hw1
              hgC1 hV (by rw [hVs]; omega) hC1 hVe)
            simp only [hg5, bind_ok]
            refine (spec_ok _).mpr (And.intro (fun q hq => by cases hq) (fun u _ => ⟨hgvsc, hG1.mono (by omega), C5, _,
              ⟨hgC5.1, hgC5.2.1, rfl⟩, ?_, by rw [hVs] at hC5s; omega, hreads, ?_⟩))
            · exact exact_congr (fun o => clo_congr (jcase_TFS hlsc hmv.symm hEt hV') o) hC5
            · rw [hgC5.2.2]
              exact ⟨fun _ => Or.inr ⟨o1, by rw [jrust_iff hlsc, ← hmv]; exact Or.inr ⟨hEt, Or.inr ho1⟩⟩,
                fun _ => rfl⟩
  · have hn0c : ¬ (Slice.len ps > 0#usize) := by scalar_tac
    simp only [hn0c, ↓reduceIte]
    have hnot : ¬ (0 < πs.length ∧
        junctionReads b ((jScan b R πs).map fun ρ => (R ρ).rep) = 0) := fun h => hn0 h.1
    refine spec_bind (Pₘ := fun g1 => GatheredRep nodes heap g1 A (readsAdd rs lam.toList) any) ?_ ?_
    · cases list <;> cases lam <;> simp only [OptPlaceRep] at hl
      · simp only [spec_ok, Option.toList, readsAdd]
        exact hg
      · apply spec_mono (gathered_read_spec hn hw hg hl (by omega))
        rintro g' ⟨h, -⟩
        simpa [readsAdd] using h
    rintro g1 hg1
    have hl1 : (readsAdd rs lam.toList).length ≤ rs.length + 1 := by
      cases lam with
      | none => simp [readsAdd]
      | some x =>
        have := length_readsAdd rs [x]
        simpa using this
    refine spec_bind (hits_loop_spec hn hw hp b hg1 hA hrsc (m := m) (by rw [List.length_map]; omega)
      (by omega) (by omega) (by omega) hroomA) ?_
    rintro ⟨heap1, g2⟩ ⟨hG1, C1, hgC1, hC1, hC1s⟩
    dsimp only at hG1 hgC1 hC1 hC1s
    simp only [Std.uncurry_apply_pair]
    have hw1 := hG1.2.1
    have hl1h := hG1.2.2.1
    have hrs1 : List.Forall₂ (RepRep nodes heap1) reps.val ((jScan b R πs).map fun ρ => (R ρ).rep) :=
      hrsc.imp fun _ _ h => repRep_mono hG1.1 h
    refine spec_bind (flags_loop_spec (w := w) hw1 hrs1 hEsc b _ _ ?_) ?_
    · intro h
      have h' : m = Slice.len ps := of_decide_eq_true h
      have : m.val = (Slice.len ps).val := by rw [h']
      omega
    rintro ⟨every, values, violation⟩ ⟨hev, hF⟩
    simp only [Std.uncurry_apply_pair]
    have hreads : readsAdd (readsAdd rs lam.toList) (πs.take m.val) =
        (if 0 < πs.length ∧ junctionReads b ((jScan b R πs).map fun ρ => (R ρ).rep) = 0 then rs
          else readsAdd rs (lam.toList ++
            πs.take (junctionReads b ((jScan b R πs).map fun ρ => (R ρ).rep)))) := by
      simp only [hnot, ↓reduceIte]
      rw [readsAdd_append_list, hmv]
    have hEiff : every = true ↔ (m.val = πs.length ∧
        ∀ ρ ∈ (jScan b R πs).take πs.length, (R ρ).rep.mayNot b = true) := by
      rw [hev, decide_eq_true_iff, hnv]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [h1, hnv], h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by scalar_tac, h2⟩
    have hg2any := hgC1.2.2
    cases every with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hEf : ¬ (m.val = πs.length ∧
          ∀ ρ ∈ (jScan b R πs).take πs.length, (R ρ).rep.mayNot b = true) :=
        fun h => absurd (hEiff.mpr h) (by simp)
      refine (spec_ok _).mpr (And.intro (fun q hq => by cases hq) (fun u _ => ⟨hgvsc, hG1.mono (by omega), C1, _,
        ⟨hgC1.1, hgC1.2.1, rfl⟩, ?_, hC1s, hreads, ?_⟩))
      · exact exact_congr (fun o => clo_congr (jcase_F hlsc hmv.symm hEf) o) hC1
      · rw [hg2any, Bool.or_eq_true, ← jHit_any]
        constructor
        · rintro (h | ⟨o, ho⟩)
          · exact Or.inl h
          · exact Or.inr ⟨o, by rw [jrust_iff hlsc, ← hmv]; exact Or.inl ho⟩
        · rintro (h | ⟨o, ho⟩)
          · exact Or.inl h
          · rw [jrust_iff hlsc, ← hmv] at ho
            rcases ho with ho | ⟨hE', -⟩
            · exact Or.inr ⟨o, ho⟩
            · exact absurd hE' hEf
    | true =>
      have hEt := hEiff.mp rfl
      obtain ⟨hv, hvn, hvs, hvo⟩ := hF rfl
      rw [hnv] at hv hvn hvs hvo
      simp only [↓reduceIte]
      cases values with
      | true =>
        have hV' := hv.mp rfl
        simp only [↓reduceIte]
        obtain ⟨⟨bv, heap3⟩, hbv, hG3, hbvr⟩ := spec_imp_exists (value_bool_spec heap1 (decide ¬b = true) hw1
          (by omega))
        simp only [hbv, bind_ok, Std.uncurry_apply_pair]
        dsimp only at hG3 hbvr
        rw [show (decide ¬b = true) = !b by cases b <;> rfl] at hbvr
        obtain ⟨g4, hg4, C4, hgC4, hC4, hC4s⟩ := spec_imp_exists (gathered_join_rep_spec hG3.2.1
          (gatheredRep_mono hG3.1 hgC1) (r := .Single bv) (B := .single (.bool (!b))) hbvr
          (by rw [single_size]; omega) hC1 (single_bool_exact (!b)))
        simp only [hg4, bind_ok, Std.uncurry_apply_pair]
        have hJ : ∃ o, JRust w b R (jScan b R πs) πs.length o :=
          ⟨_, by rw [jrust_iff hlsc, ← hmv]; exact Or.inr ⟨hEt, Or.inl ⟨hV', rfl⟩⟩⟩
        cases violation with
        | none =>
          have hVn := hvn rfl
          refine (spec_ok _).mpr (And.intro (fun q hq => by cases hq) (fun u _ => ⟨hgvsc, (hG1.trans hG3).mono (by omega), C4, _,
            ⟨hgC4.1, hgC4.2.1, rfl⟩, ?_, by rw [single_size] at hC4s; omega, hreads, ?_⟩))
          · exact exact_congr (fun o => clo_congr (jcase_TTN hlsc hmv.symm hEt hV' hVn) o) hC4
          · rw [hgC4.2.2]
            exact ⟨fun _ => Or.inr hJ, fun _ => rfl⟩
        | some r1 =>
          obtain ⟨V, hV, hVe, hVs⟩ := hvs r1 rfl
          obtain ⟨g5, hg5, C5, hgC5, hC5, hC5s⟩ := spec_imp_exists (gathered_join_rep_spec hG3.2.1
            hgC4 (repRep_mono hG3.1 hV) (by rw [hVs]; rw [single_size] at hC4s; omega) hC4 hVe)
          simp only [hg5, bind_ok]
          refine (spec_ok _).mpr (And.intro (fun q hq => by cases hq) (fun u _ => ⟨hgvsc, (hG1.trans hG3).mono (by omega), C5, _,
            ⟨hgC5.1, hgC5.2.1, rfl⟩, ?_, by rw [single_size] at hC4s; rw [hVs] at hC5s; omega,
            hreads, ?_⟩))
          · exact exact_congr (fun o => clo_congr (jcase_TTS hlsc hmv.symm hEt hV') o) hC5
          · rw [hgC5.2.2]
            exact ⟨fun _ => Or.inr hJ, fun _ => rfl⟩
      | false =>
        have hV' : ¬ ∀ ρ ∈ (jScan b R πs).take πs.length, otherValue b (R ρ).rep = true :=
          fun h => absurd (hv.mpr h) (by simp)
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Std.uncurry_apply_pair]
        cases violation with
        | none =>
          have hVn := hvn rfl
          refine (spec_ok _).mpr (And.intro (fun q hq => by cases hq) (fun u _ => ⟨hgvsc, hG1.mono (by omega), C1, _,
            ⟨hgC1.1, hgC1.2.1, rfl⟩, ?_, hC1s, hreads, ?_⟩))
          · exact exact_congr (fun o => clo_congr (jcase_TFN hlsc hmv.symm hEt hV' hVn) o) hC1
          · rw [hg2any, Bool.or_eq_true, ← jHit_any]
            constructor
            · rintro (h | ⟨o, ho⟩)
              · exact Or.inl h
              · exact Or.inr ⟨o, by rw [jrust_iff hlsc, ← hmv]; exact Or.inl ho⟩
            · rintro (h | ⟨o, ho⟩)
              · exact Or.inl h
              · rw [jrust_iff hlsc, ← hmv] at ho
                rcases ho with ho | ⟨-, ⟨hv2, -⟩ | hv2⟩
                · exact Or.inr ⟨o, ho⟩
                · exact absurd hv2 hV'
                · exact absurd hv2 (hVn o)
        | some r1 =>
          obtain ⟨V, hV, hVe, hVs⟩ := hvs r1 rfl
          obtain ⟨o1, ho1⟩ := hvo r1 rfl
          obtain ⟨g5, hg5, C5, hgC5, hC5, hC5s⟩ := spec_imp_exists (gathered_join_rep_spec hw1
            hgC1 hV (by rw [hVs]; omega) hC1 hVe)
          simp only [hg5, bind_ok]
          refine (spec_ok _).mpr (And.intro (fun q hq => by cases hq) (fun u _ => ⟨hgvsc, hG1.mono (by omega), C5, _,
            ⟨hgC5.1, hgC5.2.1, rfl⟩, ?_, by rw [hVs] at hC5s; omega, hreads, ?_⟩))
          · exact exact_congr (fun o => clo_congr (jcase_TFS hlsc hmv.symm hEt hV') o) hC5
          · rw [hgC5.2.2]
            exact ⟨fun _ => Or.inr ⟨o1, by rw [jrust_iff hlsc, ← hmv]; exact Or.inr ⟨hEt, Or.inr ho1⟩⟩,
              fun _ => rfl⟩

/-- **`junction`**: the first place that the scan looks at and that is not given is the error, and
nothing changed; when every place it looks at is given, `JTail`. -/
theorem junction_spec {w : Late.World} (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {look : eval.query.astep.Look} {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap look.reps gv R) (hE : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ))
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {list : Option eval.outcome.Place} {lam : Option Place} (hl : OptPlaceRep nodes heap list lam)
    {ps : Slice eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs) (b : Bool)
    {g : eval.query.astep.Gathered} {A : ARep} {rs : List Place} {any : Bool}
    (hg : GatheredRep nodes heap g A rs any) {T : Outcome → Prop} (hA : Exact (Clo T) A)
    (hroomH : heap.cells.val.length + πs.length + 3 ≤ Usize.max)
    (hroomR : rs.length + πs.length + 3 ≤ Usize.max) (hroomA : A.size + 2 ≤ Usize.max) :
    eval.query.astep.lists.junction heap look list ps b g ⦃ x =>
      (∀ e, x.1 = .Err e → x.2.1 = heap ∧ x.2.2 = g ∧ ∃ q k π, e = .Need q ∧ (jScan b R πs)[k]? = some π ∧
        π ∉ gv ∧ (∀ ρ ∈ (jScan b R πs).take k, ρ ∈ gv) ∧ ps.val[k]? = some q) ∧
      (∀ u, x.1 = .Ok u → (∀ ρ ∈ jScan b R πs, ρ ∈ gv) ∧
        JTail nodes heap w b R πs lam A rs any T x.2.1 x.2.2) ⦄ := by
  have hlen : ps.val.length = πs.length := hp.length_eq
  unfold eval.query.astep.lists.junction eval.query.astep.lists.junction_loop0
  apply loop.spec_decr_nat
    (measure := fun x : alloc.vec.Vec eval.query.table.Rep × Bool => πs.length - x.1.val.length)
    (inv := fun x => x.1.val.length ≤ πs.length ∧
      List.Forall₂ (RepRep nodes heap) x.1.val ((πs.take x.1.val.length).map fun ρ => (R ρ).rep) ∧
      (∀ ρ ∈ πs.take x.1.val.length, ρ ∈ gv) ∧
      jScan b R πs = πs.take x.1.val.length ++
        (if x.2 then jScan b R (πs.drop x.1.val.length) else []))
  · rintro ⟨reps, go⟩ ⟨hL, hrs, hgv, hsc⟩
    dsimp only at hL hrs hgv hsc ⊢
    by_cases hstep : go = true ∧ reps.val.length < πs.length
    · obtain ⟨rfl, hlt⟩ := hstep
      unfold eval.query.astep.lists.junction_loop0.body
      have hlt' : alloc.vec.Vec.len reps < Slice.len ps := by
        have := alloc.vec.Vec.len_val reps
        have := Slice.len_val ps
        scalar_tac
      obtain ⟨π, hπ⟩ : ∃ π, πs[reps.val.length]? = some π :=
        ⟨_, List.getElem?_eq_getElem hlt⟩
      obtain ⟨q, hq, hqr⟩ := Lists.forall₂_getElem?_right hp hπ
      have hq' : ps.val[(alloc.vec.Vec.len reps).val]? = some q := by
        rw [alloc.vec.Vec.len_val]; exact hq
      simp only [↓reduceIte, hlt', slice_index_ok _ _ _ hq', bind_ok]
      have hlook : ({ ctx := { program := look.ctx.program, annotations := look.ctx.annotations,
                               tables := look.ctx.tables, request := look.ctx.request },
                      reps := look.reps } : eval.query.astep.Look) = look := rfl
      rw [hlook]
      obtain ⟨r1, hr1, hr1e, hr1o⟩ := spec_imp_exists (rep_of_spec hn hw hrr hqr)
      rw [hr1, bind_ok]
      have hsc1 : jScan b R πs = πs.take reps.val.length ++
          (π :: (if (R π).rep.mayNot b then jScan b R (πs.drop (reps.val.length + 1)) else [])) := by
        rw [hsc]
        simp only [↓reduceIte]
        rw [jScan_drop hπ]
      cases r1 with
      | Err q' =>
        obtain ⟨hq', hπg⟩ := (hr1e q').mp rfl
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
        refine ⟨fun q'' hq'' => ?_, fun u hu => by cases hu⟩
        cases hq''
        refine ⟨trivial, trivial, q, reps.val.length, π, hq', ?_, hπg, ?_, hq⟩
        · rw [hsc1, List.getElem?_append_right (by simp)]
          simp [List.length_take, Nat.min_eq_left hL]
        · rw [hsc1, List.take_left' (by simp; omega)]
          exact hgv
      | Ok val =>
        obtain ⟨hπg, hvr⟩ := hr1o val rfl
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨go1, hgo1, hgo1v⟩ := spec_imp_exists (may_not_spec hvr b)
        rw [hgo1, bind_ok]
        obtain ⟨r2, hr2, hr2v⟩ := spec_imp_exists (rep_copy_spec hvr (hsz π hπg))
        rw [hr2, bind_ok]
        obtain ⟨reps1, hp1, hp1v⟩ := QueryDecide.push_ok' reps r2 (by
          have := Slice.len_val ps
          scalar_tac)
        rw [hp1, bind_ok, spec_ok]
        dsimp only
        have htake : πs.take (reps.val.length + 1) = πs.take reps.val.length ++ [π] := by
          rw [List.take_add_one, hπ]; rfl
        rw [hp1v, List.length_append, List.length_singleton]
        refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
        · rw [htake, List.map_append]
          exact List.rel_append hrs (List.Forall₂.cons hr2v .nil)
        · rw [htake]
          intro ρ hρ
          rcases List.mem_append.mp hρ with h | h
          · exact hgv ρ h
          · rw [List.mem_singleton.mp h]; exact hπg
        · rw [hsc1, htake, hgo1v, List.append_assoc]
          rfl
    · have hsc' : jScan b R πs = πs.take reps.val.length := by
        cases go
        · simpa using hsc
        · have hge : πs.length ≤ reps.val.length := by
            by_contra h
            exact hstep ⟨rfl, by omega⟩
          rw [List.drop_of_length_le hge] at hsc
          simpa [jScan] using hsc
      have hrsc : List.Forall₂ (RepRep nodes heap) reps.val
          ((jScan b R πs).map fun ρ => (R ρ).rep) := by rw [hsc']; exact hrs
      have hgvsc : ∀ ρ ∈ jScan b R πs, ρ ∈ gv := by rw [hsc']; exact hgv
      have hbody : eval.query.astep.lists.junction_loop0.body heap look.ctx.program
          look.ctx.annotations look.ctx.tables look.ctx.request look.reps list ps b g
          (Slice.len ps) reps go =
          eval.query.astep.lists.junction_loop0.body heap look.ctx.program
          look.ctx.annotations look.ctx.tables look.ctx.request look.reps list ps b g
          (Slice.len ps) reps false := by
        cases go
        · rfl
        · refine body_true_eq _ _ _ _ _ _ _ _ _ _ _ _ (fun h => hstep ⟨rfl, ?_⟩)
          have := alloc.vec.Vec.len_val reps
          have := Slice.len_val ps
          scalar_tac
      rw [hbody]
      apply spec_mono (junction_tail_spec (look := look) hn hw hE hl hp b hg hA hroomH hroomR hroomA
        hrsc hgvsc)
      intro r hr
      cases r with
      | done y => exact hr
      | cont x => exact hr.elim
  · refine ⟨by simp, by simp, by simp, by simp⟩

/-- **`junction` over distinct places**: as `junction_spec`, with the outcomes of the junction
(`JOut`) in place of what the Rust joins (`jrust_exact`, `jrust_cover`). -/
theorem junction_exact_spec {w : Late.World} (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {look : eval.query.astep.Look} {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap look.reps gv R) (hE : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ))
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {list : Option eval.outcome.Place} {lam : Option Place} (hl : OptPlaceRep nodes heap list lam)
    {ps : Slice eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs) (hnd : πs.Nodup) (b : Bool)
    {g : eval.query.astep.Gathered} {A : ARep} {rs : List Place} {any : Bool}
    (hg : GatheredRep nodes heap g A rs any) {T : Outcome → Prop} (hA : Exact (Clo T) A)
    (hroomH : heap.cells.val.length + πs.length + 3 ≤ Usize.max)
    (hroomR : rs.length + πs.length + 3 ≤ Usize.max) (hroomA : A.size + 2 ≤ Usize.max) :
    eval.query.astep.lists.junction heap look list ps b g ⦃ x =>
      (∀ e, x.1 = .Err e → x.2.1 = heap ∧ x.2.2 = g ∧ ∃ q k π, e = .Need q ∧ (jScan b R πs)[k]? = some π ∧
        π ∉ gv ∧ (∀ ρ ∈ (jScan b R πs).take k, ρ ∈ gv) ∧ ps.val[k]? = some q) ∧
      (∀ u, x.1 = .Ok u → (∀ ρ ∈ jScan b R πs, ρ ∈ gv) ∧
        Grew nodes heap x.2.1 (πs.length + 1) ∧ ∃ C rs', GatheredRep nodes x.2.1 x.2.2 C rs' x.2.2.any ∧
        Exact (Clo (RecordJoin.Union T (Lemma.Ir.AbsStep.JOut w b πs))) C ∧ C.size ≤ A.size ∧
        rs' = (if 0 < πs.length ∧ junctionReads b ((jScan b R πs).map fun ρ => (R ρ).rep) = 0 then rs
          else readsAdd rs (lam.toList ++
            πs.take (junctionReads b ((jScan b R πs).map fun ρ => (R ρ).rep)))) ∧
        (x.2.2.any = true ↔ any = true ∨ ∃ o, Lemma.Ir.AbsStep.JOut w b πs o)) ⦄ := by
  apply spec_mono (junction_spec hn hw hrr hE hsz hl hp b hg hA hroomH hroomR hroomA)
  rintro x ⟨herr, hok⟩
  refine ⟨herr, fun u hu => ?_⟩
  obtain ⟨hgv, hG, C, rs', hgC, hC, hCs, hrs', hany⟩ := hok u hu
  have hA' : ∀ ρ ∈ jScan b R πs, Late.ARec.Rep w ρ (R ρ) := fun ρ h => hE ρ (hgv ρ h)
  obtain ⟨h1, h2⟩ := jrust_cover (w := w) hnd hA'
  refine ⟨hgv, hG, C, rs', hgC, jrust_exact hnd hA' hC, hCs, hrs', ?_⟩
  rw [hany]
  constructor
  · rintro (h | ⟨o, ho⟩)
    · exact Or.inl h
    · obtain ⟨o', ho', -⟩ := h1 o ho
      exact Or.inr ⟨o', ho'⟩
  · rintro (h | ⟨o, ho⟩)
    · exact Or.inl h
    · obtain ⟨o', ho', -⟩ := h2 o ho
      exact Or.inr ⟨o', ho'⟩

end Lemma.Link.QueryLists
