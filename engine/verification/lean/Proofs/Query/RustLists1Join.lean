module

public import Proofs.Query.RustLists1Base
public import Proofs.Query.WorldRepMono

/-! The loops of `junction` of `astep/lists.rs` after the scan.

- `gathered_join_rep_spec`: `Gathered::join_rep` keeps the reads, sets `any`, and a rep exact for the
  closure of `T` joined with one exact for the closure of `X` is exact for the closure of their union.
- `JHit b As m`: the absorbing boolean, when one of the first `m` reps may be it.
  `hits_loop_spec`: the first loop reads the first `m` places and joins `JHit`.
- `flags_loop_spec`: the second loop gives whether every rep may be another outcome than the
  absorbing boolean, whether every one may be a value other than it, and the join of the
  violation reps of those that may be a violation. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Link.WorldMono (repRep_mono)
open Lemma.Ir.Decide (rigid_bool)

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem eqv_classical :
    (fun x y : Value => @decide (x = y) (Classical.propDecidable _)) = eqvV := by
  funext x y
  rw [Bool.eq_iff_iff]
  simp [eqvV]

/-- **`Gathered::join_rep`**: the reads stay, `any` is set, and the rep is exact for the closure of
the union of the sets that the two reps are exact for. -/
theorem gathered_join_rep_spec (hw : WfHeap nodes heap) {g : eval.query.astep.Gathered} {A : ARep}
    {rs : List Place} {any : Bool} (hg : GatheredRep nodes heap g A rs any)
    {r : eval.query.table.Rep} {B : ARep} (hr : RepRep nodes heap r B)
    (hroom : A.size + B.size + 2 ≤ Usize.max) {T X : Outcome → Prop}
    (hA : Exact (Clo T) A) (hB : Exact (Clo X) B) :
    eval.query.astep.Gathered.join_rep g r ⦃ g' => ∃ C, GatheredRep nodes heap g' C rs true ∧
      Exact (Clo (Union T X)) C ∧ C.size ≤ A.size + B.size ⦄ := by
  unfold eval.query.astep.Gathered.join_rep
  obtain ⟨j, hj, C, hC, hCs⟩ := spec_imp_exists (rep_join_spec_wf hw hg.1 hr hroom)
  rw [hj, bind_ok, spec_ok]
  have hx := join_rule hA hB
  rw [← eqv_classical] at hx
  exact ⟨C, ⟨hC, hg.2.1, rfl⟩, exact_same (Lemma.Ir.ARep.Same.symm' hCs) hx, same_join_size hw hC _ hCs⟩

theorem single_bool_exact (b : Bool) :
    Exact (Clo (· = Outcome.val (.bool b))) (.single (.bool b)) := by
  have := exact_clo (ofOutcome_exact (.val (.bool b)))
  simpa [ofOutcome, rigid_bool] using this

theorem single_size (v : Value) : (ARep.single v).size = 0 := rfl

/-! ## The loop of the hits -/

/-- The absorbing boolean, when one of the first `m` reps may be it. -/
def JHit (b : Bool) (As : List ARep) (m : Nat) (o : Outcome) : Prop :=
  o = .val (.bool b) ∧ ∃ k a, k < m ∧ As[k]? = some a ∧ a.mayBool b = true

theorem jHit_succ {b : Bool} {As : List ARep} {k : Nat} {a : ARep} (ha : As[k]? = some a)
    (o : Outcome) :
    JHit b As (k + 1) o ↔ JHit b As k o ∨ (a.mayBool b = true ∧ o = .val (.bool b)) := by
  constructor
  · rintro ⟨ho, j, a', hj, hj', hb⟩
    by_cases hjk : j < k
    · exact Or.inl ⟨ho, j, a', hjk, hj', hb⟩
    · obtain rfl : j = k := by omega
      rw [ha] at hj'
      cases hj'
      exact Or.inr ⟨hb, ho⟩
  · rintro (⟨ho, j, a', hj, hj', hb⟩ | ⟨hb, ho⟩)
    · exact ⟨ho, j, a', by omega, hj', hb⟩
    · exact ⟨ho, k, a, by omega, ha, hb⟩

theorem jHit_any (b : Bool) (As : List ARep) (m : Nat) :
    (∃ o, JHit b As m o) ↔ (As.take m).any (·.mayBool b) = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨o, -, k, a, hk, ha, hb⟩
    have hk' : (As.take m)[k]? = some a := by simp only [List.getElem?_take, hk, ↓reduceIte, ha]
    exact ⟨a, List.mem_of_getElem? hk', hb⟩
  · rintro ⟨a, ha, hb⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ha
    rw [List.getElem?_take] at hk
    split at hk
    · exact ⟨_, rfl, k, a, by omega, hk, hb⟩
    · cases hk

theorem jHit_zero (b : Bool) (As : List ARep) (o : Outcome) : ¬ JHit b As 0 o := by
  rintro ⟨-, k, a, hk, -⟩
  omega

theorem any_take_succ {b : Bool} {As : List ARep} {k : Nat} {a : ARep} (ha : As[k]? = some a) :
    (As.take (k + 1)).any (·.mayBool b) = ((As.take k).any (·.mayBool b) || a.mayBool b) := by
  rw [List.take_add_one, ha]
  simp

/-- **The loop of the hits** (lines 343 to 350): the first `m` places are read, and the absorbing
boolean is joined when one of their reps may be it. -/
theorem hits_loop_spec (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {ps : Slice eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs) (b : Bool)
    {g : eval.query.astep.Gathered} {A : ARep} {rs : List Place} {any : Bool}
    (hg : GatheredRep nodes heap g A rs any) {T : Outcome → Prop} (hA : Exact (Clo T) A)
    {reps : alloc.vec.Vec eval.query.table.Rep} {As : List ARep}
    (hr : List.Forall₂ (RepRep nodes heap) reps.val As) {m : Usize}
    (hm : m.val ≤ As.length) (hmp : m.val ≤ πs.length)
    (hroomH : heap.cells.val.length + m.val + 2 ≤ Usize.max)
    (hroomR : rs.length + m.val + 2 ≤ Usize.max) (hroomA : A.size + 2 ≤ Usize.max) :
    eval.query.astep.lists.junction_loop0_loop0 heap ps b g reps m 0#usize ⦃ x =>
      Grew nodes heap x.1 m.val ∧ ∃ C, GatheredRep nodes x.1 x.2 C (readsAdd rs (πs.take m.val))
        (any || (As.take m.val).any (·.mayBool b)) ∧
        Exact (Clo (Union T (JHit b As m.val))) C ∧ C.size ≤ A.size ⦄ := by
  unfold eval.query.astep.lists.junction_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun x : eval.heap.Heap × eval.query.astep.Gathered × Usize => m.val - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ m.val ∧ Grew nodes heap x.1 x.2.2.val ∧
      ∃ C, GatheredRep nodes x.1 x.2.1 C (readsAdd rs (πs.take x.2.2.val))
        (any || (As.take x.2.2.val).any (·.mayBool b)) ∧
        Exact (Clo (Union T (JHit b As x.2.2.val))) C ∧ C.size ≤ A.size)
  · rintro ⟨h1, g1, k⟩ ⟨hk, hG, C, hgC, hC, hCs⟩
    dsimp only at hk hG hgC hC hCs ⊢
    unfold eval.query.astep.lists.junction_loop0_loop0.body
    by_cases hlt : k < m
    · have hlt' : k.val < m.val := by scalar_tac
      obtain ⟨π, hπ⟩ : ∃ π, πs[k.val]? = some π := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨a, ha⟩ : ∃ a, As[k.val]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨p, hpp, hpr⟩ := Lemma.Link.forall₂_getElem?' hp hπ
      obtain ⟨r, hrr, hrA⟩ := Lemma.Link.forall₂_getElem?' hr ha
      have hx1 := hG.1
      have hw1 := hG.2.1
      simp only [hlt, ↓reduceIte, Lemma.Link.typ_slice_index _ _ _ hpp, bind_ok]
      have hl1 := length_readsAdd rs (πs.take k.val)
      simp only [List.length_take] at hl1
      obtain ⟨g2, hg2, hg2r, hg2e⟩ := spec_imp_exists (gathered_read_spec hn hw1 hgC
        ⟨Lemma.Link.HeapSpec.heapExtends_frame hx1 hpr.1, hpr.2⟩ (by omega))
      rw [hg2, bind_ok, Lemma.Machine.scan_vec_index_ok _ _ _ hrr, bind_ok]
      have hrA1 := repRep_mono hx1 hrA
      obtain ⟨mb, hmb, hmbv⟩ := spec_imp_exists (may_bool_spec hrA1 b)
      rw [hmb, bind_ok]
      have htake : πs.take (k.val + 1) = πs.take k.val ++ [π] := by
        rw [List.take_add_one, hπ]; rfl
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
      have hk1' : k1.val = k.val + 1 := by simpa using hk1v
      cases hmbt : mb with
      | true =>
        simp only [↓reduceIte]
        have hroom1 : h1.cells.val.length + 2 ≤ Usize.max := by have := hG.2.2.1; omega
        obtain ⟨⟨bv, h2⟩, hbv, hG2, hbvr⟩ := spec_imp_exists (value_bool_spec h1 b hw1 hroom1)
        simp only [hbv, bind_ok, Std.uncurry_apply_pair]
        dsimp only at hG2 hbvr
        have hg2' := gatheredRep_mono hG2.1 hg2r
        obtain ⟨g3, hg3, C3, hg3r, hC3, hC3s⟩ := spec_imp_exists (gathered_join_rep_spec hG2.2.1 hg2'
          (r := .Single bv) (B := .single (.bool b)) hbvr (by rw [single_size]; omega) hC
          (single_bool_exact b))
        simp only [hg3, bind_ok, hk1, spec_ok, Std.uncurry_apply_pair]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        refine ⟨by rw [hk1']; exact hG.trans hG2, C3, ?_, ?_, ?_⟩
        · rw [hk1', htake, readsAdd_append, any_take_succ ha, ← hmbv, hmbt]
          simpa using hg3r
        · rw [hk1']
          refine exact_congr (fun o => clo_congr (fun o => ?_) o) hC3
          rw [RecordJoin.Union, RecordJoin.Union, RecordJoin.Union, jHit_succ ha, ← hmbv, hmbt]
          simp only [true_and]
          tauto
        · rw [single_size] at hC3s; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hk1, bind_ok, spec_ok, Std.uncurry_apply_pair]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        refine ⟨by
          rw [hk1']
          exact ⟨hG.1, hG.2.1, by have := hG.2.2.1; omega, hG.2.2.2⟩, C, ?_, ?_, hCs⟩
        · rw [hk1', htake, readsAdd_append, any_take_succ ha, ← hmbv, hmbt, Bool.or_false]
          exact hg2r
        · rw [hk1']
          refine exact_congr (fun o => clo_congr (fun o => ?_) o) hC
          rw [RecordJoin.Union, RecordJoin.Union, jHit_succ ha, ← hmbv, hmbt]
          simp
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : k.val = m.val := by scalar_tac
      rw [hge] at hG hgC hC
      exact ⟨hG, C, hgC, hC, hCs⟩
  · refine ⟨by simp, Grew.refl hw, A, ?_, ?_, le_refl _⟩
    · simpa [readsAdd] using hg
    · exact exact_congr (fun o => clo_congr (fun o => by simp [RecordJoin.Union, jHit_zero b As o]) o) hA

/-! ## The loop of the flags -/

/-- `Rep::join` of two exact reps is exact for the closure of the union. -/
theorem rep_join_exact (hw : WfHeap nodes heap) {r1 r2 : eval.query.table.Rep} {A B : ARep}
    (ha : RepRep nodes heap r1 A) (hb : RepRep nodes heap r2 B)
    (hroom : A.size + B.size + 2 ≤ Usize.max) {T X : Outcome → Prop}
    (hA : Exact (Clo T) A) (hB : Exact (Clo X) B) :
    eval.query.table.Rep.join r1 r2 ⦃ r => ∃ C, RepRep nodes heap r C ∧
      Exact (Clo (Union T X)) C ∧ C.size ≤ A.size + B.size ⦄ := by
  apply spec_mono (rep_join_spec_wf hw ha hb hroom)
  rintro r ⟨C, hC, hCs⟩
  have hx := join_rule hA hB
  rw [← eqv_classical] at hx
  exact ⟨C, hC, exact_same (Lemma.Ir.ARep.Same.symm' hCs) hx, same_join_size hw hC _ hCs⟩

theorem violationRep_size (a : ARep) :
    (if a.isTop then topR else ARep.plain true AParts.empty).size = 0 := by
  split <;> rfl

/-- The violations that the first `k` places of `sc` may have. -/
def VSet (w : Late.World) (sc : List Place) (k : Nat) (o : Outcome) : Prop :=
  ∃ ρ ∈ sc.take k, ViolOut w ρ o

theorem vSet_succ {w : Late.World} {sc : List Place} {k : Nat} {ρ : Place} (hρ : sc[k]? = some ρ)
    (o : Outcome) : VSet w sc (k + 1) o ↔ VSet w sc k o ∨ ViolOut w ρ o := by
  simp only [VSet, List.take_add_one, hρ, Option.toList_some, List.mem_append,
    List.mem_singleton]
  constructor
  · rintro ⟨x, hx | rfl, hv⟩
    · exact Or.inl ⟨x, hx, hv⟩
    · exact Or.inr hv
  · rintro (⟨x, hx, hv⟩ | hv)
    · exact ⟨x, Or.inl hx, hv⟩
    · exact ⟨ρ, Or.inr rfl, hv⟩

theorem all_take_succ {P : Place → Prop} {sc : List Place} {k : Nat} {ρ : Place}
    (hρ : sc[k]? = some ρ) : (∀ x ∈ sc.take (k + 1), P x) ↔ (∀ x ∈ sc.take k, P x) ∧ P ρ := by
  simp only [List.take_add_one, hρ, Option.toList_some, List.mem_append, List.mem_singleton]
  constructor
  · intro h
    exact ⟨fun x hx => h x (Or.inl hx), h ρ (Or.inr rfl)⟩
  · rintro ⟨h, hp⟩ x (hx | rfl)
    · exact h x hx
    · exact hp

/-- What the loop of the flags has found over the first `k` places, while every one may be
another outcome than the absorbing boolean. -/
def FlagsInv (nodes : List ir.program.Node) (heap : eval.heap.Heap) (w : Late.World) (b : Bool)
    (R : Place → ARec) (sc : List Place) (k : Nat) (values : Bool)
    (violation : Option eval.query.table.Rep) : Prop :=
  (values = true ↔ ∀ ρ ∈ sc.take k, otherValue b (R ρ).rep = true) ∧
    (violation = none → ∀ o, ¬ VSet w sc k o) ∧
    (∀ r, violation = some r → ∃ V, RepRep nodes heap r V ∧ Exact (Clo (VSet w sc k)) V ∧
      V.size = 0) ∧
    (∀ r, violation = some r → ∃ o, VSet w sc k o)

/-- **The loop of the flags** (lines 355 to 366): whether every one of the first `n` places may be
another outcome than the absorbing boolean, and then whether every one may be a value that is not
it, and the join of the violation reps. -/
theorem flags_loop_spec {w : Late.World} (hw : WfHeap nodes heap)
    {reps : alloc.vec.Vec eval.query.table.Rep} {sc : List Place} {R : Place → ARec}
    (hr : List.Forall₂ (RepRep nodes heap) reps.val (sc.map fun ρ => (R ρ).rep))
    (hE : ∀ ρ ∈ sc, Late.ARec.Rep w ρ (R ρ)) (b : Bool) (n : Usize) (e0 : Bool)
    (he0 : e0 = true → n.val ≤ sc.length) :
    eval.query.astep.lists.junction_loop0_loop1 heap b n reps e0 true none 0#usize ⦃ x =>
      (x.1 = true ↔ e0 = true ∧ ∀ ρ ∈ sc.take n.val, (R ρ).rep.mayNot b = true) ∧
      (x.1 = true → FlagsInv nodes heap w b R sc n.val x.2.1 x.2.2) ⦄ := by
  unfold eval.query.astep.lists.junction_loop0_loop1
  apply loop.spec_decr_nat
    (measure := fun x : Bool × Bool × Option eval.query.table.Rep × Usize => n.val - x.2.2.2.val)
    (inv := fun x => x.2.2.2.val ≤ n.val ∧
      (x.1 = true ↔ e0 = true ∧ ∀ ρ ∈ sc.take x.2.2.2.val, (R ρ).rep.mayNot b = true) ∧
      (x.1 = true → FlagsInv nodes heap w b R sc x.2.2.2.val x.2.1 x.2.2.1))
  · rintro ⟨e, v, viol, k⟩ ⟨hk, he, hF⟩
    dsimp only at hk he hF ⊢
    unfold eval.query.astep.lists.junction_loop0_loop1.body
    cases het : e with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨?_, fun h => by cases h⟩
      constructor
      · intro h; cases h
      · rintro ⟨h0, hall⟩
        rw [het] at he
        exact absurd (he.mpr ⟨h0, fun ρ hρ => hall ρ (List.take_subset_take_left _ hk hρ)⟩)
          (by simp)
    | true =>
      rw [het] at he hF
      obtain ⟨h0, hall⟩ := he.mp rfl
      obtain ⟨hv, hvn, hvs, hvo⟩ := hF rfl
      by_cases hlt : k < n
      · have hlt' : k.val < n.val := by scalar_tac
        have hks : k.val < sc.length := by have := he0 h0; omega
        obtain ⟨ρ, hρ⟩ : ∃ ρ, sc[k.val]? = some ρ := ⟨_, List.getElem?_eq_getElem hks⟩
        have hρm : ρ ∈ sc := List.mem_of_getElem? hρ
        have hmap : (sc.map fun ρ => (R ρ).rep)[k.val]? = some (R ρ).rep := by simp [hρ]
        obtain ⟨r, hrr, hrA⟩ := Lemma.Link.forall₂_getElem?' hr hmap
        simp only [↓reduceIte, hlt, Lemma.Machine.scan_vec_index_ok _ _ _ hrr, bind_ok]
        obtain ⟨e1, he1, he1v⟩ := spec_imp_exists (may_not_spec hrA b)
        rw [he1, bind_ok]
        obtain ⟨v1, hv1, hv1v⟩ : ∃ v1, (if v = true then eval.query.astep.lists.may_other_value heap b r
            else ok false) = ok v1 ∧ v1 = (v && otherValue b (R ρ).rep) := by
          cases v
          · exact ⟨false, by simp, by simp⟩
          · obtain ⟨y, hy, hyv⟩ := spec_imp_exists (may_other_value_spec hrA b)
            exact ⟨y, by simp [hy], by simp [hyv]⟩
        rw [hv1, bind_ok]
        obtain ⟨mv, hmv, hmvv⟩ := spec_imp_exists (may_violation_spec hrA)
        rw [hmv, bind_ok]
        obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
        have hk1' : k1.val = k.val + 1 := by simpa using hk1v
        have hstep : ∀ viol1 : Option eval.query.table.Rep,
            FlagsInv nodes heap w b R sc (k.val + 1) (v && otherValue b (R ρ).rep) viol1 →
            (k1.val ≤ n.val ∧
              (e1 = true ↔ e0 = true ∧ ∀ ρ ∈ sc.take k1.val, (R ρ).rep.mayNot b = true) ∧
              (e1 = true → FlagsInv nodes heap w b R sc k1.val v1 viol1)) ∧
              n.val - k1.val < n.val - k.val := by
          intro viol1 hF1
          rw [hk1', hv1v]
          refine ⟨⟨by omega, ?_, fun _ => hF1⟩, by omega⟩
          rw [all_take_succ hρ, he1v]
          exact ⟨fun h => ⟨h0, hall, h⟩, fun h => h.2.2⟩
        cases hmvt : mv with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hk1, bind_ok, spec_ok]
          have hnv : ∀ o, ¬ ViolOut w ρ o := by
            rintro o ⟨hm, hnv⟩
            have := (Decide.rep_mayViolation (hE ρ hρm)).mpr ⟨o, hm, hnv⟩
            rw [← hmvv, hmvt] at this
            cases this
          refine hstep viol ⟨?_, ⟨fun h o => ?_, fun r h => ?_, fun r h => ?_⟩⟩
          · rw [all_take_succ hρ, Bool.and_eq_true, hv]
          · rw [vSet_succ hρ]
            rintro (h1 | h1)
            · exact hvn h o h1
            · exact hnv o h1
          · obtain ⟨V, hV, hVe, hVs⟩ := hvs r h
            exact ⟨V, hV, exact_congr (fun o => clo_congr (fun o => by
              rw [vSet_succ hρ]; simp [hnv o]) o) hVe, hVs⟩
          · obtain ⟨o, ho⟩ := hvo r h
            exact ⟨o, (vSet_succ hρ o).mpr (Or.inl ho)⟩
        | true =>
          simp only [↓reduceIte]
          have hmvT : (R ρ).rep.mayViolation = true := by rw [← hmvv, hmvt]
          have hVR := violationRep_exact (hE ρ hρm) hmvT
          have hVo : ∃ o, VSet w sc (k.val + 1) o := by
            obtain ⟨o, hm, hnv⟩ := (Decide.rep_mayViolation (hE ρ hρm)).mp hmvT
            exact ⟨o, (vSet_succ hρ o).mpr (Or.inr ⟨hm, hnv⟩)⟩
          obtain ⟨r1, hr1, hr1v⟩ := spec_imp_exists (violation_rep_spec hrA)
          rw [hr1, bind_ok]
          have hvalues : (v && otherValue b (R ρ).rep) = true ↔
              ∀ x ∈ sc.take (k.val + 1), otherValue b (R x).rep = true := by
            rw [all_take_succ hρ, Bool.and_eq_true, hv]
          cases hviol : viol with
          | none =>
            simp only [bind_ok, hk1, spec_ok]
            refine hstep (some r1) ⟨hvalues, ⟨fun h => absurd h (by simp), fun r h => ?_,
              fun _ _ => hVo⟩⟩
            cases h
            refine ⟨_, hr1v, exact_congr (fun o => clo_congr (fun o => ?_) o) hVR,
              violationRep_size _⟩
            rw [vSet_succ hρ]
            have := hvn hviol o
            tauto
          | some s =>
            obtain ⟨V, hV, hVe, hVs⟩ := hvs s hviol
            have hu : 4294967295 ≤ Usize.max := by scalar_tac
            obtain ⟨j, hj, C, hC, hCe, hCs⟩ := spec_imp_exists (rep_join_exact hw hV hr1v
              (by rw [hVs, violationRep_size]; omega) hVe hVR)
            simp only [hj, bind_ok, hk1, spec_ok]
            refine hstep (some j) ⟨hvalues, ⟨fun h => absurd h (by simp), fun r h => ?_,
              fun _ _ => hVo⟩⟩
            cases h
            refine ⟨C, hC, exact_congr (fun o => clo_congr (fun o => ?_) o) hCe, ?_⟩
            · rw [vSet_succ hρ]; rfl
            · rw [hVs, violationRep_size] at hCs; omega
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hkn : k.val = n.val := by scalar_tac
        rw [hkn] at hall hv hvn hvs hvo
        exact ⟨⟨fun _ => ⟨h0, hall⟩, fun _ => trivial⟩, fun _ => ⟨hv, hvn, hvs, hvo⟩⟩
  · refine ⟨by simp, ?_, fun _ => ⟨?_, fun _ o => ?_, fun r h => absurd h (by simp),
      fun r h => absurd h (by simp)⟩⟩
    · simp
    · simp
    · simp [VSet]

end Lemma.Link.QueryLists
