module
public import Proofs.Query.DirectKeyOps

public import Proofs.Query.RustLists1Base
public import Proofs.Query.WorldRepMono

/-! A junction remembers whether a violation is possible and whether one can contain
a missing source. These two flags determine the exact closure of all the violations. -/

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
    Lemma.Link.QueryLists.directJoinRep g r ⦃ g' => ∃ C, GatheredRep nodes heap g' C rs true ∧
      Exact (Clo (Union T X)) C ∧ C.size ≤ A.size + B.size ⦄ := by
  unfold Lemma.Link.QueryLists.directJoinRep
  obtain ⟨j, hj, C, hC, hCs⟩ := spec_imp_exists (rep_join_spec_wf hw hg.1 hr hroom)
  have call := Lemma.Link.QueryTable.direct_copy_result
    (call := eval.query.table.Rep.try_join Lemma.Link.QueryTable.directIds g.rep r ()) hj
  simp only [eval.query.astep.Gathered.try_join_rep,call,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied,spec_ok]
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

def violationFlags (w : Late.World) (sc : List Place) (k : Nat) (possible present : Bool) : Prop :=
  (possible = true ↔ ∃ o, VSet w sc k o) ∧
  (possible = false → present = false) ∧
  (possible = true → Exact (Clo (VSet w sc k))
    (if present then topR else .plain true AParts.empty))

theorem violationFlags.zero (w : Late.World) (sc : List Place) :
    violationFlags w sc 0 false false := by simp [violationFlags, VSet]

theorem violationFlags.next {w : Late.World} {sc : List Place} {k : Nat} {ρ : Place}
    {possible present : Bool} {a : ARec} (h : violationFlags w sc k possible present)
    (hρ : sc[k]? = some ρ) (hr : Late.ARec.Rep w ρ a) :
    violationFlags w sc (k + 1) (possible || a.rep.mayViolation) (present || a.rep.isTop) := by
  have step : ∀ o, VSet w sc (k + 1) o ↔ VSet w sc k o ∨ ViolOut w ρ o := vSet_succ hρ
  have hv : a.rep.mayViolation = true ↔ ∃ o, ViolOut w ρ o := Decide.rep_mayViolation hr
  refine ⟨?_, ?_, ?_⟩
  · simp only [Bool.or_eq_true, h.1, hv, step, exists_or]
  · intro hn
    obtain ⟨hp,ha⟩ := Bool.or_eq_false_iff.mp hn
    rw [h.2.1 hp, Bool.false_or]
    cases he : a.rep <;> simp [he, ARep.isTop, ARep.mayViolation] at ha ⊢
  · intro ht
    cases hm : a.rep.mayViolation with
    | false =>
      have hn : ∀ o, ¬ ViolOut w ρ o := fun o ho => by
        have := hv.mpr ⟨o, ho⟩
        simp [hm] at this
      have ha : a.rep.isTop = false := by
        cases he : a.rep <;> simp [he, ARep.isTop, ARep.mayViolation] at hm ⊢
      rw [ha, Bool.or_false]
      exact exact_congr (fun o => clo_congr (fun u => by simp [step, hn]) o)
        (h.2.2 (by simpa [hm] using ht))
    | true =>
      have ha := violationRep_exact hr hm
      cases hp : possible with
      | false =>
        have hn : ∀ o, ¬ VSet w sc k o := fun o ho => by
          have := h.1.mpr ⟨o,ho⟩
          simp [hp] at this
        rw [h.2.1 hp, Bool.false_or]
        exact exact_congr (fun o => clo_congr (fun u => by simp [step, hn]) o) ha
      | true =>
        have hj := join_rule (h.2.2 hp) ha
        have eq : ARep.join eqvV (if present then topR else .plain true AParts.empty)
            (if a.rep.isTop then topR else .plain true AParts.empty) =
            (if present || a.rep.isTop then topR else .plain true AParts.empty) := by
          cases present <;> cases a.rep.isTop <;> rfl
        rw [eq] at hj
        exact exact_congr (fun o => (clo_congr step o).symm) hj

structure JunctionFlags (w : Late.World) (b : Bool) (R : Place → ARec) (sc : List Place)
    (n m k : Nat) (hit every values violation present : Bool) : Prop where
  reached : hit = ((sc.map fun ρ => (R ρ).rep).take k).any (·.mayBool b)
  through : every = true ↔ m = n ∧ ∀ ρ ∈ sc.take k, (R ρ).rep.mayNot b = true
  other : values = true ↔ ∀ ρ ∈ sc.take k, otherValue b (R ρ).rep = true
  causes : violationFlags w sc k violation present

theorem JunctionFlags.start (w : Late.World) (b : Bool) (R : Place → ARec) (sc : List Place)
    (n m : Nat) : JunctionFlags w b R sc n m 0 false (decide (m = n)) true false false :=
  ⟨by simp, by simp, by simp, violationFlags.zero _ _⟩

theorem JunctionFlags.next {w : Late.World} {b : Bool} {R : Place → ARec} {sc : List Place}
    {n m k : Nat} {hit every values violation present : Bool} {ρ : Place}
    (h : JunctionFlags w b R sc n m k hit every values violation present)
    (hρ : sc[k]? = some ρ) (hr : Late.ARec.Rep w ρ (R ρ)) :
    JunctionFlags w b R sc n m (k + 1) (hit || (R ρ).rep.mayBool b)
      (every && (R ρ).rep.mayNot b) (values && otherValue b (R ρ).rep)
      (violation || (R ρ).rep.mayViolation) (present || (R ρ).rep.isTop) := by
  refine ⟨?_, ?_, ?_, h.causes.next hρ hr⟩
  · have ha : (sc.map fun x => (R x).rep)[k]? = some (R ρ).rep := by
      rw [List.getElem?_map, hρ]; rfl
    rw [any_take_succ ha, h.reached]
  · rw [Bool.and_eq_true, h.through, all_take_succ hρ, and_assoc]
  · rw [Bool.and_eq_true, h.other, all_take_succ hρ]

end Lemma.Link.QueryLists
