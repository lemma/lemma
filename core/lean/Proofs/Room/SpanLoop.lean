module
public import Specification.Link.ReasonsSize
public import Proofs.Plan.Pl2Base
public import Proofs.Math.Basic

/-! `plan::room::unit_span_failures`: the loops over the definitions and their members. Given that
`unit_span_fails` decides, for a member by its index, that it is the first with its label, holds
amounts, and its unit vectors fail the room (`SpanFails`), the loops list each failing member once
by its definition and label, which is `Decide.unitSpan`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomSpan

open Classical

/-- The member at the index `i` of `d` is the first with its label, holds amounts, and its unit
vectors fail the room of the Hermite normal form. -/
def SpanFails (P : Program) (A : Annotations) (d i : Nat) : Prop :=
  ∃ D m dim, P.definitions[d]? = some D ∧ D.members[i]? = some m ∧
    D.members.findIdx? (fun y => decide (y.label = m.label)) = some i ∧
    Hnf.amountDim m.ty = some dim ∧
    ¬ Hnf.MemberRoom (Hnf.unitVectors P A d m.label dim) (Hnf.unitTarget P A d m.label dim)

/-- The label of the member at the index `i` of `d`. -/
def labelAt (P : Program) (d i : Nat) : Nat :=
  (((P.definitions[d]?).bind fun D => D.members[i]?).map (·.label)).getD 0

/-- The members of `d`. -/
def memLen (P : Program) (d : Nat) : Nat := (((P.definitions[d]?).map (·.members.length))).getD 0

/-- The failures of the first `n` members of `d`. -/
noncomputable def inner (P : Program) (A : Annotations) (d n : Nat) : List (Nat × Nat) :=
  ((List.range n).filter fun i => decide (SpanFails P A d i)).map fun i => (d, labelAt P d i)

/-- The failures of the first `k` definitions. -/
noncomputable def outer (P : Program) (A : Annotations) (k : Nat) : List (Nat × Nat) :=
  (List.range k).flatMap fun d => inner P A d (memLen P d)

theorem inner_succ (P : Program) (A : Annotations) (d n : Nat) :
    inner P A d (n + 1) =
      inner P A d n ++ (if SpanFails P A d n then [(d, labelAt P d n)] else []) := by
  unfold inner
  rw [List.range_succ, List.filter_append]
  by_cases h : SpanFails P A d n <;> simp [h]

theorem outer_succ (P : Program) (A : Annotations) (k : Nat) :
    outer P A (k + 1) = outer P A k ++ inner P A k (memLen P k) := by
  unfold outer
  rw [List.range_succ, List.flatMap_append]
  simp

theorem inner_length (P : Program) (A : Annotations) (d n : Nat) : (inner P A d n).length ≤ n := by
  unfold inner
  simp only [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem outer_length (P : Program) (A : Annotations) (k : Nat) :
    (outer P A k).length ≤ ((List.range k).map (memLen P)).sum := by
  induction k with
  | zero => simp [outer]
  | succ k ih =>
    rw [outer_succ, List.range_succ]
    simp only [List.length_append, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    have := inner_length P A k (memLen P k)
    omega

theorem sum_le_mul (f : Nat → Nat) (b : Nat) (hf : ∀ d, f d ≤ b) :
    ∀ k, ((List.range k).map f).sum ≤ k * b
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    have := sum_le_mul f b hf k
    have := hf k
    rw [Nat.succ_mul]
    omega

theorem usize_max_64' (hp : Platform64) : Usize.max = 2 ^ 64 - 1 := by
  have : System.Platform.numBits = 64 := hp
  rw [Usize.max_def]
  have hn : Usize.numBits = 64 := by simp [Usize.numBits, UScalarTy.numBits, this]
  rw [hn]

/-- The failures of a representable program fit a `Vec`. -/
theorem outer_room (P : Program) (A : Annotations) (hP : P.Representable) (k : Nat)
    (hk : k ≤ P.definitions.length) : (outer P A k).length < Usize.max := by
  obtain ⟨hplat, -, hcount, -⟩ := hP
  have hm : ∀ d, memLen P d ≤ nameLimit - 1 := by
    intro d
    unfold memLen
    cases hD : P.definitions[d]? with
    | none => simp
    | some D =>
      have := (hcount.2.2.2.1 D (List.mem_of_getElem? hD)).1
      simp only [Option.map_some, Option.getD_some]
      omega
  have h1 := outer_length P A k
  have h2 := sum_le_mul (memLen P) (nameLimit - 1) hm k
  have h3 : k ≤ nameLimit - 1 := by have := hcount.1; omega
  have h4 : k * (nameLimit - 1) ≤ (nameLimit - 1) * (nameLimit - 1) := Nat.mul_le_mul_right _ h3
  have h5 : (nameLimit - 1) * (nameLimit - 1) < Usize.max := by
    rw [usize_max_64' hplat]
    unfold nameLimit
    omega
  omega

/-- The values of a list of pairs of `usize`. -/
def vals (p : Usize × Usize) : Nat × Nat := (p.1.val, p.2.val)

/-- The context of `unit_span_failures`. -/
def spanCtx (rp : ir.program.Program) (ra : ir.annotations.Annotations) (t : eval.context.Tables)
    (req : eval.request.Request) : eval.context.Ctx :=
  { program := rp, annotations := ra, tables := t, request := req }

theorem def_at (rp : ir.program.Program) (P : Program) (hprog : ProgramRep rp P) (d : Nat)
    (hd : d < P.definitions.length) :
    ∃ rd D, rp.definitions.val[d]? = some rd ∧ P.definitions[d]? = some D ∧
      DefRep rp.exprs.nodes.val rd D := by
  obtain ⟨D, hD⟩ : ∃ D, P.definitions[d]? = some D := ⟨_, List.getElem?_eq_getElem hd⟩
  obtain ⟨rd, hrd, hrep⟩ := forall₂_getElem?' hprog.1 hD
  exact ⟨rd, D, hrd, hD, hrep⟩

/-- The loop over the members of `d`. -/
theorem inner_loop_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (hprog : ProgramRep rp P) (hP : P.Representable) (t : eval.context.Tables)
    (req : eval.request.Request) (d : Usize) (hd : d.val < P.definitions.length)
    (hF : ∀ i : Usize, i.val < memLen P d.val →
      plan.room.unit_span_fails (spanCtx rp ra t req) d i ⦃ b =>
        (b = true ↔ SpanFails P A d.val i.val) ⦄)
    (out : alloc.vec.Vec (Usize × Usize)) (hout : out.val.map vals = outer P A d.val) :
    plan.room.unit_span_failures_loop0_loop0 rp.definitions t req rp ra out d 0#usize ⦃ out' =>
      out'.val.map vals = outer P A (d.val + 1) ⦄ := by
  obtain ⟨rd, D, hrd, hD, hdr⟩ := def_at rp P hprog d.val hd
  have hlen : rd.members.val.length = memLen P d.val := by
    unfold memLen; rw [hD]; simpa using hdr.1.length_eq
  unfold plan.room.unit_span_failures_loop0_loop0 plan.room.unit_span_failures_loop0_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × Usize) × Usize) => memLen P d.val - q.2.val)
    (inv := fun q => q.2.val ≤ memLen P d.val ∧
      q.1.val.map vals = outer P A d.val ++ inner P A d.val q.2.val)
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    dsimp only at hj ho ⊢
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    by_cases hjl : j.val < memLen P d.val
    · have hjl' : j < alloc.vec.Vec.len rd.members := (vec_len_lt _ j).mpr (by omega)
      simp only [hjl', ↓reduceIte]
      have hfs := hF j hjl
      have hctx : ({ program := rp, annotations := ra, tables := t, request := req } :
          eval.context.Ctx) = spanCtx rp ra t req := rfl
      rw [hctx]
      step with hfs as ⟨b, hb⟩
      obtain ⟨mm, hmm⟩ : ∃ mm, D.members[j.val]? = some mm :=
        ⟨_, List.getElem?_eq_getElem (by unfold memLen at hjl; rw [hD] at hjl; simpa using hjl)⟩
      obtain ⟨rm, hrm, hmrep⟩ := forall₂_getElem?' hdr.1 hmm
      have hlab : labelAt P d.val j.val = mm.label := by
        unfold labelAt; rw [hD]; simp [hmm]
      have hroomv : o.val.length < Usize.max := by
        have h1 : o.val.length = (outer P A d.val).length + (inner P A d.val j.val).length := by
          have := congrArg List.length ho
          simp only [List.length_map, List.length_append] at this
          exact this
        have h2 := outer_room P A hP (d.val + 1) (by omega)
        have h3 : (inner P A d.val j.val).length ≤ (inner P A d.val (memLen P d.val)).length := by
          unfold inner
          simp only [List.length_map]
          apply List.Sublist.length_le
          apply List.Sublist.filter
          exact (List.range_sublist).mpr (by omega)
        rw [outer_succ] at h2
        simp only [List.length_append] at h2
        omega
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        rw [vec_idx j hrm]
        simp only [bind_ok]
        step with alloc.vec.Vec.push_spec o _ hroomv as ⟨o1, ho1⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [ho1, hj1, List.map_append, ho, inner_succ]
        have hsf : SpanFails P A d.val j.val := hb.mp hbt
        simp only [hsf, ↓reduceIte, List.append_assoc]
        simp [vals, hlab, hmrep.1.1]
      · have hbf : b = false := by simpa using hbt
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [ho, hj1, inner_succ]
        have hsf : ¬ SpanFails P A d.val j.val := fun h => hbt (hb.mpr h)
        simp [hsf]
    · have hjl' : ¬ j < alloc.vec.Vec.len rd.members := by rw [vec_len_lt]; omega
      simp only [hjl', ↓reduceIte, spec_ok]
      have : j.val = memLen P d.val := by omega
      rw [ho, this, outer_succ]
  · exact ⟨by simp, by simpa [inner] using hout⟩

/-- The loop over the definitions. -/
theorem outer_loop_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (hprog : ProgramRep rp P) (hP : P.Representable) (t : eval.context.Tables)
    (req : eval.request.Request)
    (hF : ∀ d i : Usize, d.val < P.definitions.length → i.val < memLen P d.val →
      plan.room.unit_span_fails (spanCtx rp ra t req) d i ⦃ b =>
        (b = true ↔ SpanFails P A d.val i.val) ⦄) :
    plan.room.unit_span_failures_loop0 rp t req rp ra
      (alloc.vec.Vec.new (Usize × Usize)) 0#usize ⦃ out' =>
      out'.val.map vals = outer P A P.definitions.length ⦄ := by
  have hpl : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  unfold plan.room.unit_span_failures_loop0 plan.room.unit_span_failures_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × Usize) × Usize) =>
      P.definitions.length - q.2.val)
    (inv := fun q => q.2.val ≤ P.definitions.length ∧ q.1.val.map vals = outer P A q.2.val)
  · rintro ⟨o, k⟩ ⟨hk, ho⟩
    dsimp only at hk ho ⊢
    by_cases hkl : k.val < P.definitions.length
    · have hkl' : k < alloc.vec.Vec.len rp.definitions := (vec_len_lt _ k).mpr (by omega)
      simp only [hkl', ↓reduceIte]
      step with inner_loop_spec rp ra P A hprog hP t req k hkl (fun i hi => hF k i hkl hi) o ho
        as ⟨o1, ho1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by omega, by rw [ho1, hk1], by omega⟩
    · have hkl' : ¬ k < alloc.vec.Vec.len rp.definitions := by rw [vec_len_lt]; omega
      simp only [hkl', ↓reduceIte, spec_ok]
      have : k.val = P.definitions.length := by omega
      rw [ho, this]
  · exact ⟨by simp, by simp [outer]⟩

theorem find?_iff_findIdx? {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (m : α), xs.find? p = some m ↔ ∃ i, xs.findIdx? p = some i ∧ xs[i]? = some m
  | [], m => by simp
  | x :: xs, m => by
    by_cases hx : p x = true
    · simp only [List.find?_cons, hx, List.findIdx?_cons, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨0, rfl, rfl⟩
      · rintro ⟨i, rfl, h⟩; simpa using h
    · have hx' : p x = false := by simpa using hx
      simp only [List.find?_cons, hx', List.findIdx?_cons, Bool.false_eq_true, ↓reduceIte]
      rw [find?_iff_findIdx? p xs m]
      constructor
      · rintro ⟨i, hi, hm⟩
        exact ⟨i + 1, by simp [hi], by simpa using hm⟩
      · rintro ⟨i, hi, hm⟩
        obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hi
        exact ⟨k, hk, by simpa using hm⟩

/-- A failing member, by its index, is a failing member of `Decide.unitSpan`, by its label. -/
theorem fails_iff (P : Program) (A : Annotations) (d l : Nat) :
    (∃ i, i < memLen P d ∧ SpanFails P A d i ∧ l = labelAt P d i) ↔
      ∃ D m dim, P.definitions[d]? = some D ∧ D.member l = some m ∧
        Hnf.amountDim m.ty = some dim ∧
        ¬ Hnf.MemberRoom (Hnf.unitVectors P A d l dim) (Hnf.unitTarget P A d l dim) := by
  constructor
  · rintro ⟨i, -, ⟨D, m, dim, hD, hm, hidx, hdim, hno⟩, rfl⟩
    have hlab : labelAt P d i = m.label := by unfold labelAt; rw [hD]; simp [hm]
    rw [hlab]
    refine ⟨D, m, dim, hD, ?_, hdim, hno⟩
    exact (find?_iff_findIdx? _ D.members m).mpr ⟨i, hidx, hm⟩
  · rintro ⟨D, m, dim, hD, hm, hdim, hno⟩
    have hl : m.label = l := by simpa using List.find?_some hm
    obtain ⟨i, hidx, hmi⟩ := (find?_iff_findIdx? _ D.members m).mp hm
    have hil : i < D.members.length := (List.getElem?_eq_some_iff.mp hmi).1
    have hlab : labelAt P d i = m.label := by unfold labelAt; rw [hD]; simp [hmi]
    refine ⟨i, by unfold memLen; rw [hD]; simpa using hil, ⟨D, m, dim, hD, hmi, ?_, hdim, ?_⟩,
      by rw [hlab, hl]⟩
    · rw [hl]; exact hidx
    · rw [hl]; exact hno

theorem mem_outer (P : Program) (A : Annotations) (n d l : Nat) :
    (d, l) ∈ outer P A n ↔ d < n ∧ ∃ i, i < memLen P d ∧ SpanFails P A d i ∧ l = labelAt P d i := by
  unfold outer inner
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨d', hd', i, ⟨hi, hs⟩, rfl, rfl⟩
    exact ⟨hd', i, hi, hs, rfl⟩
  · rintro ⟨hd, i, hi, hs, rfl⟩
    exact ⟨d, hd, i, ⟨hi, hs⟩, rfl, rfl⟩

/-- Two failing members of a definition with one label are one member. -/
theorem fails_inj (P : Program) (A : Annotations) (d i j : Nat) (hi : SpanFails P A d i)
    (hj : SpanFails P A d j) (hl : labelAt P d i = labelAt P d j) : i = j := by
  obtain ⟨D, m, -, hD, hm, hidx, -⟩ := hi
  obtain ⟨D', m', -, hD', hm', hidx', -⟩ := hj
  rw [hD] at hD'
  obtain rfl := Option.some.inj hD'
  have h1 : labelAt P d i = m.label := by unfold labelAt; rw [hD]; simp [hm]
  have h2 : labelAt P d j = m'.label := by unfold labelAt; rw [hD]; simp [hm']
  rw [h1, h2] at hl
  rw [hl] at hidx
  rw [hidx] at hidx'
  exact Option.some.inj hidx'

theorem outer_nodup (P : Program) (A : Annotations) (n : Nat) : (outer P A n).Nodup := by
  unfold outer
  rw [List.nodup_flatMap]
  refine ⟨fun d _ => ?_, ?_⟩
  · unfold inner
    refine List.Nodup.map_on (fun i hi j hj hij => ?_) ((List.nodup_range).filter _)
    simp only [List.mem_filter, decide_eq_true_eq] at hi hj
    simp only [Prod.mk.injEq] at hij
    exact fails_inj P A d i j hi.2 hj.2 hij.2
  · refine List.Pairwise.imp (fun {a b} hab => ?_) (List.nodup_range)
    show List.Disjoint (inner P A a (memLen P a)) (inner P A b (memLen P b))
    rw [List.disjoint_iff_ne]
    intro x hx y hy hxy
    unfold inner at hx hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
    simp only [Prod.mk.injEq] at hxy
    exact hab hxy.1

/-- **`unit_span_failures`** lists the failures of `Program.HnfRoom`, given the tables of the
program and that `unit_span_fails` decides `SpanFails`. -/
theorem unitSpan_of_fails (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hin : PlanInputs rp ra P A) (t : eval.context.Tables)
    (ht : eval.context.tables_of rp ra = ok t)
    (hF : ∀ (req : eval.request.Request) (d i : Usize), d.val < P.definitions.length →
      i.val < memLen P d.val →
      plan.room.unit_span_fails (spanCtx rp ra t req) d i ⦃ b =>
        (b = true ↔ SpanFails P A d.val i.val) ⦄) :
    ∃ out, plan.room.unit_span_failures rp ra = .ok out ∧
      (out.val.map fun p => (p.1.val, p.2.val)).Nodup ∧
      ∀ d l, (d, l) ∈ out.val.map (fun p => (p.1.val, p.2.val)) ↔
        ∃ D m dim, P.definitions[d]? = some D ∧ D.member l = some m ∧
          Hnf.amountDim m.ty = some dim ∧
          ¬ Hnf.MemberRoom (Hnf.unitVectors P A d l dim) (Hnf.unitTarget P A d l dim) := by
  unfold plan.room.unit_span_failures
  rw [ht]
  simp only [bind_ok, eval.request.Request.new]
  obtain ⟨out, hout, hv⟩ := Lemma.Proofs.spec_imp_exists
    (outer_loop_spec rp ra P A hin.1 hin.2.2.2.2.1 t _ (hF _))
  refine ⟨out, hout, ?_, fun d l => ?_⟩
  · have : (out.val.map fun p => (p.1.val, p.2.val)) = out.val.map vals := rfl
    rw [this, hv]
    exact outer_nodup P A _
  · have : (out.val.map fun p => (p.1.val, p.2.val)) = out.val.map vals := rfl
    rw [this, hv, mem_outer, ← fails_iff]
    constructor
    · exact fun h => h.2
    · rintro ⟨i, hi, hs, hl⟩
      refine ⟨?_, i, hi, hs, hl⟩
      obtain ⟨D, -, -, hD, -⟩ := hs
      exact (List.getElem?_eq_some_iff.mp hD).1

end Lemma.Link.RoomSpan
