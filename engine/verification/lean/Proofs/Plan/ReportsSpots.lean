module
public import Specification.Link.Plan
public import Proofs.Plan.Pl2Base
public import Proofs.Plan.PremisesBasic
public import Proofs.Plan.MeasuresLookupBase
public import Proofs.Plan.ReportsSpotsLean

/-! `plan::spots`: the members by first label and the sizes by measure and name. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

theorem findIdx?_rel {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {p : α → Bool} {q : β → Bool} (hpq : ∀ a b, R a b → p a = q b) :
    l.findIdx? p = m.findIdx? q := by
  induction h with
  | nil => rfl
  | cons hr _ ih => rw [List.findIdx?_cons, List.findIdx?_cons, hpq _ _ hr, ih]

/-- `is_first_member`: the member at `m` is the first with its label. -/
theorem is_first_member_spec (rp : ir.program.Program) (d m : Usize)
    (rd : ir.program.Definition) (D : Definition) (mm : MemberDecl) (rm : ir.program.Member)
    (hrd : rp.definitions.val[d.val]? = some rd) (hdr : DefRep rp.exprs.nodes.val rd D)
    (hrm : rd.members.val[m.val]? = some rm)
    (hrep : MemberRep rp.exprs.nodes.val rm mm) :
    plan.is_first_member rp d m ⦃ r =>
      r = true ↔ D.members.findIdx? (fun y => decide (y.label = mm.label)) = some m.val ⦄ := by
  unfold plan.is_first_member
  simp only [alloc.vec.Vec.index_slice_index]
  rw [vec_idx d hrd]
  simp only [bind_ok]
  rw [vec_idx m hrm]
  simp only [bind_ok]
  step with Meas.find_member_spec rd rm.label as ⟨o, ho⟩
  have hrel := findIdx?_rel hdr.1 (p := fun x => decide (x.label = rm.label))
    (q := fun y => decide (y.label = mm.label)) (fun a b hab => by
      have h1 := hab.1.1
      have h2 := hrep.1.1
      simp only [decide_eq_decide]
      constructor
      · intro h; rw [← h1, h]; exact h2
      · intro h; exact UScalar.eq_of_val_eq (by rw [h1, h, h2]))
  rw [hrel] at ho
  cases o with
  | none => simp only [spec_ok]; rw [← ho]; simp
  | some k =>
    simp only [spec_ok, decide_eq_true_eq]
    simp only [Option.map_some] at ho
    rw [← ho]
    exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq (Option.some.inj h)⟩

/-- The loop over the members of a definition. -/
theorem member_spots_spec (rp : ir.program.Program) (d : Usize) (dl : Nat)
    (rd : ir.program.Definition) (D : Definition) (hd : NatRep d dl)
    (hrd : rp.definitions.val[d.val]? = some rd) (hdr : DefRep rp.exprs.nodes.val rd D)
    (out : alloc.vec.Vec plan.reports.Spot) (L0 : List Spot)
    (hout : List.Forall₂ SpotRep out.val L0)
    (hb : L0.length + D.members.length ≤ Usize.max) :
    plan.member_spots_loop rp d out 0#usize ⦃ r =>
      List.Forall₂ SpotRep r.val (L0 ++ memberSpotsL dl D D.members.length) ⦄ := by
  unfold plan.member_spots_loop plan.member_spots_loop.body
  have hmlen : rd.members.val.length = D.members.length := hdr.1.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.reports.Spot × Usize) => D.members.length - q.2.val)
    (inv := fun q => q.2.val ≤ D.members.length ∧
      List.Forall₂ SpotRep q.1.val (L0 ++ memberSpotsL dl D q.2.val))
  · rintro ⟨cur, m⟩ ⟨hm, hcur⟩
    simp only at hm hcur ⊢
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    by_cases hlt : m < alloc.vec.Vec.len rd.members
    · simp only [hlt, ↓reduceIte]
      have hm' : m.val < D.members.length := by
        have := (vec_len_lt rd.members m).mp hlt; omega
      obtain ⟨mm, hmm⟩ : ∃ mm, D.members[m.val]? = some mm := ⟨D.members[m.val], by simp [hm']⟩
      obtain ⟨rm, hrm, hrep⟩ := PremMember_of_rep hdr hmm
      step with is_first_member_spec rp d m rd D mm rm hrd hdr hrm hrep as ⟨b, hbb⟩
      have hlen : cur.val.length ≤ L0.length + m.val := by
        rw [hcur.length_eq]
        have : (memberSpotsL dl D m.val).length ≤ m.val := by
          unfold memberSpotsL
          exact (List.length_filterMap_le _ _).trans (by simp)
        simp; omega
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        rw [vec_idx m hrm]
        simp only [bind_ok]
        have hpush : cur.val.length < Usize.max := by omega
        step with alloc.vec.Vec.push_spec cur
          (plan.reports.Spot.Member d rm.label) hpush as ⟨cur1, hcur1⟩
        step as ⟨m1, hm1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hcur1, hm1, memberSpotsL_succ]
        have hstep : memberStep dl D m.val = some (Spot.member dl mm.label) := by
          unfold memberStep
          rw [hmm]
          simp only [Option.bind_some]
          have := hbb.mp hbt
          simp [this]
        rw [hstep, ← List.append_assoc]
        exact List.rel_append hcur (List.Forall₂.cons ⟨hd, hrep.1⟩ List.Forall₂.nil)
      · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
        step as ⟨m1, hm1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hm1, memberSpotsL_succ]
        have hstep : memberStep dl D m.val = none := by
          unfold memberStep
          rw [hmm]
          simp only [Option.bind_some]
          have h2 : ¬ D.members.findIdx? (fun y => decide (y.label = mm.label)) = some m.val :=
            fun h => hbt (hbb.mpr h)
          simp [h2]
        rw [hstep]
        simpa using hcur
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : m.val = D.members.length := by
        have : ¬ m.val < rd.members.val.length := fun h => hlt ((vec_len_lt rd.members m).mpr h)
        omega
      rw [this] at hcur
      exact hcur
  · exact ⟨by simp, by simpa [memberSpotsL] using hout⟩

theorem rep_natrep_eq {a b : Usize} {x y : Nat} (ha : NatRep a x) (hb : NatRep b y) :
    a = b ↔ x = y := by
  constructor
  · rintro rfl; rw [← ha.1, ← hb.1]
  · intro h; exact UScalar.eq_of_val_eq (by rw [ha.1, hb.1]; exact h)

/-- A pair of measure and name of the Rust stands for one of the Lean. -/
def PairRep (a : Usize × Usize) (b : Nat × Nat) : Prop := NatRep a.1 b.1 ∧ NatRep a.2 b.2

/-- `seen_size`. -/
theorem seen_size_spec (seen : Slice (Usize × Usize)) (S : List (Nat × Nat))
    (hS : List.Forall₂ PairRep seen.val S) (m u : Usize) (ml ul : Nat)
    (hm : NatRep m ml) (hu : NatRep u ul) :
    plan.seen_size seen m u ⦃ r => r = true ↔ (ml, ul) ∈ S ⦄ := by
  unfold plan.seen_size plan.seen_size_loop plan.seen_size_loop.body
  have hlen : seen.val.length = S.length := hS.length_eq
  apply loop.spec_decr_nat
    (measure := fun (k : Usize) => S.length - k.val)
    (inv := fun k => k.val ≤ S.length ∧ (ml, ul) ∉ S.take k.val)
  · intro k ⟨hk, hinv⟩
    simp only at hk hinv ⊢
    by_cases hlt : k < Slice.len seen
    · simp only [hlt, ↓reduceIte]
      have hk' : k.val < S.length := by
        have := (slice_len_lt seen k).mp hlt; omega
      obtain ⟨p, hp⟩ : ∃ p, S[k.val]? = some p := ⟨S[k.val], by simp [hk']⟩
      obtain ⟨⟨q1, q2⟩, hq, hqr⟩ := forall₂_getElem?' hS hp
      rw [slice_at k hq]
      simp only [bind_ok]
      have e1 := rep_natrep_eq hqr.1 hm
      have e2 := rep_natrep_eq hqr.2 hu
      have hmem : S.take (k.val + 1) = S.take k.val ++ [p] := by
        rw [List.take_add_one, hp]; simp
      change (if q1 = m then _ else _ : Result _) ⦃ _ ⦄
      by_cases h1 : q1 = m
      · simp only [h1, ↓reduceIte]
        by_cases h2 : q2 = u
        · simp only [h2, ↓reduceIte, spec_ok]
          have hp1 : p.1 = ml := e1.mp h1
          have hp2 : p.2 = ul := e2.mp h2
          have hpe : p = (ml, ul) := Prod.ext hp1 hp2
          exact ⟨fun _ => List.mem_of_getElem? (hpe ▸ hp), fun _ => trivial⟩
        · simp only [h2, ↓reduceIte]
          step as ⟨k1, hk1⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hk1, hmem]
          simp only [List.mem_append, List.mem_singleton, not_or]
          refine ⟨hinv, fun h => h2 (e2.mpr ?_)⟩
          rw [← h]
      · simp only [h1, ↓reduceIte]
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hk1, hmem]
        simp only [List.mem_append, List.mem_singleton, not_or]
        refine ⟨hinv, fun h => h1 (e1.mpr ?_)⟩
        rw [← h]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : k.val = S.length := by
        have : ¬ k.val < seen.val.length := fun h => hlt ((slice_len_lt seen k).mpr h)
        omega
      rw [this, List.take_length] at hinv
      exact ⟨fun h => absurd h (by simp), fun h => absurd h hinv⟩
  · exact ⟨by simp, by simp⟩

/-- The spots of the sizes of some pairs of measure and name. -/
def sizeSpotsOf (dl : Nat) (S : List (Nat × Nat)) : List Spot :=
  S.map fun p => Spot.size dl p.1 p.2

/-- The loop over the units of one table. -/
theorem size_spots_rows_spec (rp : ir.program.Program) (d t : Usize) (dl : Nat)
    (rd : ir.program.Definition) (rt : ir.program.Table) (tl : Table) (hd : NatRep d dl)
    (hrd : rp.definitions.val[d.val]? = some rd) (hrt : rd.tables.val[t.val]? = some rt)
    (hrep : TableRep rp.exprs.nodes.val rt tl)
    (out : alloc.vec.Vec plan.reports.Spot) (seen : alloc.vec.Vec (Usize × Usize))
    (L0 : List Spot) (S : List (Nat × Nat))
    (hout : List.Forall₂ SpotRep out.val (L0 ++ sizeSpotsOf dl S))
    (hseen : List.Forall₂ PairRep seen.val S)
    (hb : L0.length + S.length + tl.rows.length ≤ Usize.max) :
    plan.size_spots_loop0_loop0 rp.definitions d out seen t 0#usize ⦃ r =>
      List.Forall₂ PairRep r.2.val ((tablePairs tl).foldl ddStep S) ∧
      List.Forall₂ SpotRep r.1.val (L0 ++ sizeSpotsOf dl ((tablePairs tl).foldl ddStep S)) ⦄ := by
  unfold plan.size_spots_loop0_loop0 plan.size_spots_loop0_loop0.body
  have hrlen : rt.rows.val.length = tl.rows.length := hrep.2.length_eq
  have hpl : (tablePairs tl).length = tl.rows.length := by simp [tablePairs]
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.reports.Spot × alloc.vec.Vec (Usize × Usize) × Usize) =>
      tl.rows.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ tl.rows.length ∧
      List.Forall₂ PairRep q.2.1.val (((tablePairs tl).take q.2.2.val).foldl ddStep S) ∧
      List.Forall₂ SpotRep q.1.val
        (L0 ++ sizeSpotsOf dl (((tablePairs tl).take q.2.2.val).foldl ddStep S)))
  · rintro ⟨cur, sn, r⟩ ⟨hr, hsn, hcur⟩
    simp only at hr hsn hcur ⊢
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    rw [vec_idx t hrt]
    simp only [bind_ok]
    by_cases hlt : r < alloc.vec.Vec.len rt.rows
    · simp only [hlt, ↓reduceIte]
      have hr' : r.val < tl.rows.length := by
        have := (vec_len_lt rt.rows r).mp hlt; omega
      obtain ⟨ur, hur⟩ : ∃ ur, tl.rows[r.val]? = some ur := ⟨tl.rows[r.val], by simp [hr']⟩
      obtain ⟨rr, hrr, hrrep⟩ := PremRow_of_rep hrep hur
      rw [vec_idx r hrr]
      simp only [bind_ok]
      obtain ⟨x, hx⟩ : ∃ x, (tablePairs tl)[r.val]? = some x :=
        ⟨(tablePairs tl)[r.val]'(by omega), by simp [hpl, hr']⟩
      have hxv : x = (tl.measure, ur.name) := by
        simp [tablePairs, hur] at hx; exact hx.symm
      set Sf := ((tablePairs tl).take r.val).foldl ddStep S with hSf
      have hsnl : sn.val.length = Sf.length := hsn.length_eq
      have hSfl : Sf.length ≤ S.length + r.val := by
        have h1 : Sf.length ≤ S.length + ((tablePairs tl).take r.val).length :=
          ddFold_length_le _ _
        have h2 : ((tablePairs tl).take r.val).length ≤ r.val := by simp
        omega
      have hstep : ((tablePairs tl).take (r.val + 1)).foldl ddStep S = ddStep Sf x := by
        rw [List.take_add_one, hx, hSf]
        simp [List.foldl_append]
      step with seen_size_spec (alloc.vec.Vec.deref sn) Sf (by simpa using hsn) rt.measure rr.name
        tl.measure ur.name hrep.1 hrrep.1 as ⟨b, hb2⟩
      have hxmem : (tl.measure, ur.name) ∈ Sf ↔ b = true := hb2.symm
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        step as ⟨r1, hr1⟩
        have hmem : x ∈ Sf := by rw [hxv]; exact hxmem.mpr hbt
        have hnew : ((tablePairs tl).take r1.val).foldl ddStep S = Sf := by
          rw [hr1, hstep]; unfold ddStep; simp only [hmem, ↓reduceIte]
        rw [hnew]
        exact ⟨by omega, hsn, hcur, by omega⟩
      · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
        have hnm : x ∉ Sf := by rw [hxv]; exact fun h => hbt (hxmem.mp h)
        have hp1 : sn.val.length < Usize.max := by omega
        have hp2 : cur.val.length < Usize.max := by
          have := hcur.length_eq
          simp only [List.length_append, sizeSpotsOf, List.length_map] at this
          omega
        step with alloc.vec.Vec.push_spec sn (rt.measure, rr.name) hp1 as ⟨sn1, hsn1⟩
        step with alloc.vec.Vec.push_spec cur (plan.reports.Spot.Size d rt.measure rr.name) hp2
          as ⟨cur1, hcur1⟩
        step as ⟨r1, hr1⟩
        have hnew : ((tablePairs tl).take r1.val).foldl ddStep S = Sf ++ [x] := by
          rw [hr1, hstep]; unfold ddStep; simp only [hnm, ↓reduceIte]
        rw [hnew]
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [hsn1]
          refine List.rel_append hsn (List.Forall₂.cons ?_ List.Forall₂.nil)
          rw [hxv]; exact ⟨hrep.1, hrrep.1⟩
        · rw [hcur1]
          have : L0 ++ sizeSpotsOf dl (Sf ++ [x]) =
              (L0 ++ sizeSpotsOf dl Sf) ++ [Spot.size dl x.1 x.2] := by
            simp [sizeSpotsOf]
          rw [this]
          refine List.rel_append hcur (List.Forall₂.cons ?_ List.Forall₂.nil)
          rw [hxv]; exact ⟨hd, hrep.1, hrrep.1⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : r.val = tl.rows.length := by
        have : ¬ r.val < rt.rows.val.length := fun h => hlt ((vec_len_lt rt.rows r).mpr h)
        omega
      rw [this] at hsn hcur
      have h2 : (tablePairs tl).take tl.rows.length = tablePairs tl := by
        rw [← hpl]; exact List.take_length
      rw [h2] at hsn hcur
      exact ⟨hsn, hcur⟩
  · exact ⟨by simp, by simpa using hseen, by simpa using hout⟩

/-- The loop over the tables of a definition. -/
theorem size_spots_tables_spec (rp : ir.program.Program) (d : Usize) (dl : Nat)
    (rd : ir.program.Definition) (D : Definition) (hd : NatRep d dl)
    (hrd : rp.definitions.val[d.val]? = some rd) (hdr : DefRep rp.exprs.nodes.val rd D)
    (out : alloc.vec.Vec plan.reports.Spot) (seen : alloc.vec.Vec (Usize × Usize))
    (L0 : List Spot) (S0 : List (Nat × Nat))
    (hout : List.Forall₂ SpotRep out.val (L0 ++ sizeSpotsOf dl S0))
    (hseen : List.Forall₂ PairRep seen.val S0)
    (hb : L0.length + S0.length + (D.tables.flatMap tablePairs).length ≤ Usize.max) :
    plan.size_spots_loop0 rp d out seen 0#usize ⦃ r =>
      List.Forall₂ SpotRep r.val
        (L0 ++ sizeSpotsOf dl ((D.tables.flatMap tablePairs).foldl ddStep S0)) ⦄ := by
  unfold plan.size_spots_loop0 plan.size_spots_loop0.body
  have htlen : rd.tables.val.length = D.tables.length := hdr.2.2.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.reports.Spot × alloc.vec.Vec (Usize × Usize) × Usize) =>
      D.tables.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ D.tables.length ∧
      List.Forall₂ PairRep q.2.1.val (((D.tables.take q.2.2.val).flatMap tablePairs).foldl ddStep S0) ∧
      List.Forall₂ SpotRep q.1.val
        (L0 ++ sizeSpotsOf dl (((D.tables.take q.2.2.val).flatMap tablePairs).foldl ddStep S0)))
  · rintro ⟨cur, sn, t⟩ ⟨ht, hsn, hcur⟩
    simp only at ht hsn hcur ⊢
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    by_cases hlt : t < alloc.vec.Vec.len rd.tables
    · simp only [hlt, ↓reduceIte]
      have ht' : t.val < D.tables.length := by
        have := (vec_len_lt rd.tables t).mp hlt; omega
      obtain ⟨tl, htl⟩ : ∃ tl, D.tables[t.val]? = some tl := ⟨D.tables[t.val], by simp [ht']⟩
      obtain ⟨rt, hrt, hrep⟩ := PremTable_of_rep hdr htl
      set Sf := ((D.tables.take t.val).flatMap tablePairs).foldl ddStep S0 with hSf
      have hsub : (D.tables.take (t.val + 1)).flatMap tablePairs =
          (D.tables.take t.val).flatMap tablePairs ++ tablePairs tl := by
        rw [List.take_add_one, htl]; simp [List.flatMap_append]
      have hlenT : ((D.tables.take (t.val + 1)).flatMap tablePairs).length ≤
          (D.tables.flatMap tablePairs).length := by
        have h := congrArg (fun l => (l.flatMap tablePairs).length)
          (List.take_append_drop (t.val + 1) D.tables)
        simp only [List.flatMap_append, List.length_append] at h
        omega
      rw [hsub, List.length_append] at hlenT
      have hSfl : Sf.length ≤ S0.length + ((D.tables.take t.val).flatMap tablePairs).length :=
        ddFold_length_le _ _
      have hpl : (tablePairs tl).length = tl.rows.length := by simp [tablePairs]
      step with size_spots_rows_spec rp d t dl rd rt tl hd hrd hrt hrep cur sn L0 Sf hcur hsn
        (by omega) as ⟨o2, s2, hres1, hres2⟩
      step as ⟨t1, ht1⟩
      have hnew : (((D.tables.take t1.val).flatMap tablePairs).foldl ddStep S0) =
          (tablePairs tl).foldl ddStep Sf := by
        rw [ht1, hsub, hSf, List.foldl_append]
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hnew]; exact hres1
      · rw [hnew]; exact hres2
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : t.val = D.tables.length := by
        have : ¬ t.val < rd.tables.val.length := fun h => hlt ((vec_len_lt rd.tables t).mpr h)
        omega
      rw [this, List.take_length] at hcur
      exact hcur
  · exact ⟨by simp, by simpa using hseen, by simpa using hout⟩

end Lemma.Link
