module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q42Shapes

/-! `plan::room::regions`, the first two loops: the shape, the row members and the places of each
definition (`regions_loop0_spec`), and the roots of each definition that the query may meet
(`regions_loop1_spec`, `Room.rootsMet`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) (A : Annotations) (N : Nat)

/-- As many occurrences with one frame as the occurrences of the definition. -/
theorem occ1_length (E : Env) (p : Nat) (D : Definition) :
    ((D.roots A p).flatMap fun x => occO P A N true (rootO E p 1 x)).length =
      (D.occs A p 0).length := by
  unfold Definition.occs
  rw [List.length_flatMap, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro x _
  exact occO_length P A N true (rootO E p 1 x) 0

theorem occ1_some (p : Nat) (D : Definition) (hD : P.definitions[p]? = some D) :
    occ1 P A N p = (D.roots A p).flatMap fun x => occO P A N true (rootO (rootEnv P A N p) p 1 x) := by
  unfold occ1; rw [hD]

/-- What the first loop of `regions` gives each definition. -/
structure Reg0 (sh : List plan.room.Shape) (rw : List (alloc.vec.Vec Usize)) (pl : List U128)
    (k : Nat) : Prop where
  shl : sh.length = k
  rwl : rw.length = k
  pll : pl.length = k
  shape : ∀ p (h : p < k), ShPost (occ1 P A N p) ((sh[p]'(by omega)).apps, (sh[p]'(by omega)).prods)
  rows : ∀ p < k, ∀ g, cntIn (idsAt rw p) g = rowMembers P p g
  places : ∀ p (h : p < k), (pl[p]'(by omega)).val = cl (rootPlaces P A p)

theorem idsAt_push_lt' {β : Type} (xs : List β) (v : β) (p : Nat) (h : p < xs.length) :
    (xs ++ [v])[p]? = xs[p]? := List.getElem?_append_left h

/-- The first loop of `regions`. -/
theorem regions_loop0_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hin : BudgetInputs rp ra P A)
    (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence))
    (hoccs : List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) occs.val P.definitions.zipIdx) :
    plan.room.regions_loop0 occs rp.exprs rp.definitions rp.measures rp.root ra
      (alloc.vec.Vec.len rp.definitions) (alloc.vec.Vec.new plan.room.Shape)
      (alloc.vec.Vec.new (alloc.vec.Vec Usize)) (alloc.vec.Vec.new U128) 0#usize ⦃ r =>
        Reg0 P A N r.1.val r.2.1.val r.2.2.val P.definitions.length ⦄ := by
  have hprog : ProgramRep rp P := hin.1
  have hrep : Walkable P := hin.2.2.2.2.1
  have hn : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  unfold plan.room.regions_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.room.Shape × alloc.vec.Vec (alloc.vec.Vec Usize) ×
      alloc.vec.Vec U128 × Usize) => P.definitions.length - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ P.definitions.length ∧
      Reg0 P A N q.1.val q.2.1.val q.2.2.1.val q.2.2.2.val)
  · rintro ⟨sh, rw, pl, p⟩ ⟨hp, hr⟩
    dsimp only at hp hr ⊢
    unfold plan.room.regions_loop0.body
    by_cases hpn : p < alloc.vec.Vec.len rp.definitions
    · have hpn' : p.val < P.definitions.length := by
        have := alloc.vec.Vec.len_val rp.definitions; scalar_tac
      simp only [hpn, ↓reduceIte]
      have hD : P.definitions[p.val]? = some P.definitions[p.val] := List.getElem?_eq_getElem hpn'
      have hz : P.definitions.zipIdx[p.val]? = some (P.definitions[p.val], p.val) := by simp [hpn']
      obtain ⟨v, hv, hvr⟩ := forall₂_getElem?' hoccs hz
      have hT : ((P.definitions[p.val].roots A p.val).flatMap fun x =>
          occO P A N true (rootO (rootEnv P A N p.val) p.val 1 x)).length ≤ Usize.max := by
        rw [occ1_length, ← hvr.length_eq]
        exact v.property
      step with shape_of_spec rp ra P A N hin p P.definitions[p.val] hD (rootEnv P A N p.val) hT as
        ⟨s, hs⟩
      have hcap : sh.val.length < Usize.max := by
        have := rp.definitions.property; have := hr.shl; scalar_tac
      step with alloc.vec.Vec.push_spec sh s hcap as ⟨sh1, hsh1⟩
      step with row_members_spec rp P hprog p P.definitions[p.val] hD as ⟨rm, hrml, hrmc⟩
      have hcap' : rw.val.length < Usize.max := by
        have := rp.definitions.property; have := hr.rwl; scalar_tac
      step with alloc.vec.Vec.push_spec rw rm hcap' as ⟨rw1, hrw1⟩
      obtain ⟨rd, hrd, hdr⟩ := forall₂_getElem?' hprog.1 hD
      rw [vec_idx p hrd]
      simp only [bind_ok]
      have hml : rd.members.val.length = P.definitions[p.val].members.length := hdr.1.length_eq
      step as ⟨c1, hc1⟩
      have hc1' : c1.val = cl P.definitions[p.val].members.length := by
        have h0 : (alloc.vec.Vec.len rd.members).val = rd.members.val.length := by simp
        have hle := usize_le_cap (alloc.vec.Vec.len rd.members)
        rw [h0, hml] at hle
        rw [hc1, cast_usize_u128, h0, hml, cl_of_le hle]
      obtain ⟨D', hD', hsum, hle⟩ := rows_rust hprog hrep.2.2.1 p.val (by omega)
      step with row_count_spec rp p D' hD' (by rw [hsum]; exact hle) as ⟨rc, hrc⟩
      step as ⟨c2, hc2⟩
      have hc2' : c2.val = cl (rowsAt P p.val) := by
        rw [hc2, cast_usize_u128, hrc, rowsAt_cl P hrep.2.2.1, hsum]
      step with sat_add_cl c1 c2 _ _ hc1' hc2' as ⟨i5, hi5⟩
      rw [slice_at p hv]
      simp only [bind_ok]
      step with applied_of_spec rp ra (alloc.vec.Vec.deref v) (P.definitions[p.val].occs A p.val 0)
        (by rw [deref_val]; exact hvr) as ⟨ap, hap⟩
      step as ⟨c3, hc3⟩
      have hapl : ap.val.length = appsOf P A p.val := by
        unfold appsOf
        rw [hD]
        dsimp only
        rw [show ap.val.length = (ids ap).length by simp [ids], hap, length_filterMap_appOf]
        rfl
      have hc3' : c3.val = cl (appsOf P A p.val) := by
        have h0 : (alloc.vec.Vec.len ap).val = ap.val.length := by simp
        have hle := usize_le_cap (alloc.vec.Vec.len ap)
        rw [h0, hapl] at hle
        rw [hc3, cast_usize_u128, h0, hapl, cl_of_le hle]
      step with sat_add_cl i5 c3 _ _ hi5 hc3' as ⟨i8, hi8⟩
      have hcap'' : pl.val.length < Usize.max := by
        have := rp.definitions.property; have := hr.pll; scalar_tac
      step with alloc.vec.Vec.push_spec pl i8 hcap'' as ⟨pl1, hpl1⟩
      step as ⟨p1, hp1⟩
      refine ⟨by omega, ⟨by rw [hsh1]; simp [hr.shl, hp1], by rw [hrw1]; simp [hr.rwl, hp1],
        by rw [hpl1]; simp [hr.pll, hp1], ?_, ?_, ?_⟩, by omega⟩
      · intro q hq
        by_cases hqp : q < p.val
        · have h1 := hr.shape q hqp
          simp only [hsh1, List.getElem_append_left (by rw [hr.shl]; exact hqp)]
          exact h1
        · have hqe : q = p.val := by rw [hp1] at hq; omega
          subst hqe
          simp only [hsh1, List.getElem_append_right (by rw [hr.shl]), hr.shl, Nat.sub_self,
            List.getElem_cons_zero]
          rw [occ1_some P A N p.val _ hD]
          exact hs
      · intro q hq g
        rw [hrw1]
        by_cases hqp : q < p.val
        · rw [idsAt_push_lt _ _ _ (by rw [hr.rwl]; exact hqp)]
          exact hr.rows q hqp g
        · have hqe : q = p.val := by rw [hp1] at hq; omega
          subst hqe
          have e2 : p.val = rw.val.length := hr.rwl.symm
          conv => lhs; rw [e2]
          rw [idsAt_push_eq]
          exact hrmc g
      · intro q hq
        by_cases hqp : q < p.val
        · have h1 := hr.places q hqp
          simp only [hpl1, List.getElem_append_left (by rw [hr.pll]; exact hqp)]
          exact h1
        · have hqe : q = p.val := by rw [hp1] at hq; omega
          subst hqe
          simp only [hpl1, List.getElem_append_right (by rw [hr.pll]), hr.pll, Nat.sub_self,
            List.getElem_cons_zero]
          rw [hi8]
          unfold rootPlaces
          rw [hD]
          congr 1
          congr 1
          unfold rowsAt
          rw [hD]
          rfl
    · have hpn' : ¬ p.val < P.definitions.length := by
        have := alloc.vec.Vec.len_val rp.definitions; scalar_tac
      simp only [hpn, ↓reduceIte, spec_ok]
      have hpe : p.val = P.definitions.length := by omega
      rw [hpe] at hr
      exact hr
  · refine ⟨by simp, ⟨by simp, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new],
      fun q hq => by simp at hq, fun q hq => by simp at hq, fun q hq => by simp at hq⟩⟩

/-- The roots of `dd` met, before the factor `Cm`. -/
noncomputable def metAt (P : Program) (A : Annotations) (N dd : Nat) : Nat :=
  ((List.range P.definitions.length).map fun p => P.framesOf A N p * rowMembers P p dd).sum

theorem rootsMet_eq (dd : Nat) : rootsMet P A N dd = Cm * metAt P A N dd := by
  unfold rootsMet metAt
  rw [Lemma.Link.zipIdx_map_range P.definitions (fun _ q => P.framesOf A N q * rowMembers P q dd) 0]
  congr 2
  apply List.map_congr_left
  intro q hq
  have : q < P.definitions.length := List.mem_range.mp hq
  simp [List.getElem?_eq_getElem this]

/-- The second loop of `regions`: the roots met of each definition. -/
theorem regions_loop1_spec (frames : Slice U128)
    (hfr : VRep frames.val P.definitions.length (P.framesOf A N))
    (rw : alloc.vec.Vec (alloc.vec.Vec Usize)) (hrw : rw.val.length = P.definitions.length)
    (hrows : ∀ p < P.definitions.length, ∀ g, cntIn (idsAt rw.val p) g = rowMembers P p g)
    (n : Usize) (hn : n.val = P.definitions.length)
    (z : alloc.vec.Vec U128) (hz : VRep z.val P.definitions.length fun _ => 0) :
    plan.room.regions_loop1 frames n rw z 0#usize ⦃ r =>
      VRep r.val P.definitions.length (metAt P A N) ⦄ := by
  unfold plan.room.regions_loop1
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec U128 × Usize) =>
      P.definitions.length - q.2.val)
    (inv := fun q => q.2.val ≤ P.definitions.length ∧
      VRep q.1.val P.definitions.length fun g =>
        ((List.range q.2.val).map fun p => P.framesOf A N p * rowMembers P p g).sum)
  · rintro ⟨met, p⟩ ⟨hp, hm⟩
    dsimp only at hp hm ⊢
    unfold plan.room.regions_loop1.body
    by_cases hpn : p < n
    · have hpn' : p.val < P.definitions.length := by scalar_tac
      simp only [hpn, ↓reduceIte, deref_mut_eq, bind_ok]
      have hrp : rw.val[p.val]? = some rw.val[p.val] := List.getElem?_eq_getElem (by omega)
      simp only [alloc.vec.Vec.index_slice_index]
      rw [vec_idx p hrp]
      simp only [bind_ok]
      have hfl : p.val < frames.val.length := by rw [hfr.1]; exact hpn'
      rw [slice_at p (List.getElem?_eq_getElem hfl)]
      simp only [bind_ok]
      step with put_add_all_spec (alloc.vec.Vec.deref rw.val[p.val]) met.slice
        P.definitions.length _ hm frames.val[p.val] (P.framesOf A N p.val) (hfr.2 _ hfl) as
        ⟨s2, hs2⟩
      step as ⟨p1, hp1⟩
      refine ⟨by omega, ?_, by omega⟩
      refine VRep_congr hs2 fun g _ => ?_
      rw [hp1, sum_range_succ']
      congr 1
      have hidq : idsAt rw.val p.val = ids rw.val[p.val] := by simp [idsAt, hrp]
      have := hrows p.val hpn' g
      rw [hidq] at this
      unfold cntIn at this
      rw [← filter_ids_length] at this
      simp only [alloc.vec.Vec.deref, Slice.from_val]
      rw [this, Nat.mul_comm]
    · have hpn' : ¬ p.val < P.definitions.length := by scalar_tac
      simp only [hpn, ↓reduceIte, spec_ok]
      have hpe : p.val = P.definitions.length := by omega
      rw [hpe] at hm
      exact hm
  · exact ⟨by simp, VRep_congr hz fun g _ => by simp⟩

end Lemma.Link.RoomQ
