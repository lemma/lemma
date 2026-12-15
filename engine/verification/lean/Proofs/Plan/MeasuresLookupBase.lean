module
public import Proofs.Plan.MeasuresBase

/-! Lists and lookups of `engine/src/core/plan/measures.rs`: the first index of a list that has a
property, the loops that find it, and `find_member`, `find_size` (package PM-A). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

/-! ## Lists -/

theorem vindex_eq {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val] := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, List.getElem?_eq_getElem h]

theorem firstSome_findIdx {β : Type} (l : List β) (p : β → Bool) (G : Nat → Option Nat)
    (hG : ∀ j, G j = (l[j]?).bind fun x => if p x = true then some j else none) (r : Option Nat)
    (hr : FirstSome G 0 l.length r) : r = l.findIdx? p := by
  rcases hr with ⟨rfl, hnone⟩ | ⟨j, v, -, hj, hGj, rfl, hbef⟩
  · symm
    rw [List.findIdx?_eq_none_iff]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have := hnone j (Nat.zero_le _) hj
    rw [hG, List.getElem?_eq_getElem hj] at this
    by_contra hc
    simp [hc] at this
  · rw [hG, List.getElem?_eq_getElem hj] at hGj
    have hp : p l[j] = true := by
      by_contra hc
      simp [hc] at hGj
    have hv : v = j := by simp [hp] at hGj; exact hGj.symm
    subst hv
    symm
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hj, hp, fun j' hj' => ?_⟩
    have := hbef j' (Nat.zero_le _) hj'
    rw [hG, List.getElem?_eq_getElem (by omega)] at this
    intro hc
    simp [hc] at this

theorem firstSome_find {β κ : Type} (l : List β) (p : β → Bool) (g : β → κ) (G : Nat → Option κ)
    (hG : ∀ j, G j = (l[j]?).bind fun x => if p x = true then some (g x) else none) (r : Option κ)
    (hr : FirstSome G 0 l.length r) : r = (l.find? p).map g := by
  rcases hr with ⟨rfl, hnone⟩ | ⟨j, v, -, hj, hGj, rfl, hbef⟩
  · have hf : l.find? p = none := by
      rw [List.find?_eq_none]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have := hnone j (Nat.zero_le _) hj
      rw [hG, List.getElem?_eq_getElem hj] at this
      by_contra hc
      simp [hc] at this
    rw [hf]; rfl
  · rw [hG, List.getElem?_eq_getElem hj] at hGj
    have hp : p l[j] = true := by
      by_contra hc
      simp [hc] at hGj
    have hv : v = g l[j] := by simp [hp] at hGj; exact hGj.symm
    subst hv
    have : l.find? p = some l[j] := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨hp, j, hj, rfl, fun j' hj' => ?_⟩
      have := hbef j' (Nat.zero_le _) hj'
      rw [hG, List.getElem?_eq_getElem (by omega)] at this
      cases hc : p l[j'] <;> simp [hc] at this ⊢
    rw [this]; rfl

/-! ## `find_member` -/

theorem find_member_spec (d : ir.program.Definition) (label : Usize) :
    plan.measures.find_member d label ⦃ r =>
      r.map (·.val) = d.members.val.findIdx? (fun m => decide (m.label = label)) ⦄ := by
  unfold plan.measures.find_member plan.measures.find_member_loop
  have hn : d.members.val.length ≤ Usize.max := d.members.property
  have h := scan_find_spec (n := d.members.val.length) hn (fun o => o) (fun (x : Usize) => x.val)
    (fun found i => plan.measures.find_member_loop.body d label found i)
    (fun i => do
      let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Member)
        d.members i
      if m.label = label then ok (some i) else ok none)
    (fun j => (d.members.val[j]?).bind fun m => if decide (m.label = label) = true then some j else none)
    ?_ ?_ none 0#usize (by simp)
  · refine spec_mono h ?_
    rintro r ⟨o, rfl, -, h2⟩
    exact (firstSome_findIdx _ _ _ (fun j => rfl) _ (h2 rfl)).symm ▸ rfl
  · intro found i hi
    unfold plan.measures.find_member_loop.body
    cases found with
    | some x => simp [core.option.Option.is_none]
    | none =>
      by_cases hlt : i.val < d.members.val.length
      · have hlt' : i < alloc.vec.Vec.len d.members := by simpa [UScalar.lt_equiv] using hlt
        simp [core.option.Option.is_none, hlt, hlt']
      · have hlt' : ¬ i < alloc.vec.Vec.len d.members := by simpa [UScalar.lt_equiv] using hlt
        simp [core.option.Option.is_none, hlt, hlt']
  · intro i hi
    have hi' : i < alloc.vec.Vec.len d.members := by simpa [UScalar.lt_equiv] using hi
    step as ⟨m, hm⟩
    have hmi : d.members.val[i.val]? = some m := by
      rw [List.getElem?_eq_getElem hi, hm]
    by_cases he : m.label = label
    · simp [he, hmi]
    · simp [he, hmi]

/-! ## `find_size` -/

theorem find_size_spec (d : ir.program.Definition) (m u : Usize) :
    plan.measures.find_size d m u ⦃ r =>
      r = (d.tables.val.find? (fun t => decide (t.measure = m))).bind
        fun t => (t.rows.val.find? (fun ur => decide (ur.name = u))).map (·.size) ⦄ := by
  unfold plan.measures.find_size plan.measures.find_size_loop0
  have hn : d.tables.val.length ≤ Usize.max := d.tables.property
  have h := scan_find_spec (n := d.tables.val.length) hn (fun o => (d, o)) (fun (x : Usize) => x.val)
    (fun found i => plan.measures.find_size_loop0.body d m found i)
    (fun i => do
      let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Table)
        d.tables i
      if t.measure = m then ok (some i) else ok none)
    (fun j => (d.tables.val[j]?).bind fun t => if decide (t.measure = m) = true then some j else none)
    ?_ ?_ none 0#usize (by simp)
  · refine spec_bind h ?_
    rintro ⟨def1, table⟩ ⟨o, ho, -, h2⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ho
    have hidx := firstSome_findIdx _ _ _ (fun j => rfl) _ (h2 rfl)
    cases table with
    | none =>
      have : def1.tables.val.findIdx? (fun t => decide (t.measure = m)) = none := by simpa using hidx.symm
      simp [List.find?_eq_bind_findIdx?_getElem?, this]
    | some t =>
      have hs : def1.tables.val.findIdx? (fun t => decide (t.measure = m)) = some t.val := by
        simpa using hidx.symm
      have hlt : t.val < def1.tables.val.length := (List.findIdx?_eq_some_iff_getElem.mp hs).1
      have hfind : def1.tables.val.find? (fun t => decide (t.measure = m)) = some def1.tables.val[t.val] := by
        rw [List.find?_eq_bind_findIdx?_getElem?, hs]
        simp [List.getElem?_eq_getElem hlt]
      simp only [hfind, Option.bind_some]
      have hn1 : (def1.tables.val[t.val]).rows.val.length ≤ Usize.max := (def1.tables.val[t.val]).rows.property
      have h1 := scan_find_spec (n := (def1.tables.val[t.val]).rows.val.length) hn1 (fun o => o)
        (fun (x : Usize) => x)
        (fun found j => plan.measures.find_size_loop1.body def1 u t found j)
        (fun j => do
          let ur ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.UnitRow)
            (def1.tables.val[t.val]).rows j
          if ur.name = u then ok (some ur.size) else ok none)
        (fun j => ((def1.tables.val[t.val]).rows.val[j]?).bind fun ur =>
          if decide (ur.name = u) = true then some ur.size else none)
        ?_ ?_ none 0#usize (by simp)
      · refine spec_mono h1 ?_
        rintro r ⟨o, rfl, -, h2⟩
        have := firstSome_find _ _ (fun (ur : ir.program.UnitRow) => ur.size) _ (fun j => rfl) _ (h2 rfl)
        simp only [Option.map_id'] at this; convert this using 2
      · intro found j hj
        unfold plan.measures.find_size_loop1.body
        cases found with
        | some x => simp [core.option.Option.is_none]
        | none =>
          simp only [core.option.Option.is_none, Option.isNone_none, ite_true]
          rw [vindex_eq _ _ hlt]
          simp only [Aeneas.Std.bind_ok]
          by_cases hr : j.val < (def1.tables.val[t.val]).rows.val.length
          · have hr' : j < (def1.tables.val[t.val]).rows.len := by simpa [UScalar.lt_equiv] using hr
            simp only [hr', hr, ite_true, vindex_eq _ _ hr]
            simp
          · have hr' : ¬ j < (def1.tables.val[t.val]).rows.len := by simpa [UScalar.lt_equiv] using hr
            simp only [hr', hr, ite_false]
      · intro j hj
        have hj' : j < (def1.tables.val[t.val]).rows.len := by simpa [UScalar.lt_equiv] using hj
        step as ⟨ur, hur⟩
        have hmi : (def1.tables.val[t.val]).rows.val[j.val]? = some ur := by
          rw [List.getElem?_eq_getElem hj, hur]
        by_cases he : ur.name = u
        · simp [he, hmi]
        · simp [he, hmi]
  · intro found i hi
    unfold plan.measures.find_size_loop0.body
    cases found with
    | some x => simp [core.option.Option.is_none]
    | none =>
      by_cases hlt : i.val < d.tables.val.length
      · have hlt' : i < alloc.vec.Vec.len d.tables := by simpa [UScalar.lt_equiv] using hlt
        simp [core.option.Option.is_none, hlt, hlt']
      · have hlt' : ¬ i < alloc.vec.Vec.len d.tables := by simpa [UScalar.lt_equiv] using hlt
        simp [core.option.Option.is_none, hlt, hlt']
  · intro i hi
    have hi' : i < alloc.vec.Vec.len d.tables := by simpa [UScalar.lt_equiv] using hi
    step as ⟨t, ht⟩
    have hmi : d.tables.val[i.val]? = some t := by
      rw [List.getElem?_eq_getElem hi, ht]
    by_cases he : t.measure = m
    · simp [he, hmi]
    · simp [he, hmi]

end Lemma.Link.Meas
