module
public import Proofs.Encode.Exprs
public import Proofs.Heap.Nodes

/-! `Ctx::new` adds the `sizeOf` expressions of the units of the tables to the table of the program
and changes nothing else. The table stays well formed, and every unit of every table has its
`sizeOf` node. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-! ## The nodes that `Ctx::new` adds -/

/-- The table `E` is the table `E0` with `sizeOf` nodes added at the end, none twice. -/
structure NewInv (E0 E : ir.program.Exprs) : Prop where
  prefix_ : E0.nodes.val <+: E.nodes.val
  sizeOf : ∀ (i : Nat) (n : ir.program.Node), E0.nodes.val.length ≤ i → E.nodes.val[i]? = some n →
    ∃ m u, n = ir.program.Node.SizeOf m u
  distinct : ∀ (i j : Nat) (n : ir.program.Node), E0.nodes.val.length ≤ i → E.nodes.val[i]? = some n →
    E.nodes.val[j]? = some n → i = j

theorem NewInv.refl (E : ir.program.Exprs) : NewInv E E where
  prefix_ := List.prefix_refl _
  sizeOf := fun i n h1 h2 => by
    exfalso
    have := (List.getElem?_eq_some_iff.mp h2).1
    omega
  distinct := fun i j n h1 h2 _ => by
    exfalso
    have := (List.getElem?_eq_some_iff.mp h2).1
    omega

theorem NewInv.of_eq {E0 E E' : ir.program.Exprs} (h : NewInv E0 E)
    (he : E'.nodes.val = E.nodes.val) : NewInv E0 E' := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp only [he]
  · exact a
  · exact b
  · exact c

theorem NewInv.intern {E0 E : ir.program.Exprs} {node : ir.program.Node} {r : Usize × ir.program.Exprs}
    (h : NewInv E0 E) (hs : ∃ m u, node = ir.program.Node.SizeOf m u) (hr : InternSays E node r) :
    NewInv E0 r.2 := by
  rcases hr with ⟨h1, _⟩ | ⟨h1, _, h3⟩
  · exact h.of_eq h1
  · refine ⟨?_, ?_, ?_⟩
    · rw [h1]; exact h.prefix_.trans (List.prefix_append _ _)
    · intro i n hi hn
      rw [h1] at hn
      by_cases hl : i < E.nodes.val.length
      · rw [List.getElem?_append_left hl] at hn
        exact h.sizeOf i n hi hn
      · have hi' : i = E.nodes.val.length := by
          have := (List.getElem?_eq_some_iff.mp hn).1
          simp at this
          omega
        subst hi'
        simp at hn
        subst hn
        exact hs
    · intro i j n hi hn hm
      rw [h1] at hn hm
      by_cases hl : i < E.nodes.val.length
      · rw [List.getElem?_append_left hl] at hn
        by_cases hjl : j < E.nodes.val.length
        · rw [List.getElem?_append_left hjl] at hm
          exact h.distinct i j n hi hn hm
        · have hj' : j = E.nodes.val.length := by
            have := (List.getElem?_eq_some_iff.mp hm).1
            simp at this
            omega
          subst hj'
          simp at hm
          subst hm
          exact absurd rfl (h3 i _ hn)
      · have hi' : i = E.nodes.val.length := by
          have := (List.getElem?_eq_some_iff.mp hn).1
          simp at this
          omega
        subst hi'
        simp at hn
        subst hn
        by_cases hjl : j < E.nodes.val.length
        · rw [List.getElem?_append_left hjl] at hm
          exact absurd rfl (h3 j _ hm)
        · have hj' : j = E.nodes.val.length := by
            have := (List.getElem?_eq_some_iff.mp hm).1
            simp at this
            omega
          exact hj'.symm

theorem InternSays.has {E : ir.program.Exprs} {node : ir.program.Node} {r : Usize × ir.program.Exprs}
    (h : InternSays E node r) : ∃ i : Nat, r.2.nodes.val[i]? = some node := by
  rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
  · exact ⟨r.1.val, by rw [h1]; exact h2⟩
  · exact ⟨E.nodes.val.length, by rw [h1]; simp⟩

theorem InternSays.prefix_ {E : ir.program.Exprs} {node : ir.program.Node} {r : Usize × ir.program.Exprs}
    (h : InternSays E node r) : E.nodes.val <+: r.2.nodes.val := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1]
  · rw [h1]; exact List.prefix_append _ _

theorem InternSays.length {E : ir.program.Exprs} {node : ir.program.Node} {r : Usize × ir.program.Exprs}
    (h : InternSays E node r) : r.2.nodes.val.length ≤ E.nodes.val.length + 1 ∧
      (r.2.nodes.val.length = E.nodes.val.length ∨ r.2.nodes.val.length = E.nodes.val.length + 1) := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1]; omega
  · rw [h1]; simp

theorem InternSays.valid {E : ir.program.Exprs} {node : ir.program.Node} {r : Usize × ir.program.Exprs}
    (h : InternSays E node r) (hE : ∀ n ∈ E.nodes.val, NodeValid n) (hn : NodeValid node) :
    ∀ n ∈ r.2.nodes.val, NodeValid n := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1]; exact hE
  · rw [h1]
    intro n hn'
    rcases List.mem_append.mp hn' with h | h
    · exact hE n h
    · rw [List.mem_singleton.mp h]; exact hn

/-- What the loop that interns the `sizeOf` nodes of a list of pairs gives. -/
theorem new_loop1_spec (E0 : ir.program.Exprs) (sizes : alloc.vec.Vec (Usize × Usize)) :
    ∀ (E : ir.program.Exprs) (s : Usize), s.val ≤ sizes.val.length → NewInv E0 E →
      (∀ n ∈ E.nodes.val, NodeValid n) →
      E.nodes.val.length + (sizes.val.length - s.val) ≤ Usize.max →
      eval.context.Ctx.new_loop0_loop1 E sizes s ⦃ E' =>
        NewInv E0 E' ∧ (∀ n ∈ E'.nodes.val, NodeValid n) ∧ E.nodes.val <+: E'.nodes.val ∧
        E'.nodes.val.length ≤ E.nodes.val.length + (sizes.val.length - s.val) ∧
        (∀ p ∈ sizes.val.drop s.val, ∃ i : Nat, E'.nodes.val[i]? = some (ir.program.Node.SizeOf p.1 p.2)) ⦄ := by
  intro E s hs hinv hv hcap
  unfold eval.context.Ctx.new_loop0_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : ir.program.Exprs × Usize) => sizes.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ sizes.val.length ∧ s.val ≤ q.2.val ∧ NewInv E0 q.1 ∧
      (∀ n ∈ q.1.nodes.val, NodeValid n) ∧ E.nodes.val <+: q.1.nodes.val ∧
      q.1.nodes.val.length + (sizes.val.length - q.2.val) ≤ Usize.max ∧
      q.1.nodes.val.length ≤ E.nodes.val.length + (q.2.val - s.val) ∧
      (∀ k, s.val ≤ k → k < q.2.val → ∀ p, sizes.val[k]? = some p →
        ∃ i : Nat, q.1.nodes.val[i]? = some (ir.program.Node.SizeOf p.1 p.2)))
  · rintro ⟨e, i⟩ ⟨hi, his, hin, hvv, hpre, hc, hlen0, hpres⟩
    simp only at hi his hin hvv hpre hc hlen0 hpres ⊢
    unfold eval.context.Ctx.new_loop0_loop1.body
    dsimp only
    split_ifs with h
    · have hlt : i.val < sizes.val.length := by scalar_tac
      step as ⟨x1, x2, hx⟩
      have hcap' : e.nodes.val.length < Usize.max := by omega
      step with exprs_intern_spec e (ir.program.Node.SizeOf x1 x2) hvv trivial hcap' as ⟨id, e1, hI⟩
      step as ⟨i', hi'⟩
      have hlen := hI.length
      have hnew : NewInv E0 e1 := NewInv.intern hin ⟨x1, x2, rfl⟩ hI
      refine ⟨by omega, by omega, hnew, hI.valid hvv trivial, hpre.trans hI.prefix_, ?_, ?_, ?_, by omega⟩
      · simp only at hlen ⊢
        omega
      · simp only at hlen ⊢
        omega
      · intro k hk1 hk2 p hp
        by_cases hki : k < i.val
        · obtain ⟨j, hj⟩ := hpres k hk1 hki p hp
          exact ⟨j, by
            obtain ⟨t, ht⟩ := hI.prefix_
            rw [← ht, List.getElem?_append_left (by exact (List.getElem?_eq_some_iff.mp hj).1)]
            exact hj⟩
        · have hk : k = i.val := by omega
          subst hk
          have hsp : p = (x1, x2) := by
            have := List.getElem?_eq_getElem (l := sizes.val) hlt
            rw [hp] at this
            exact (Option.some.inj this).trans hx.symm
          subst hsp
          exact hI.has
    · simp only [spec_ok]
      have hl : i.val = sizes.val.length := by scalar_tac
      refine ⟨hin, hvv, hpre, by omega, ?_⟩
      intro p hp
      obtain ⟨k, hkp⟩ := List.mem_iff_getElem?.mp hp
      rw [List.getElem?_drop] at hkp
      exact hpres (s.val + k) (by omega) (by
        have := (List.getElem?_eq_some_iff.mp hkp).1
        omega) p hkp
  · exact ⟨hs, le_rfl, hinv, hv, List.prefix_refl _, hcap, by simp, fun k h1 h2 => by dsimp only at h1 h2; omega⟩

/-! ## The pairs of a measure and a unit -/

/-- The measure and the unit of each row of a table. -/
def rowPairs (t : ir.program.Table) : List (Usize × Usize) :=
  t.rows.val.map fun r => (t.measure, r.name)

/-- The pairs of the tables of a definition. -/
def tablesPairs (ts : List ir.program.Table) : List (Usize × Usize) := ts.flatMap rowPairs

/-- The pairs of the tables of the definitions. -/
def defsPairs (ds : List ir.program.Definition) : List (Usize × Usize) :=
  ds.flatMap fun D => tablesPairs D.tables.val

theorem rowPairs_length (t : ir.program.Table) : (rowPairs t).length = t.rows.val.length := by
  simp [rowPairs]

theorem new_loop000_spec (table : ir.program.Table) :
    ∀ (sizes : alloc.vec.Vec (Usize × Usize)) (r : Usize), r.val ≤ table.rows.val.length →
      sizes.val.length + (table.rows.val.length - r.val) ≤ Usize.max →
      eval.context.Ctx.new_loop0_loop0_loop0 sizes table r ⦃ res =>
        res.val = sizes.val ++ (rowPairs table).drop r.val ⦄ := by
  intro sizes r hr hcap
  unfold eval.context.Ctx.new_loop0_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × Usize) × Usize) => table.rows.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ table.rows.val.length ∧
      q.1.val ++ (rowPairs table).drop q.2.val = sizes.val ++ (rowPairs table).drop r.val ∧
      q.1.val.length + (table.rows.val.length - q.2.val) ≤ Usize.max)
  · rintro ⟨sz, i⟩ ⟨hi, heq, hc⟩
    simp only at hi heq hc ⊢
    unfold eval.context.Ctx.new_loop0_loop0_loop0.body
    dsimp only
    split_ifs with h
    · have hlt : i.val < table.rows.val.length := by scalar_tac
      step as ⟨ur, hur⟩
      have hcap' : sz.val.length < Usize.max := by omega
      step as ⟨sz1, hsz1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by simp [hsz1]; omega, by omega⟩
      rw [hsz1, hi1]
      have hp : (rowPairs table)[i.val]? = some (table.measure, ur.name) := by
        simp only [rowPairs, List.getElem?_map]
        rw [List.getElem?_eq_getElem hlt, hur]; rfl
      have hd : (rowPairs table).drop i.val = (table.measure, ur.name) :: (rowPairs table).drop (i.val + 1) := by
        have hl : i.val < (rowPairs table).length := by rw [rowPairs_length]; exact hlt
        rw [List.drop_eq_getElem_cons hl]
        have := (List.getElem?_eq_some_iff.mp hp).2
        rw [this]
      rw [hd] at heq
      simpa using heq
    · simp only [spec_ok]
      have hl : i.val = table.rows.val.length := by scalar_tac
      rw [hl] at heq
      have : (rowPairs table).drop table.rows.val.length = [] := by
        apply List.drop_of_length_le; rw [rowPairs_length]
      rw [this] at heq
      simpa using heq
  · exact ⟨hr, rfl, hcap⟩

theorem tablesPairs_drop (ts : List ir.program.Table) (t : Nat) (h : t < ts.length) :
    tablesPairs (ts.drop t) = rowPairs ts[t] ++ tablesPairs (ts.drop (t + 1)) := by
  unfold tablesPairs
  rw [List.drop_eq_getElem_cons h, List.flatMap_cons]

theorem new_loop00_spec (v : alloc.vec.Vec ir.program.Definition) (d : Usize) (D : ir.program.Definition)
    (hd : v.val[d.val]? = some D) :
    ∀ (sizes : alloc.vec.Vec (Usize × Usize)) (t : Usize), t.val ≤ D.tables.val.length →
      sizes.val.length + (tablesPairs (D.tables.val.drop t.val)).length ≤ Usize.max →
      eval.context.Ctx.new_loop0_loop0 v d sizes t ⦃ res =>
        res.val = sizes.val ++ tablesPairs (D.tables.val.drop t.val) ⦄ := by
  intro sizes t ht hcap
  unfold eval.context.Ctx.new_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × Usize) × Usize) => D.tables.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ D.tables.val.length ∧
      q.1.val ++ tablesPairs (D.tables.val.drop q.2.val) =
        sizes.val ++ tablesPairs (D.tables.val.drop t.val) ∧
      q.1.val.length + (tablesPairs (D.tables.val.drop q.2.val)).length ≤ Usize.max)
  · rintro ⟨sz, i⟩ ⟨hi, heq, hc⟩
    simp only at hi heq hc ⊢
    unfold eval.context.Ctx.new_loop0_loop0.body
    have hlt0 : d.val < v.val.length := (List.getElem?_eq_some_iff.mp hd).1
    step as ⟨d1, hd1⟩
    have hd1' : d1 = D := by
      have := List.getElem?_eq_getElem hlt0
      rw [hd] at this
      exact hd1.trans (Option.some.inj this).symm
    subst hd1'
    split_ifs with h
    · have hlt : i.val < d1.tables.val.length := by scalar_tac
      step as ⟨table, htab⟩
      have hdr := tablesPairs_drop d1.tables.val i.val hlt
      have htab' : d1.tables.val[i.val] = table := htab.symm
      rw [htab'] at hdr
      have hrl : 0 ≤ table.rows.val.length := Nat.zero_le _
      have hl := rowPairs_length table
      have hcap2 : sz.val.length + (table.rows.val.length - (0#usize).val) ≤ Usize.max := by
        rw [hdr] at hc
        simp only [List.length_append] at hc
        simp
        omega
      step with new_loop000_spec table sz 0#usize (by simp) hcap2 as ⟨sz1, hsz1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hi1, hsz1]
        simp only [List.drop_zero]
        rw [hdr] at heq
        simpa [List.append_assoc] using heq
      · rw [hi1]
        have : sz1.val.length = sz.val.length + (rowPairs table).length := by
          rw [hsz1]; simp
        rw [hdr] at hc
        simp only [List.length_append] at hc
        omega
    · simp only [spec_ok]
      have hl : i.val = d1.tables.val.length := by scalar_tac
      rw [hl] at heq
      have : d1.tables.val.drop d1.tables.val.length = [] := List.drop_of_length_le (le_refl _)
      rw [this] at heq
      simpa [tablesPairs] using heq
  · exact ⟨ht, rfl, hcap⟩

theorem defsPairs_drop (ds : List ir.program.Definition) (d : Nat) (h : d < ds.length) :
    defsPairs (ds.drop d) = tablesPairs ds[d].tables.val ++ defsPairs (ds.drop (d + 1)) := by
  unfold defsPairs
  rw [List.drop_eq_getElem_cons h, List.flatMap_cons]

theorem defsPairs_append (a b : List ir.program.Definition) :
    defsPairs (a ++ b) = defsPairs a ++ defsPairs b := by
  simp [defsPairs, List.flatMap_append]

theorem new_loop0_spec (E0 : ir.program.Exprs) (defs : alloc.vec.Vec ir.program.Definition) :
    ∀ (program : ir.program.Program) (d : Usize), program.definitions = defs →
      d.val ≤ defs.val.length → NewInv E0 program.exprs →
      (∀ n ∈ program.exprs.nodes.val, NodeValid n) →
      program.exprs.nodes.val.length + (defsPairs (defs.val.drop d.val)).length ≤ Usize.max →
      eval.context.Ctx.new_loop0 program d ⦃ res =>
        ∃ E : ir.program.Exprs, res = (E, program.definitions, program.measures, program.root) ∧
          NewInv E0 E ∧ (∀ n ∈ E.nodes.val, NodeValid n) ∧
          program.exprs.nodes.val <+: E.nodes.val ∧
          ∀ p ∈ defsPairs (defs.val.drop d.val), ∃ i : Nat, E.nodes.val[i]? =
            some (ir.program.Node.SizeOf p.1 p.2) ⦄ := by
  intro program d hdefs hd hinv hv hcap
  unfold eval.context.Ctx.new_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : ir.program.Program × Usize) => defs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ defs.val.length ∧ d.val ≤ q.2.val ∧ q.1.definitions = defs ∧
      q.1.measures = program.measures ∧ q.1.root = program.root ∧ NewInv E0 q.1.exprs ∧
      (∀ n ∈ q.1.exprs.nodes.val, NodeValid n) ∧ program.exprs.nodes.val <+: q.1.exprs.nodes.val ∧
      q.1.exprs.nodes.val.length + (defsPairs (defs.val.drop q.2.val)).length ≤ Usize.max ∧
      (∀ p ∈ defsPairs ((defs.val.take q.2.val).drop d.val),
        ∃ i : Nat, q.1.exprs.nodes.val[i]? = some (ir.program.Node.SizeOf p.1 p.2)))
  · rintro ⟨pr, i⟩ ⟨hi, hdi, hpd, hpm, hpr, hin, hvv, hpre, hc, hpres⟩
    simp only at hi hdi hpd hpm hpr hin hvv hpre hc hpres ⊢
    unfold eval.context.Ctx.new_loop0.body
    dsimp only
    split_ifs with h
    · have hlt : i.val < defs.val.length := by
        have : i.val < pr.definitions.val.length := by scalar_tac
        rw [hpd] at this; exact this
      have hD : pr.definitions.val[i.val]? = some (defs.val[i.val]) := by
        rw [hpd]; exact List.getElem?_eq_getElem hlt
      have hdr := defsPairs_drop defs.val i.val hlt
      have hl0 : (tablesPairs defs.val[i.val].tables.val).length +
          (defsPairs (defs.val.drop (i.val + 1))).length ≤ Usize.max - pr.exprs.nodes.val.length := by
        rw [hdr] at hc; simp only [List.length_append] at hc; omega
      have hcap1 : (alloc.vec.Vec.new (Usize × Usize)).val.length +
          (tablesPairs (defs.val[i.val].tables.val.drop (0#usize).val)).length ≤ Usize.max := by
        simp [alloc.vec.Vec.new]; omega
      step with new_loop00_spec pr.definitions i _ hD (alloc.vec.Vec.new (Usize × Usize)) 0#usize
        (by simp) hcap1 as ⟨sizes, hsizes⟩
      have hsz : sizes.val = tablesPairs defs.val[i.val].tables.val := by
        rw [hsizes]; simp [alloc.vec.Vec.new]
      have hcap2 : pr.exprs.nodes.val.length + (sizes.val.length - (0#usize).val) ≤ Usize.max := by
        rw [hsz]; simp; omega
      step with new_loop1_spec E0 sizes pr.exprs 0#usize (by simp) hin hvv hcap2 as ⟨E1, hn1, hv1, hp1, hl1, hpr1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, by omega, hpd, hpm, hpr, hn1, hv1, hpre.trans hp1, ?_, ?_, by omega⟩
      · rw [hdr] at hc
        simp only [List.length_append] at hc
        have hdr1 : (defsPairs (defs.val.drop (i.val + 1))).length = (defsPairs (defs.val.drop (i1.val))).length := by
          rw [hi1]
        rw [← hdr1]
        simp only [hsz] at hl1
        omega
      · intro p hp
        have hsplit : (defs.val.take i1.val).drop d.val =
            (defs.val.take i.val).drop d.val ++ [defs.val[i.val]] := by
          rw [hi1, List.take_add_one, List.getElem?_eq_getElem hlt]
          simp only [Option.toList_some]
          rw [List.drop_append_of_le_length (by simp; omega)]
        rw [hsplit, defsPairs_append, List.mem_append] at hp
        rcases hp with hp | hp
        · obtain ⟨j, hj⟩ := hpres p hp
          obtain ⟨t, ht⟩ := hp1
          exact ⟨j, by
            rw [← ht, List.getElem?_append_left (by exact (List.getElem?_eq_some_iff.mp hj).1)]
            exact hj⟩
        · apply hpr1 p
          simp only [defsPairs, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hp
          rw [hsz]
          simpa using hp
    · simp only [spec_ok]
      have hl : i.val = defs.val.length := by
        have : ¬ i.val < pr.definitions.val.length := by scalar_tac
        rw [hpd] at this; omega
      refine ⟨pr.exprs, ?_, hin, hvv, hpre, ?_⟩
      · simp [hpd, hpm, hpr, ← hdefs]
      · intro p hp
        apply hpres
        rw [hl, List.take_length]
        exact hp
  · refine ⟨hd, le_rfl, hdefs, rfl, rfl, hinv, hv, List.prefix_refl _, hcap, fun p hp => ?_⟩
    exfalso
    have : (defs.val.take d.val).drop d.val = [] := List.drop_of_length_le (by simp)
    rw [this] at hp
    simp [defsPairs] at hp

/-! ## The table stays well formed -/

theorem exprRep_sizeOf_inv {nodes : List ir.program.Node} {j ml ul : Nat}
    (h : ExprRep nodes j (.sizeOf ml ul)) :
    ∃ (m u : Usize), nodes[j]? = some (ir.program.Node.SizeOf m u) ∧ NatRep m ml ∧ NatRep u ul := by
  cases h
  exact ⟨_, _, ‹_›, ‹_›, ‹_›⟩

theorem wfExprs_new {E0 E : ir.program.Exprs} (h0 : WfExprs E0.nodes.val) (hinv : NewInv E0 E)
    (hv : ∀ n ∈ E.nodes.val, NodeValid n) : WfExprs E.nodes.val := by
  obtain ⟨hp0, hi0, _⟩ := h0
  have hparts : ∀ (i : Nat) (n : ir.program.Node), E.nodes.val[i]? = some n →
      ∀ j ∈ nodeParts n, j < i := by
    intro i n hn
    by_cases hl : i < E0.nodes.val.length
    · obtain ⟨t, ht⟩ := hinv.prefix_
      have : E0.nodes.val[i]? = some n := by
        rw [← ht, List.getElem?_append_left hl] at hn; exact hn
      exact hp0 i n this
    · obtain ⟨m, u, rfl⟩ := hinv.sizeOf i n (by omega) hn
      simp [nodeParts]
  have hsz : ∀ (i : Nat) (e : Expr), E0.nodes.val.length ≤ i → ExprRep E.nodes.val i e →
      ∃ (ml ul : Nat) (m u : Usize), e = .sizeOf ml ul ∧ E.nodes.val[i]? = some (ir.program.Node.SizeOf m u) ∧
        NatRep m ml ∧ NatRep u ul := by
    intro i e hi h
    cases h with
    | sizeOf hh hm hu => exact ⟨_, _, _, _, rfl, hh, hm, hu⟩
    | _ => (obtain ⟨m, u, hm⟩ := hinv.sizeOf i _ hi ‹E.nodes.val[i]? = some _›; cases hm)
  have hmain : ∀ (i j : Nat) (e : Expr), E0.nodes.val.length ≤ i → ExprRep E.nodes.val i e →
      ExprRep E.nodes.val j e → i = j := by
    intro i j e hi h1 h2
    obtain ⟨ml, ul, m, u, rfl, hn, hm, hu⟩ := hsz i e hi h1
    obtain ⟨m', u', hj, hm', hu'⟩ := exprRep_sizeOf_inv h2
    have e1 : m' = m := (scalar_eq_iff _ _).mpr (hm'.1.trans hm.1.symm)
    have e2 : u' = u := (scalar_eq_iff _ _).mpr (hu'.1.trans hu.1.symm)
    subst e1 e2
    exact hinv.distinct i j _ hi hn hj
  refine ⟨hparts, ?_, fun i n hn => hv n (List.mem_of_getElem? hn)⟩
  intro i j e h1 h2
  by_cases hi : E0.nodes.val.length ≤ i
  · exact hmain i j e hi h1 h2
  · by_cases hj : E0.nodes.val.length ≤ j
    · exact (hmain j i e hj h2 h1).symm
    · have hpre := hinv.prefix_
      exact hi0 i j e (HeapSpec.exprRep_trunc hpre hparts i e h1 (by omega))
        (HeapSpec.exprRep_trunc hpre hparts j e h2 (by omega))

/-! ## `Ctx::new` -/

theorem ctx_new_spec (program : ir.program.Program) (ann : ir.annotations.Annotations)
    (req : eval.request.Request) (hv : ∀ n ∈ program.exprs.nodes.val, NodeValid n)
    (hcap : program.exprs.nodes.val.length + (defsPairs program.definitions.val).length ≤ Usize.max) :
    eval.context.Ctx.new program ann req ⦃ ctx =>
      ∃ E : ir.program.Exprs,
        ctx = ⟨⟨E, program.definitions, program.measures, program.root⟩, ann, req⟩ ∧
        NewInv program.exprs E ∧ (∀ n ∈ E.nodes.val, NodeValid n) ∧
        program.exprs.nodes.val <+: E.nodes.val ∧
        ∀ p ∈ defsPairs program.definitions.val, ∃ i : Nat,
          E.nodes.val[i]? = some (ir.program.Node.SizeOf p.1 p.2) ⦄ := by
  unfold eval.context.Ctx.new
  refine spec_bind (new_loop0_spec program.exprs program.definitions program 0#usize rfl (by simp)
    (NewInv.refl _) hv (by simpa using hcap)) ?_
  rintro ⟨e, v, v1, i⟩ ⟨E, hres, hn, hvE, hpre, hpres⟩
  simp only [Prod.mk.injEq] at hres
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hres
  refine (spec_ok _).mpr ?_
  exact ⟨e, rfl, hn, hvE, hpre, by simpa using hpres⟩

theorem defRep_mono {nodes nodes' : List ir.program.Node} (h : nodes <+: nodes')
    {d : ir.program.Definition} {D : Definition} (hd : DefRep nodes d D) : DefRep nodes' d D := by
  have hm := HeapSpec.NodesMono.of_prefix h
  have hE := (HeapSpec.exprRep_mono hm).1
  obtain ⟨h1, h2, h3⟩ := hd
  refine ⟨h1.imp fun a b hab => ⟨hab.1, hab.2.1, hab.2.2.1, hE _ _ hab.2.2.2⟩, h2,
    h3.imp fun a b hab => ⟨hab.1, hab.2.imp fun x y hxy => ⟨hxy.1, hE _ _ hxy.2⟩⟩⟩

theorem programRep_mono {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    {E : ir.program.Exprs} (hpre : rp.exprs.nodes.val <+: E.nodes.val) :
    ProgramRep ⟨E, rp.definitions, rp.measures, rp.root⟩ P := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hE := (HeapSpec.exprRep_mono (HeapSpec.NodesMono.of_prefix hpre)).1
  exact ⟨h1.imp fun a b hab => defRep_mono hpre hab, h2, h3, fun D hD t ht r hr =>
    let ⟨i, hi⟩ := h4 D hD t ht r hr
    ⟨i, hE _ _ hi⟩⟩

theorem sum_forall₂_length {α β : Type} {R : α → β → Prop} {f : α → Nat} {g : β → Nat}
    (hfg : ∀ a b, R a b → f a = g b) {l : List α} {l' : List β} (h : List.Forall₂ R l l') :
    (l.map f).sum = (l'.map g).sum := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp [hfg _ _ hab, ih]

theorem defsPairs_length (ds : List ir.program.Definition) :
    (defsPairs ds).length = (ds.map fun D => (D.tables.val.map fun t => t.rows.val.length).sum).sum := by
  induction ds with
  | nil => simp [defsPairs]
  | cons D ds ih =>
    have : (tablesPairs D.tables.val).length = (D.tables.val.map fun t => t.rows.val.length).sum := by
      unfold tablesPairs
      induction D.tables.val with
      | nil => simp
      | cons t ts ih2 => simp [List.length_flatMap, rowPairs_length] at *
    simp only [defsPairs, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem defsPairs_lt {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hc : (P.definitions.map fun D => (D.tables.map fun t => t.rows.length).sum).sum < nameLimit) :
    (defsPairs rp.definitions.val).length < nameLimit := by
  rw [defsPairs_length]
  have := sum_forall₂_length (R := DefRep rp.exprs.nodes.val)
    (f := fun D => (D.tables.val.map fun t => t.rows.val.length).sum)
    (g := fun D => (D.tables.map fun t => t.rows.length).sum)
    (fun D D' hd => sum_forall₂_length (R := TableRep rp.exprs.nodes.val)
      (f := fun t => t.rows.val.length) (g := fun t => t.rows.length)
      (fun t t' ht => ht.2.length_eq) hd.2.2) h.1
  rw [this]
  exact hc

/-- The sizes of units that `Ctx::new` has to hold: the Rust table can hold them. -/
def NewBound : Prop :=
  ∀ (d : CtxData) (c : Ctx), CtxDataRep d c → c.Representable →
    d.program.exprs.nodes.val.length + (defsPairs d.program.definitions.val).length ≤ Usize.max

theorem newBound : NewBound := by
  intro d c hrep hc
  have hp : Platform64 := hc.1.1
  have h1 := usize_max_of_platform hp
  have h2 : d.program.exprs.nodes.val.length < nameLimit := hrep.2.2.2.2.2.2.2
  have h3 := defsPairs_lt hrep.1 hc.1.2.2.1.2.2.2.2.1
  simp only [nameLimit] at h2 h3
  omega

theorem newRefines_of (hb : NewBound) : NewRefines := by
  intro d c hrep hc
  have hcap := hb d c hrep hc
  obtain ⟨hpr, hwp, hann, hwa, hreq, hwr, hwh, _⟩ := hrep
  have hv : ∀ n ∈ d.program.exprs.nodes.val, NodeValid n := fun n hn => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hn
    exact hwp.2.2 i n hi
  obtain ⟨ctx, hctx, E, rfl, hinv, hvE, hpre, _⟩ := spec_imp_exists (ctx_new_spec d.program
    d.annotations d.request hv hcap)
  refine ⟨_, hctx, ⟨programRep_mono hpr hpre, hann, hreq⟩, ?_, hwa, ?_, hwr⟩
  · exact wfExprs_new hwp hinv hvE
  · exact HeapSpec.wfHeap_extend_nodes hwh hpre (wfExprs_new hwp hinv hvE)

theorem newRefines : NewRefines := newRefines_of newBound

end Lemma.Link.Encode
