module
public import Proofs.Encode.Exprs
public import Proofs.Encode.ExprSlots
public import Proofs.Encode.TyExists
public import Proofs.Encode.IntakeLink
public import Proofs.Table.AppsTable
public import Proofs.Table.BuildAnn
public import Proofs.Table.BuildRows
public import Proofs.Heap.Parts

/-! `Prepared::new` adds the `sizeOf` expressions of the units of the tables to the table of the
program (`intern_sizes`) and changes nothing else of it. The table stays well formed, and every
unit of every table has its `sizeOf` node. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-! ## The nodes that `intern_sizes` adds -/

/-- The table `E` is the table `E0` with `sizeOf` nodes added at the end, none twice; its index has
at most 16 slots or four times its nodes. -/
structure NewInv (E0 E : ir.program.Exprs) : Prop where
  prefix_ : E0.nodes.val <+: E.nodes.val
  sizeOf : ∀ (i : Nat) (n : ir.program.Node), E0.nodes.val.length ≤ i → E.nodes.val[i]? = some n →
    ∃ m u, n = ir.program.Node.SizeOf m u
  distinct : ∀ (i j : Nat) (n : ir.program.Node), E0.nodes.val.length ≤ i → E.nodes.val[i]? = some n →
    E.nodes.val[j]? = some n → i = j
  index : ExprsIndexAgrees E
  slots : E.slots.val.length ≤ max 16 (4 * E.nodes.val.length)

theorem NewInv.refl (E : ir.program.Exprs) (hx : ExprsIndexAgrees E)
    (hs : E.slots.val.length ≤ max 16 (4 * E.nodes.val.length)) : NewInv E E where
  prefix_ := List.prefix_refl _
  sizeOf := fun i n h1 h2 => by
    exfalso
    have := (List.getElem?_eq_some_iff.mp h2).1
    omega
  distinct := fun i j n h1 h2 _ => by
    exfalso
    have := (List.getElem?_eq_some_iff.mp h2).1
    omega
  index := hx
  slots := hs

theorem NewInv.of_eq {E0 E E' : ir.program.Exprs} (h : NewInv E0 E)
    (he : E'.nodes.val = E.nodes.val) (hx : ExprsIndexAgrees E')
    (hs : E'.slots.val.length ≤ max 16 (4 * E'.nodes.val.length)) : NewInv E0 E' := by
  obtain ⟨a, b, c, -, -⟩ := h
  refine ⟨?_, ?_, ?_, hx, hs⟩ <;> simp only [he]
  · exact a
  · exact b
  · exact c

theorem NewInv.intern {E0 E : ir.program.Exprs} {node : ir.program.Node} {r : Usize × ir.program.Exprs}
    (h : NewInv E0 E) (hs : ∃ m u, node = ir.program.Node.SizeOf m u) (hr : InternSays E node r)
    (hsl : r.2.slots.val.length ≤ max 16 (4 * r.2.nodes.val.length)) :
    NewInv E0 r.2 := by
  rcases hr.1 with ⟨h1, _⟩ | ⟨h1, _, h3⟩
  · exact h.of_eq h1 hr.2 hsl
  · refine ⟨?_, ?_, ?_, hr.2, hsl⟩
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
  rcases h.1 with ⟨h1, h2, -⟩ | ⟨h1, h2, _⟩
  · exact ⟨r.1.val, by rw [h1]; exact h2⟩
  · exact ⟨E.nodes.val.length, by rw [h1]; simp⟩

theorem InternSays.prefix_ {E : ir.program.Exprs} {node : ir.program.Node} {r : Usize × ir.program.Exprs}
    (h : InternSays E node r) : E.nodes.val <+: r.2.nodes.val := by
  rcases h.1 with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1]
  · rw [h1]; exact List.prefix_append _ _

theorem InternSays.length {E : ir.program.Exprs} {node : ir.program.Node} {r : Usize × ir.program.Exprs}
    (h : InternSays E node r) : r.2.nodes.val.length ≤ E.nodes.val.length + 1 ∧
      (r.2.nodes.val.length = E.nodes.val.length ∨ r.2.nodes.val.length = E.nodes.val.length + 1) := by
  rcases h.1 with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1]; omega
  · rw [h1]; simp

theorem InternSays.valid {E : ir.program.Exprs} {node : ir.program.Node} {r : Usize × ir.program.Exprs}
    (h : InternSays E node r) (hE : ∀ n ∈ E.nodes.val, NodeValid n) (hn : NodeValid node) :
    ∀ n ∈ r.2.nodes.val, NodeValid n := by
  rcases h.1 with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1]; exact hE
  · rw [h1]
    intro n hn'
    rcases List.mem_append.mp hn' with h | h
    · exact hE n h
    · rw [List.mem_singleton.mp h]; exact hn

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

/-- In a well-formed table, a `sizeOf` node of a measure and a unit below the limit of names is at
one index at most: the expressions of the table are distinct (`WfExprs`). -/
theorem sizeOf_unique {nodes : List ir.program.Node} (hw : WfExprs nodes) {m u : Usize}
    (hm : m.val < nameLimit) (hu : u.val < nameLimit) :
    ∀ i j : Nat, nodes[i]? = some (ir.program.Node.SizeOf m u) →
      nodes[j]? = some (ir.program.Node.SizeOf m u) → i = j :=
  fun i j hi hj => hw.2.1 i j _ (.sizeOf hi ⟨rfl, hm⟩ ⟨rfl, hu⟩) (.sizeOf hj ⟨rfl, hm⟩ ⟨rfl, hu⟩)

/-- What the loop that interns the `sizeOf` nodes of a list of pairs gives. -/
theorem new_loop1_spec (E0 : ir.program.Exprs) (sizes : alloc.vec.Vec (Usize × Usize))
    (h0 : WfExprs E0.nodes.val)
    (hb : ∀ p ∈ sizes.val, p.1.val < nameLimit ∧ p.2.val < nameLimit) :
    ∀ (E : ir.program.Exprs) (s : Usize), s.val ≤ sizes.val.length → NewInv E0 E →
      (∀ n ∈ E.nodes.val, NodeValid n) →
      E.nodes.val.length + (sizes.val.length - s.val) + 1 ≤ Usize.max →
      eval.context.intern_sizes_loop0_loop1 E sizes s ⦃ E' =>
        NewInv E0 E' ∧ (∀ n ∈ E'.nodes.val, NodeValid n) ∧ E.nodes.val <+: E'.nodes.val ∧
        E'.nodes.val.length ≤ E.nodes.val.length + (sizes.val.length - s.val) ∧
        (∀ p ∈ sizes.val.drop s.val, ∃ i : Nat, E'.nodes.val[i]? = some (ir.program.Node.SizeOf p.1 p.2)) ⦄ := by
  intro E s hs hinv hv hcap
  unfold eval.context.intern_sizes_loop0_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : ir.program.Exprs × Usize) => sizes.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ sizes.val.length ∧ s.val ≤ q.2.val ∧ NewInv E0 q.1 ∧
      (∀ n ∈ q.1.nodes.val, NodeValid n) ∧ E.nodes.val <+: q.1.nodes.val ∧
      q.1.nodes.val.length + (sizes.val.length - q.2.val) + 1 ≤ Usize.max ∧
      q.1.nodes.val.length ≤ E.nodes.val.length + (q.2.val - s.val) ∧
      (∀ k, s.val ≤ k → k < q.2.val → ∀ p, sizes.val[k]? = some p →
        ∃ i : Nat, q.1.nodes.val[i]? = some (ir.program.Node.SizeOf p.1 p.2)))
  · rintro ⟨e, i⟩ ⟨hi, his, hin, hvv, hpre, hc, hlen0, hpres⟩
    simp only at hi his hin hvv hpre hc hlen0 hpres ⊢
    unfold eval.context.intern_sizes_loop0_loop1.body
    dsimp only
    split_ifs with h
    · have hlt : i.val < sizes.val.length := by scalar_tac
      step as ⟨x1, x2, hx⟩
      have hcap' : e.nodes.val.length + 2 ≤ Usize.max := by omega
      have hbx : x1.val < nameLimit ∧ x2.val < nameLimit :=
        hb (x1, x2) (by rw [hx]; exact List.getElem_mem hlt)
      have hu := sizeOf_unique (wfExprs_new h0 hin hvv) hbx.1 hbx.2
      step with spec_and
        (exprs_intern_spec e (ir.program.Node.SizeOf x1 x2) hvv trivial hin.index hu hcap')
        (exprs_intern_slots_spec e (ir.program.Node.SizeOf x1 x2) hvv trivial hin.index hu hcap'
          hin.slots) as ⟨id, e1, hI, hIs⟩
      step as ⟨i', hi'⟩
      have hlen := hI.length
      have hnew : NewInv E0 e1 := NewInv.intern hin ⟨x1, x2, rfl⟩ hI hIs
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
      eval.context.intern_sizes_loop0_loop0_loop0 sizes table r ⦃ res =>
        res.val = sizes.val ++ (rowPairs table).drop r.val ⦄ := by
  intro sizes r hr hcap
  unfold eval.context.intern_sizes_loop0_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × Usize) × Usize) => table.rows.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ table.rows.val.length ∧
      q.1.val ++ (rowPairs table).drop q.2.val = sizes.val ++ (rowPairs table).drop r.val ∧
      q.1.val.length + (table.rows.val.length - q.2.val) ≤ Usize.max)
  · rintro ⟨sz, i⟩ ⟨hi, heq, hc⟩
    simp only at hi heq hc ⊢
    unfold eval.context.intern_sizes_loop0_loop0_loop0.body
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
      eval.context.intern_sizes_loop0_loop0 v d sizes t ⦃ res =>
        res.val = sizes.val ++ tablesPairs (D.tables.val.drop t.val) ⦄ := by
  intro sizes t ht hcap
  unfold eval.context.intern_sizes_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × Usize) × Usize) => D.tables.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ D.tables.val.length ∧
      q.1.val ++ tablesPairs (D.tables.val.drop q.2.val) =
        sizes.val ++ tablesPairs (D.tables.val.drop t.val) ∧
      q.1.val.length + (tablesPairs (D.tables.val.drop q.2.val)).length ≤ Usize.max)
  · rintro ⟨sz, i⟩ ⟨hi, heq, hc⟩
    simp only at hi heq hc ⊢
    unfold eval.context.intern_sizes_loop0_loop0.body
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

theorem new_loop0_spec (E0 : ir.program.Exprs) (defs : alloc.vec.Vec ir.program.Definition)
    (h0 : WfExprs E0.nodes.val)
    (hb : ∀ p ∈ defsPairs defs.val, p.1.val < nameLimit ∧ p.2.val < nameLimit) :
    ∀ (program : ir.program.Program) (d : Usize), program.definitions = defs →
      d.val ≤ defs.val.length → NewInv E0 program.exprs →
      (∀ n ∈ program.exprs.nodes.val, NodeValid n) →
      program.exprs.nodes.val.length + (defsPairs (defs.val.drop d.val)).length + 1 ≤ Usize.max →
      eval.context.intern_sizes_loop0 program d ⦃ res =>
        ∃ E : ir.program.Exprs, res = (E, program.definitions, program.measures, program.root) ∧
          NewInv E0 E ∧ (∀ n ∈ E.nodes.val, NodeValid n) ∧
          program.exprs.nodes.val <+: E.nodes.val ∧
          E.nodes.val.length ≤
            program.exprs.nodes.val.length + (defsPairs (defs.val.drop d.val)).length ∧
          ∀ p ∈ defsPairs (defs.val.drop d.val), ∃ i : Nat, E.nodes.val[i]? =
            some (ir.program.Node.SizeOf p.1 p.2) ⦄ := by
  intro program d hdefs hd hinv hv hcap
  unfold eval.context.intern_sizes_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : ir.program.Program × Usize) => defs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ defs.val.length ∧ d.val ≤ q.2.val ∧ q.1.definitions = defs ∧
      q.1.measures = program.measures ∧ q.1.root = program.root ∧ NewInv E0 q.1.exprs ∧
      (∀ n ∈ q.1.exprs.nodes.val, NodeValid n) ∧ program.exprs.nodes.val <+: q.1.exprs.nodes.val ∧
      q.1.exprs.nodes.val.length + (defsPairs (defs.val.drop q.2.val)).length + 1 ≤ Usize.max ∧
      q.1.exprs.nodes.val.length + (defsPairs (defs.val.drop q.2.val)).length ≤
        program.exprs.nodes.val.length + (defsPairs (defs.val.drop d.val)).length ∧
      (∀ p ∈ defsPairs ((defs.val.take q.2.val).drop d.val),
        ∃ i : Nat, q.1.exprs.nodes.val[i]? = some (ir.program.Node.SizeOf p.1 p.2)))
  · rintro ⟨pr, i⟩ ⟨hi, hdi, hpd, hpm, hpr, hin, hvv, hpre, hc, hcl, hpres⟩
    simp only at hi hdi hpd hpm hpr hin hvv hpre hc hcl hpres ⊢
    unfold eval.context.intern_sizes_loop0.body
    dsimp only
    split_ifs with h
    · have hlt : i.val < defs.val.length := by
        have : i.val < pr.definitions.val.length := by scalar_tac
        rw [hpd] at this; exact this
      have hD : pr.definitions.val[i.val]? = some (defs.val[i.val]) := by
        rw [hpd]; exact List.getElem?_eq_getElem hlt
      have hdr := defsPairs_drop defs.val i.val hlt
      have hl0 : (tablesPairs defs.val[i.val].tables.val).length +
          (defsPairs (defs.val.drop (i.val + 1))).length + 1 ≤
            Usize.max - pr.exprs.nodes.val.length := by
        rw [hdr] at hc; simp only [List.length_append] at hc; omega
      have hcap1 : (alloc.vec.Vec.new (Usize × Usize)).val.length +
          (tablesPairs (defs.val[i.val].tables.val.drop (0#usize).val)).length ≤ Usize.max := by
        simp [alloc.vec.Vec.new]; omega
      step with new_loop00_spec pr.definitions i _ hD (alloc.vec.Vec.new (Usize × Usize)) 0#usize
        (by simp) hcap1 as ⟨sizes, hsizes⟩
      have hsz : sizes.val = tablesPairs defs.val[i.val].tables.val := by
        rw [hsizes]; simp [alloc.vec.Vec.new]
      have hcap2 : pr.exprs.nodes.val.length + (sizes.val.length - (0#usize).val) + 1 ≤ Usize.max := by
        rw [hsz]; simp; omega
      have hbs : ∀ p ∈ sizes.val, p.1.val < nameLimit ∧ p.2.val < nameLimit := by
        intro p hp
        apply hb p
        rw [hsz] at hp
        exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hlt, hp⟩
      step with new_loop1_spec E0 sizes h0 hbs pr.exprs 0#usize (by simp) hin hvv hcap2 as ⟨E1, hn1, hv1, hp1, hl1, hpr1⟩
      step as ⟨i1, hi1⟩
      have hdr1 : (defsPairs (defs.val.drop (i.val + 1))).length =
          (defsPairs (defs.val.drop (i1.val))).length := by
        rw [hi1]
      refine ⟨by omega, by omega, hpd, hpm, hpr, hn1, hv1, hpre.trans hp1, ?_, ?_, ?_, by omega⟩
      · rw [hdr] at hc
        simp only [List.length_append] at hc
        rw [← hdr1]
        simp only [hsz] at hl1
        omega
      · rw [hdr] at hcl
        simp only [List.length_append] at hcl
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
      refine ⟨pr.exprs, ?_, hin, hvv, hpre, ?_, ?_⟩
      · simp [hpd, hpm, hpr, ← hdefs]
      · rw [hl, List.drop_length] at hcl
        simpa [defsPairs] using hcl
      · intro p hp
        apply hpres
        rw [hl, List.take_length]
        exact hp
  · refine ⟨hd, le_rfl, hdefs, rfl, rfl, hinv, hv, List.prefix_refl _, hcap, le_rfl, fun p hp => ?_⟩
    exfalso
    have : (defs.val.take d.val).drop d.val = [] := List.drop_of_length_le (by simp)
    rw [this] at hp
    simp [defsPairs] at hp

/-! ## The table stays well formed -/

/-! ## `intern_sizes` -/

theorem intern_sizes_spec (program : ir.program.Program)
    (hv : ∀ n ∈ program.exprs.nodes.val, NodeValid n) (h0 : WfExprs program.exprs.nodes.val)
    (hb : ∀ p ∈ defsPairs program.definitions.val, p.1.val < nameLimit ∧ p.2.val < nameLimit)
    (hx : ExprsIndexAgrees program.exprs)
    (hsl : program.exprs.slots.val.length ≤ max 16 (4 * program.exprs.nodes.val.length))
    (hcap : program.exprs.nodes.val.length + (defsPairs program.definitions.val).length + 1 ≤
      Usize.max) :
    eval.context.intern_sizes program ⦃ p =>
      ∃ E : ir.program.Exprs,
        p = ⟨E, program.definitions, program.measures, program.root⟩ ∧
        NewInv program.exprs E ∧ (∀ n ∈ E.nodes.val, NodeValid n) ∧
        program.exprs.nodes.val <+: E.nodes.val ∧
        E.nodes.val.length ≤
          program.exprs.nodes.val.length + (defsPairs program.definitions.val).length ∧
        ∀ p ∈ defsPairs program.definitions.val, ∃ i : Nat,
          E.nodes.val[i]? = some (ir.program.Node.SizeOf p.1 p.2) ⦄ := by
  unfold eval.context.intern_sizes
  refine spec_bind (new_loop0_spec program.exprs program.definitions h0 hb program 0#usize rfl (by simp)
    (NewInv.refl _ hx hsl) hv (by simpa using hcap)) ?_
  rintro ⟨e, v, v1, i⟩ ⟨E, hres, hn, hvE, hpre, hlen, hpres⟩
  simp only [Prod.mk.injEq] at hres
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hres
  refine (spec_ok _).mpr ?_
  exact ⟨e, rfl, hn, hvE, hpre, by simpa using hlen, by simpa using hpres⟩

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

theorem defsPairs_count {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P) :
    (defsPairs rp.definitions.val).length =
      (P.definitions.map fun D => (D.tables.map fun t => t.rows.length).sum).sum := by
  rw [defsPairs_length]
  exact sum_forall₂_length (R := DefRep rp.exprs.nodes.val)
    (f := fun D => (D.tables.val.map fun t => t.rows.val.length).sum)
    (g := fun D => (D.tables.map fun t => t.rows.length).sum)
    (fun D D' hd => sum_forall₂_length (R := TableRep rp.exprs.nodes.val)
      (f := fun t => t.rows.val.length) (g := fun t => t.rows.length)
      (fun t t' ht => ht.2.length_eq) hd.2.2) h.1

theorem defsPairs_lt {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hc : (P.definitions.map fun D => (D.tables.map fun t => t.rows.length).sum).sum < nameLimit) :
    (defsPairs rp.definitions.val).length < nameLimit := by
  rw [defsPairs_count h]
  exact hc

/-- The sizes of units that `intern_sizes` has to hold: the Rust table can hold them. -/
def NewBound : Prop :=
  ∀ (d : CtxData) (c : Ctx), CtxDataRep d c → c.Representable →
    d.program.exprs.nodes.val.length + (defsPairs d.program.definitions.val).length + 1 ≤ Usize.max

theorem newBound : NewBound := by
  intro d c hrep hc
  have hp : Platform64 := hc.1.1
  have h1 := usize_max_of_platform hp
  have h2 : d.program.exprs.nodes.val.length < nameLimit := hrep.2.2.2.2.2.2.2.2.1
  have h3 := defsPairs_lt hrep.1 hc.1.2.2.1.2.2.2.2.1
  simp only [nameLimit] at h2 h3
  omega

/-! ## The room of the tables of `Prepared::new` -/

/-- A sum of fewer than `N` numbers, each below `N`, is at most `(N - 1) * (N - 1)`. -/
theorem sum_le_sq {l : List Nat} {N : Nat} (hl : l.length < N) (hx : ∀ x ∈ l, x < N) :
    l.sum ≤ (N - 1) * (N - 1) := by
  have h1 : l.sum ≤ l.length * (N - 1) := by
    simpa using List.sum_le_length_nsmul l (N - 1) (fun x hx' => by have := hx x hx'; omega)
  calc l.sum ≤ l.length * (N - 1) := h1
    _ ≤ (N - 1) * (N - 1) := Nat.mul_le_mul_right _ (by omega)

/-- The members of all the definitions of a representable program are fewer than a `usize` counts. -/
theorem members_room {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hP : P.Representable) :
    (rp.definitions.val.map fun D => D.members.val.length).sum + 1 ≤ Usize.max := by
  have he := sum_forall₂_length (f := fun D : ir.program.Definition => D.members.val.length)
    (g := fun D : Definition => D.members.length) (fun _ _ hab => hab.1.length_eq) h.1
  rw [he]
  have hc := hP.2.2.1
  have hs := sum_le_sq (N := nameLimit) (l := P.definitions.map fun D => D.members.length)
    (by simpa using hc.1) (fun x hx => by
      obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hx
      exact (hc.2.2.2.1 D hD).1)
  have hmax := usize_max_64 hP.1
  have hN : (nameLimit - 1) * (nameLimit - 1) + 1 ≤ 2 ^ 64 - 1 := by norm_num [nameLimit]
  omega

/-- The tables of all the definitions of a representable program are fewer than a `usize` counts. -/
theorem tables_room {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hP : P.Representable) :
    (rp.definitions.val.map fun D => D.tables.val.length).sum + 1 ≤ Usize.max := by
  have he := sum_forall₂_length (f := fun D : ir.program.Definition => D.tables.val.length)
    (g := fun D : Definition => D.tables.length) (fun _ _ hab => hab.2.2.length_eq) h.1
  rw [he]
  have hc := hP.2.2.1.2.2.2.2.2.1
  have hmax := usize_max_of_platform hP.1
  simp only [nameLimit] at hc
  omega

/-- The rows of all the tables of a representable program are fewer than a `usize` counts. -/
theorem rows_room {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hP : P.Representable) :
    (rp.definitions.val.map fun D => (D.tables.val.map fun t => t.rows.val.length).sum).sum + 1 ≤
      Usize.max := by
  rw [← defsPairs_length]
  have hc := defsPairs_lt h hP.2.2.1.2.2.2.2.1
  have hmax := usize_max_of_platform hP.1
  simp only [nameLimit] at hc
  omega

/-- The entries of the members of well formed annotations are fewer than a `usize` counts: their
roots are distinct nodes, fewer than 2^32. -/
theorem ann_members_room {ra : ir.annotations.Annotations} (hw : WfAnnotations ra)
    (hp : Platform64) : ra.members.val.length + 1 ≤ Usize.max := by
  have hnd : (ra.members.val.map (·.root.val)).Nodup :=
    hw.2.2.2.1.sublist ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
  have hsub : (ra.members.val.map (·.root.val)).toFinset ⊆ Finset.range (2 ^ 32) := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have := hw.2.1 m hm
    have := hw.2.2.2.2
    exact Finset.mem_range.mpr (by omega)
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_range, List.length_map] at hcard
  have hmax := usize_max_of_platform hp
  omega

open Classical in
/-- The nodes that roots reach, when each stands for an expression of a list and no two stand for
one expression, are no more than the expressions of the list. -/
theorem reached_count_le {nodes : List ir.program.Node} {R : List (Option Usize × Usize)}
    {es : List Expr} (hinj : ∀ i j e, ExprRep nodes i e → ExprRep nodes j e → i = j)
    (hcov : ∀ k, TableSpec.Reached nodes R k → ∃ x, ExprRep nodes k x ∧ x ∈ es) :
    ((List.range nodes.length).map fun e => if TableSpec.Reached nodes R e then 1 else 0).sum ≤
      es.length := by
  have hsum : ((List.range nodes.length).map fun e =>
      if TableSpec.Reached nodes R e then 1 else 0).sum =
      ((Finset.range nodes.length).filter (TableSpec.Reached nodes R)).card := by
    rw [Finset.card_filter, Finset.sum_range, ← List.sum_ofFn]
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp
  rw [hsum]
  let f : Nat → Expr := fun k =>
    if h : ∃ x, ExprRep nodes k x ∧ x ∈ es then h.choose else Expr.boolean true
  have hf : ∀ k, TableSpec.Reached nodes R k → ExprRep nodes k (f k) ∧ f k ∈ es := by
    intro k hk
    have h := hcov k hk
    simp only [f, h, ↓reduceDIte]
    exact h.choose_spec
  calc ((Finset.range nodes.length).filter (TableSpec.Reached nodes R)).card
      ≤ es.toFinset.card := by
        apply Finset.card_le_card_of_injOn f
        · intro k hk
          exact List.mem_toFinset.mpr (hf k (Finset.mem_filter.mp hk).2).2
        · intro k hk k' hk' heq
          have h1 := (hf k (Finset.mem_filter.mp hk).2).1
          have h2 := (hf k' (Finset.mem_filter.mp hk').2).1
          exact hinj k k' (f k) h1 (heq ▸ h2)
    _ ≤ es.length := List.toFinset_card_le es

/-- The parts outside bodies of the node of an expression are no more than its parts. -/
theorem partsOutside_le_parts {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    {n : ir.program.Node} (h : ExprRep nodes i e) (hn : nodes[i]? = some n) :
    (partsOutside n).length ≤ e.parts.length := by
  obtain ⟨n', hn', hnone, hsome⟩ := exprRep_partsOutside h
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  cases hb : e.bodyOp? with
  | none => exact (hnone hb).length_eq.le
  | some lb =>
    obtain ⟨l, b⟩ := lb
    obtain ⟨j, hj, _⟩ := hsome l b hb
    rw [hj, Expr.bodyOp_parts hb]
    simp

theorem exprRep_index_lt {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (h : ExprRep nodes i e) : i < nodes.length := by
  cases h <;> rename_i hn <;> exact (List.getElem?_eq_some_iff.mp hn).1

/-- The search for the applications of a representable program, whose table of expressions is well
formed, is within its bounds. -/
theorem searchOk_of_room {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hw : WfExprs rp.exprs.nodes.val) (hc : P.Counted) (A : Annotations)
    (room : TableSpec.SearchRoom rp) :
    TableSpec.SearchOk rp := by
  obtain ⟨es, hes, hlt, -⟩ := hc.2.2.2.2.2.2.2.2
  have hreach : ∀ D ∈ rp.definitions.val, ∀ e, TableSpec.Reached rp.exprs.nodes.val (defRoots D) e →
      ∃ x, ExprRep rp.exprs.nodes.val e x ∧ P.HasExpr x := by
    rintro D hD e ⟨r, hr, hre⟩
    exact reached_hasExpr A h hD hr hre
  refine ⟨room, ?_, ?_, ?_, hw, ?_⟩
  · rw [h.1.length_eq]
    simpa [nameLimit] using hc.1
  · intro D hD
    unfold TableSpec.reachedCount
    refine le_trans (reached_count_le (es := es) hw.2.1 fun k hk => ?_) (Nat.le_pred_of_lt hlt)
    obtain ⟨x, hx, hxe⟩ := hreach D hD k hk
    exact ⟨x, hx, hes x hxe⟩
  · intro D hD e n he hn
    obtain ⟨x, hx, hxe⟩ := hreach D hD e he
    exact (partsOutside_le_parts hx hn).trans (Nat.le_pred_of_lt (hc.2.2.2.2.2.2.1 x hxe).1)
  · intro D hD r hr
    obtain ⟨Dl, hDl, h1⟩ := List.Forall₂.exists_of_mem_left' h.1 hD
    obtain ⟨rl, -, hex, -⟩ := defRoots_rep (A := A) (d := 0) h1 hr
    exact exprRep_index_lt hex

theorem searchOk_of {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hw : WfExprs rp.exprs.nodes.val) (hP : P.Representable) (A : Annotations) :
    TableSpec.SearchOk rp :=
  searchOk_of_room h hw hP.2.2.1 A (Or.inl (usize_max_64 hP.1))

/-- The spots of the units of the tables of a program: the definition, the measure and the unit. -/
def spotKeys (P : Program) : List (Nat × Nat × Nat) :=
  (List.range P.definitions.length).flatMap fun d =>
    match P.definitions[d]? with
    | some D => D.tables.flatMap fun t => t.rows.map fun r => (d, t.measure, r.name)
    | none => []

theorem spotKeys_length (P : Program) :
    (spotKeys P).length = (P.definitions.map fun D => (D.tables.map fun t => t.rows.length).sum).sum := by
  unfold spotKeys
  rw [List.length_flatMap]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < P.definitions.length := by simpa using h1
  simp [List.getElem?_eq_getElem hi, List.length_flatMap]

/-- The keys of the ranks of units of annotations at the spots of a program are spots. -/
theorem unitRanks_in_spots {ra : ir.annotations.Annotations} {P : Program} (h : AnnAtSpots ra P) :
    ∀ x ∈ ra.unit_ranks.val, (x.definition.val, x.measure.val, x.unit.val) ∈ spotKeys P := by
  intro x hx
  obtain ⟨D, hD, t, ht, htm, r, hr, hrn⟩ := h.2.2 x hx
  unfold spotKeys
  refine List.mem_flatMap.mpr ⟨x.definition.val,
    List.mem_range.mpr (List.getElem?_eq_some_iff.mp hD).1, ?_⟩
  rw [hD]
  exact List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨r, hr, by rw [htm, hrn]⟩⟩

/-- `Prepared::new` then `Ctx::new` give a context that stands for the context of the data and is
well formed: its program is that of the data with the `sizeOf` nodes added, and its tables agree
with the program and the annotations. -/
theorem new_forall₂_left {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr⟩ := ih ha'
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

/-- The measure and the unit of each row of each table of a program that stands for a Lean program
are below the limit of names (`TableRep`). -/
theorem defsPairs_names {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P) :
    ∀ p ∈ defsPairs rp.definitions.val, p.1.val < nameLimit ∧ p.2.val < nameLimit := by
  intro p hp
  obtain ⟨d, hd, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨t, ht, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  obtain ⟨D, -, hD⟩ := new_forall₂_left h.1 hd
  obtain ⟨T, -, hT⟩ := new_forall₂_left hD.2.2 ht
  obtain ⟨R, -, hR⟩ := new_forall₂_left hT.2 hr
  exact ⟨hT.1.1 ▸ hT.1.2, hR.1.1 ▸ hR.1.2⟩

/-- The extra workspace used when preparing the encoded program and its application table. -/
structure PreparedRoom (d : CtxData) : Prop where
  nodes : d.program.exprs.nodes.val.length + (defsPairs d.program.definitions.val).length + 1 ≤
    Usize.max
  members : (d.program.definitions.val.map fun D => D.members.val.length).sum + 1 ≤ Usize.max
  tables : (d.program.definitions.val.map fun D => D.tables.val.length).sum + 1 ≤ Usize.max
  annotations : d.annotations.members.val.length + 1 ≤ Usize.max
  search : ∀ p, eval.context.intern_sizes d.program = ok p → TableSpec.SearchRoom p

theorem new_of_room {d : CtxData} {c : Ctx} (hrep : CtxDataRep d c) (hc : c.prog.Counted)
    (room : PreparedRoom d) :
    ∃ p ctx, eval.context.Prepared.new d.program d.annotations = .ok p ∧
      eval.context.Ctx.new p d.request = .ok ctx ∧ CtxRep ctx d.heap c ∧ WfCtx ctx d.heap := by
  have hcap := room.nodes
  obtain ⟨hpr, hwp, hann, hwa, hspots, hreq, hwr, hwh, hnl, hsl⟩ := hrep
  have hv : ∀ n ∈ d.program.exprs.nodes.val, NodeValid n := fun n hn => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hn
    exact hwp.1.2.2 i n hi
  obtain ⟨p1, hp1, E, rfl, hinv, hvE, hpre, hlen, -⟩ :=
    spec_imp_exists (intern_sizes_spec d.program hv hwp.1 (defsPairs_names hpr) hwp.2 hsl hcap)
  have hwE : WfExprs E.nodes.val := wfExprs_new hwp.1 hinv hvE
  have hprE := programRep_mono hpr hpre
  have hrows : (defsPairs d.program.definitions.val).length + 1 ≤ Usize.max := by omega
  have hS : (spotKeys c.prog).length + 1 ≤ Usize.max := by
    rw [spotKeys_length, ← defsPairs_count hpr]
    exact hrows
  rw [defsPairs_length] at hrows
  obtain ⟨p, hp, hpp, hpa, hT⟩ := spec_imp_exists (TableSpec.prepared_new_spec d.program
    d.annotations hp1 (searchOk_of_room hprE hwE hc c.ann (room.search _ hp1)) room.members
    room.tables hrows (by simp only; omega) room.annotations
    (spotKeys c.prog) (unitRanks_in_spots hspots) hS)
  refine ⟨p, _, hp, rfl, ?_, ?_⟩
  · simp only [hpp, hpa]
    exact ⟨hprE, hann, hreq⟩
  · simp only [hpp, hpa]
    exact ⟨⟨hwE, hinv.index⟩, hwa, HeapSpec.wfHeap_extend_nodes hwh hpre hwE, hwr, hT⟩

theorem newRefines_of (hb : NewBound) : NewRefines := by
  intro d c hrep hc
  exact new_of_room hrep hc.1.2.2.1
    ⟨hb d c hrep hc, members_room hrep.1 hc.1, tables_room hrep.1 hc.1,
      ann_members_room hrep.2.2.2.1 hc.1.1, fun _ _ => Or.inl (usize_max_64 hc.1.1)⟩

theorem newRefines : NewRefines := newRefines_of newBound

end Lemma.Link.Encode
