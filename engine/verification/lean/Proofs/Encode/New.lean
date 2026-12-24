module
public import Proofs.Encode.Exprs
public import Proofs.Encode.ExprSlots
public import Proofs.Encode.TyExists
public import Proofs.Encode.IntakeLink
public import Proofs.Table.AppsTable
public import Proofs.Table.AppsReach
public import Proofs.Table.BuildAnn
public import Proofs.Table.BuildRows
public import Proofs.Heap.Parts
public import Proofs.CommonRust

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

/-- What the loop that interns the `sizeOf` nodes of a list of pairs gives. -/
theorem intern_rows_spec (E0 : ir.program.Exprs) (table : ir.program.Table)
    (h0 : WfExprs E0.nodes.val)
    (hb : ∀ p ∈ (rowPairs table), p.1.val < nameLimit ∧ p.2.val < nameLimit) :
    ∀ (E : ir.program.Exprs) (s : Usize), s.val ≤ table.rows.val.length → NewInv E0 E →
      (∀ n ∈ E.nodes.val, NodeValid n) →
      E.nodes.val.length + (table.rows.val.length - s.val) + 1 ≤ Usize.max →
      eval.context.intern_rows_loop E table s ⦃ E' =>
        NewInv E0 E' ∧ (∀ n ∈ E'.nodes.val, NodeValid n) ∧ E.nodes.val <+: E'.nodes.val ∧
        E'.nodes.val.length ≤ E.nodes.val.length + (table.rows.val.length - s.val) ∧
        (∀ p ∈ (rowPairs table).drop s.val, ∃ i : Nat, E'.nodes.val[i]? = some (ir.program.Node.SizeOf p.1 p.2)) ⦄ := by
  intro E s hs hinv hv hcap
  unfold eval.context.intern_rows_loop
  apply loop.spec_decr_nat
    (measure := fun (q : ir.program.Exprs × Usize) => table.rows.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ table.rows.val.length ∧ s.val ≤ q.2.val ∧ NewInv E0 q.1 ∧
      (∀ n ∈ q.1.nodes.val, NodeValid n) ∧ E.nodes.val <+: q.1.nodes.val ∧
      q.1.nodes.val.length + (table.rows.val.length - q.2.val) + 1 ≤ Usize.max ∧
      q.1.nodes.val.length ≤ E.nodes.val.length + (q.2.val - s.val) ∧
      (∀ k, s.val ≤ k → k < q.2.val → ∀ p, (rowPairs table)[k]? = some p →
        ∃ i : Nat, q.1.nodes.val[i]? = some (ir.program.Node.SizeOf p.1 p.2)))
  · rintro ⟨e, i⟩ ⟨hi, his, hin, hvv, hpre, hc, hlen0, hpres⟩
    simp only at hi his hin hvv hpre hc hlen0 hpres ⊢
    unfold eval.context.intern_rows_loop.body
    dsimp only
    split_ifs with h
    · have hlt : i.val < table.rows.val.length := by scalar_tac
      step as ⟨row, hrow⟩
      let x1 := table.measure
      let x2 := row.name
      have idx : (rowPairs table)[i.val]? = some (x1,x2) := by
        rw [rowPairs,List.getElem?_map,List.getElem?_eq_getElem hlt,← hrow]
        rfl
      have hcap' : e.nodes.val.length + 2 ≤ Usize.max := by omega
      have hbx : x1.val < nameLimit ∧ x2.val < nameLimit :=
        hb (x1, x2) (List.mem_of_getElem? idx)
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
          rw [idx,Option.some.injEq] at hp
          subst p
          exact hI.has
    · simp only [spec_ok]
      have hl : i.val = table.rows.val.length := by scalar_tac
      refine ⟨hin, hvv, hpre, by omega, ?_⟩
      intro p hp
      obtain ⟨k, hkp⟩ := List.mem_iff_getElem?.mp hp
      rw [List.getElem?_drop] at hkp
      exact hpres (s.val + k) (by omega) (by
        have lt := (List.getElem?_eq_some_iff.mp hkp).1
        rw [rowPairs_length] at lt
        omega) p hkp
  · exact ⟨hs, le_rfl, hinv, hv, List.prefix_refl _, hcap, by simp, fun k h1 h2 => by dsimp only at h1 h2; omega⟩

theorem tablesPairs_drop (ts : List ir.program.Table) (t : Nat) (h : t < ts.length) :
    tablesPairs (ts.drop t) = rowPairs ts[t] ++ tablesPairs (ts.drop (t + 1)) := by
  unfold tablesPairs
  rw [List.drop_eq_getElem_cons h, List.flatMap_cons]

/-- Intern a definition in table order. Each row extends the same expression table,
including when a size was already interned by an earlier definition. -/
theorem intern_tables_spec (E0 : ir.program.Exprs) (D : ir.program.Definition)
    (h0 : WfExprs E0.nodes.val)
    (hb : ∀ p ∈ tablesPairs D.tables.val, p.1.val < nameLimit ∧ p.2.val < nameLimit)
    (E : ir.program.Exprs) (hinv : NewInv E0 E) (hv : ∀ n ∈ E.nodes.val, NodeValid n)
    (hcap : E.nodes.val.length + (tablesPairs D.tables.val).length + 1 ≤ Usize.max) :
    eval.context.intern_tables E D ⦃ E' =>
      NewInv E0 E' ∧ (∀ n ∈ E'.nodes.val, NodeValid n) ∧ E.nodes.val <+: E'.nodes.val ∧
      E'.nodes.val.length ≤ E.nodes.val.length + (tablesPairs D.tables.val).length ∧
      ∀ p ∈ tablesPairs D.tables.val, ∃ i : Nat, E'.nodes.val[i]? =
        some (ir.program.Node.SizeOf p.1 p.2) ⦄ := by
  unfold eval.context.intern_tables eval.context.intern_tables_loop
  apply loop.spec_decr_nat
    (measure := fun (q : ir.program.Exprs × Usize) => D.tables.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ D.tables.val.length ∧ NewInv E0 q.1 ∧
      (∀ n ∈ q.1.nodes.val, NodeValid n) ∧ E.nodes.val <+: q.1.nodes.val ∧
      q.1.nodes.val.length + (tablesPairs (D.tables.val.drop q.2.val)).length ≤
        E.nodes.val.length + (tablesPairs D.tables.val).length ∧
      ∀ p ∈ tablesPairs (D.tables.val.take q.2.val),
        ∃ i : Nat, q.1.nodes.val[i]? = some (ir.program.Node.SizeOf p.1 p.2))
  · rintro ⟨es, i⟩ ⟨hi, hin, valid, pre, space, seen⟩
    dsimp only at hi hin valid pre space seen ⊢
    unfold eval.context.intern_tables_loop.body
    dsimp only
    split_ifs with h
    · have lt : i.val < D.tables.val.length := by scalar_tac
      step as ⟨table,eq⟩
      have tail := tablesPairs_drop D.tables.val i.val lt
      rw [← eq] at tail
      rw [tail,List.length_append,rowPairs_length] at space
      have names : ∀ p ∈ rowPairs table, p.1.val < nameLimit ∧ p.2.val < nameLimit :=
        fun p hp => hb p (List.mem_flatMap.mpr ⟨table,by rw [eq]; exact List.getElem_mem lt,hp⟩)
      unfold eval.context.intern_rows
      step with intern_rows_spec E0 table h0 names es 0#usize (by simp) hin valid
        (by simp; omega) as ⟨next,inv,valid',pre',len,rows⟩
      step as ⟨j,hj⟩
      refine ⟨by omega,inv,valid',pre.trans pre',?_,?_,by omega⟩
      · simp only [hj]
        simp at len
        omega
      · intro p hp
        rw [hj,List.take_add_one,List.getElem?_eq_getElem lt,← eq] at hp
        simp only [tablesPairs,Option.toList_some,List.flatMap_append,List.flatMap_cons,
          List.flatMap_nil,List.append_nil,List.mem_append] at hp
        rcases hp with earlier | current
        · obtain ⟨k,hk⟩ := seen p earlier
          obtain ⟨more,he⟩ := pre'
          exact ⟨k,by rw [← he,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]; exact hk⟩
        · exact rows p (by simpa using current)
    · have last : i.val = D.tables.val.length := by scalar_tac
      simp only [spec_ok]
      rw [last,List.drop_length] at space
      rw [last,List.take_length] at seen
      exact ⟨hin,valid,pre,by simpa [tablesPairs] using space,seen⟩
  · simpa [hinv,tablesPairs] using hv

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
      eval.context.intern_sizes_loop program d ⦃ res =>
        ∃ E : ir.program.Exprs, res = (E, program.definitions, program.measures, program.root) ∧
          NewInv E0 E ∧ (∀ n ∈ E.nodes.val, NodeValid n) ∧
          program.exprs.nodes.val <+: E.nodes.val ∧
          E.nodes.val.length ≤
            program.exprs.nodes.val.length + (defsPairs (defs.val.drop d.val)).length ∧
          ∀ p ∈ defsPairs (defs.val.drop d.val), ∃ i : Nat, E.nodes.val[i]? =
            some (ir.program.Node.SizeOf p.1 p.2) ⦄ := by
  intro program d hdefs hd hinv hv hcap
  unfold eval.context.intern_sizes_loop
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
    unfold eval.context.intern_sizes_loop.body
    dsimp only
    split_ifs with h
    · have hlt : i.val < defs.val.length := by
        have : i.val < pr.definitions.val.length := by scalar_tac
        rw [hpd] at this; exact this
      have hdr := defsPairs_drop defs.val i.val hlt
      have hl0 : (tablesPairs defs.val[i.val].tables.val).length +
          (defsPairs (defs.val.drop (i.val + 1))).length + 1 ≤
            Usize.max - pr.exprs.nodes.val.length := by
        rw [hdr] at hc; simp only [List.length_append] at hc; omega
      rw [hpd,Lemma.Link.Meas.vindex_eq defs i hlt]
      simp only [bind_ok]
      have hbs : ∀ p ∈ tablesPairs defs.val[i.val].tables.val, p.1.val < nameLimit ∧ p.2.val < nameLimit :=
        fun p hp => hb p (List.mem_flatMap.mpr ⟨_,List.getElem_mem hlt,hp⟩)
      step with intern_tables_spec E0 _ h0 hbs pr.exprs hin hvv (by omega) as
        ⟨E1, hn1, hv1, hp1, hl1, hpr1⟩
      step as ⟨i1, hi1⟩
      have hdr1 : (defsPairs (defs.val.drop (i.val + 1))).length =
          (defsPairs (defs.val.drop (i1.val))).length := by
        rw [hi1]
      refine ⟨by omega, by omega, hpm, hpr, hn1, hv1, hpre.trans hp1, ?_, ?_, ?_, by omega⟩
      · rw [hdr] at hc
        simp only [List.length_append] at hc
        rw [← hdr1]
        omega
      · rw [hdr] at hcl
        simp only [List.length_append] at hcl
        rw [← hdr1]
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
          exact hp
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
  refine ⟨h1.imp fun a b hab => ⟨hab.1, hab.2.1, hab.2.2.1, hE _ _ hab.2.2.2.1, hab.2.2.2.2⟩, h2,
    h3.imp fun a b hab => ⟨hab.1, hab.2.imp fun x y hxy => ⟨hxy.1, hE _ _ hxy.2⟩⟩⟩

theorem programRep_mono {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    {E : ir.program.Exprs} (hpre : rp.exprs.nodes.val <+: E.nodes.val) :
    ProgramRep ⟨E, rp.definitions, rp.measures, rp.root⟩ P := by
  exact ⟨h.1.imp fun _ _ hab => defRep_mono hpre hab, h.2⟩

/-- Each row in the semantic program has a corresponding entry in the
    sequence traversed by the interner, including repeated unit names. -/
theorem interned_size_nodes {rp : ir.program.Program} {P : Program} {E : ir.program.Exprs}
    (h : ProgramRep rp P)
    (present : ∀ p ∈ defsPairs rp.definitions.val, ∃ i : Nat,
      E.nodes.val[i]? = some (ir.program.Node.SizeOf p.1 p.2)) :
    SizeNodesRust ⟨E, rp.definitions, rp.measures, rp.root⟩ P := by
  intro D hd t ht r hr
  obtain ⟨_,di⟩ := List.mem_iff_getElem?.mp hd
  obtain ⟨_,ti⟩ := List.mem_iff_getElem?.mp ht
  obtain ⟨_,ri⟩ := List.mem_iff_getElem?.mp hr
  obtain ⟨rd,rdAt,dRep⟩ := forall₂_getElem?' h.1 di
  obtain ⟨rt,rtAt,tRep⟩ := forall₂_getElem?' dRep.2.2 ti
  obtain ⟨rr,rrAt,rRep⟩ := forall₂_getElem?' tRep.2 ri
  have pair : (rt.measure,rr.name) ∈ defsPairs rp.definitions.val :=
    List.mem_flatMap.mpr ⟨rd,List.mem_of_getElem? rdAt,
      List.mem_flatMap.mpr ⟨rt,List.mem_of_getElem? rtAt,
        List.mem_map.mpr ⟨rr,List.mem_of_getElem? rrAt,rfl⟩⟩⟩
  obtain ⟨i,node⟩ := present _ pair
  exact ⟨i,.sizeOf node tRep.1 rRep.1⟩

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
theorem new_bound {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    (h : ProgramRep rp P) (hP : P.Fits) (hR : DataRoom rp ra) :
    rp.exprs.nodes.val.length + (defsPairs rp.definitions.val).length + 1 ≤ Usize.max := by
  have items := hP.items
  have large := (Program.largest_spec hP.2.2.1).1
  have rows := defsPairs_count h
  unfold DataRoom at hR
  unfold Program.rowCount at items
  omega

/-! ## The room of the tables of `Prepared::new` -/

/-- The members of all the definitions of a representable program are fewer than a `usize` counts. -/
theorem members_room {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hP : P.Fits) :
    (rp.definitions.val.map fun D => D.members.val.length).sum + 1 ≤ Usize.max := by
  have he := sum_forall₂_length (f := fun D : ir.program.Definition => D.members.val.length)
    (g := fun D : Definition => D.members.length) (fun _ _ hab => hab.1.length_eq) h.1
  rw [he]
  have items := hP.items
  have large := (Program.largest_spec hP.2.2.1).1
  unfold Program.memberCount at items
  omega

/-- The tables of all the definitions of a representable program are fewer than a `usize` counts. -/
theorem tables_room {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hP : P.Fits) :
    (rp.definitions.val.map fun D => D.tables.val.length).sum + 1 ≤ Usize.max := by
  have he := sum_forall₂_length (f := fun D : ir.program.Definition => D.tables.val.length)
    (g := fun D : Definition => D.tables.length) (fun _ _ hab => hab.2.2.length_eq) h.1
  rw [he]
  have items := hP.items
  have large := (Program.largest_spec hP.2.2.1).1
  unfold Program.tableCount at items
  omega

/-- The rows of all the tables of a representable program are fewer than a `usize` counts. -/
theorem rows_room {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hP : P.Fits) :
    (rp.definitions.val.map fun D => (D.tables.val.map fun t => t.rows.val.length).sum).sum + 1 ≤
      Usize.max := by
  rw [← defsPairs_length, defsPairs_count h]
  have items := hP.items
  have large := (Program.largest_spec hP.2.2.1).1
  unfold Program.rowCount at items
  omega

theorem discoveryReady_of {rp : ir.program.Program} {P : Program} {A : Annotations}
    (h : ProgramRep rp P) (below : TableSpec.PartsBelow rp.exprs.nodes.val)
    (hshaped : Shaped P A) (hA : Annotations.Fits P A) :
    TableSpec.DiscoveryReady rp ∧ TableSpec.SearchFits rp := by
  obtain ⟨room,fits⟩ := TableSpec.searchBounds_of_shaped h hshaped hA
  refine ⟨⟨room,below,?_⟩,fits⟩
  intro D hD r hr
  obtain ⟨Dl, hDl, h1⟩ := Lemma.Link.QuerySearch.forall₂_mem_left h.1 hD
  obtain ⟨rl, -, hex, -⟩ := defRoots_rep (A := A) (d := 0) h1 hr
  exact Lemma.Link.ExprRep.lt hex

/-- The search for the applications of an accepted program that the machine has room for is within
its bounds. -/
theorem searchOk_of {rp : ir.program.Program} {P : Program} {A : Annotations} (h : ProgramRep rp P)
    (hw : WfExprs rp.exprs.nodes.val) (hshaped : Shaped P A) (hA : Annotations.Fits P A) :
    TableSpec.SearchOk rp := by
  have ready := (discoveryReady_of h (partsBelow_of_wf hw) hshaped hA).1
  exact ⟨ready.1,hw,ready.2.2⟩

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

/-- The measure and the unit of each row of each table of a program that stands for a Lean program
are below the limit of names (`TableRep`). -/
theorem defsPairs_names {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P) :
    ∀ p ∈ defsPairs rp.definitions.val, p.1.val < nameLimit ∧ p.2.val < nameLimit := by
  intro p hp
  obtain ⟨d, hd, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨t, ht, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  obtain ⟨D, -, hD⟩ := Lemma.Link.QuerySearch.forall₂_mem_left h.1 hd
  obtain ⟨T, -, hT⟩ := Lemma.Link.QuerySearch.forall₂_mem_left hD.2.2 ht
  obtain ⟨R, -, hR⟩ := Lemma.Link.QuerySearch.forall₂_mem_left hT.2 hr
  exact ⟨hT.1.1 ▸ hT.1.2, hR.1.1 ▸ hR.1.2⟩

/-- `Prepared::make` and `Ctx::new` give a context that stands for that of the data, when the machine
has room for the program. -/
theorem new_of_room {d : CtxData} {c : Ctx} (hrep : CtxDataRep d c) (hP : c.prog.Fits)
    (hA : Annotations.Fits c.prog c.ann) (hR : DataRoom d.program d.annotations)
    (hshaped : Shaped c.prog c.ann) :
    ∃ p ctx, eval.context.Prepared.make d.program d.annotations = .ok p ∧
      eval.context.Ctx.new p d.request = .ok ctx ∧ CtxRep ctx d.heap c ∧ WfCtx ctx d.heap := by
  obtain ⟨hpr, hwp, hann, hwa, hspots, hreq, hwr, hwh, hnl, hsl⟩ := hrep
  have hcap := new_bound hpr hP hR
  have hanns : d.annotations.members.val.length + 1 ≤ Usize.max := by unfold DataRoom at hR; omega
  have hv : ∀ n ∈ d.program.exprs.nodes.val, NodeValid n := fun n hn => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hn
    exact hwp.1.2.2 i n hi
  obtain ⟨p1, hp1, E, rfl, hinv, hvE, hpre, hlen, present⟩ :=
    spec_imp_exists (intern_sizes_spec d.program hv hwp.1 (defsPairs_names hpr) hwp.2 hsl hcap)
  have hwE : WfExprs E.nodes.val := wfExprs_new hwp.1 hinv hvE
  have hprE := programRep_mono hpr hpre
  have hrows : (defsPairs d.program.definitions.val).length + 1 ≤ Usize.max := by omega
  have hS : (spotKeys c.prog).length + 1 ≤ Usize.max := by
    rw [spotKeys_length, ← defsPairs_count hpr]
    exact hrows
  rw [defsPairs_length] at hrows
  obtain ⟨p, hp, hpp, hpa, hT⟩ := spec_imp_exists (TableSpec.prepared_make_spec d.program
    d.annotations hp1 (searchOk_of hprE hwE hshaped hA) (members_room hprE hP)
    (tables_room hprE hP) hrows (by simp only; omega) hanns
    (spotKeys c.prog) (unitRanks_in_spots hspots) hS)
  refine ⟨p, _, hp, rfl, ?_, ?_⟩
  · simp only [hpp, hpa]
    exact ⟨hprE, hann, hreq, interned_size_nodes hpr present⟩
  · simp only [hpp, hpa]
    exact ⟨⟨hwE, hinv.index⟩, hwa, HeapSpec.wfHeap_extend_nodes hwh hpre hwE, hwr, hT⟩

/-- `Prepared::new` gives the context, or it stops for the room of the program. -/
theorem newRefines_of (hr : RoomRefines) : NewRefines := by
  intro d c hrep hc hacc
  obtain ⟨r, run, hroom⟩ := hr d.program d.annotations c.prog c.ann hrep.1 hrep.2.1 hrep.2.2.1
    hrep.2.2.2.1 hc.1 hc.2.1
  unfold eval.context.Prepared.new
  rw [run]
  cases r with
  | Err s =>
    refine ⟨.Err s, ?_, hroom⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u =>
    obtain ⟨p, ctx, hp, hnew, hctx, hwf⟩ :=
      new_of_room hrep hroom.1 hroom.2.1 hroom.2.2 hacc.hshaped
    refine ⟨.Ok p, ?_, ⟨hroom.1, hroom.2.1, hc.2.2⟩, ctx, hnew, hctx, hwf⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch, hp]

end Lemma.Link.Encode
