module
public import Proofs.Room.QueryRequest
public import Proofs.TypeSound.P_OccB

/-! A planner path and all argument labels fit in the operand slots of the checked forest. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir

namespace Lemma.Link.NarrowWalk

private theorem child_fits {a : Ann} {e : Expr} {F : Nat} {b : Bool}
    (shape : Ann.Fits a e) {c : Expr × Ann × Nat × Bool}
    (hc : c ∈ Expr.children F b a e) : Ann.Fits c.2.1 c.1 := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (Expr.children_part hc)
  obtain ⟨he, ha⟩ := List.getElem?_zip_eq_some.mp hi
  cases shape with
  | node _ h => exact h (c.2.1, c.1) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨ha, he⟩))

private theorem sub_occ {a : Ann} {r e : Expr} (shape : Ann.Fits a r) (sub : e.Sub r) :
    ∃ o ∈ Expr.occ 0 a r, o.1 = e ∧ Ann.Fits o.2.2.2 e := by
  induction sub using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨(r, 0, false, a), by simp [Expr.occ, Expr.occFuel], rfl, shape⟩
  | @head u p h _ ih =>
    obtain ⟨⟨p1, f, b, pa⟩, ho, rfl, fit⟩ := ih
    obtain ⟨i, hi⟩ := List.getElem?_of_mem h
    have hl : i < pa.parts.length := by
      cases fit with
      | node len _ => rw [len]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨c, hc, he, -⟩ := Expr.children_cover (F := f) (b := b) (e := p1) (a := pa) (q := (u,pa.parts[i]))
      (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hi, List.getElem?_eq_getElem hl⟩))
    exact ⟨_, Expr.mem_occ_child ho hc, he, he ▸ child_fits fit hc⟩

private theorem slots_flatMap {α : Type} (xs : List α) (f : α → List Expr)
    (bound : ∀ x ∈ xs, pathSlots (f x) + 1 ≤ (f x).length) :
    pathSlots (xs.flatMap f) + xs.length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp [pathSlots]
  | cons x xs ih =>
    have := bound x List.mem_cons_self
    have := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    rw [List.flatMap_cons, pathSlots_append, List.length_append, List.length_cons]
    omega

private theorem slots_occ {n F : Nat} {b : Bool} {a : Ann} {e : Expr}
    (hn : SizeOf.sizeOf e < n) (shape : Ann.Fits a e) :
    pathSlots ((Expr.occFuel n F b a e).map Prod.fst) + 1 ≤
      ((Expr.occFuel n F b a e).map Prod.fst).length := by
  induction n generalizing F b a e with
  | zero => omega
  | succ k ih =>
    have len : (Expr.children F b a e).length = e.parts.length := by
      cases shape with
      | node h _ =>
        unfold Expr.children
        split
        · split
          · rename_i _ _ _ _ hx _
            simp [hx]
          · simp [h]
        · simp [h]
    have bound := slots_flatMap (Expr.children F b a e)
      (fun c => (Expr.occFuel k c.2.2.1 c.2.2.2 c.2.1 c.1).map Prod.fst)
      (fun c hc => ih (by have := Expr.children_size hc; omega) (child_fits shape hc))
    rw [len] at bound
    rw [Expr.occFuel_succ, List.map_cons, List.map_flatMap, List.length_cons]
    change e.parts.length + pathSlots _ + 1 ≤ _ + 1
    rw [Nat.add_comm e.parts.length]
    exact Nat.add_le_add_right bound 1

private noncomputable def forest (P : Program) (A : Annotations) : List Expr :=
  P.definitions.zipIdx.flatMap fun p => (p.1.occs A p.2 0).map Prod.fst

private theorem forest_bound {P : Program} {A : Annotations}
    (shape : Shaped P A) (small : ¬ TooLarge P A) : pathSlots (forest P A) ≤ largest := by
  have count : (forest P A).length ≤ largest := by
    unfold forest
    simp only [List.length_flatMap, List.length_map]
    exact Nat.le_of_not_gt fun h => small (.inr (.inr (.inl h)))
  refine le_trans ?_ count
  unfold forest
  suffices ∀ xs : List (Definition × Nat), (∀ p ∈ xs, P.definitions[p.2]? = some p.1) →
      pathSlots (xs.flatMap fun p => (p.1.occs A p.2 0).map Prod.fst) ≤
        (xs.flatMap fun p => (p.1.occs A p.2 0).map Prod.fst).length by
    apply this
    rintro ⟨D,d⟩ h
    obtain ⟨i, hi⟩ := List.getElem?_of_mem h
    simp at hi
    obtain ⟨h1,h2⟩ := hi
    subst d
    exact h1
  intro xs
  induction xs with
  | nil => simp [pathSlots]
  | cons p xs ih =>
    intro h
    have tail := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have head := slots_flatMap (p.1.roots A p.2) (fun r => (Expr.occ 0 r.2 r.1).map Prod.fst)
      (fun r hr => slots_occ (Nat.lt_succ_self _) (shape _ _ (h p List.mem_cons_self) _ hr))
    rw [List.flatMap_cons, pathSlots_append, List.length_append, Definition.occs, List.map_flatMap]
    exact Nat.add_le_add (le_trans (Nat.le_add_right _ _) head) tail

private theorem in_forest {P : Program} {A : Annotations} (shape : Shaped P A)
    {e : Expr} (he : P.HasExpr e) (hne : e.parts ≠ []) : e ∈ forest P A := by
  obtain ⟨D, hD, hx⟩ := he
  obtain ⟨d, hd⟩ := List.getElem?_of_mem hD
  have root : ∃ r ∈ D.roots A d, e.Sub r.1 := by
    rcases hx with ⟨m, hm, hs⟩ | ⟨t, ht, r, hr, hs | rfl⟩
    · exact ⟨_, Definition.mem_roots.mpr (.inl ⟨m, hm, rfl⟩), hs⟩
    · exact ⟨_, Definition.mem_roots.mpr (.inr ⟨t, ht, r, hr, rfl⟩), hs⟩
    · exact (hne rfl).elim
  obtain ⟨r, hr, hs⟩ := root
  obtain ⟨o, ho, eq, -⟩ := sub_occ (shape d D hd _ hr) hs
  have hz : P.definitions.zipIdx[d]? = some (D, d) := by simp [hd]
  exact List.mem_flatMap.mpr ⟨(D,d), List.mem_of_getElem? hz,
    List.mem_map.mpr ⟨o, List.mem_flatMap.mpr ⟨r, hr, ho⟩, eq⟩⟩

private theorem cut_leaves (xs : List Expr) :
    pathSlots xs = pathSlots (xs.filter fun e => !e.parts.isEmpty) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    cases h : e.parts with
    | nil => simpa [List.filter_cons, h, pathSlots] using ih
    | cons => simp [h, pathSlots] at ih ⊢; exact ih

/-- Part sizes strictly decrease down a path, so every node along it occurs only once. -/
theorem path_of_plan {P : Program} {A : Annotations} (shape : Shaped P A)
    (small : ¬ TooLarge P A) (xs : List Expr) (chain : xs.IsChain (fun a b => b ∈ a.parts))
    (all : ∀ e ∈ xs, P.HasExpr e) : pathSlots xs ≤ largest := by
  have strict : xs.IsChain (fun a b => SizeOf.sizeOf b < SizeOf.sizeOf a) :=
    chain.imp fun _ _ h => Expr.sizeOf_lt_of_mem_parts h
  have nd : xs.Nodup := by
    have pair := strict.pairwise
    exact pair.imp (fun {_ b} h eq => by subst b; exact Nat.lt_irrefl _ h)
  have incl : xs.filter (fun e => !e.parts.isEmpty) ⊆ forest P A := by
    intro e he
    obtain ⟨mem, ne⟩ := List.mem_filter.mp he
    exact in_forest shape (all e mem) (by intro eq; simp [eq] at ne)
  obtain ⟨ys, perm, sub⟩ := List.subperm_iff.mp ((nd.filter _).subperm incl)
  rw [cut_leaves]
  refine le_trans ?_ (forest_bound shape small)
  unfold pathSlots
  rw [← (perm.map _).sum_eq]
  exact (sub.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

private def argumentLabels : Expr → List Nat
  | .apply _ _ args => args.map Prod.fst
  | _ => []

/-- Each named argument consumes a part of an application in the checked forest. -/
theorem labels_of_plan {P : Program} {A : Annotations} (shape : Shaped P A)
    (small : ¬ TooLarge P A) :
    ∃ labels : Finset Nat, labels.card ≤ largest ∧ ∀ l, ArgumentLabel P l → l ∈ labels := by
  refine ⟨((forest P A).flatMap argumentLabels).toFinset, ?_, ?_⟩
  · apply le_trans (List.toFinset_card_le _)
    rw [List.length_flatMap]
    refine le_trans (List.sum_le_sum ?_) (forest_bound shape small)
    intro e _
    cases e <;> simp [argumentLabels, Expr.parts]
  · rintro l ⟨d, n, args, hx, e, he⟩
    have hn : (Expr.apply d n args).parts ≠ [] := by
      have h : e ∈ (Expr.apply d n args).parts := List.mem_map.mpr ⟨(l,e), he, rfl⟩
      exact List.ne_nil_of_mem h
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_, in_forest shape hx hn,
      List.mem_map.mpr ⟨(l,e), he, rfl⟩⟩)

private theorem amount_wf {P : Program} {d : Nat} {e : Elem} {dim : Dimension}
    (wf : e.WF P d) (hd : Hnf.amountElemDim e = some dim) : Meas.WF P (.dimension dim) := by
  unfold Hnf.amountElemDim at hd
  split at hd <;> simp_all [Elem.WF, RangeOf.WF]

theorem axes_of_plan {P : Program} {A : Annotations} (typed : WellTyped P A)
    (small : ¬ TooLarge P A) (D : Definition) (hD : D ∈ P.definitions)
    (m : MemberDecl) (hm : m ∈ D.members) (dim : Dimension)
    (hd : Hnf.amountDim m.ty = some dim) (x : Nat) (hx : x ∈ Hnf.dimAxes dim) :
    x < Usize.max := by
  obtain ⟨d, hdD⟩ := List.getElem?_of_mem hD
  have wf := ((typed.2.2 d D hdD).2.1 m hm).1
  have ok : Meas.WF P (.dimension dim) := by
    cases t : m.ty <;> rw [t] at hd wf
    · exact amount_wf (d := d) wf hd
    · exact amount_wf (d := d) wf hd
    · cases hd
  have own := (ok.2 x (by simpa [Hnf.dimAxes] using hx)).1
  have := (List.getElem?_eq_some_iff.mp own).1
  have measures : P.measures.length ≤ largest := Nat.le_of_not_gt fun h => small (.inr (.inl h))
  have : 4294967295 ≤ Usize.max := by scalar_tac
  unfold largest at measures
  omega

private theorem scopes_sub {e r : Expr} (sub : e.Sub r) (root : ScopeFits r 0) : ScopeFits e 0 := by
  induction sub with
  | refl => exact root
  | tail _ step ih =>
    cases root with
    | node _ part _ => exact ih (part _ step)

/-- The input check is needed only at roots. Interned size lookups have no bodies. -/
theorem of_plan {P : Program} {A : Annotations} {L : Limits} (h : Planned P A L)
    (roots : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ r ∈ D.roots A d, ScopeFits r.1 0) :
    NarrowWalk P := by
  refine ⟨path_of_plan h.haccepted.hshaped h.hsmall, ?_,
    Nat.le_of_not_gt (fun hm => h.hsmall (.inr (.inl hm))),
    axes_of_plan h.haccepted.htyped h.hsmall, labels_of_plan h.haccepted.hshaped h.hsmall⟩
  rintro e ⟨D, hD, he⟩
  obtain ⟨d, hd⟩ := List.getElem?_of_mem hD
  rcases he with ⟨m, hm, hs⟩ | ⟨t, ht, r, hr, hs | rfl⟩
  · exact scopes_sub hs (roots d D hd _ (Definition.mem_roots.mpr (.inl ⟨m, hm, rfl⟩)))
  · exact scopes_sub hs (roots d D hd _ (Definition.mem_roots.mpr (.inr ⟨t, ht, r, hr, rfl⟩)))
  · exact .node (by decide) (by simp [Expr.parts]) (by simp [Expr.bodyOp?])

end Lemma.Link.NarrowWalk

namespace Lemma.Link

/-- The same storage checks as context preparation, plus the limit on nested list bodies,
suffice for request admission on a narrow target. -/
theorem BudgetInputs.of_setup {d : CtxData} {c : Ctx} {L : Limits}
    (rep : CtxDataRep d c) (enc : c.Encodable) (setup : Setup c c.ann L)
    (nodes : d.program.exprs.nodes.val.length + (Encode.defsPairs d.program.definitions.val).length + 1 ≤
      Usize.max)
    (tables : (d.program.definitions.val.map fun D => D.tables.val.length).sum + 1 ≤ Usize.max)
    (annotations : d.annotations.members.val.length + 1 ≤ Usize.max)
    (stack : 1 + (d.program.exprs.nodes.val.map fun n => (nodeParts n).length).sum ≤ Usize.max)
    (roots : ∀ (i : Nat) (D : Definition), c.prog.definitions[i]? = some D →
      ∀ r ∈ D.roots c.ann i, ScopeFits r.1 0) : BudgetInputs d.program d.annotations c.prog c.ann := by
  obtain ⟨hp, hw, ha, hwf, -, -, -, -, -, hsl⟩ := rep
  have inv := Encode.NewInv.refl _ hw.2 hsl
  have definitions : c.prog.definitions.length ≤ largest :=
    Nat.le_of_not_gt fun h => setup.planned.hsmall (.inl h)
  have fuel : d.program.definitions.val.length < Usize.max := by
    rw [hp.1.length_eq]
    exact definitions.trans_lt (by unfold largest; scalar_tac)
  rw [Encode.defsPairs_length] at nodes
  exact ⟨hp, hw, ha, hwf, ⟨.inr (NarrowWalk.of_plan setup.planned roots), enc.1⟩, enc.2.1,
    PlanWorkspace.of_setup hp hw setup fuel tables (by omega) annotations
      ((Nat.add_le_add_left inv.partsTotal 1).trans stack)⟩

open Encode Result in
/-- Preparing the program only adds size leaves. They do not consume additional search stack
entries, so the same bounds hold when request admission runs on a prepared context. -/
theorem BudgetInputs.prepared {d : CtxData} {c : Ctx} {L : Limits}
    (rep : CtxDataRep d c) (setup : Setup c c.ann L)
    (inputs : BudgetInputs d.program d.annotations c.prog c.ann)
    (nodes : d.program.exprs.nodes.val.length + (defsPairs d.program.definitions.val).length + 1 ≤
      Usize.max)
    (stack : 1 + (d.program.exprs.nodes.val.map fun n => (nodeParts n).length).sum ≤ Usize.max)
    {p : eval.context.Prepared}
    (call : eval.context.Prepared.new d.program d.annotations = ok p) :
    BudgetInputs p.program p.annotations c.prog c.ann := by
  obtain ⟨hp, hw, ha, hwf, walk, ann, space⟩ := inputs
  obtain ⟨-, -, -, -, -, -, -, -, -, hsl⟩ := rep
  have valid : ∀ n ∈ d.program.exprs.nodes.val, NodeValid n := by
    intro n hn
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hn
    exact hw.1.2.2 i n hi
  obtain ⟨q, hq, E, rfl, inv, validE, pre, -, -⟩ :=
    Lemma.Proofs.spec_imp_exists (intern_sizes_spec d.program valid hw.1 (defsPairs_names hp) hw.2 hsl nodes)
  unfold eval.context.Prepared.new at call
  rw [hq, bind_ok] at call
  obtain ⟨tables, -, done⟩ := (HeapSpec.bind_eq_ok _ _ _).mp call
  obtain rfl := Result.ok_injective done
  have hwE : WfProgram ⟨E, d.program.definitions, d.program.measures, d.program.root⟩ :=
    ⟨wfExprs_new hw.1 inv validE, inv.index⟩
  exact ⟨programRep_mono hp pre, hwE, ha, hwf, walk, ann,
    PlanWorkspace.of_setup (programRep_mono hp pre) hwE setup space.fuel space.tables space.rows
      space.annotations ((Nat.add_le_add_left inv.partsTotal 1).trans stack)⟩

end Lemma.Link
