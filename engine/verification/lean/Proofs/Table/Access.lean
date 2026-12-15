module
public import Proofs.Table.Get

/-! The lookups of a context (`eval/context.rs`) from the tables that agree with its program and
annotations (`TablesRep`): each accessor gives the first match of the search it stands for. For
each, the statement in the terms of `TablesRep` (`member_index_spec`, `size_of_expr_spec`,
`application_spec`, ...) and the statement as a search in the program or the annotations
(`member_find`, `size_row_find`, `member_rank_find`, ...). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.TableSpec

open Lemma.Ir Lemma.Link Lemma.Link.HeapSpec

/-! ## Searches -/

theorem beq_val (a b : Usize) : (a.val == b.val) = decide (a = b) := by
  by_cases h : a = b
  · simp [h]
  · have : a.val ≠ b.val := fun e => h (usize_ext e)
    simp [h, this]

/-- The element at the first index that satisfies a test is the first element that does. -/
theorem find?_of_findIdx? {α : Type} {l : List α} {p : α → Bool} {k : Nat}
    (h : l.findIdx? p = some k) : ∃ x, l[k]? = some x ∧ l.find? p = some x := by
  obtain ⟨hk, hpk, hbefore⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  refine ⟨l[k], List.getElem?_eq_getElem hk, List.find?_eq_some_iff_getElem.mpr
    ⟨hpk, k, hk, rfl, fun j hj => by simpa using hbefore j hj⟩⟩

/-- No element satisfies a test when no index does. -/
theorem find?_none_of_findIdx? {α : Type} {l : List α} {p : α → Bool}
    (h : l.findIdx? p = none) : l.find? p = none :=
  List.find?_eq_none.mpr fun x hx => by simpa using List.findIdx?_eq_none_iff.mp h x hx

theorem onTwo_zero (g : Nat → Nat → Option Nat) (a b : Nat) : onTwo g a b (0#usize).val = g a b := by
  simp [onTwo]

/-! ## Members -/

/-- `Ctx::member_index`: the position of the first member of the definition with the label. -/
theorem member_index_spec {ctx : eval.context.Ctx}
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (d l : Usize) :
    eval.context.Ctx.member_index ctx d l ⦃ r =>
      r.map (·.val) = memberAt ctx.program d.val l.val ⦄ := by
  unfold eval.context.Ctx.member_index
  refine spec_mono (get_rep hT.1 d l 0#usize) ?_
  intro r hr
  rw [hr, onTwo_zero]

/-- `Ctx::member_index` as the search of the members of the definition. -/
theorem member_index_find {ctx : eval.context.Ctx}
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (d l : Usize) :
    eval.context.Ctx.member_index ctx d l ⦃ r =>
      match ctx.program.definitions.val[d.val]? with
      | none => r = none
      | some D => r.map (·.val) = D.members.val.findIdx? (fun m => decide (m.label = l)) ⦄ := by
  refine spec_mono (member_index_spec hT d l) ?_
  intro r hr
  unfold memberAt at hr
  cases hD : ctx.program.definitions.val[d.val]? with
  | none =>
    rw [hD] at hr
    cases r with
    | none => rfl
    | some _ => simp at hr
  | some D =>
    rw [hD] at hr
    simp only [Option.bind_some] at hr
    rw [hr]
    congr 1
    funext m
    exact beq_val _ _

/-- The member at the position that `Ctx::member_index` gives, as the search of the members. -/
theorem member_at_index {ctx : eval.context.Ctx}
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (d l : Usize) :
    ∃ o, eval.context.Ctx.member_index ctx d l = ok o ∧
      match o with
      | none => ∀ D, ctx.program.definitions.val[d.val]? = some D →
          D.members.val.find? (fun m => decide (m.label = l)) = none
      | some k => ∃ D m, ctx.program.definitions.val[d.val]? = some D ∧
          D.members.val[k.val]? = some m ∧
          D.members.val.find? (fun m => decide (m.label = l)) = some m := by
  obtain ⟨o, ho, hov⟩ := spec_imp_exists (member_index_find hT d l)
  refine ⟨o, ho, ?_⟩
  cases hD : ctx.program.definitions.val[d.val]? with
  | none =>
    rw [hD] at hov
    subst hov
    intro D hD'
    simp at hD'
  | some D =>
    rw [hD] at hov
    cases o with
    | none =>
      intro D' hD'
      cases hD'
      exact find?_none_of_findIdx? (by simpa using hov.symm)
    | some k =>
      obtain ⟨m, hm, hf⟩ := find?_of_findIdx? (by simpa using hov.symm)
      exact ⟨D, m, rfl, hm, hf⟩

/-- A field of the member that `Ctx::member_index` finds, as the search of the members. -/
theorem member_field_find {ctx : eval.context.Ctx} {β : Type} (fld : ir.program.Member → β)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (d l : Usize) :
    (do
      let o ← eval.context.Ctx.member_index ctx d l
      match o with
      | none => ok none
      | some k =>
        let d1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          ir.program.Definition) ctx.program.definitions d
        let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          ir.program.Member) d1.members k
        ok (some (fld m)) : Result (Option β)) ⦃ r =>
      match ctx.program.definitions.val[d.val]? with
      | none => r = none
      | some D => r = (D.members.val.find? (fun m => decide (m.label = l))).map fld ⦄ := by
  obtain ⟨o, ho, hov⟩ := member_at_index hT d l
  rw [ho, bind_ok]
  cases o with
  | none =>
    rw [spec_ok]
    split
    · rfl
    · next D hD => rw [hov D hD]; rfl
  | some k =>
    obtain ⟨D, m, hD, hm, hf⟩ := hov
    dsimp only
    rw [vec_index_ok hD, bind_ok, vec_index_ok hm, bind_ok, spec_ok, hD]
    dsimp only
    rw [hf]
    rfl

/-- `Ctx::member`: the first member of the definition with the label. -/
theorem member_find {ctx : eval.context.Ctx}
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (d l : Usize) :
    eval.context.Ctx.member ctx d l ⦃ r =>
      match ctx.program.definitions.val[d.val]? with
      | none => r = none
      | some D => r = D.members.val.find? (fun m => decide (m.label = l)) ⦄ := by
  unfold eval.context.Ctx.member
  refine spec_mono (member_field_find id hT d l) ?_
  intro r hr
  cases hD : ctx.program.definitions.val[d.val]? with
  | none => rw [hD] at hr; exact hr
  | some D => rw [hD] at hr; simpa using hr

/-- `Ctx::member_expr`: the expression of the first member of the definition with the label. -/
theorem member_expr_find {ctx : eval.context.Ctx}
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (d l : Usize) :
    eval.context.Ctx.member_expr ctx d l ⦃ r =>
      match ctx.program.definitions.val[d.val]? with
      | none => r = none
      | some D => r = (D.members.val.find? (fun m => decide (m.label = l))).map (·.expr) ⦄ := by
  unfold eval.context.Ctx.member_expr
  exact member_field_find (·.expr) hT d l

/-- `Ctx::about`: the member that the first member of the definition with the label is about. -/
theorem about_find {ctx : eval.context.Ctx}
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (d l : Usize) :
    eval.context.Ctx.about ctx d l ⦃ r =>
      match ctx.program.definitions.val[d.val]? with
      | none => r = none
      | some D => r = (D.members.val.find? (fun m => decide (m.label = l))).map (·.about) ⦄ := by
  unfold eval.context.Ctx.about
  exact member_field_find (·.about) hT d l

/-! ## The sizes of units -/

/-- `Ctx::size_row`: the size of the first row with the unit in the first table of the measure of
the definition. -/
theorem size_row_find {ctx : eval.context.Ctx}
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (d m u : Usize) :
    eval.context.Ctx.size_row ctx d m u ⦃ r =>
      match ctx.program.definitions.val[d.val]? with
      | none => r = none
      | some D =>
        r = ((D.tables.val.find? (fun t => decide (t.measure = m))).bind fun t =>
          (t.rows.val.find? (fun x => decide (x.name = u))).map (·.size)) ⦄ := by
  unfold eval.context.Ctx.size_row
  obtain ⟨o, ho, hov⟩ := spec_imp_exists (get_rep hT.2.1 d m 0#usize)
  rw [ho, bind_ok]
  rw [onTwo_zero] at hov
  unfold measureTableAt at hov
  cases hD : ctx.program.definitions.val[d.val]? with
  | none =>
    rw [hD] at hov
    cases o with
    | none => simp [spec_ok]
    | some _ => simp at hov
  | some D =>
    rw [hD] at hov
    simp only [Option.bind_some] at hov
    have hp : (fun t : ir.program.Table => t.measure.val == m.val) =
        (fun t => decide (t.measure = m)) := by funext t; exact beq_val _ _
    rw [hp] at hov
    cases o with
    | none =>
      simp only [spec_ok]
      rw [find?_none_of_findIdx? (by simpa using hov.symm)]
      rfl
    | some t =>
      obtain ⟨T, hT', hfT⟩ := find?_of_findIdx? (by simpa using hov.symm)
      dsimp only
      rw [hfT, Option.bind_some]
      obtain ⟨o2, ho2, ho2v⟩ := spec_imp_exists (get_rep hT.2.2.1 d t u)
      rw [ho2, bind_ok]
      unfold unitRowAt at ho2v
      rw [hD] at ho2v
      simp only [Option.bind_some, hT'] at ho2v
      have hq : (fun x : ir.program.UnitRow => x.name.val == u.val) =
          (fun x => decide (x.name = u)) := by funext x; exact beq_val _ _
      rw [hq] at ho2v
      cases o2 with
      | none =>
        simp only [spec_ok]
        rw [find?_none_of_findIdx? (by simpa using ho2v.symm)]
        rfl
      | some r =>
        obtain ⟨R, hR, hfR⟩ := find?_of_findIdx? (by simpa using ho2v.symm)
        dsimp only
        rw [vec_index_ok hD, bind_ok, vec_index_ok hT', bind_ok, vec_index_ok hR, bind_ok, spec_ok,
          hfR]
        rfl

/-- `Ctx::size_of_expr`: the id of the first node `sizeOf m u`, when the program has one. -/
theorem size_of_expr_spec {ctx : eval.context.Ctx}
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (m u : Usize)
    (hex : ∃ i : Nat, ctx.program.exprs.nodes.val[i]? = some (ir.program.Node.SizeOf m u)) :
    eval.context.Ctx.size_of_expr ctx m u ⦃ i =>
      sizeOfAt ctx.program m.val u.val = some i.val ∧
        ctx.program.exprs.nodes.val[i.val]? = some (ir.program.Node.SizeOf m u) ⦄ := by
  unfold eval.context.Ctx.size_of_expr
  obtain ⟨o, ho, hov⟩ := spec_imp_exists (get_rep hT.2.2.2.1 m u 0#usize)
  rw [ho, bind_ok]
  rw [onTwo_zero] at hov
  unfold sizeOfAt at hov
  cases o with
  | none =>
    exfalso
    obtain ⟨i, hi⟩ := hex
    have := List.findIdx?_eq_none_iff.mp (by simpa using hov.symm)
      _ (List.mem_of_getElem? hi)
    simp [isSizeOf] at this
  | some i =>
    obtain ⟨hk, hpk, -⟩ := List.findIdx?_eq_some_iff_getElem.mp (by simpa using hov.symm)
    simp only [spec_ok]
    refine ⟨by unfold sizeOfAt; simpa using hov.symm, ?_⟩
    rw [List.getElem?_eq_getElem hk]
    revert hpk
    cases ctx.program.exprs.nodes.val[i.val] with
    | SizeOf a b =>
      intro hpk
      simp only [isSizeOf, Bool.and_eq_true, beq_iff_eq] at hpk
      rw [usize_ext hpk.1, usize_ext hpk.2]
    | _ => simp [isSizeOf]

/-- `Ctx::size_of_expr` stands for the expression `sizeOf` of the measure and the unit. -/
theorem size_of_expr_rep {ctx : eval.context.Ctx}
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) {m u : Usize} {ml ul : Nat}
    (hm : NatRep m ml) (hu : NatRep u ul)
    (hex : ∃ i, ExprRep ctx.program.exprs.nodes.val i (.sizeOf ml ul)) :
    eval.context.Ctx.size_of_expr ctx m u ⦃ i =>
      ExprRep ctx.program.exprs.nodes.val i.val (.sizeOf ml ul) ⦄ := by
  have hex' : ∃ i : Nat, ctx.program.exprs.nodes.val[i]? = some (ir.program.Node.SizeOf m u) := by
    obtain ⟨i, hi⟩ := hex
    cases hi with
    | @sizeOf _ m' u' _ _ h hm' hu' =>
      have e1 : m' = m := usize_ext (hm'.1.trans hm.1.symm)
      have e2 : u' = u := usize_ext (hu'.1.trans hu.1.symm)
      subst e1 e2
      exact ⟨i, h⟩
  refine spec_mono (size_of_expr_spec hT m u hex') ?_
  rintro i ⟨-, hi⟩
  exact .sizeOf hi hm hu

/-! ## Ranks -/

/-- `Ctx::member_rank`: the rank of the root of the first annotation of the member, and 0 when it
has none. -/
theorem member_rank_find {ctx : eval.context.Ctx}
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (d l : Usize)
    (hroots : ∀ m ∈ ctx.annotations.members.val, m.root.val < ctx.annotations.nodes.val.length) :
    eval.context.Ctx.member_rank ctx d l ⦃ r =>
      (ctx.annotations.members.val.find?
          (fun x => x.definition.val == d.val && x.label.val == l.val) = none → r.val = 0) ∧
      ∀ x, ctx.annotations.members.val.find?
          (fun x => x.definition.val == d.val && x.label.val == l.val) = some x →
        ∃ n, ctx.annotations.nodes.val[x.root.val]? = some n ∧ r.val = n.rank.val ⦄ := by
  unfold eval.context.Ctx.member_rank
  obtain ⟨o, ho, hov⟩ := spec_imp_exists (get_rep hT.2.2.2.2.2.1 d l 0#usize)
  rw [ho, bind_ok]
  rw [onTwo_zero] at hov
  unfold memberAnnAt at hov
  cases o with
  | none =>
    simp only [spec_ok]
    have hf := find?_none_of_findIdx? hov.symm
    refine ⟨fun _ => rfl, fun x hx => ?_⟩
    rw [hf] at hx
    cases hx
  | some i =>
    obtain ⟨x, hx, hf⟩ := find?_of_findIdx? hov.symm
    have hxr := hroots x (List.mem_of_getElem? hx)
    obtain ⟨n, hn⟩ : ∃ n, ctx.annotations.nodes.val[x.root.val]? = some n :=
      ⟨_, List.getElem?_eq_getElem hxr⟩
    dsimp only
    rw [vec_index_ok hx, bind_ok, vec_index_ok hn, bind_ok, spec_ok]
    refine ⟨fun h => (by rw [hf] at h; cases h), fun y hy => ?_⟩
    rw [hf] at hy
    cases hy
    exact ⟨n, hn, rfl⟩

/-- `Ctx::unit_rank`: the rank of the first rank of the unit, and 0 when it has none. -/
theorem unit_rank_find {ctx : eval.context.Ctx}
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (d m u : Usize) :
    eval.context.Ctx.unit_rank ctx d m u ⦃ r =>
      (ctx.annotations.unit_ranks.val.find?
          (fun x => x.definition.val == d.val && x.measure.val == m.val && x.unit.val == u.val) =
          none → r.val = 0) ∧
      ∀ x, ctx.annotations.unit_ranks.val.find?
          (fun x => x.definition.val == d.val && x.measure.val == m.val && x.unit.val == u.val) =
          some x → r.val = x.rank.val ⦄ := by
  unfold eval.context.Ctx.unit_rank
  obtain ⟨o, ho, hov⟩ := spec_imp_exists (get_rep hT.2.2.2.2.2.2 d m u)
  rw [ho, bind_ok]
  unfold unitRankAt at hov
  cases o with
  | none =>
    simp only [spec_ok]
    have hf := find?_none_of_findIdx? hov.symm
    refine ⟨fun _ => rfl, fun x hx => ?_⟩
    rw [hf] at hx
    cases hx
  | some i =>
    obtain ⟨x, hx, hf⟩ := find?_of_findIdx? hov.symm
    dsimp only
    rw [vec_index_ok hx, bind_ok, spec_ok]
    refine ⟨fun h => (by rw [hf] at h; cases h), fun y hy => ?_⟩
    rw [hf] at hy
    cases hy
    rfl

/-! ## Applications -/

/-- No root of the definition `d` reaches an application with the name `n`. -/
def AppNone (rp : ir.program.Program) (d n : Nat) : Prop :=
  ∀ D, rp.definitions.val[d]? = some D → ∀ r ∈ defRoots D,
    ∀ e, ¬ ApplicationFrom rp.exprs.nodes.val n r.2.val e

/-- The node `e` is an application with the name `n` that the first root of the definition `d` that
reaches one reaches, the first in the order of the search from that root, and `o` is the label of
that root. -/
def AppFirst (rp : ir.program.Program) (d n : Nat) (o : Option Usize) (e : Nat) : Prop :=
  ∃ (D : ir.program.Definition) (i : Nat) (r : Option Usize × Usize),
    rp.definitions.val[d]? = some D ∧ (defRoots D)[i]? = some r ∧ o = r.1 ∧
    ApplicationFrom rp.exprs.nodes.val n r.2.val e ∧
    (∀ (j : Nat) (r' : Option Usize × Usize), j < i → (defRoots D)[j]? = some r' →
      ∀ e', ¬ ApplicationFrom rp.exprs.nodes.val n r'.2.val e') ∧
    (outsideOrder rp.exprs.nodes.val r.2.val).find? (isApplicationNamed rp.exprs.nodes.val n) =
      some e

/-- `Ctx::application`: the application with the name in the definition, and the label of the
root it is reached from (`ApplicationsRep`). -/
theorem application_spec {ctx : eval.context.Ctx}
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (d n : Usize) :
    eval.context.Ctx.application ctx d n ⦃ r =>
      match r with
      | none => AppNone ctx.program d.val n.val
      | some (o, e) => AppFirst ctx.program d.val n.val o e.val ⦄ := by
  obtain ⟨hw, hA⟩ := hT.2.2.2.2.1
  unfold eval.context.Ctx.application
  obtain ⟨o, ho, hov⟩ := spec_imp_exists (get_spec ctx.tables.application_of (d, n, 0#usize) hw)
  rw [ho, bind_ok]
  have hk := hA d.val n.val 0
  have hov' : o.map (·.val) = keyGet ctx.tables.application_of d.val n.val 0 := hov
  rw [← hov'] at hk
  cases o with
  | none =>
    simp only [spec_ok]
    exact hk rfl
  | some k =>
    obtain ⟨-, D, a, i, r, hD, ha, hr, hao, hfrom, hfirst⟩ := hk
    dsimp only
    rw [vec_index_ok ha, bind_ok, spec_ok]
    exact ⟨D, i, r, hD, hr, hao, hfrom, hfirst⟩

/-- `Ctx::applied_definition`: the definition that the application with the name in the definition
applies. -/
theorem applied_definition_spec {ctx : eval.context.Ctx}
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (d n : Usize) :
    eval.context.Ctx.applied_definition ctx d n ⦃ r =>
      match r with
      | none => AppNone ctx.program d.val n.val
      | some f => ∃ (o : Option Usize) (e : Nat) (n' : Usize)
          (args : alloc.vec.Vec ir.program.Argument), AppFirst ctx.program d.val n.val o e ∧
          ctx.program.exprs.nodes.val[e]? = some (.Apply f n' args) ∧ n'.val = n.val ⦄ := by
  unfold eval.context.Ctx.applied_definition
  obtain ⟨o, ho, hov⟩ := spec_imp_exists (application_spec hT d n)
  rw [ho, bind_ok]
  cases o with
  | none => simpa only [spec_ok] using hov
  | some p =>
    obtain ⟨ow, e⟩ := p
    have hf := hov
    obtain ⟨D, i, r, hD, hr, hao, hfrom, hfirst⟩ := hov
    obtain ⟨-, f, n', args, hnode, hn'⟩ := hfrom
    have hlt : e.val < ctx.program.exprs.nodes.val.length := (List.getElem?_eq_some_iff.mp hnode).1
    step as ⟨nd, hnd'⟩
    have : nd = ir.program.Node.Apply f n' args := by
      rw [List.getElem?_eq_getElem hlt] at hnode
      rw [hnd']; exact Option.some.inj hnode
    subst this
    simp only [spec_ok]
    exact ⟨ow, e.val, n', args, hf, hnode, hn'⟩

end Lemma.Link.TableSpec
