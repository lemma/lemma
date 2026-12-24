module
public import Proofs.Sites.U6SiteEdgesLoops
public import Proofs.Sites.U7Tables
public import Specification.Ir.MissingList

/-! The order of the edges of `graph::site_edges`: the edges of a definition are its steps below a
site in the order of `Program.siteSteps`, the applications in the order of the entries of the table
of applications, then the `given` lists of rows in the order of the members. The table of
`counted_tables` holds the applications of a definition in the order of the search of the plan,
each name once. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link Lemma.Proofs

namespace Lemma.Link.RoomUnit

open Lemma.Link.TableSpec Lemma.Link.Encode Lemma.Link.RoomSpan Lemma.Link.HeapSpec Lemma.Ir.Hnf

/-- The entries of the table of applications of each definition, in the order of the table, name
the applications of the definition in the order of the search of the plan, each name once
(`Program.applicationNames`). -/
def AppEntriesOrdered (t : eval.context.Tables) (P : Program) (A : Annotations) : Prop :=
  ∀ d, d < P.definitions.length →
    (t.application_of.entries.val.filter (fun e => decide (e.key.1.val = d))).map
      (fun e => e.key.2.1.val) = P.applicationNames A d

/-- An edge of the Rust stands for a step of the Lean: an application by its name or a label of a
list of rows, and the definition it leads to. -/
def StepRep (x : eval.heap.Seg × Usize) (s : Segment × Nat) : Prop :=
  (match x.1, s.1 with
    | .Application nm, .application n => nm.val = n
    | .Label lab, .label l => lab.val = l
    | _, _ => False) ∧ x.2.val = s.2

/-! ## The names of the table of applications -/

/-- The name of an application of the Rust is that of the expression it stands for. -/
theorem nameAt_rep {nodes : List ir.program.Node} {i : Nat} {x : Expr} (h : ExprRep nodes i x) :
    nameAt nodes i = match x with
      | .apply _ n _ => some n
      | _ => none := by
  have key : ∀ n, nameAt nodes i = some n ↔ ∃ f args, x = .apply f n args := by
    intro n
    rw [← exprRep_isApp h n, ← isAppNamed_iff_bool]
    unfold nameAt
    cases hn : nodes[i]? with
    | none =>
      simp only [Option.bind_none, Option.map_none, reduceCtorEq, false_iff]
      rintro ⟨f, n', args, h', -⟩
      rw [hn] at h'
      exact absurd h' (by simp)
    | some nd => exact (isAppNamed_iff hn).symm
  cases hx : nameAt nodes i with
  | some n =>
    obtain ⟨f, args, rfl⟩ := (key n).mp hx
    rfl
  | none =>
    cases x with
    | apply f n args =>
      have := (key n).mpr ⟨f, args, rfl⟩
      rw [hx] at this
      exact absurd this (by simp)
    | _ => rfl

theorem names_rep {nodes : List ir.program.Node} : ∀ {L : List Nat} {O : List Expr},
    List.Forall₂ (fun i (x : Expr) => ExprRep nodes i x) L O →
    L.filterMap (nameAt nodes) = O.filterMap fun x => match x with
      | .apply _ n _ => some n
      | _ => none
  | _, _, .nil => rfl
  | _, _, .cons hx h => by
    rename_i x _ _
    rw [List.filterMap_cons, List.filterMap_cons, nameAt_rep hx, names_rep h]
    cases x <;> rfl

/-- The names of the marked nodes of the walks from the roots of a definition are the names of its
applications in the order of the search of the plan. -/
theorem firstNames_application {nodes : List ir.program.Node} (hb : PartsBelow nodes) {P : Program}
    {A : Annotations} {d : Nat} {D : ir.program.Definition} {Dl : Definition}
    (hD : DefRep nodes D Dl) (hDl : P.definitions[d]? = some Dl) :
    firstNames nodes (visited nodes (defRoots D)) = P.applicationNames A d := by
  rw [firstNames_visited, Program.applicationNames, hDl]
  dsimp only
  rw [← List.filterMap_flatMap, names_rep (O := (Dl.rootsOf A d).flatMap fun r => r.2.1.outside)]
  · rfl
  refine Lemma.Link.Encode.forall₂_flatMap
    (Lemma.Link.Encode.defRoots_forall₂ (d := d) (A := A) hD) fun r _ rl _ hr => ?_
  exact order_outside hb (sizeOf rl.2.1 + 1) (r.2.val + 1) rl.2.1 r.2.val hr.1 (le_refl _) (by omega)

/-- The table of applications that `counted_tables` makes has the applications of each definition
in the order of the search of the plan. -/
theorem counted_tables_ordered {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A) (hshaped : Shaped P A)
    {t : eval.context.Tables} (ht : eval.context.counted_tables rp ra = ok t) :
    AppEntriesOrdered t P A := by
  have named := counted_tables_named hin hshaped ht
  obtain ⟨hprog, hwp, -⟩ := hin
  intro d hd
  obtain ⟨rd, D, hrd, hD, hdr⟩ := def_at rp P hprog d hd
  rw [← firstNames_application (partsBelow_of_wf hwp.1) hdr hD]
  exact named d rd hrd

/-! ## The edges -/

/-- The step of an application by its name. -/
noncomputable def appStep (P : Program) (A : Annotations) (d n : Nat) : Option (Segment × Nat) :=
  match P.application A d n with
  | some (_, .apply f _ _) => some (Segment.application n, f)
  | _ => none

/-- The steps of the applications of `d` among the first `k` entries. -/
noncomputable def appSteps (P : Program) (A : Annotations) (E : List eval.table.KeyEntry)
    (k d : Nat) : List (Segment × Nat) :=
  (((E.take k).filter (fun e => decide (e.key.1.val = d))).map
    (fun e => e.key.2.1.val)).filterMap (appStep P A d)

/-- The steps to the rows of the first `i` members of `d`. -/
noncomputable def rowSteps (P : Program) (d i : Nat) : List (Segment × Nat) :=
  match P.definitions[d]? with
  | none => []
  | some D => (List.range i).filterMap D.rowStep

/-- The edges after `k` entries of the table and the first `rows d` members of each definition `d`
are the steps of those, in their order. -/
def OInv (P : Program) (A : Annotations) (E : List eval.table.KeyEntry)
    (out : List (alloc.vec.Vec (eval.heap.Seg × Usize))) (k : Nat) (rows : Nat → Nat) : Prop :=
  out.length = P.definitions.length ∧ ∀ d v, out[d]? = some v →
    List.Forall₂ StepRep v.val (appSteps P A E k d ++ rowSteps P d (rows d))

theorem appSteps_succ {P : Program} {A : Annotations} {E : List eval.table.KeyEntry} {k : Nat}
    {ke : eval.table.KeyEntry} (hk : E[k]? = some ke) (d : Nat) :
    appSteps P A E (k + 1) d = appSteps P A E k d ++
      if ke.key.1.val = d then (appStep P A d ke.key.2.1.val).toList else [] := by
  unfold appSteps
  rw [List.take_add_one, hk, List.filter_append, List.map_append, List.filterMap_append]
  congr 1
  by_cases h : ke.key.1.val = d
  · cases hs : appStep P A d ke.key.2.1.val <;> simp [h, hs]
  · simp [h]

theorem rowSteps_succ {P : Program} {d i : Nat} {D : Definition} (hD : P.definitions[d]? = some D) :
    rowSteps P d (i + 1) = rowSteps P d i ++ (D.rowStep i).toList := by
  unfold rowSteps
  rw [hD]
  dsimp only
  rw [List.range_succ, List.filterMap_append]
  cases h : D.rowStep i <;> simp [h]

theorem rowSteps_zero (P : Program) (d : Nat) : rowSteps P d 0 = [] := by
  unfold rowSteps
  split <;> simp

theorem appSteps_length (P : Program) (A : Annotations) (E : List eval.table.KeyEntry) (k d : Nat) :
    (appSteps P A E k d).length ≤ k := by
  unfold appSteps
  refine (List.length_filterMap_le _ _).trans ?_
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem rowSteps_length (P : Program) (d i : Nat) : (rowSteps P d i).length ≤ i := by
  unfold rowSteps
  split
  · simp
  · exact (List.length_filterMap_le _ _).trans (by simp)

/-- The definition of the rows of a type. -/
theorem rowsOf_eq {T : Ty} {f : Nat} (h : T = .list (.inst {f}) ∨ T = .list (.row f)) :
    T.rowsOf = some f := by
  have ex : ∃ f, T = .list (.inst {f}) ∨ T = .list (.row f) := ⟨f, h⟩
  unfold Ty.rowsOf
  rw [dite_eq_left ex]
  have same := ex.choose_spec
  generalize ex.choose = g at same
  congr 1
  rcases h with h | h <;> rcases same with s | s <;> rw [h] at s <;> simp_all

theorem rowStep_of_edge {D : Definition} {i f : Nat} {m : MemberDecl} (hm : D.members[i]? = some m)
    (h : RowEdgeAt D i f) : D.rowStep i = some (Segment.label m.label, f) := by
  obtain ⟨m', hm', first, given, ty⟩ := h
  obtain rfl : m = m' := Option.some.inj (hm.symm.trans hm')
  unfold Definition.rowStep
  rw [hm, Option.bind_some, ite_eq_left ⟨first, given⟩, rowsOf_eq ty]
  rfl

theorem rowStep_none {D : Definition} {i : Nat} (h : ∀ f, ¬ RowEdgeAt D i f) :
    D.rowStep i = none := by
  unfold Definition.rowStep
  cases hm : D.members[i]? with
  | none => rfl
  | some m =>
    rw [Option.bind_some]
    split
    · next c =>
      unfold Ty.rowsOf
      split
      · next ex => exact absurd ⟨m, hm, c.1, c.2, ex.choose_spec⟩ (h ex.choose)
      · rfl
    · rfl

/-- An edge added to the list of one definition. -/
theorem oinv_push {P : Program} {A : Annotations} {E : List eval.table.KeyEntry}
    {out : List (alloc.vec.Vec (eval.heap.Seg × Usize))} {k k' : Nat} {rows rows' : Nat → Nat}
    (h : OInv P A E out k rows) {d : Nat} {v w : alloc.vec.Vec (eval.heap.Seg × Usize)}
    (hv : out[d]? = some v) {x : eval.heap.Seg × Usize} (hw : w.val = v.val ++ [x])
    {s : Segment × Nat} (hs : StepRep x s)
    (here : appSteps P A E k' d ++ rowSteps P d (rows' d) =
      (appSteps P A E k d ++ rowSteps P d (rows d)) ++ [s])
    (other : ∀ d', d' ≠ d → appSteps P A E k' d' ++ rowSteps P d' (rows' d') =
      appSteps P A E k d' ++ rowSteps P d' (rows d')) : OInv P A E (out.set d w) k' rows' := by
  refine ⟨by rw [List.length_set]; exact h.1, fun d' v' hv' => ?_⟩
  by_cases same : d' = d
  · subst same
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hv).1] at hv'
    obtain rfl := Option.some.inj hv'
    rw [here, hw]
    exact List.rel_append (h.2 d' v hv) (.cons hs .nil)
  · rw [List.getElem?_set_ne (Ne.symm same)] at hv'
    rw [other d' same]
    exact h.2 d' v' hv'

theorem oinv_same {P : Program} {A : Annotations} {E : List eval.table.KeyEntry}
    {out : List (alloc.vec.Vec (eval.heap.Seg × Usize))} {k k' : Nat} {rows rows' : Nat → Nat}
    (h : OInv P A E out k rows)
    (same : ∀ d, d < P.definitions.length → appSteps P A E k' d ++ rowSteps P d (rows' d) =
      appSteps P A E k d ++ rowSteps P d (rows d)) : OInv P A E out k' rows' :=
  ⟨h.1, fun d v hv => by
    rw [same d (by rw [← h.1]; exact (List.getElem?_eq_some_iff.mp hv).1)]
    exact h.2 d v hv⟩

/-- The loop of the applications gives their steps in the order of the entries. -/
theorem order_loop0_spec (ctx : eval.context.Ctx) (P : Program) (A : Annotations)
    (hA : AppAgree ctx P A) (n : Usize) (hn : n.val = P.definitions.length)
    (hroom : ctx.tables.application_of.entries.val.length < Usize.max)
    (out : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (i1 : Usize)
    (hi : i1.val ≤ ctx.tables.application_of.entries.val.length)
    (hinv : OInv P A ctx.tables.application_of.entries.val out.val i1.val (fun _ => 0)) :
    eval.query.graph.fill_site_edges_loop0 ctx.program.exprs ctx.program.definitions
      ctx.program.measures ctx.program.root ctx.annotations ctx.tables.members
      ctx.tables.measure_tables ctx.tables.unit_rows ctx.tables.size_of
      ctx.tables.application_of.entries ctx.tables.application_of.slots
      ctx.tables.applications ctx.tables.member_anns ctx.tables.unit_ranks
      ctx.request out n ctx.tables.application_of.entries i1 ⦃ out' =>
      OInv P A ctx.tables.application_of.entries.val out'.val
        ctx.tables.application_of.entries.val.length (fun _ => 0) ⦄ := by
  unfold eval.query.graph.fill_site_edges_loop0 eval.query.graph.fill_site_edges_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize)) × Usize) =>
      ctx.tables.application_of.entries.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ ctx.tables.application_of.entries.val.length ∧
      OInv P A ctx.tables.application_of.entries.val q.1.val q.2.val (fun _ => 0))
  · rintro ⟨o, k⟩ ⟨hk, hI⟩
    dsimp only at hk hI ⊢
    by_cases hkl : k.val < ctx.tables.application_of.entries.val.length
    · have hkl' : k < alloc.vec.Vec.len ctx.tables.application_of.entries :=
        (vec_len_lt _ k).mpr hkl
      simp only [hkl', ↓reduceIte]
      obtain ⟨ke, hke⟩ : ∃ ke, ctx.tables.application_of.entries.val[k.val]? = some ke :=
        ⟨_, List.getElem?_eq_getElem hkl⟩
      rw [vec_index_ok hke, bind_ok]
      have next := fun d => appSteps_succ (P := P) (A := A) hke d
      rcases hkey : ke.key with ⟨kd, kn, kc⟩
      simp only [hkey] at next
      by_cases hdn : kd.val < n.val
      · have hdn' : kd < n := by scalar_tac
        simp only [uncurry_apply_pair]
        simp only [hdn', ↓reduceIte, Std.bind_assoc]
        refine spec_bind (hA.agree kd kn) ?_
        rintro o2 ⟨hnone, hsome⟩
        cases o2 with
        | none =>
          simp only [bind_ok]
          step as ⟨k1, hk1⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hk1]
          refine oinv_same hI fun d _ => ?_
          rw [next d]
          have gone : appStep P A kd.val kn.val = none := by
            unfold appStep
            cases ha : P.application A kd.val kn.val with
            | none => rfl
            | some p => exact absurd ha (hnone rfl p.1 p.2)
          by_cases h : kd.val = d
          · subst h; simp [gone]
          · simp [h]
        | some f =>
          obtain ⟨l0, args0, ha0⟩ := hsome f rfl
          obtain ⟨v, hv⟩ : ∃ v, o.val[kd.val]? = some v :=
            ⟨_, List.getElem?_eq_getElem (by rw [hI.1]; omega)⟩
          simp only []
          rw [alloc.vec.Vec.index_mut_slice_index, vec_idx_mut kd hv]
          simp only [bind_ok]
          have hvl : v.val.length < Usize.max := by
            have h1 := (hI.2 kd.val v hv).length_eq
            have h2 := appSteps_length P A ctx.tables.application_of.entries.val k.val kd.val
            rw [rowSteps_zero, List.append_nil] at h1
            omega
          step with alloc.vec.Vec.push_spec v _ hvl as ⟨v5, hv5⟩
          step as ⟨k1, hk1⟩
          have found : appStep P A kd.val kn.val = some (Segment.application kn.val, f.val) := by
            unfold appStep
            rw [show P.application A kd.val kn.val = _ from ha0]
          refine ⟨by omega, ?_, by omega⟩
          rw [hk1, alloc.vec.Vec.set_val_eq]
          refine oinv_push hI hv hv5 (s := (Segment.application kn.val, f.val)) ⟨rfl, rfl⟩ ?_ ?_
          · simp [next kd.val, found, rowSteps_zero]
          · intro d' ne
            simp [next d', Ne.symm ne]
      · have hdn' : ¬ kd < n := by scalar_tac
        simp only [uncurry_apply_pair]
        simp only [hdn', ↓reduceIte, bind_ok]
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hk1]
        refine oinv_same hI fun d hd => ?_
        simp [next d, show kd.val ≠ d by omega]
    · have hkl' : ¬ k < alloc.vec.Vec.len ctx.tables.application_of.entries := by
        rw [vec_len_lt]; exact hkl
      simp only [hkl', ↓reduceIte, spec_ok]
      have : k.val = ctx.tables.application_of.entries.val.length := by omega
      rw [← this]
      exact hI
  · exact ⟨hi, hinv⟩

/-- The loop over the members of a definition adds the steps to its rows in the order of the
members. -/
theorem order_loop1_loop0_spec (ctx : eval.context.Ctx) (P : Program) (A : Annotations)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (hprog : ProgramRep ctx.program P)
    (d : Usize) (hd : d.val < P.definitions.length)
    (hroom : ctx.tables.application_of.entries.val.length + memLen P d.val < Usize.max)
    (out : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (i1 : Usize)
    (hi : i1.val ≤ memLen P d.val)
    (hinv : OInv P A ctx.tables.application_of.entries.val out.val
      ctx.tables.application_of.entries.val.length (rowsAt P d.val i1.val)) :
    eval.query.graph.fill_site_edges_loop1_loop0 ctx.program.exprs ctx.program.definitions
      ctx.program.measures ctx.program.root ctx.annotations ctx.tables.members
      ctx.tables.measure_tables ctx.tables.unit_rows ctx.tables.size_of
      ctx.tables.application_of.entries ctx.tables.application_of.slots
      ctx.tables.applications ctx.tables.member_anns ctx.tables.unit_ranks
      ctx.request out d i1 ⦃ out' =>
      OInv P A ctx.tables.application_of.entries.val out'.val
        ctx.tables.application_of.entries.val.length (rowsAt P (d.val + 1) 0) ⦄ := by
  obtain ⟨rd, D, hrd, hD, hdr⟩ := def_at ctx.program P hprog d.val hd
  have hlen : rd.members.val.length = memLen P d.val := by
    unfold memLen; rw [hD]; simpa using hdr.1.length_eq
  unfold eval.query.graph.fill_site_edges_loop1_loop0 eval.query.graph.fill_site_edges_loop1_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize)) × Usize) =>
      memLen P d.val - q.2.val)
    (inv := fun q => q.2.val ≤ memLen P d.val ∧
      OInv P A ctx.tables.application_of.entries.val q.1.val
        ctx.tables.application_of.entries.val.length (rowsAt P d.val q.2.val))
  · rintro ⟨o, k⟩ ⟨hk, hI⟩
    dsimp only at hk hI ⊢
    rw [vec_index_ok hrd, bind_ok]
    by_cases hkl : k.val < memLen P d.val
    · have hkl' : k < alloc.vec.Vec.len rd.members := (vec_len_lt _ k).mpr (by omega)
      simp only [hkl', ↓reduceIte]
      obtain ⟨rm, hrm⟩ : ∃ rm, rd.members.val[k.val]? = some rm :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨m, hm, hmrep⟩ : ∃ m, D.members[k.val]? = some m ∧
          MemberRep ctx.program.exprs.nodes.val rm m := by
        have := Lemma.Link.Encode.forall₂_getElem?' hdr.1 k.val
        rw [hrm] at this
        cases hm : D.members[k.val]? with
        | none => rw [hm] at this; exact this.elim
        | some m => rw [hm] at this; exact ⟨m, rfl, this⟩
      have here : ∀ i, rowsAt P d.val i d.val = i := fun i => by simp [rowsAt]
      have away : ∀ i d', d' ≠ d.val → rowsAt P d.val i d' = rowsAt P d.val k.val d' :=
        fun i d' ne => by simp [rowsAt, ne]
      refine spec_bind (row_edge_spec hT d k hrd hdr hrm) ?_
      rintro o2 ⟨hnone, hsome⟩
      cases o2 with
      | none =>
        simp only [bind_ok]
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hk1]
        refine oinv_same hI fun d' _ => ?_
        by_cases same : d' = d.val
        · subst same
          rw [here, here, rowSteps_succ hD, rowStep_none (hnone rfl)]
          simp
        · rw [away _ d' same]
      | some x =>
        obtain ⟨s, fu⟩ := x
        obtain ⟨hs, hre⟩ := hsome s fu rfl
        subst hs
        obtain ⟨v, hv⟩ : ∃ v, o.val[d.val]? = some v :=
          ⟨_, List.getElem?_eq_getElem (by rw [hI.1]; omega)⟩
        simp only []
        rw [alloc.vec.Vec.index_mut_slice_index, vec_idx_mut d hv]
        simp only [bind_ok]
        have hvl : v.val.length < Usize.max := by
          have h1 := (hI.2 d.val v hv).length_eq
          have h2 := appSteps_length P A ctx.tables.application_of.entries.val
            ctx.tables.application_of.entries.val.length d.val
          have h3 := rowSteps_length P d.val k.val
          rw [here, List.length_append] at h1
          omega
        step with alloc.vec.Vec.push_spec v _ hvl as ⟨v5, hv5⟩
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hk1, alloc.vec.Vec.set_val_eq]
        refine oinv_push hI hv hv5 (s := (Segment.label m.label, fu.val)) ⟨hmrep.1.1, rfl⟩ ?_ ?_
        · rw [here, here, rowSteps_succ hD, rowStep_of_edge hm hre]
          simp
        · intro d' ne
          rw [away _ d' ne]
    · have hkl' : ¬ k < alloc.vec.Vec.len rd.members := by
        rw [vec_len_lt]; omega
      simp only [hkl', ↓reduceIte, spec_ok]
      have : k.val = memLen P d.val := by omega
      rw [this, rowsAt_next] at hI
      exact hI
  · exact ⟨hi, hinv⟩

/-- The loop over the definitions adds the steps to the rows of each. -/
theorem order_loop1_spec (ctx : eval.context.Ctx) (P : Program) (A : Annotations)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (hprog : ProgramRep ctx.program P)
    (n : Usize) (hn : n.val = P.definitions.length)
    (hroom : ctx.tables.application_of.entries.val.length +
      memBefore P P.definitions.length < Usize.max)
    (out : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (d : Usize)
    (hd : d.val ≤ P.definitions.length)
    (hinv : OInv P A ctx.tables.application_of.entries.val out.val
      ctx.tables.application_of.entries.val.length (rowsAt P d.val 0)) :
    eval.query.graph.fill_site_edges_loop1 ctx.program.exprs ctx.program.definitions
      ctx.program.measures ctx.program.root ctx.annotations ctx.tables.members
      ctx.tables.measure_tables ctx.tables.unit_rows ctx.tables.size_of
      ctx.tables.application_of.entries ctx.tables.application_of.slots
      ctx.tables.applications ctx.tables.member_anns ctx.tables.unit_ranks
      ctx.request out n d ⦃ out' =>
      OInv P A ctx.tables.application_of.entries.val out'.val
        ctx.tables.application_of.entries.val.length (rowsAt P P.definitions.length 0) ⦄ := by
  unfold eval.query.graph.fill_site_edges_loop1 eval.query.graph.fill_site_edges_loop1.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize)) × Usize) =>
      P.definitions.length - q.2.val)
    (inv := fun q => q.2.val ≤ P.definitions.length ∧
      OInv P A ctx.tables.application_of.entries.val q.1.val
        ctx.tables.application_of.entries.val.length (rowsAt P q.2.val 0))
  · rintro ⟨o, k⟩ ⟨hk, hI⟩
    dsimp only at hk hI ⊢
    by_cases hkn : k.val < P.definitions.length
    · have hkn' : k < n := by scalar_tac
      simp only [hkn', ↓reduceIte]
      obtain ⟨D, hD⟩ : ∃ D, P.definitions[k.val]? = some D := ⟨_, List.getElem?_eq_getElem hkn⟩
      have hml : memLen P k.val = D.members.length := by unfold memLen; rw [hD]; rfl
      have hsucc : memBefore P (k.val + 1) = memBefore P k.val + memLen P k.val := by
        unfold memBefore; rw [sum_take_succ _ _ hD, hml]
      have hle : memBefore P (k.val + 1) ≤ memBefore P P.definitions.length := by
        unfold memBefore; rw [List.take_length]; exact sum_take_le _ _ _
      step with order_loop1_loop0_spec ctx P A hT hprog k hkn (by omega) o 0#usize
        (by simp) (by simpa using hI) as ⟨o1, hI1⟩
      step as ⟨k1, hk1⟩
      exact ⟨by omega, by rw [hk1]; exact hI1, by omega⟩
    · have hkn' : ¬ k < n := by scalar_tac
      simp only [hkn', ↓reduceIte, spec_ok]
      have : k.val = P.definitions.length := by omega
      rw [this] at hI
      exact hI
  · exact ⟨hd, hinv⟩

/-- The edges of a definition that `site_edges` makes are its steps below a site, in the order of
`Program.siteSteps`. -/
theorem site_edges_order (ctx : eval.context.Ctx) (P : Program) (A : Annotations)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (hprog : ProgramRep ctx.program P)
    (hA : AppAgree ctx P A)
    (hroom : ctx.tables.application_of.entries.val.length +
      memBefore P P.definitions.length < Usize.max)
    (ordered : AppEntriesOrdered ctx.tables P A) :
    eval.query.graph.site_edges ctx ⦃ out =>
      ∀ d v, out.val[d]? = some v → List.Forall₂ StepRep v.val (P.siteSteps A d) ⦄ := by
  have hlen : ctx.program.definitions.val.length = P.definitions.length := hprog.1.length_eq
  unfold eval.query.graph.site_edges eval.query.graph.fill_site_edges
  have hn : (alloc.vec.Vec.len ctx.program.definitions).val = P.definitions.length := by
    rw [alloc.vec.Vec.len_val]; exact hlen
  step with site_edges_loop0_spec (alloc.vec.Vec.len ctx.program.definitions)
    (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) (by simp) as ⟨o0, hl0, he0⟩
  have hI0 : OInv P A ctx.tables.application_of.entries.val o0.val 0 (fun _ => 0) := by
    refine ⟨by rw [hl0, hn], fun d v hv => ?_⟩
    rw [he0 v (List.mem_of_getElem? hv), rowSteps_zero]
    simp [appSteps]
  step with order_loop0_spec ctx P A hA _ hn (by omega) o0 0#usize (by simp) hI0 as ⟨o1, hI1⟩
  have hr0 : (fun _ : Nat => 0) = rowsAt P 0 0 := by
    funext d'; unfold rowsAt; simp
  rw [hr0] at hI1
  refine spec_mono (order_loop1_spec ctx P A hT hprog _ hn hroom o1 0#usize (by simp) hI1) ?_
  intro o2 hI2
  rw [rowsAt_all] at hI2
  intro d v hv
  have hd : d < P.definitions.length := by
    rw [← hI2.1]; exact (List.getElem?_eq_some_iff.mp hv).1
  have h := hI2.2 d v hv
  unfold appSteps at h
  rw [List.take_length, ordered d hd] at h
  obtain ⟨D, hD⟩ : ∃ D, P.definitions[d]? = some D := ⟨_, List.getElem?_eq_getElem hd⟩
  have rows : rowSteps P d (memLen P d) = (List.range D.members.length).filterMap D.rowStep := by
    simp [rowSteps, memLen, hD]
  rw [rows] at h
  unfold Program.siteSteps
  rw [hD]
  exact h

end Lemma.Link.RoomUnit
