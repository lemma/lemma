module
public import Proofs.Admission.EndsSpots

/-! The walk over the definitions: the rows of a table, the tables, the members, and the
definitions of the program. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link.Admission
open HeapSpec ControlFlow plan.admission.evidence

variable {t : Artifact} {a : ir.annotations.Annotations} {sizes exprs : Slice U64}

private theorem flat_index {α β : Type} (xs : List α) (f : α → List β) (n : Nat) :
    (xs.zipIdx n).flatMap (fun p => f p.1) = xs.flatMap f := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem flat_one {α β : Type} (xs : List α) (f : α → β) :
    xs.flatMap (fun x => [f x]) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem row_step (tab : Tables t a sizes.val exprs.val) (d : Usize) (T : ir.program.Table)
    {r : ir.program.UnitRow} {i j : Usize} {u : Uses} {vs : List Spot}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.UnitRow) T.rows i =
      ok r) (more : i < T.rows.len) (inc : i + 1#usize = ok j) (h : Walk t a u vs) :
    ∃ v u', Uses.table_loop.body sizes exprs d T u a i true = ok (cont (u',a,j,v)) ∧
      if v then Walk t a u' (vs ++ [.size d.val T.measure.val r.name.val r.size.val])
      else ¬ t.AtSpots := by
  obtain ⟨⟨o1,ranks⟩,markR,marksR,_⟩ := spec_imp_exists
    (targets_mark_ends h.ranks tab.rankOnce (d,T.measure,r.name))
  obtain ⟨⟨o,units⟩,markU,marksU,found⟩ := spec_imp_exists
    (targets_mark_ends h.units tab.sizeOnce (d,T.measure,r.name))
  let x := Spot.size d.val T.measure.val r.name.val r.size.val
  let w : Uses := { u with units := units, ranks := ranks }
  have nums : Numbers t w vs := ⟨h.numbers.occurrences,h.numbers.trees,h.numbers.roots,
    h.numbers.inside⟩
  have finish {v : Bool} {u' : Uses} (rec_ : u'.members = w.members ∧ u'.units = w.units ∧
      u'.ranks = w.ranks ∧ if v then Numbers t u' (vs ++ [x]) else ¬ t.AtSpots) :
      if v then Walk t a u' (vs ++ [x]) else ¬ t.AtSpots := by
    obtain ⟨m,n,k,rest⟩ := rec_
    cases v with
    | false => exact rest
    | true =>
      refine ⟨?_,?_,?_,rest⟩
      · rw [m,List.filterMap_append]
        rw [show [x].filterMap Spot.memberKey = [] from rfl,List.append_nil]
        exact h.members
      · rw [n,List.filterMap_append]
        exact marksU
      · rw [k,List.filterMap_append]
        exact marksR
  cases o with
  | none =>
    obtain ⟨⟨v,u'⟩,run,rec_⟩ := spec_imp_exists (record_ends tab nums x r.size rfl none
      (tab.size_missing found))
    refine ⟨v,u',?_,finish rec_⟩
    simp only [Uses.table_loop.body,ite_true,more,read,bind_ok,uncurry,
      markR,markU,inc]
    rw [show Uses.record { u with units := units, ranks := ranks } sizes exprs r.size none = ok (v,u')
      from run]
    simp
  | some k =>
    obtain ⟨e,atE,root⟩ := tab.size_found found
    obtain ⟨⟨v,u'⟩,run,rec_⟩ := spec_imp_exists (record_ends tab nums x r.size rfl
      (some e.root) root)
    refine ⟨v,u',?_,finish rec_⟩
    simp only [Uses.table_loop.body,ite_true,more,read,bind_ok,uncurry,
      markR,markU,inc,vec_index_ok atE]
    rw [show Uses.record { u with units := units, ranks := ranks } sizes exprs r.size (some e.root) = ok (v,u')
      from run]
    simp

/-- The rows of a table. -/
theorem table_walk (tab : Tables t a sizes.val exprs.val) (d : Usize) (T : ir.program.Table)
    {u : Uses} {vs : List Spot} (h : Walk t a u vs) :
    ∃ v u', u.table a sizes exprs d T = ok (v,u') ∧
      if v then Walk t a u' (vs ++ rowSpots d.val T.measure.val (T.rows.val.map storedRow))
      else ¬ t.AtSpots := by
  obtain ⟨v,u',run,rest⟩ := walk_loop (t := t) (a := a) T.rows
    (fun _ r => [Spot.size d.val T.measure.val r.name.val r.size.val])
    (fun (q : Uses × ir.annotations.Annotations × Usize × Bool) =>
      Uses.table_loop.body sizes exprs d T q.1 q.2.1 q.2.2.1 q.2.2.2)
    (fun u i v => (u,a,i,v)) (fun u v => (v,u))
    (by intro u i; simp [Uses.table_loop.body])
    (by
      intro u i le
      have stop : ¬ i < T.rows.len := by scalar_tac
      simp [Uses.table_loop.body,stop])
    (by
      intro u i j vs lt inc h
      have more : i < T.rows.len := by scalar_tac
      have get := List.getElem?_eq_getElem lt
      exact row_step tab d T (vec_index_ok get) more inc h)
    u 0#usize vs h
  refine ⟨v,u',run,?_⟩
  have same : (T.rows.val.zipIdx.drop (0#usize : Usize).val).flatMap (fun p =>
      [Spot.size d.val T.measure.val p.1.name.val p.1.size.val]) =
      rowSpots d.val T.measure.val (T.rows.val.map storedRow) := by
    show (T.rows.val.zipIdx 0).flatMap _ = _
    refine (flat_index _ (fun r : ir.program.UnitRow =>
      [Spot.size d.val T.measure.val r.name.val r.size.val]) 0).trans ?_
    rw [flat_one,rowSpots,List.map_map]
    rfl
  rwa [same] at rest

private theorem table_step (tab : Tables t a sizes.val exprs.val) (d : Usize)
    (D : ir.program.Definition) {T : ir.program.Table} {i j : Usize} {u : Uses} {vs : List Spot}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Table) D.tables i =
      ok T) (more : i < D.tables.len) (inc : i + 1#usize = ok j) (h : Walk t a u vs) :
    ∃ v u', Uses.definition_loop1.body a sizes exprs d D u i true = ok (cont (u',j,v)) ∧
      if v then Walk t a u' (vs ++ rowSpots d.val T.measure.val (T.rows.val.map storedRow))
      else ¬ t.AtSpots := by
  obtain ⟨v,u',run,rest⟩ := table_walk tab d T h
  refine ⟨v,u',?_,rest⟩
  simp only [Uses.definition_loop1.body,ite_true,more,read,run,inc,bind_ok,uncurry]

/-- The tables of a definition. -/
theorem tables_walk (tab : Tables t a sizes.val exprs.val) (d : Usize)
    (D : ir.program.Definition) {u : Uses} {vs : List Spot} (h : Walk t a u vs) :
    ∃ v u', u.definition_loop1 a sizes exprs d D 0#usize true = ok (v,u') ∧
      if v then Walk t a u' (vs ++ tableSpots d.val (D.tables.val.map storedTable))
      else ¬ t.AtSpots := by
  obtain ⟨v,u',run,rest⟩ := walk_loop (t := t) (a := a) D.tables
    (fun _ T => rowSpots d.val T.measure.val (T.rows.val.map storedRow))
    (fun (q : Uses × Usize × Bool) =>
      Uses.definition_loop1.body a sizes exprs d D q.1 q.2.1 q.2.2)
    (fun u i v => (u,i,v)) (fun u v => (v,u))
    (by intro u i; simp [Uses.definition_loop1.body])
    (by
      intro u i le
      have stop : ¬ i < D.tables.len := by scalar_tac
      simp [Uses.definition_loop1.body,stop])
    (by
      intro u i j vs lt inc h
      have more : i < D.tables.len := by scalar_tac
      have get := List.getElem?_eq_getElem lt
      exact table_step tab d D (vec_index_ok get) more inc h)
    u 0#usize vs h
  refine ⟨v,u',run,?_⟩
  have same : (D.tables.val.zipIdx.drop (0#usize : Usize).val).flatMap (fun p =>
      rowSpots d.val p.1.measure.val (p.1.rows.val.map storedRow)) =
      tableSpots d.val (D.tables.val.map storedTable) := by
    show (D.tables.val.zipIdx 0).flatMap _ = _
    refine (flat_index _ (fun T : ir.program.Table =>
      rowSpots d.val T.measure.val (T.rows.val.map storedRow)) 0).trans ?_
    rw [tableSpots,List.flatMap_map]
    rfl
  rwa [same] at rest

private theorem member_step (tab : Tables t a sizes.val exprs.val) (d : Usize)
    (D : ir.program.Definition) {m : ir.program.Member} {i j : Usize} {u : Uses} {vs : List Spot}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Member) D.members i =
      ok m) (more : i < D.members.len) (inc : i + 1#usize = ok j) (h : Walk t a u vs) :
    ∃ v u', Uses.definition_loop0.body sizes exprs d D u a i true = ok (cont (u',a,j,v)) ∧
      if v then Walk t a u' (vs ++ [.member d.val m.label.val m.expr.val])
      else ¬ t.AtSpots := by
  obtain ⟨⟨o,members⟩,mark,marks,found⟩ := spec_imp_exists
    (targets_mark_ends h.members tab.memberOnce (d,m.label,0#usize))
  let x := Spot.member d.val m.label.val m.expr.val
  let w : Uses := { u with members := members }
  have nums : Numbers t w vs := ⟨h.numbers.occurrences,h.numbers.trees,h.numbers.roots,
    h.numbers.inside⟩
  have finish {v : Bool} {u' : Uses} (rec_ : u'.members = w.members ∧ u'.units = w.units ∧
      u'.ranks = w.ranks ∧ if v then Numbers t u' (vs ++ [x]) else ¬ t.AtSpots) :
      if v then Walk t a u' (vs ++ [x]) else ¬ t.AtSpots := by
    obtain ⟨m,n,k,rest⟩ := rec_
    cases v with
    | false => exact rest
    | true =>
      refine ⟨?_,?_,?_,rest⟩
      · rw [m,List.filterMap_append]
        exact marks
      · rw [n,List.filterMap_append]
        rw [show [x].filterMap Spot.sizeKey = [] from rfl,List.append_nil]
        exact h.units
      · rw [k,List.filterMap_append]
        rw [show [x].filterMap Spot.sizeKey = [] from rfl,List.append_nil]
        exact h.ranks
  cases o with
  | none =>
    obtain ⟨⟨v,u'⟩,run,rec_⟩ := spec_imp_exists (record_ends tab nums x m.expr rfl none
      (tab.member_missing found))
    refine ⟨v,u',?_,finish rec_⟩
    simp only [Uses.definition_loop0.body,ite_true,more,read,bind_ok,uncurry,
      mark,inc]
    rw [show Uses.record { u with members := members } sizes exprs m.expr none = ok (v,u')
      from run]
    simp
  | some k =>
    obtain ⟨e,atE,root⟩ := tab.member_found found
    obtain ⟨⟨v,u'⟩,run,rec_⟩ := spec_imp_exists (record_ends tab nums x m.expr rfl
      (some e.root) root)
    refine ⟨v,u',?_,finish rec_⟩
    simp only [Uses.definition_loop0.body,ite_true,more,read,bind_ok,uncurry,
      mark,inc,vec_index_ok atE]
    rw [show Uses.record { u with members := members } sizes exprs m.expr (some e.root) = ok (v,u')
      from run]
    simp

/-- The members of a definition. -/
theorem members_walk (tab : Tables t a sizes.val exprs.val) (d : Usize)
    (D : ir.program.Definition) {u : Uses} {vs : List Spot} (h : Walk t a u vs) :
    ∃ v u', u.definition_loop0 a sizes exprs d D 0#usize true = ok (u',a,D,v) ∧
      if v then Walk t a u' (vs ++ memberSpots d.val (D.members.val.map storedMember))
      else ¬ t.AtSpots := by
  obtain ⟨v,u',run,rest⟩ := walk_loop (t := t) (a := a) D.members
    (fun _ m => [Spot.member d.val m.label.val m.expr.val])
    (fun (q : Uses × ir.annotations.Annotations × Usize × Bool) =>
      Uses.definition_loop0.body sizes exprs d D q.1 q.2.1 q.2.2.1 q.2.2.2)
    (fun u i v => (u,a,i,v)) (fun u v => (u,a,D,v))
    (by intro u i; simp [Uses.definition_loop0.body])
    (by
      intro u i le
      have stop : ¬ i < D.members.len := by scalar_tac
      simp [Uses.definition_loop0.body,stop])
    (by
      intro u i j vs lt inc h
      have more : i < D.members.len := by scalar_tac
      have get := List.getElem?_eq_getElem lt
      exact member_step tab d D (vec_index_ok get) more inc h)
    u 0#usize vs h
  refine ⟨v,u',run,?_⟩
  have same : (D.members.val.zipIdx.drop (0#usize : Usize).val).flatMap (fun p =>
      [Spot.member d.val p.1.label.val p.1.expr.val]) =
      memberSpots d.val (D.members.val.map storedMember) := by
    show (D.members.val.zipIdx 0).flatMap _ = _
    refine (flat_index _ (fun m : ir.program.Member =>
      [Spot.member d.val m.label.val m.expr.val]) 0).trans ?_
    rw [flat_one,memberSpots,List.map_map]
    rfl
  rwa [same] at rest

/-- One definition: its members and then its tables. -/
theorem definition_walk (tab : Tables t a sizes.val exprs.val) (d : Usize)
    (D : ir.program.Definition) {u : Uses} {vs : List Spot} (h : Walk t a u vs) :
    ∃ v u', u.definition a sizes exprs d D = ok (v,u') ∧
      if v then Walk t a u' (vs ++ definitionSpots d.val (storedDefinition D))
      else ¬ t.AtSpots := by
  obtain ⟨v,u',run,rest⟩ := members_walk tab d D h
  unfold Uses.definition
  simp only [run,bind_ok,uncurry]
  cases v with
  | false =>
    refine ⟨false,u',?_,rest⟩
    unfold Uses.definition_loop1
    rw [loop]
    simp [Uses.definition_loop1.body]
  | true =>
    obtain ⟨v,w,run,last⟩ := tables_walk tab d D rest
    refine ⟨v,w,run,?_⟩
    rw [definitionSpots,← List.append_assoc]
    exact last

private theorem definition_step (tab : Tables t a sizes.val exprs.val) (p : ir.program.Program)
    (counts : alloc.vec.Vec U64) (same : sizes = alloc.vec.Vec.deref counts)
    {D : ir.program.Definition} {i j : Usize} {u : Uses} {vs : List Spot}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Definition)
      p.definitions i = ok D) (more : i < p.definitions.len) (inc : i + 1#usize = ok j)
    (h : Walk t a u vs) :
    ∃ v u', evidence_loop1.body p a.nodes a.members a.sizes a.unit_ranks exprs counts true u i =
        ok (cont (v,u',j)) ∧
      if v then Walk t a u' (vs ++ definitionSpots i.val (storedDefinition D))
      else ¬ t.AtSpots := by
  subst same
  obtain ⟨v,u',run,rest⟩ := definition_walk tab i D h
  refine ⟨v,u',?_,rest⟩
  simp only [evidence_loop1.body,ite_true,more,read,run,inc,bind_ok,uncurry]

/-- Every definition of the program. -/
theorem definitions_walk (tab : Tables t a sizes.val exprs.val) (p : ir.program.Program)
    (stored : t.definitions = p.definitions.val.map storedDefinition)
    (counts : alloc.vec.Vec U64) (same : sizes = alloc.vec.Vec.deref counts)
    {u : Uses} (h : Walk t a u []) :
    ∃ v u', evidence_loop1 p a.nodes a.members a.sizes a.unit_ranks exprs counts true u 0#usize =
        ok (v,u') ∧ if v then Walk t a u' (spots t) else ¬ t.AtSpots := by
  subst same
  obtain ⟨v,u',run,rest⟩ := walk_loop (t := t) (a := a) p.definitions
    (fun d D => definitionSpots d (storedDefinition D))
    (fun (q : Bool × Uses × Usize) =>
      evidence_loop1.body p a.nodes a.members a.sizes a.unit_ranks exprs counts q.1 q.2.1 q.2.2)
    (fun u i v => (v,u,i)) (fun u v => (v,u))
    (by intro u i; simp [evidence_loop1.body])
    (by
      intro u i le
      have stop : ¬ i < p.definitions.len := by scalar_tac
      simp [evidence_loop1.body,stop])
    (by
      intro u i j vs lt inc h
      have more : i < p.definitions.len := by scalar_tac
      have get := List.getElem?_eq_getElem lt
      exact definition_step tab p counts rfl (vec_index_ok get) more inc h)
    u 0#usize [] h
  refine ⟨v,u',run,?_⟩
  have same : (p.definitions.val.zipIdx.drop (0#usize : Usize).val).flatMap (fun q =>
      definitionSpots q.2 (storedDefinition q.1)) = spots t := by
    show (p.definitions.val.zipIdx 0).flatMap _ = _
    rw [spots,stored,List.zipIdx_map,List.flatMap_map]
    rfl
  rwa [List.nil_append,same] at rest

end Lemma.Link.Admission
