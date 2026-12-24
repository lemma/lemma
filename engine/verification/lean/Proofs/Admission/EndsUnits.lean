module
public import Proofs.Admission.Ends
public import Proofs.Admission.DistinctUnits
public import Specification.Link.Artifact

/-! The count of the distinct units returns, or it stops at a request that the machine does not
pass. The count is the number of pairs of a measure and a name that the tables have, each once. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.Admission
open HeapSpec TableSpec PlanRoom Encode ControlFlow eval.table plan.admission.declarations

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {s : InferenceLayout} {entry : Usize} {g : Growth}

/-- The table holds each of the pairs once, and nothing else. -/
structure UnitsHeld (t : KeyTable) (pairs : List (Usize × Usize)) : Prop where
  valid : WfKeyTable t
  plain : ∀ e ∈ t.entries.val, e.key.2.2 = 0#usize
  once : (unitKeys t).Nodup
  same : ∀ x, x ∈ unitKeys t ↔ x ∈ pairs

theorem UnitsHeld.length {t : KeyTable} {pairs : List (Usize × Usize)} (h : UnitsHeld t pairs) :
    t.entries.val.length = pairs.dedup.length := by
  have perm : (unitKeys t).Perm pairs.dedup :=
    (List.perm_ext_iff_of_nodup h.once (List.nodup_dedup _)).mpr fun x => by
      rw [h.same,List.mem_dedup]
  simpa [unitKeys] using perm.length_eq

theorem UnitsHeld.length_le {t : KeyTable} {pairs : List (Usize × Usize)}
    (h : UnitsHeld t pairs) : t.entries.val.length ≤ pairs.length := by
  rw [h.length]
  exact (List.dedup_sublist _).length_le

theorem UnitsHeld.insert {a b : KeyTable} {pairs : List (Usize × Usize)} {k n v : Usize}
    {added : Bool} (h : UnitsHeld a pairs) (valid : WfKeyTable b)
    (effect : Inserted a (k,n,0#usize) v (added,b)) : UnitsHeld b (pairs ++ [(k,n)]) := by
  rcases effect with ⟨_,fresh,append⟩ | ⟨_,⟨e,mem,key⟩,rfl⟩
  · have new : (k,n) ∉ unitKeys a := by
      intro mem
      obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
      apply fresh e he
      have zero := h.plain e he
      obtain ⟨⟨x,y,z⟩,w⟩ := e
      simp only [Prod.mk.injEq] at eq zero ⊢
      exact ⟨eq.1,eq.2,zero⟩
    have keys : unitKeys b = unitKeys a ++ [(k,n)] := by simp [unitKeys,append]
    refine ⟨valid,?_,?_,?_⟩
    · intro e he
      rw [append,List.mem_append] at he
      rcases he with he | he
      · exact h.plain e he
      · obtain rfl := List.mem_singleton.mp he
        rfl
    · rw [keys]
      exact List.nodup_append.mpr ⟨h.once,List.nodup_singleton _,by
        intro x hx y hy eq
        obtain rfl := List.mem_singleton.mp hy
        exact new (eq ▸ hx)⟩
    · intro x
      rw [keys,List.mem_append,List.mem_append,h.same]
  · refine ⟨valid,h.plain,h.once,fun x => ?_⟩
    rw [h.same,List.mem_append]
    refine ⟨.inl,fun hx => hx.elim id fun last => ?_⟩
    obtain rfl := List.mem_singleton.mp last
    exact (h.same _).mp (List.mem_map.mpr ⟨e,mem,by simp [key]⟩)

theorem table_units_ends (physical : ValidationHost host m live s entry g)
    (here : live state prior) (paid : Passed m prior) {units : KeyTable}
    {pairs : List (Usize × Usize)} (held : UnitsHeld units pairs) (t : ir.program.Table)
    (room : pairs.length + (rowPairs t).length ≤ Usize.max) :
    table_units host state units t ⦃ r =>
      EndsAt m live prior r.1 r.2.1 (fun _ => UnitsHeld r.2.2 (pairs ++ rowPairs t)) ⦄ := by
  unfold table_units table_units_loop
  refine host_loop (S := M × KeyTable × Usize)
    (R := core.result.Result Unit eval.storage.Stop × M × KeyTable) (at_ := (·.1))
    (measure := fun q => t.rows.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ t.rows.val.length ∧
      UnitsHeld q.2.1 (pairs ++ (rowPairs t).take q.2.2.val))
    (answer := (·.1)) (last := (·.2.1)) (post := fun r _ => UnitsHeld r.2.2 (pairs ++ rowPairs t))
    ?_ here paid ⟨by simp,by simpa using held⟩
  rintro ⟨h,u,i⟩ before alive passed ⟨le,holds⟩
  dsimp only at alive le holds ⊢
  by_cases more : i < t.rows.len
  · have lt : i.val < t.rows.val.length := by scalar_tac
    have read := vec_index_ok (v := t.rows) (u := i) (List.getElem?_eq_getElem lt)
    obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have hj : j.val = i.val + 1 := by simpa using eq
    have size := holds.length_le
    rw [List.length_append,List.length_take,rowPairs_length,min_eq_left le] at size
    rw [rowPairs_length] at room
    obtain ⟨⟨r,u1,h1⟩,run,ended⟩ := spec_imp_exists (try_insert_ends physical alive passed
      holds.valid (t.measure,t.rows.val[i.val].name,0#usize) 0#usize (fun _ => by omega))
    cases r with
    | Err reason =>
      have step : table_units_loop.body host t h u i = ok (done (.Err reason,h1,u1)) := by
        simp [table_units_loop.body,more,read,run,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      simp only [step,spec_ok]
      exact EndsAt.stopped ended
    | Ok added =>
      obtain ⟨events,alive',passed',effect,valid⟩ := EndsAt.opened ended
      have step : table_units_loop.body host t h u i = ok (cont (h1,u1,j)) := by
        simp [table_units_loop.body,more,read,run,inc,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch]
      simp only [step,spec_ok]
      refine ⟨events,alive',passed',⟨by omega,?_⟩,by omega⟩
      have next : (rowPairs t).take j.val =
          (rowPairs t).take i.val ++ [(t.measure,t.rows.val[i.val].name)] := by
        rw [hj,List.take_add_one,rowPairs,List.getElem?_map,List.getElem?_eq_getElem lt]
        rfl
      rw [next,← List.append_assoc]
      exact holds.insert valid effect
  · have step : table_units_loop.body host t h u i = ok (done (.Ok (),h,u)) := by
      simp [table_units_loop.body,more]
    simp only [step,spec_ok]
    refine EndsAt.here alive passed ?_
    rwa [List.take_of_length_le (by rw [rowPairs_length]; scalar_tac)] at holds

theorem definition_units_ends (physical : ValidationHost host m live s entry g)
    (here : live state prior) (paid : Passed m prior) {units : KeyTable}
    {pairs : List (Usize × Usize)} (held : UnitsHeld units pairs) (d : ir.program.Definition)
    (room : pairs.length + (tablesPairs d.tables.val).length ≤ Usize.max) :
    definition_units host state units d ⦃ r =>
      EndsAt m live prior r.1 r.2.1
        (fun _ => UnitsHeld r.2.2 (pairs ++ tablesPairs d.tables.val)) ⦄ := by
  unfold definition_units definition_units_loop
  refine host_loop (S := M × KeyTable × Usize)
    (R := core.result.Result Unit eval.storage.Stop × M × KeyTable) (at_ := (·.1))
    (measure := fun q => d.tables.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ d.tables.val.length ∧
      UnitsHeld q.2.1 (pairs ++ tablesPairs (d.tables.val.take q.2.2.val)))
    (answer := (·.1)) (last := (·.2.1))
    (post := fun r _ => UnitsHeld r.2.2 (pairs ++ tablesPairs d.tables.val))
    ?_ here paid ⟨by simp,by simpa [tablesPairs] using held⟩
  rintro ⟨h,u,i⟩ before alive passed ⟨le,holds⟩
  dsimp only at alive le holds ⊢
  by_cases more : i < d.tables.len
  · have lt : i.val < d.tables.val.length := by scalar_tac
    have read := vec_index_ok (v := d.tables) (u := i) (List.getElem?_eq_getElem lt)
    obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have hj : j.val = i.val + 1 := by simpa using eq
    have next : tablesPairs (d.tables.val.take j.val) =
        tablesPairs (d.tables.val.take i.val) ++ rowPairs d.tables.val[i.val] := by
      rw [hj,List.take_add_one,List.getElem?_eq_getElem lt]
      rw [tablesPairs,List.flatMap_append]
      simp [tablesPairs]
    have whole : tablesPairs d.tables.val =
        tablesPairs (d.tables.val.take j.val) ++ tablesPairs (d.tables.val.drop j.val) := by
      simp only [tablesPairs,← List.flatMap_append,List.take_append_drop]
    rw [whole,next] at room
    simp only [List.length_append] at room
    obtain ⟨⟨r,h1,u1⟩,run,ended⟩ := spec_imp_exists (table_units_ends physical alive passed
      holds d.tables.val[i.val] (by rw [List.length_append]; omega))
    cases r with
    | Err reason =>
      have step : definition_units_loop.body host d h u i = ok (done (.Err reason,h1,u1)) := by
        simp [definition_units_loop.body,more,read,run,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      simp only [step,spec_ok]
      exact EndsAt.stopped ended
    | Ok added =>
      obtain ⟨events,alive',passed',grown⟩ := EndsAt.opened ended
      have step : definition_units_loop.body host d h u i = ok (cont (h1,u1,j)) := by
        simp only [definition_units_loop.body,more,ite_true,read,run,inc,bind_ok,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch]
      simp only [step,spec_ok]
      refine ⟨events,alive',passed',⟨by omega,?_⟩,by omega⟩
      rw [next,← List.append_assoc]
      exact grown
  · have step : definition_units_loop.body host d h u i = ok (done (.Ok (),h,u)) := by
      simp [definition_units_loop.body,more]
    simp only [step,spec_ok]
    refine EndsAt.here alive passed ?_
    rwa [List.take_of_length_le (by scalar_tac)] at holds

theorem unitKeys_new {t : KeyTable} (fresh : KeyTable.new = ok t) : UnitsHeld t [] := by
  obtain ⟨b,run,empty,wf⟩ := spec_imp_exists TableSpec.new_spec
  cases ok_injective (run.symm.trans fresh)
  exact ⟨wf,by simp [empty],by simp [unitKeys,empty],by simp [unitKeys,empty]⟩

/-- The count is the number of distinct pairs. The premise is what `declarations` has checked
before this call: a word holds the count of the rows. -/
theorem distinct_units_ends (physical : ValidationHost host m live s entry g)
    (here : live state prior) (paid : Passed m prior) (p : ir.program.Program)
    (room : (defsPairs p.definitions.val).length ≤ Usize.max) :
    distinct_units host state p ⦃ r =>
      EndsAt m live prior r.1 r.2
        (fun n => n.val = (defsPairs p.definitions.val).dedup.length) ⦄ := by
  obtain ⟨⟨r,first⟩,create,made⟩ := spec_imp_exists (try_new_ends physical here paid)
  cases r with
  | Err reason =>
    have run : distinct_units host state p = ok (.Err reason,first) := by
      simp [distinct_units,create,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    rw [run,spec_ok]
    exact EndsAt.stopped made
  | Ok table =>
    obtain ⟨start,alive,passed,fresh⟩ := EndsAt.opened made
    have run : distinct_units host state p = distinct_units_loop host first p table 0#usize := by
      simp [distinct_units,create,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    rw [run]
    unfold distinct_units_loop
    refine spec_mono (host_loop (S := M × KeyTable × Usize)
      (R := core.result.Result Usize eval.storage.Stop × M) (at_ := (·.1))
      (measure := fun q => p.definitions.val.length - q.2.2.val)
      (inv := fun q => q.2.2.val ≤ p.definitions.val.length ∧
        UnitsHeld q.2.1 (defsPairs (p.definitions.val.take q.2.2.val)))
      (answer := (·.1)) (last := (·.2))
      (post := fun _ n => n.val = (defsPairs p.definitions.val).dedup.length)
      ?_ alive passed ⟨by simp,by simpa [defsPairs] using unitKeys_new fresh⟩)
      fun _ ended => EndsAt.extend ended
    rintro ⟨h,u,i⟩ before alive passed ⟨le,holds⟩
    dsimp only at alive le holds ⊢
    by_cases more : i < p.definitions.len
    · have lt : i.val < p.definitions.val.length := by scalar_tac
      have read := vec_index_ok (v := p.definitions) (u := i) (List.getElem?_eq_getElem lt)
      obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      have hj : j.val = i.val + 1 := by simpa using eq
      have next : defsPairs (p.definitions.val.take j.val) =
          defsPairs (p.definitions.val.take i.val) ++
            tablesPairs p.definitions.val[i.val].tables.val := by
        rw [hj,List.take_add_one,List.getElem?_eq_getElem lt]
        rw [defsPairs,List.flatMap_append]
        simp [defsPairs]
      have whole : defsPairs p.definitions.val = defsPairs (p.definitions.val.take j.val) ++
          defsPairs (p.definitions.val.drop j.val) := by
        simp only [defsPairs,← List.flatMap_append,List.take_append_drop]
      have space := room
      rw [whole,next] at space
      simp only [List.length_append] at space
      obtain ⟨⟨r,h1,u1⟩,run,ended⟩ := spec_imp_exists (definition_units_ends physical alive passed
        holds p.definitions.val[i.val] (by omega))
      cases r with
      | Err reason =>
        have step : distinct_units_loop.body host p h u i = ok (done (.Err reason,h1)) := by
          simp [distinct_units_loop.body,more,read,run,uncurry,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        simp only [step,spec_ok]
        exact EndsAt.stopped ended
      | Ok added =>
        obtain ⟨events,alive',passed',grown⟩ := EndsAt.opened ended
        have step : distinct_units_loop.body host p h u i = ok (cont (h1,u1,j)) := by
          simp only [distinct_units_loop.body,more,ite_true,read,run,inc,bind_ok,uncurry,
            core.result.Result.Insts.CoreOpsTry.branch]
        simp only [step,spec_ok]
        refine ⟨events,alive',passed',⟨by omega,?_⟩,by omega⟩
        rw [next]
        exact grown
    · have step : distinct_units_loop.body host p h u i = ok (done (.Ok u.entries.len,h)) := by
        simp [distinct_units_loop.body,more]
      simp only [step,spec_ok]
      refine EndsAt.here alive passed ?_
      rw [List.take_of_length_le (by scalar_tac)] at holds
      simpa using holds.length

theorem artifact_distinctUnits (p : ir.program.Program) (a : ir.annotations.Annotations) :
    (artifactOf p a).distinctUnits = (defsPairs p.definitions.val).dedup.length := by
  have inj : Function.Injective fun x : Usize × Usize => (x.1.val,x.2.val) := by
    rintro ⟨x,y⟩ ⟨z,w⟩ eq
    simp only [Prod.mk.injEq] at eq
    exact Prod.ext (UScalar.eq_of_val_eq eq.1) (UScalar.eq_of_val_eq eq.2)
  have same : ((artifactOf p a).definitions.flatMap fun D => D.tables.flatMap fun T =>
      T.rows.map fun r => (T.measure,r.name)) =
      (defsPairs p.definitions.val).map fun x => (x.1.val,x.2.val) := by
    simp [artifactOf,storedDefinition,storedTable,storedRow,defsPairs,tablesPairs,rowPairs,
      List.flatMap_map,List.map_flatMap,Function.comp_def]
  unfold Artifact.distinctUnits
  rw [same,List.dedup_map_of_injective inj,List.length_map]

end Lemma.Link.Admission
