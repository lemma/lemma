module
public import Proofs.ListAdmission
public import Proofs.Sites.U15AppEntries
public import Proofs.Plan.WidthInputs

/-! The list admission check on the program and annotations of a plan: what it decides, and that
the list it names is the first missing list in the order of the search. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.RoomUnit

open Lemma.Link.RoomSpan Lemma.Link.TableSpec in
/-- The table of applications and the members of a program leave room for the edges of the sites. -/
theorem site_graph_room {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A) (shape : Shaped P A) (t : eval.context.Tables)
    (hcnt : t.application_of.entries.val.length ≤ TableSpec.prefixCount rp rp.definitions.val.length) :
    t.application_of.entries.val.length + memBefore P P.definitions.length + 1 < Usize.max := by
  have hmem := memBefore_le_spotNodes P A
  have happ := prefixCount_le_spotNodes hin.1 shape
  have hspots := hin.2.2.2.2.2.1.2.1
  have hroom := nodeLimit_room.1
  omega

theorem needs_sites_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (inputs : PlanInputs rp ra P A)
    (typed : WellTyped P A) :
    plan.input_lists.needs_sites rp ⦃ r => r = false → ListsNeverMissing P A ∧
      ∀ D ∈ P.definitions, ∀ m ∈ D.members, ¬m.MissingList ⦄ := by
  have prog := inputs.1
  have len := prog.1.length_eq
  unfold plan.input_lists.needs_sites plan.input_lists.needs_sites_loop
  apply loop.spec_decr_nat
    (measure := fun i : Usize => P.definitions.length - i.val)
    (inv := fun i => i.val ≤ P.definitions.length ∧ ∀ D ∈ P.definitions.take i.val,
      ∀ m ∈ D.members, ¬m.MissingList)
  · rintro i ⟨le,prior⟩
    unfold plan.input_lists.needs_sites_loop.body
    by_cases hi : i.val < P.definitions.length
    · have lt : i < alloc.vec.Vec.len rp.definitions := by
        simpa [alloc.vec.Vec.len,UScalar.lt_equiv,len] using hi
      have hd := List.getElem?_eq_getElem hi
      obtain ⟨rd,hrd,rep⟩ := forall₂_getElem?' prog.1 hd
      simp only [lt,↓reduceIte,vec_at i hrd,bind_ok]
      refine spec_bind (has_candidate_spec rp (alloc.vec.Vec.deref rd.members)
        (ms := P.definitions[i.val].members) (by rw [deref_val]; exact rep.1)) ?_
      intro found candidate
      cases found with
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte]
        step as ⟨j,hj⟩
        refine ⟨by omega,?_,by omega⟩
        rw [hj,List.take_add_one,hd]
        simp only [Option.toList_some,List.mem_append,List.mem_singleton]
        rintro D (mem | rfl) m hm
        · exact prior D mem m hm
        · exact fun h => Bool.false_ne_true (candidate.mpr ⟨m,hm,h⟩)
      | true => simp
    · have stop : ¬ i < alloc.vec.Vec.len rp.definitions := by
        simpa [alloc.vec.Vec.len,UScalar.lt_equiv,len] using hi
      rw [List.take_of_length_le (by omega : P.definitions.length ≤ i.val)] at prior
      simp only [stop,↓reduceIte,spec_ok]
      intro _
      refine ⟨?_,prior⟩
      apply (listsNeverMissing_iff_candidates typed).mpr
      intro d D hd m mem missing
      exact (prior D (List.mem_of_getElem? hd) m mem missing).elim
  · simp

theorem find_missing_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (inputs : PlanInputs rp ra P A)
    (shape : Shaped P A) (scopeOk : Scoped P A) (typed : WellTyped P A) :
    plan.input_lists.find_missing rp ra ⦃ r => ListDecision P A r ∧
      r.map (fun p => (p.1.val, p.2.val)) = P.firstMissingList A ⦄ := by
  unfold plan.input_lists.find_missing
  refine spec_bind (needs_sites_spec inputs typed) ?_
  rintro (_ | _) checked
  · exact (spec_ok ..).mpr ⟨(checked rfl).1,
      (Option.map_none _).trans (firstMissingList_none (A := A) (checked rfl).2).symm⟩
  · obtain ⟨tables,call,repT,count⟩ := counted_tables_plan inputs shape
    simp only [↓reduceIte,call,bind_ok,plan.input_lists.check_tables,eval.request.Request.new]
    exact check_sites_spec (P := P) (A := A)
      ⟨inputs.1,inputs.2.1.1,repT,shape,scopeOk,typed⟩ (site_graph_room inputs shape tables count)
      (counted_tables_ordered inputs shape call)

theorem find_missing_iff {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (inputs : PlanInputs rp ra P A)
    (shape : Shaped P A) (scopeOk : Scoped P A) (typed : WellTyped P A) :
    plan.input_lists.find_missing rp ra = ok none ↔ ListsNeverMissing P A := by
  obtain ⟨result,call,post,-⟩ := spec_imp_exists (find_missing_spec inputs shape scopeOk typed)
  rw [call,ok.injEq]
  cases result with
  | none => exact ⟨fun _ => post,fun _ => rfl⟩
  | some pair =>
    obtain ⟨d,l⟩ := pair
    obtain ⟨D,hd,m,mem,missing,eq,free⟩ := post
    exact ⟨(fun h => by cases h),fun lists =>
      ((listsNeverMissing_iff_candidates typed).mp lists _ D hd m mem missing (eq.symm ▸ free)).elim⟩

end Lemma.Link.RoomUnit
