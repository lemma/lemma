module

public import Proofs.Query.RustLists1Elem

public import Proofs.Query.JunctionOperands

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Link.WorldEnsure (from_halt)

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem fScan_drop {R : Place → ARec} {πs : List Place} {L : Nat} {π : Place}
    (h : πs[L]? = some π) : fScan R (πs.drop L) =
      π :: (if (R π).rep.mayBool false then fScan R (πs.drop (L + 1)) else []) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hlt]
  rfl

theorem find_conditions_spec (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {look : eval.query.astep.Look} {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap look.reps gv R)
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {ps : Slice eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs)
    (room : πs.length + 3 ≤ Usize.max) :
    eval.query.astep.lists.find_conditions directIds directReps heap look ps () ⦃ r =>
      (∀ e, r.1 = .Err e → ∃ q k π, e = .Need q ∧ (fScan R πs)[k]? = some π ∧
        π ∉ gv ∧ (∀ ρ ∈ (fScan R πs).take k, ρ ∈ gv) ∧ ps.val[k]? = some q) ∧
      (∀ reps, r.1 = .Ok reps → (∀ ρ ∈ fScan R πs, ρ ∈ gv) ∧
        List.Forall₂ (RepRep nodes heap) reps.val ((fScan R πs).map fun ρ => (R ρ).rep)) ⦄ := by
  have hlen : ps.val.length = πs.length := hp.length_eq
  unfold eval.query.astep.lists.find_conditions eval.query.astep.lists.find_conditions_loop
  apply loop.spec_decr_nat
    (measure := fun x : Unit × alloc.vec.Vec eval.query.table.Rep × Bool => πs.length - x.2.1.val.length)
    (inv := fun x => x.2.1.val.length ≤ πs.length ∧
      List.Forall₂ (RepRep nodes heap) x.2.1.val ((πs.take x.2.1.val.length).map fun ρ => (R ρ).rep) ∧
      (∀ ρ ∈ πs.take x.2.1.val.length, ρ ∈ gv) ∧
      fScan R πs = πs.take x.2.1.val.length ++
        (if x.2.2 then fScan R (πs.drop x.2.1.val.length) else []))
  · rintro ⟨⟨⟩, reps, go⟩ ⟨hL, hrs, hgv, hsc⟩
    dsimp only at hL hrs hgv hsc ⊢
    by_cases hstep : go = true ∧ reps.val.length < πs.length
    · obtain ⟨rfl, hlt⟩ := hstep
      unfold eval.query.astep.lists.find_conditions_loop.body
      have hlt' : alloc.vec.Vec.len reps < Slice.len ps := by
        have := alloc.vec.Vec.len_val reps
        have := Slice.len_val ps
        scalar_tac
      obtain ⟨π, hπ⟩ : ∃ π, πs[reps.val.length]? = some π :=
        ⟨_, List.getElem?_eq_getElem hlt⟩
      obtain ⟨q, hq, hqr⟩ := Lemma.Link.forall₂_getElem?' hp hπ
      have hq' : ps.val[(alloc.vec.Vec.len reps).val]? = some q := by
        rw [alloc.vec.Vec.len_val]; exact hq
      have hng := not_le.mpr hlt'
      simp only [↓reduceIte, hng, Lemma.Link.typ_slice_index _ _ _ hq', bind_ok]
      have hlook : ({ ctx := { program := look.ctx.program, annotations := look.ctx.annotations,
                               tables := look.ctx.tables, request := look.ctx.request },
                      reps := look.reps } : eval.query.astep.Look) = look := rfl
      rw [hlook]
      obtain ⟨⟨r1,⟨⟩⟩, hr1, hr1e, hr1o⟩ := spec_imp_exists (rep_copy_lists_spec (look := look) hn hw hrr hsz hqr)
      simp only [hr1, bind_ok, uncurry] at *
      have hsc1 : fScan R πs = πs.take reps.val.length ++
          (π :: (if (R π).rep.mayBool false then fScan R (πs.drop (reps.val.length + 1)) else [])) := by
        rw [hsc]
        simp only [↓reduceIte]
        rw [fScan_drop hπ]
      cases r1 with
      | Err q' =>
        obtain ⟨hq', hπg⟩ := (hr1e q').mp rfl
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
        refine ⟨fun q'' hq'' => ?_, fun u hu => by cases hu⟩
        cases hq''
        refine ⟨q, reps.val.length, π, hq', ?_, hπg, ?_, hq⟩
        · rw [hsc1, List.getElem?_append_right (by simp)]
          simp [List.length_take, Nat.min_eq_left hL]
        · rw [hsc1, List.take_left' (by simp; omega)]
          exact hgv
      | Ok val =>
        obtain ⟨hπg, hvr⟩ := hr1o val rfl
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨go1, hgo1, hgo1v⟩ := spec_imp_exists (may_bool_spec hvr false)
        rw [hgo1, bind_ok]
        obtain ⟨reps1, hp1, hp1v⟩ := Lemma.Link.gv_push_ok reps val (by omega)
        simp only [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,
          hp1, bind_ok, uncurry, eval.query.astep.lists.allocated,
          spec_ok]
        have htake : πs.take (reps.val.length + 1) = πs.take reps.val.length ++ [π] := by
          rw [List.take_add_one, hπ]; rfl
        rw [hp1v, List.length_append, List.length_singleton]
        refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
        · rw [htake, List.map_append]
          exact List.rel_append hrs (List.Forall₂.cons hvr .nil)
        · rw [htake]
          intro ρ hρ
          rcases List.mem_append.mp hρ with h | h
          · exact hgv ρ h
          · rw [List.mem_singleton.mp h]; exact hπg
        · rw [hsc1, htake, hgo1v, List.append_assoc]
          rfl
    · have hsc' : fScan R πs = πs.take reps.val.length := by
        cases go
        · simpa using hsc
        · have hge : πs.length ≤ reps.val.length := by
            by_contra h
            exact hstep ⟨rfl, by omega⟩
          rw [List.drop_of_length_le hge] at hsc
          simpa [fScan] using hsc
      have hrsc : List.Forall₂ (RepRep nodes heap) reps.val
          ((fScan R πs).map fun ρ => (R ρ).rep) := by rw [hsc']; exact hrs
      have hgvsc : ∀ ρ ∈ fScan R πs, ρ ∈ gv := by rw [hsc']; exact hgv
      unfold eval.query.astep.lists.find_conditions_loop.body
      have hge : go = true → alloc.vec.Vec.len reps ≥ Slice.len ps := by
        intro hg
        have := alloc.vec.Vec.len_val reps
        have := Slice.len_val ps
        have hle : πs.length ≤ reps.val.length := Nat.le_of_not_gt (fun h => hstep ⟨hg, h⟩)
        change (Slice.len ps).val ≤ (alloc.vec.Vec.len reps).val
        exact (Slice.len_val ps).trans_le (hlen.trans_le (hle.trans (alloc.vec.Vec.len_val reps).symm.le))
      cases go <;> simp only [↓reduceIte, Bool.false_eq_true, spec_ok, hge]
      all_goals
        refine ⟨(fun _ h => by cases h), ?_⟩
        rintro _ h
        cases h
        exact ⟨hgvsc,hrsc⟩
  · refine ⟨by simp, by simp, by simp, by simp⟩

end Lemma.Link.QueryLists
