module
public import Proofs.Query.StableRowTotal
public import Proofs.Query.StableRowAdmission
public import Proofs.Query.StableRowFits
public import Proofs.Query.StableDemand
public import Proofs.Query.Contracts
public import Proofs.Encode.Exists
public import Proofs.Encode.New
public import Proofs.Plan.Room
public import Proofs.Plan.Room64

@[expose] public section
open Aeneas Aeneas.Std Result WP Lemma.Proofs
namespace Lemma.Link.QueryContract
open Lemma.Link Lemma.Ir Lemma.Link.QueryTop Lemma.Link.HeapSpec

/-- The selected entry is represented in the actual memo after preparation and total evaluation. -/
theorem prepared_entry {c : Ctx} {π : Place} (width : Usize.numBits = 64)
    (fits : c.Fits) (setup : Setup c c.ann) (prec : c.δ = δRust)
    (target : ∀ es, TotalLaw c es → HasEntry es π)
    (room : 64 * totalWork c < 2 ^ 64) :
    ∃ d : CtxData, ∃ prep ctx memo heap place es,
      CtxDataRep d c ∧ InitialHeap c d.heap ∧
      eval.context.Prepared.new d.program d.annotations = .ok (.Ok prep) ∧
      eval.context.Ctx.new prep d.request = .ok ctx ∧
      eval.total ctx d.heap = .ok (.Ok memo,heap) ∧
      QueryInputs ctx heap c memo es place π := by
  have rep : c.Representable :=
    ⟨fits.1.2,⟨fits.2.1.1,lt_of_lt_of_le fits.2.1.2.1 (min_le_left _ _),fits.2.1.2.2⟩,fits.2.2⟩
  have planRoom := planWork_room64 rep.1 rep.2.1
  have laws := setup.structural.total
  rw [totalWork,dite_eq_left laws] at room
  have cost : 64 * Machine.machineWork c laws.choose < 2 ^ Usize.numBits := by
    rw [width,Machine.machineWork]
    omega
  obtain ⟨d,data,initial,sized⟩ := Encode.encodeRequest c fits
    (lt_of_le_of_lt (Nat.mul_le_mul_left 64 (Machine.requestWork_le c laws.choose)) cost)
  obtain ⟨r,create,prepared⟩ := Encode.newRefines_of roomRefines d c data rep setup.planned.1
  cases r with
  | Err reason => exact (prepared.2 sized (by rw [width]; exact planRoom)).elim
  | Ok prep =>
    obtain ⟨-,ctx,make,hctx,wf⟩ := prepared
    obtain ⟨r,heap,run,post⟩ := Machine.total_run Lemma.Proofs.stepRefines stepCursor_proof
      determinism hctx wf initial fits prec setup laws.choose_spec
    cases r with
    | Err reason =>
      have lt := post.2
      have limit : Usize.max + 1 = 2 ^ Usize.numBits := by simp [Usize.max, Usize.numBits]
      omega
    | Ok memo =>
      obtain ⟨es,env,law,-⟩ := post
      have hm := env.2.2.2.2.2.1
      obtain ⟨e,he,eq⟩ := target es law
      obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp he
      have idx : i < memo.entries.val.length := by rw [hm.1.length_eq]; exact hi
      have ep := (hm.1.get idx hi).1
      simp only [List.get_eq_getElem,ei,eq] at ep
      exact ⟨d,prep,ctx,memo,heap,_,es,data,initial,create,make,run,
        inputs_of_total hctx wf initial fits prec setup run hm ep (target es law)⟩

end Lemma.Link.QueryContract

namespace Lemma.Ir.RowFork
open Lemma.Link Lemma.Link.QueryContract Lemma.Link.QueryTop Lemma.Link.RequiredLoop

theorem no_accepting_solution (nodes : List ir.program.Node) :
    ¬ ∃ origin A heap res, Solution origin false nodes (bare (context 62))
      (some (context 62).rowDepth) (place 62) A heap res := by
  rintro ⟨origin,A,heap,res,solution⟩
  have inst := first_row_receiver (c := bare (context 62)) (Φ := frame 62 2)
    (l := 1) (m := rows 62) (d := 62) rfl (root_at 62) rfl rfl (.inl rfl)
  have reached := Relation.ReflTransGen.single (pending 62).2
  exact MemberFork.no_solution (c := bare (context 62)) (d := 62) (owner := 0)
    (fork 62) (reached.tail (.member (l := 0) (m := result (body 62)) inst (level_at (n := 62) le_rfl) rfl)) solution

end Lemma.Ir.RowFork
