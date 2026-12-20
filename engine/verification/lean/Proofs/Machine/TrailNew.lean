module
public import Proofs.Machine.RunPlace

/-! `Trail::new`: nothing is found of the paths, no reads are kept, and the key is the most parts
of a key of a definition of the program (`Program.maxKey`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem trail_new_loop_spec {rp : ir.program.Program} {P : Program}
    (hdefs : List.Forall₂ (DefRep rp.exprs.nodes.val) rp.definitions.val P.definitions) :
    eval.machine.Trail.new_loop rp 0#usize 0#usize ⦃ r =>
      r.1 = rp.root ∧ r.2.val = P.maxKey ⦄ := by
  have hlen : rp.definitions.val.length = P.definitions.length := List.Forall₂.length_eq hdefs
  unfold eval.machine.Trail.new_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Usize × Usize) => rp.definitions.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rp.definitions.val.length ∧
      max q.1.val (((P.definitions.drop q.2.val).map (·.key.length)).foldr max 0) = P.maxKey)
  · rintro ⟨key, d⟩ ⟨hd, hk⟩
    simp only at hd hk ⊢
    unfold eval.machine.Trail.new_loop.body
    by_cases hlt : d < alloc.vec.Vec.len rp.definitions
    · have hd' : d.val < P.definitions.length := by simp at hlt; omega
      simp only [hlt, ite_true]
      obtain ⟨d1, hd1, hrep⟩ := Lemma.Link.forall₂_getElem?' hdefs (List.getElem?_eq_getElem hd')
      have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Definition)
          rp.definitions d = ok d1 := by
        simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hd1]
      simp only [hix, bind_ok]
      have hkl : (alloc.vec.Vec.len d1.key).val = P.definitions[d.val].key.length := by
        rw [alloc.vec.Vec.len_val]
        exact List.Forall₂.length_eq hrep.2.1
      rw [List.drop_eq_getElem_cons hd'] at hk
      simp only [List.map_cons, List.foldr_cons] at hk
      by_cases hgt : alloc.vec.Vec.len d1.key > key
      · have hgt' : key.val < (alloc.vec.Vec.len d1.key).val := by scalar_tac
        simp only [hgt, ite_true, bind_ok]
        step as ⟨d2, hd2⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hd2, ← hk]
        omega
      · have hgt' : (alloc.vec.Vec.len d1.key).val ≤ key.val := by scalar_tac
        simp only [hgt, ite_false, bind_ok]
        step as ⟨d2, hd2⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hd2, ← hk]
        omega
    · have hd' : P.definitions.length ≤ d.val := by simp at hlt; omega
      simp only [hlt, ite_false, spec_ok]
      rw [List.drop_of_length_le hd'] at hk
      exact ⟨trivial, by simpa using hk⟩
  · exact ⟨by simp, by simp [Program.maxKey]⟩

theorem trail_new_spec (named : NamedModel) {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} (hrep : CtxRep ctx heap c) (M : Memo) (keep : Bool) :
    eval.machine.Trail.new ctx keep ⦃ t => t.keep = keep ∧
      t.reads = alloc.vec.Vec.new (alloc.vec.Vec eval.outcome.Place) ∧
      t.key.val = c.prog.maxKey ∧ named.Inv ctx c heap M t.named ∧ named.size t.named = 0 ⦄ := by
  unfold eval.machine.Trail.new
  obtain ⟨n, hn, hinv, hsz⟩ := named.new ctx c heap M hrep
  refine spec_bind (trail_new_loop_spec hrep.1.1) ?_
  rintro ⟨i, key⟩ ⟨hi, hkey⟩
  simp only at hi hkey
  subst hi
  show (do
    let np ← eval.paths.NamedPaths.new ctx.program.root
    ok (eval.machine.Trail.mk np keep (alloc.vec.Vec.new (alloc.vec.Vec eval.outcome.Place)) key)) ⦃ _ ⦄
  rw [hn]
  simp only [bind_ok, spec_ok]
  exact ⟨trivial, trivial, hkey, hinv, hsz⟩

end Lemma.Machine
