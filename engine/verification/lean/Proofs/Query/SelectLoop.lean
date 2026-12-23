module
public import Proofs.Query.ChoiceReads
@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.CloseLoop

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.TableSpec Lemma.Link.QueryTable
  Lemma.Link.CloseCalls
open Lemma.Link.WorldId (from_err)

variable {nodes : List ir.program.Node} {c : Ctx} {es : List Entry} {e : Entry}
  (hS : Setup c c.ann) (hT : TotalLaw c es) (he : e ∈ es) (hrep : c.Fits)
  (hδ : c.δ = δRust)

include hS hT he hrep hδ

theorem select_loop_spec {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c (wide c) W heap ps) (hwf : WfHeap nodes heap)
    {vals : List eval.request.ReqVal} {M : eval.query.machine.Machine}
    (hI : MInv c (Seeds c e.place) .Pending vals heap ps W.ways [] [] [] [] [] M)
    {reads : eval.query.table.IdSet} {rs : List Nat} (hrs : IdSetRep reads rs)
    (hlt : ∀ i ∈ rs, i < ps.length)
    (hok : ∀ ρ, MayRead' (c.widening c.ann) e.place ρ ↔ ∃ i, ps[i]? = some ρ ∧ i ∈ rs)
    (choice : OneChoice e.place) (pending : MayBePresent (c.widening c.ann) e.place)
    (admitted : CanValue (MustLoop.bare c) c.ann e.place)
    {origin : eval.heap.Heap} {accepting : eval.query.world.World}
    {sets : eval.query.machine.Musts} {root : Usize}
    (solution : MustLoop.Solution origin false nodes (MustLoop.bare c) c.rowDepth
      e.place accepting heap (sets,root)) :
    eval.query.machine.Machine.select_loop M W heap accepting sets reads 0#usize ⦃ r => match r.1 with
      | .Ok _ => ∃ ps', WStep nodes c W heap ps r.2.2.1 r.2.2.2 ps' ∧
          ∃ xs', MInv c (Seeds c e.place) .Pending vals r.2.2.2 ps' r.2.2.1.ways xs' [] [] [] [] r.2.1 ∧
          ∀ i ∈ rs, ∀ ρ, ps[i]? = some ρ →
            CanValue (MustLoop.bare c) c.ann ρ → MayBePresent (c.widening c.ann) ρ → InC xs' ps' ρ
      | .Err s => s = .Index ⦄ := by
  unfold eval.query.machine.Machine.select_loop
  have hlen : reads.items.val.length = rs.length := by rw [← hrs.1, List.length_map]
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.machine.Machine × eval.query.world.World ×
      eval.heap.Heap × Usize) => rs.length - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ rs.length ∧ ∃ ps1 xs1,
      WStep nodes c W heap ps q.2.1 q.2.2.1 ps1 ∧
      MInv c (Seeds c e.place) .Pending vals q.2.2.1 ps1 q.2.1.ways xs1 [] [] [] [] q.1 ∧
      ∀ i ∈ rs.take q.2.2.2.val, ∀ ρ, ps[i]? = some ρ →
        CanValue (MustLoop.bare c) c.ann ρ → MayBePresent (c.widening c.ann) ρ → InC xs1 ps1 ρ)
  · rintro ⟨M1, W1, heap1, i⟩ ⟨hi, ps1, xs1, hst1, hI1, hh1⟩
    dsimp only at hi hst1 hI1 hh1 ⊢
    unfold eval.query.machine.Machine.select_loop.body
    by_cases hin : i.val < rs.length
    · have hin' : i < alloc.vec.Vec.len reads.items := by
        simp [alloc.vec.Vec.len, hlen]; exact hin
      simp only [hin', ↓reduceIte]
      have hri : reads.items.val[i.val]? = some reads.items.val[i.val] :=
        List.getElem?_eq_getElem (by rw [hlen]; exact hin)
      rw [vec_index_ok hri, bind_ok]
      have hrv : reads.items.val[i.val].val = rs[i.val] := by
        have := congrArg (fun l => l[i.val]?) hrs.1
        simp only [List.getElem?_map] at this
        rw [hri, List.getElem?_eq_getElem hin] at this
        simpa using this
      have mem := List.getElem_mem hin
      obtain ⟨ρ, hρ⟩ : ∃ ρ, ps[rs[i.val]]? = some ρ :=
        ⟨_,List.getElem?_eq_getElem (hlt _ mem)⟩
      have read := (hok ρ).mpr ⟨_, hρ, mem⟩
      have need : MustRule.Needs (MustLoop.bare c) (MustLoop.Rc (MustLoop.bare c)) e.place ρ := by
        obtain ⟨Φ,d,test,body,ty,eq⟩ := choice
        rw [eq] at read ⊢
        rcases singleton_choice_read read with rfl | rfl | rfl <;> exact .choose (by simp)
      have hρ1 : ps1[(reads.items.val[i.val]).val]? = some ρ := by
        rw [hrv]; exact QueryWays.pre_get hst1.places hρ
      refine spec_bind (QueryGraph.place_of_table hst1.rep.table hρ1) ?_
      intro child hp
      have hn : WfExprs nodes := by rw [← hst1.rep.nodesEq]; exact hst1.rep.wfCtx.1.1
      obtain ⟨arm,ho,hv⟩ := solution.operand hn hst1.heap hst1.wf hst1.rep.small hp need
      simp only [ho,bind_ok,core.option.Option.expect,ofOption]
      refine spec_bind hv ?_
      intro b hb
      obtain ⟨i2, hi2e, hi2⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      replace hi2 : i2.val = i.val + 1 := by rw [hi2]; simp
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hi2e, bind_ok, spec_ok]
        refine ⟨⟨by omega, ps1, xs1, hst1, hI1, ?_⟩, by omega⟩
        rw [hi2,List.take_add_one,List.getElem?_eq_getElem hin]
        intro j hj σ hσ can present
        rcases List.mem_append.mp hj with old | last
        · exact hh1 j old σ hσ can present
        · simp at last; subst j
          rw [hρ] at hσ; cases hσ
          cases hb.mpr can
      | true =>
      simp only [↓reduceIte]
      have seed : Seeds c e.place ρ := ⟨pending, admitted, .inr ⟨choice, read, hb.mp rfl⟩⟩
      refine spec_bind (meet_spec hS hT he hrep hδ hst1.rep hst1.wf hI1
        hρ1 seed.reaches fun hf => ⟨_, seed, closes_here hf⟩) ?_
      rintro ⟨r, M2, W2, heap2⟩ hr
      simp only [uncurry]
      cases r with
      | Err s =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
        exact hr
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨ps2, hst2, xs2, hI2, hg2, hf2⟩ := hr
        simp only [hi2e, bind_ok]
        rw [spec_ok]
        dsimp only at hst2 hI2 hg2 hf2 ⊢
        refine ⟨⟨by omega, ps2, xs2, hst1.trans hst2, hI2, ?_⟩, by omega⟩
        rw [hi2, List.take_add_one, List.getElem?_eq_getElem hin]
        intro j hj ρ' hρ' can hf
        rcases List.mem_append.mp hj with hj | hj
        · exact inC_grow (hg2.1.imp fun _ h => h.1)
            (inC_mono hst2.places (hh1 j hj ρ' hρ' can hf))
        · simp at hj; subst hj
          rw [hρ] at hρ'; cases hρ'
          exact hf2 hf
    · have hin' : ¬ i < alloc.vec.Vec.len reads.items := by
        simp [alloc.vec.Vec.len, hlen]; omega
      simp only [hin', ↓reduceIte, spec_ok]
      have hie : i.val = rs.length := by omega
      rw [hie, List.take_length] at hh1
      exact ⟨ps1, hst1, xs1, hI1, hh1⟩
  · exact ⟨by simp, ps, [], WStep.refl hwf hW, hI, by simp⟩

end Lemma.Link.CloseLoop
