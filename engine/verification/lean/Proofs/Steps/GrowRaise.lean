module
public import Proofs.Steps.StepViolate
public import Proofs.Steps.GrowS1
public import Proofs.Determinism

/-! sl-run-14: the cells of a raise and of the violation of the operands, relative to the objects
they intern (`raiseObjs`, `outObjs`, Specification/Link/Objects.lean), and the rules that read
their places, apply a strict operator and finish (`S1Phase`): `prim`, `range`, `lower`, `upper`,
`member`, `violate` (`StepRefinesGrow.*`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link

open Lemma.Ir
open Lemma.Link.RoomLedger (SObj ObjRep)
open Lemma.Link.RoomCount (srcsOf)

/-! ## One intern -/

/-- **An intern that adds at most one cell, which stands for an object of `S`, and adds none when
the heap held that object, adds no cell relative to `S`.** -/
theorem grow_of_found1 {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap} {id : Nat}
    {S : List SObj} {x : SObj} (hx : HeapExtends heap heap')
    (hl : heap'.cells.val.length ≤ heap.cells.val.length + 1) (hrep : ObjRep nodes heap' id x)
    (hfound : (∃ j, ObjRep nodes heap j x) → heap' = heap) (hxS : x ∈ S) :
    Grow nodes S 0 heap heap' := by
  by_cases hf : ∃ j, ObjRep nodes heap j x
  · rw [hfound hf]; exact grow_refl _ _ _
  · have hlt : held nodes heap S + 1 ≤ held nodes heap' S := by
      unfold held
      refine countP_succ_le (fun y _ hp => ?_) hxS (by simpa using hf) (by simpa using ⟨id, hrep⟩)
      simp only [decide_eq_true_eq] at hp ⊢
      obtain ⟨j, hj⟩ := hp
      exact ⟨j, QueryWorld.objRep_mono hx hj⟩
    unfold Grow; omega

/-- A heap that stays grows by no cell. -/
theorem grow_of_same {nodes : List ir.program.Node} {S : List SObj} {c : Nat}
    {heap heap' : eval.heap.Heap} (h : heap' = heap) : Grow nodes S c heap heap' := by
  subst h; exact grow_mono_c (grow_refl _ _ _) (Nat.zero_le _)

/-- A run that pairs what a function gives with the heap `h` keeps the heap. -/
theorem gv_bind_keep {α β : Type} {m : Result α} {h : β} {r : α × β}
    (hr : Std.bind m (fun s => ok (s, h)) = ok r) : r.2 = h := by
  refine Result.cases (motive := fun m => Std.bind m (fun s => ok (s, h)) = ok r → r.2 = h) m
    ?_ ?_ ?_ hr
  · intro x hx
    simp only [bind_ok] at hx
    rw [← s1_ok_inj hx]
  · intro i k hk
    exact absurd hk (by simp)
  · intro hd
    exact absurd hd (by simp)

/-- The heap of a run whose post bounds the growth of the heap it gives. -/
theorem grow_of_spec {α : Type} {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {run : Result (α × eval.heap.Heap)} {X : List SObj}
    (h : run ⦃ r => ∀ S : List SObj, (∀ x ∈ X, x ∈ S) → Grow nodes S 0 heap r.2 ⦄) :
    ∀ r heap', run = ok (r, heap') → ∀ S : List SObj, (∀ x ∈ X, x ∈ S) →
      Grow nodes S 0 heap heap' := by
  intro r heap' hr
  obtain ⟨x, hx, hp⟩ := s1_spec_exists h
  rw [hr] at hx
  rw [← s1_ok_inj hx] at hp
  exact hp

/-! ## The outcome of a rule -/

/-- The rule of `π` has the outcome `o`: it is `stepOut` (`Step.det`). -/
theorem stepOut_of_step {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : Step c M π rs o) : stepOut c M π = some o := by
  have hex : ∃ rs o, Step c M π rs o := ⟨rs, o, h⟩
  unfold stepOut
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hA : M.Agree M := fun _ _ _ a b => Option.some.inj (a.symm.trans b)
  exact congrArg some (Step.det hA hex.choose_spec.choose_spec h).2

theorem stepObjs_of_step {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : Step c M π rs o) : stepObjs c M π = outObjs c π.frame o := by
  unfold stepObjs; rw [stepOut_of_step h]

/-- The violation of an outcome is among its objects. -/
theorem srcsOf_sub_outObjs (c : Ctx) (Φ : Frame) (o : Outcome) :
    ∀ x ∈ srcsOf (some o), x ∈ outObjs c Φ o := by
  intro x hx
  cases o with
  | val v => simp [srcsOf] at hx
  | violation S hS =>
    simp only [srcsOf, List.mem_singleton] at hx
    subst hx
    match S, hS with
    | [s], _ =>
      by_cases he : s.subject = c.subject Φ
      · obtain ⟨sb, sr⟩ := s
        simp only at he
        subst he
        simp [outObjs, raiseObjs]
      · simp [outObjs, he]
    | s :: t :: u, _ => simp [outObjs]

/-- The objects of a raise are those of its outcome. -/
theorem outObjs_raise (c : Ctx) (Φ : Frame) (r : Requirement) :
    outObjs c Φ (c.raise Φ r) = raiseObjs c Φ r := by
  simp [Ctx.raise, outObjs]

/-! ## The violation of the operands -/

theorem s1_violation_of_grow {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (v : Slice Usize) {ss : List Source} (h : S1Srcs nodes heap v.val ss) (hnd : v.val.Nodup) :
    eval.outcomes.violation_of heap v ⦃ _ heap' =>
      ∀ S : List SObj, (∀ x ∈ srcsOf (violationOf ss), x ∈ S) → Grow nodes S 0 heap heap' ⦄ := by
  unfold eval.outcomes.violation_of
  have hlen : v.val.length = ss.length := h.length_eq
  by_cases hs : ss = []
  · subst hs
    have : v.val.length = 0 := by simpa using hlen
    simp [core.slice.Slice.is_empty, this, grow_refl]
  · have : ¬ v.val.length = 0 := by
      intro h0; apply hs; simpa [h0] using hlen.symm
    obtain ⟨id, heap', hi, hext, -, hl, hsr, -, hfound⟩ :=
      HeapSpec.intern_violation_spec heap v hwf hroom (s1_srcs_ids h)
        (hnd.map (fun a b h => UScalar.eq_of_val_eq h))
    have hg : ∀ S : List SObj, (∀ x ∈ srcsOf (violationOf ss), x ∈ S) → Grow nodes S 0 heap heap' :=
      fun S hS => grow_of_found1 (x := .srcs ss) hext hl hsr hfound
        (hS _ (by simp [violationOf, hs, srcsOf]))
    simpa [core.slice.Slice.is_empty, this, hi] using hg

theorem s1_combined_grow {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (os : Slice eval.outcome.Outcome) {os' : List Outcome}
    (h : List.Forall₂ (OutcomeRep nodes heap) os.val os') :
    eval.outcomes.combined heap os ⦃ _ heap' =>
      ∀ S : List SObj, (∀ x ∈ srcsOf (Outcome.combined os'), x ∈ S) → Grow nodes S 0 heap heap' ⦄ := by
  obtain ⟨all, hall, hsr, hnd⟩ := s1_spec_exists (s1_all_sources hwf hroom os h)
  unfold eval.outcomes.combined
  simp only [hall, bind_ok]
  exact s1_violation_of_grow hwf hroom (alloc.vec.Vec.deref all) (by rw [s1_deref_val]; exact hsr)
    (by rw [s1_deref_val]; exact hnd)

/-- **`strict` interns at most the violation of the operands.** -/
theorem s1_strict_grow {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (os : Slice eval.outcome.Outcome) {os' : List Outcome}
    (h : List.Forall₂ (OutcomeRep nodes heap) os.val os') :
    eval.outcomes.strict heap os ⦃ _ heap' =>
      ∀ S : List SObj, (∀ x ∈ srcsOf (Outcome.combined os'), x ∈ S) → Grow nodes S 0 heap heap' ⦄ := by
  obtain ⟨r, heap', hr, -⟩ := s1_spec_exists_pair (s1_strict hwf hroom os h)
  rw [hr]
  simp only [spec_ok]
  cases r with
  | Values vs =>
    rw [s1_strict_values_heap hr]
    exact fun S _ => grow_refl _ _ _
  | Violation o =>
    unfold eval.outcomes.strict at hr
    obtain ⟨b, hbk, -⟩ := s1_spec_exists (s1_all_val os)
    rw [hbk] at hr
    simp only [bind_ok] at hr
    by_cases hbb : b = true
    · subst hbb
      simp only [↓reduceIte] at hr
      generalize eval.outcomes.strict_loop os (alloc.vec.Vec.new Usize) 0#usize = sl at hr
      cases sl <;> simp at hr
    · simp only [hbb, Bool.false_eq_true, ↓reduceIte] at hr
      obtain ⟨r1, heap1, hc, hg⟩ := s1_spec_exists_pair (s1_combined_grow hwf hroom os h)
      rw [hc] at hr
      cases r1 with
      | none => simp at hr
      | some o1 =>
        simp only [bind_ok] at hr
        have h' := s1_ok_inj hr
        injection h' with _ h2
        subst h2
        exact hg

/-! ## A raise -/

/-- **`raise` interns the objects of the raise** (`raiseObjs`, without what the requirement
interns, which the rule interns before). -/
theorem s1_raise_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {nodes : List ir.program.Node} (hp : ProgramRep ctx.program c.prog)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hnodes : nodes = ctx.program.exprs.nodes.val)
    (hwf : WfHeap nodes heap) (hwe : WfExprs nodes)
    (hroom : heap.cells.val.length + 4 ≤ Usize.max) {frame : Usize}
    {Φ : Frame} (hfr : FrameRep nodes heap frame.val Φ) {req : eval.heap.Requirement}
    {rr : Requirement} (hreq : Lists.RequirementRep nodes heap req rr) :
    eval.outcomes.raise ctx heap frame req ⦃ _ heap' =>
      ∀ S : List SObj, (∀ x ∈ raiseObjs c Φ rr, x ∈ S) → Grow nodes S 0 heap heap' ⦄ := by
  unfold eval.outcomes.raise eval.outcomes.source
  obtain ⟨s, heap1, hs, d, hint, -, hsr⟩ := s1_spec_exists_pair
    (s1_subject hp hT hnodes hwf hwe (by omega) hfr)
  rw [hs]
  simp only [bind_ok]
  have hwf1 := hint.2.1
  have hext := hint.1
  have hreq1 := s1_requirementMono hext hreq
  have hl1 := hint.2.2.2.1
  obtain ⟨rd, hrd, hrdr, hrdp, hrdv, hrdk⟩ := s1_req_draft hreq1
  simp only [hrd, bind_ok]
  obtain ⟨id, heap2, hi, hint2⟩ := s1_intern hwf1 (.Source s rd) (fun h => False.elim h)
    (by
      intro x hx
      simp only [draftParts, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Lists.subject_lt hsr
      · exact hrdp x hx)
    (hrdv s) trivial (hrdk s) (by omega)
  have hl2 := hint2.2.2.2.1
  obtain ⟨cl, hc, hcv⟩ := hint2.2.2.1
  obtain ⟨rd2, hrd2, hrdr2, -⟩ := s1_req_draft (s1_requirementMono hint2.1 hreq1)
  simp only [hrd, ok.injEq] at hrd2
  subst hrd2
  have hsrc : SourceRep nodes heap2 id.val ⟨c.subject Φ, rr⟩ :=
    (sourceRep_iff_view hc hcv).mpr ⟨Lists.subjectMono hint2.1 hsr, hrdr2⟩
  have hsl : (Array.to_slice (Array.make 1#usize [id])).val = [id] := rfl
  obtain ⟨vi, heap3, hvi, hext3, -, hl3, hsr3, -, hfound3⟩ :=
    HeapSpec.intern_violation_spec heap2 (Array.to_slice (Array.make 1#usize [id])) hint2.2.1
      (by omega) (ss := [⟨c.subject Φ, rr⟩]) (by rw [hsl]; exact .cons hsrc .nil) (by rw [hsl]; simp)
  have hfinal : ∀ S : List SObj, (∀ x ∈ raiseObjs c Φ rr, x ∈ S) → Grow nodes S 0 heap heap3 := by
    intro S hS
    have g1 : Grow nodes S 0 heap heap1 :=
      grow_of_interned hint (o := .subj (c.subject Φ)) hsr (hS _ (by simp [raiseObjs]))
    have g2 : Grow nodes S 0 heap1 heap2 :=
      grow_of_interned hint2 (o := .src ⟨c.subject Φ, rr⟩) hsrc (hS _ (by simp [raiseObjs]))
    have g3 : Grow nodes S 0 heap2 heap3 :=
      grow_of_found1 (x := .srcs [⟨c.subject Φ, rr⟩]) hext3 hl3 hsr3 hfound3
        (hS _ (by simp [raiseObjs]))
    exact grow_trans (grow_trans g1 g2) g3
  simpa [hi, hvi, HeapSpec.lift_ok] using hfinal

end Lemma.Link
