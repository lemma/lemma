module
public import Proofs.Steps.StepLeaf

/-! The rule of `binder` (`StepRefines.nameBinder`, the binder half): `force` of the
thunk that the frame binds, and the place it reads. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- `frame_binding` walks the chain of the frame cells from the binder `i`: the thunk and position of binder
`k`, none when the frame has fewer binders. -/
theorem s1_frame_binding_loop {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hb : ∀ i c, heap.cells.val[i]? = some c → ∀ j ∈ cellParts heap c, j < i) (f : Nat) :
    ∀ {Ψ : Frame}, FrameRep nodes heap f Ψ → ∀ (cur i k : Usize), cur.val = f → i.val ≤ k.val →
      eval.cells.frame_binding_loop heap k cur i none false ⦃ r =>
        match Ψ.bound[k.val - i.val]? with
        | some x => ∃ b, r = some b ∧ ThunkRep nodes heap b.thunk.val x.1.1 ∧ WordRep b.position x.1.2
        | none => r = none ⦄ := by
  induction f using Nat.strong_induction_on with
  | _ f ih =>
    intro Ψ h
    cases h with
    | @root _ j o I ol hc hj ho =>
      intro cur i k hf hik
      subst hf
      unfold eval.cells.frame_binding_loop
      unfold loop
      simp only [eval.cells.frame_binding_loop.body, Bool.false_eq_true, ↓reduceIte,
        given_index_cell heap cur _ hc, bind_ok]
      unfold loop
      simp [Frame.bound]
    | @cons _ j p o b I bl ol t n e hc hj ho ht hn he hp =>
      intro cur i k hf hik
      subst hf
      unfold eval.cells.frame_binding_loop
      unfold loop
      simp only [eval.cells.frame_binding_loop.body, Bool.false_eq_true, ↓reduceIte,
        given_index_cell heap cur _ hc, bind_ok]
      by_cases hik' : i = k
      · subst hik'
        simp only [↓reduceIte]
        unfold loop
        simp [Frame.bound, ht, hn]
      · simp only [hik', ↓reduceIte]
        have hlt : i.val < k.val := by
          have : i.val ≠ k.val := fun h => hik' (UScalar.eq_of_val_eq h)
          omega
        obtain ⟨i1, hi1, hi1v⟩ := spec_imp_exists
          (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        have hi1v' : i1.val = i.val + 1 := by simpa using hi1v
        rw [hi1]
        simp only [bind_ok]
        have hplt : p.val < cur.val := hb _ _ hc p.val (by simp [cellParts])
        have := ih p.val hplt hp p i1 k rfl (by omega)
        unfold eval.cells.frame_binding_loop at this
        refine spec_mono this (fun r hr => ?_)
        have hidx : k.val - i.val = (k.val - i1.val) + 1 := by omega
        simpa [Frame.bound, hidx] using hr

theorem s1_frame_binder_some (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (hwf : WfHeap nodes heap) {frame : Usize} {Φ : Frame} (hf : FrameRep nodes heap frame.val Φ)
    (k : Usize) (hk : k.val < Φ.binders.length) :
    ∃ t, eval.cells.frame_binder heap frame k = ok (some t) ∧
      ∃ x, Φ.binders[k.val]? = some x ∧ ThunkRep nodes heap t.val x := by
  obtain ⟨r, hr, hpost⟩ := spec_imp_exists
    (s1_frame_binding_loop hwf.2.1 frame.val hf frame 0#usize k rfl (by simp))
  have hk' : k.val < Φ.bound.length := by simpa [Frame.binders] using hk
  have hx := List.getElem?_eq_getElem hk'
  simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, hx] at hpost
  obtain ⟨b, rfl, ht, _⟩ := hpost
  refine ⟨b.thunk, ?_, _, ?_, ht⟩
  · rw [eval.cells.frame_binder,eval.cells.frame_binding,hr,bind_ok]
    simp only [core.option.Option.map, eval.cells.frame_binder.closure.Insts.CoreOpsFunctionFnOnceTupleBindUsize.call_once]
    simp only [Bind.bind,bind_ok]
  · simp [Frame.binders,List.getElem?_map,hx]

theorem s1_frame_binder_none (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (hwf : WfHeap nodes heap) {frame : Usize} {Φ : Frame} (hf : FrameRep nodes heap frame.val Φ)
    (k : Usize) (hk : Φ.binders[k.val]? = none) :
    eval.cells.frame_binder heap frame k = ok none := by
  obtain ⟨r, hr, hpost⟩ := spec_imp_exists
    (s1_frame_binding_loop hwf.2.1 frame.val hf frame 0#usize k rfl (by simp))
  have hnone : Φ.bound[k.val]? = none := by simpa [Frame.binders,List.getElem?_map] using hk
  simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, hnone] at hpost
  subst hpost
  rw [eval.cells.frame_binder,eval.cells.frame_binding,hr,bind_ok]
  rfl

/-- The rule of a thunk: it ends, and a place that it needs is the place of the thunk. -/
theorem s1_force_full {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hwe : WfExprs nodes) {memo : eval.outcome.Memo}
    {es : List Entry} (hm : Lists.MemoReads nodes heap memo es) {t : Usize} {T : Thunk}
    (hT : ThunkRep nodes heap t.val T) :
    (∃ rs o, eval.reads.force heap memo t = ok (.Got rs o)) ∨
    (∃ q x Φ, eval.reads.force heap memo t = ok (.Need q) ∧ T = .pending x Φ ∧
      PlaceRep nodes heap q ⟨Φ, x⟩ ∧ Memo.ofEntries es ⟨Φ, x⟩ = none) := by
  cases hT with
  | ready hc hv =>
    rename_i v x
    left
    refine ⟨alloc.vec.Vec.new eval.outcome.Place, .Val v, ?_⟩
    unfold eval.reads.force eval.reads.thunk_read
    rw [given_index_cell heap t _ hc]
    simp
  | pending hc he hf =>
    rename_i e f x Φ
    have hrep : PlaceRep nodes heap ({ frame := f, expr := e } : eval.outcome.Place)
        ⟨Φ, x⟩ := ⟨hf, he⟩
    obtain ⟨r, hr, hrr⟩ := s1_spec_exists (s1_get_spec hwf hwe hm hrep)
    cases r with
    | none =>
      right
      have hM : Memo.ofEntries es ⟨Φ, x⟩ = none := by
        cases hh : Memo.ofEntries es ⟨Φ, x⟩ <;> simp_all [OptOutcomeRep]
      refine ⟨{ frame := f, expr := e }, x, Φ, ?_, rfl, hrep, hM⟩
      unfold eval.reads.force eval.reads.thunk_read
      rw [given_index_cell heap t _ hc]
      simp [hr]
    | some o1 =>
      left
      obtain ⟨v, hv, hvl⟩ := s1_spec_exists (s1_one_place { frame := f, expr := e })
      refine ⟨v, o1, ?_⟩
      unfold eval.reads.force eval.reads.thunk_read
      rw [given_index_cell heap t _ hc]
      simp only [hr, bind_ok, hv]

theorem s1_forces_cases {M : Memo} {T : Thunk} {rs : List Place} {o : Outcome}
    (h : Forces M T rs o) :
    (∃ v, T = .ready v ∧ rs = [] ∧ o = .val v) ∨
    (∃ e Φ, T = .pending e Φ ∧ rs = [⟨Φ, e⟩] ∧ M ⟨Φ, e⟩ = some o) := by
  cases h with
  | ready => exact Or.inl ⟨_, rfl, rfl, rfl⟩
  | pending hM => exact Or.inr ⟨_, _, rfl, rfl, hM⟩

/-- What a rule gives from the result of forcing a thunk. -/
def S1Stepped : eval.reads.Forced → eval.outcome.Stepped
  | .Got reads o => .Done reads o
  | .Need p => .Need p 0#usize

theorem s1_binder_exec (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (place : eval.outcome.Place) (u : Usize) (t : Usize) (f : eval.reads.Forced)
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Binder u))
    (hfb : eval.cells.frame_binder heap place.frame u = ok (some t))
    (hf : eval.reads.force heap memo t = ok f) :
    eval.steps.step ctx heap memo place 0#usize = ok (S1Stepped f, heap) := by
  unfold eval.steps.step eval.steps.step_with_reads
  rw [s1_node_index ctx place _ hn]
  simp only [bind_ok]
  unfold eval.steps.step_binder
  rw [hfb]
  simp only [bind_ok]
  rw [hf]
  cases f <;> simp [S1Stepped]

/-- The rule of `binder`. -/
theorem s1_stepAt_binder {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {Φ : Frame}
    {k : Nat} (henv : StepEnv ctx heap c memo es)
    (hfr : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hex : ExprRep ctx.program.exprs.nodes.val place.expr.val (.binder k)) :
    S1Body ctx heap c memo es place ⟨Φ, .binder k⟩ := by
  obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts henv.core
  cases hex with
  | binder hn hk =>
    rename_i u
    have hku : u.val = k := hk.1
    by_cases hb : ∃ x, Φ.binders[k]? = some x
    · obtain ⟨x, hbx⟩ := hb
      have hlt : k < Φ.binders.length := (List.getElem?_eq_some_iff.mp hbx).1
      obtain ⟨t, hfb, x', hbx', hxt⟩ := s1_frame_binder_some heap hwf hfr u (by omega)
      rw [hku] at hbx'
      have hxx : x' = x := by rw [hbx] at hbx'; exact (Option.some.inj hbx').symm
      subst hxx
      have hx' : ∀ tl, Φ.binders[k]? = some tl → tl = x' := fun tl h => by
        rw [hbx] at h; exact (Option.some.inj h).symm
      have hfull := s1_force_full hwf hwe hm hxt
      have hforce := helper_force ctx heap c memo es t x' henv.core hxt
      rcases hfull with ⟨rs, o, hF⟩ | ⟨q, y, Ψ, hF, hT, hq, hM⟩
      · have hexec := s1_binder_exec ctx heap memo place u t _ hn hfb hF
        obtain ⟨rs', o', hdone, hforces⟩ := hforce.1 rs o hF
        refine ⟨?_, ?_⟩
        · intro s heap' h
          rw [hexec] at h
          have h' := s1_ok_inj h
          injection h' with h1 h2
          subst h1 h2
          refine ⟨HeapSpec.heapExtends_refl _, hwf, Lemma.Link.StepEnv.cellsSmall henv, ⟨_, _, hdone⟩, ?_⟩
          intro rs'' o'' hd
          have e1 := Lists.placesFun hd.1 hdone.1
          have e2 := Lists.outcomeFun hd.2 hdone.2
          subst e1 e2
          exact ⟨Step.binder hbx hforces, by omega⟩
        · intro M' rs'' o'' hext hs _
          cases hs with
          | binder ht hfM =>
            obtain rfl := hx' _ ht
            rcases s1_forces_cases hforces with ⟨v, rfl, rfl, rfl⟩ | ⟨e, Ψ, rfl, rfl, hMe⟩
            · rcases s1_forces_cases hfM with ⟨v', hv, rfl, rfl⟩ | ⟨e', Ψ', hp, _, _⟩
              · cases hv
                exact ⟨fun _ => ⟨rs, o, heap, hexec, hdone⟩, fun hn' => absurd (by simp) hn'⟩
              · cases hp
            · rcases s1_forces_cases hfM with ⟨v', hv, _, _⟩ | ⟨e', Ψ', hp, hrs, hMe'⟩
              · cases hv
              · cases hp
                subst hrs
                have := hext _ _ hMe
                rw [hMe'] at this
                have ho := Option.some.inj this
                subst ho
                refine ⟨fun _ => ⟨rs, o, heap, hexec, hdone⟩, fun hn' => absurd ?_ hn'⟩
                intro r hr
                simp only [List.mem_singleton] at hr
                subst hr
                simp [hMe]
      · have hexec := s1_binder_exec ctx heap memo place u t _ hn hfb hF
        subst hT
        refine ⟨?_, ?_⟩
        · intro s heap' h
          rw [hexec] at h
          have h' := s1_ok_inj h
          injection h' with h1 h2
          subst h1 h2
          exact ⟨HeapSpec.heapExtends_refl _, hwf, Lemma.Link.StepEnv.cellsSmall henv, ⟨_, hq⟩, by omega⟩
        · intro M' rs'' o'' hext hs _
          cases hs with
          | binder ht hfM =>
            obtain rfl := hx' _ ht
            rcases s1_forces_cases hfM with ⟨v', hv, _, _⟩ | ⟨e', Ψ', hp, hrs, hMe'⟩
            · cases hv
            · cases hp
              subst hrs
              refine ⟨fun hc => absurd hM (hc ⟨Ψ, y⟩ (by simp)), fun _ => ?_⟩
              exact ⟨q, 0#usize, heap, ⟨Ψ, y⟩, hexec, hq, [], [], rfl, hM, by simp⟩
    · -- no binder is bound at `k`: no rule applies, and the rule panics
      have hnone : Φ.binders[k]? = none := by
        cases hh : Φ.binders[k]? with
        | none => rfl
        | some x => exact absurd ⟨x, hh⟩ hb
      have hfb := s1_frame_binder_none heap hwf hfr u (by rw [hku]; exact hnone)
      refine ⟨?_, ?_⟩
      · intro s heap' h
        unfold eval.steps.step eval.steps.step_with_reads at h
        rw [s1_node_index ctx place _ hn] at h
        simp only [bind_ok] at h
        unfold eval.steps.step_binder at h
        rw [hfb] at h
        simp only [bind_ok] at h
        exact absurd h (by simp)
      · intro M' rs'' o'' _ hs _
        cases hs with
        | binder ht _ => exact absurd ⟨_, ht⟩ hb

end Lemma.Link
