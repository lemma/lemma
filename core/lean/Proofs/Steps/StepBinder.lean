module
public import Proofs.Steps.StepLeaf

/-! Package S1: the rule of `binder` (`StepRefines.nameBinder`, the binder half): `force` of the
thunk that the frame binds, and the place it reads. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem s1_binds_length {nodes : List ir.program.Node} {cells : List eval.heap.Cell} :
    ∀ {bs : List eval.heap.Bind} {bl : List ((Thunk × Nat) × Expr)},
    BindsRep nodes cells bs bl → bs.length = bl.length
  | [], bl, h => by cases h; rfl
  | b :: xs, bl, h => by
    cases h with
    | cons ht hj he hr => simp [s1_binds_length hr]

theorem s1_binds_get {nodes : List ir.program.Node} {cells : List eval.heap.Cell} :
    ∀ {bs : List eval.heap.Bind} {bl : List ((Thunk × Nat) × Expr)},
    BindsRep nodes cells bs bl → ∀ {k : Nat} (hk : k < bs.length),
    ∃ x, bl[k]? = some x ∧ ThunkRep nodes cells (bs[k]).thunk.val x.1.1
  | [], bl, h, k, hk => by simp at hk
  | b :: xs, bl, h, k, hk => by
    cases h with
    | @cons _ _ t j e rest ht hj he hr =>
      cases k with
      | zero => exact ⟨((t, j), e), by simp, by simpa using ht⟩
      | succ k =>
        obtain ⟨x, hx, hxt⟩ := s1_binds_get hr (k := k) (by simpa using hk)
        exact ⟨x, by simpa using hx, by simpa using hxt⟩

theorem s1_frame_binder_some (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    {frame : Usize} {Φ : Frame} (hf : FrameRep nodes heap.cells.val frame.val Φ) (k : Usize)
    (hk : k.val < Φ.binders.length) :
    ∃ t, eval.cells.frame_binder heap frame k = ok (some t) ∧
      ∃ x, Φ.binders[k.val]? = some x ∧ ThunkRep nodes heap.cells.val t.val x := by
  cases hf with
  | @mk _ j bs o I bl ol hc hj hb ho =>
    have hlen := s1_binds_length hb
    have hk' : k.val < bs.val.length := by
      simp only [Frame.binders, Frame.bound, List.length_map] at hk
      omega
    obtain ⟨x, hx, hxt⟩ := s1_binds_get hb hk'
    refine ⟨(bs.val[k.val]).thunk, ?_, x.1.1, ?_, hxt⟩
    · unfold eval.cells.frame_binder
      rw [given_index_cell heap frame _ hc]
      have hix : alloc.vec.Vec.index_usize bs k = ok (bs.val[k.val]) := by
        simp [alloc.vec.Vec.index_usize, hk']
      simp [hk', hix]
    · simp [Frame.binders, Frame.bound, hx]

theorem s1_frame_binder_none (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    {frame : Usize} {Φ : Frame} (hf : FrameRep nodes heap.cells.val frame.val Φ) (k : Usize)
    (hk : Φ.binders[k.val]? = none) :
    eval.cells.frame_binder heap frame k = ok none := by
  cases hf with
  | @mk _ j bs o I bl ol hc hj hb ho =>
    have hlen := s1_binds_length hb
    have hk' : ¬ k.val < bs.val.length := by
      intro h
      have : k.val < (Frame.mk I bl ol).binders.length := by
        simp only [Frame.binders, Frame.bound, List.length_map]
        omega
      have := List.getElem?_eq_getElem this
      rw [hk] at this
      cases this
    unfold eval.cells.frame_binder
    rw [given_index_cell heap frame _ hc]
    simp [hk']

/-- The rule of a thunk: it ends, and a place that it needs is the place of the thunk. -/
theorem s1_force_full {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap.cells.val) (hwe : WfExprs nodes) {memo : eval.outcome.Memo}
    {es : List Entry} (hm : MemoRep nodes heap.cells.val memo es) {t : Usize} {T : Thunk}
    (hT : ThunkRep nodes heap.cells.val t.val T) :
    (∃ rs o, eval.reads.force heap memo t = ok (.Got rs o)) ∨
    (∃ q x Φ, eval.reads.force heap memo t = ok (.Need q) ∧ T = .pending x Φ ∧
      PlaceRep nodes heap.cells.val q ⟨Φ, x⟩ ∧ Memo.ofEntries es ⟨Φ, x⟩ = none) := by
  cases hT with
  | ready hc hv =>
    rename_i v x
    left
    refine ⟨alloc.vec.Vec.new eval.outcome.Place, .Val v, ?_⟩
    unfold eval.reads.force
    rw [given_index_cell heap t _ hc]
    simp
  | pending hc he hf =>
    rename_i e f x Φ
    have hrep : PlaceRep nodes heap.cells.val ({ frame := f, expr := e } : eval.outcome.Place)
        ⟨Φ, x⟩ := ⟨hf, he⟩
    obtain ⟨r, hr, hrr⟩ := s1_spec_exists (s1_get_spec hwf hwe hm hrep)
    cases r with
    | none =>
      right
      have hM : Memo.ofEntries es ⟨Φ, x⟩ = none := by
        cases hh : Memo.ofEntries es ⟨Φ, x⟩ <;> simp_all [OptOutcomeRep]
      refine ⟨{ frame := f, expr := e }, x, Φ, ?_, rfl, hrep, hM⟩
      unfold eval.reads.force
      rw [given_index_cell heap t _ hc]
      simp [hr]
    | some o1 =>
      left
      obtain ⟨v, hv, hvl⟩ := s1_spec_exists (s1_one_place { frame := f, expr := e })
      obtain ⟨o2, ho2, rfl⟩ := s1_spec_exists (s1_copy_outcome o1)
      refine ⟨v, o2, ?_⟩
      unfold eval.reads.force
      rw [given_index_cell heap t _ hc]
      simp only [hr, bind_ok, hv, ho2]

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
  | .Need p => .Need p

theorem s1_binder_exec (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (place : eval.outcome.Place) (u : Usize) (t : Usize) (f : eval.reads.Forced)
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Binder u))
    (hfb : eval.cells.frame_binder heap place.frame u = ok (some t))
    (hf : eval.reads.force heap memo t = ok f) :
    eval.steps.step ctx heap memo place = ok (S1Stepped f, heap) := by
  unfold eval.steps.step
  rw [s1_node_index ctx place _ hn]
  simp only [bind_ok]
  unfold eval.steps.step_binder
  rw [hfb]
  simp only [bind_ok]
  rw [hf]
  cases f <;> simp [S1Stepped]

/-- The rule of `binder`. -/
theorem s1_stepAt_binder {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {Φ : Frame}
    {k : Nat} (henv : StepEnv ctx heap c L memo es)
    (hfr : FrameRep ctx.program.exprs.nodes.val heap.cells.val place.frame.val Φ)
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
      obtain ⟨t, hfb, x', hbx', hxt⟩ := s1_frame_binder_some heap hfr u (by omega)
      rw [hku] at hbx'
      have hxx : x' = x := by rw [hbx] at hbx'; exact (Option.some.inj hbx').symm
      subst hxx
      have hx' : ∀ tl, Φ.binders[k]? = some tl → tl = x' := fun tl h => by
        rw [hbx] at h; exact (Option.some.inj h).symm
      have hfull := s1_force_full hwf hwe hm hxt
      have hforce := helper_force ctx heap c L memo es t x' henv.core hxt
      rcases hfull with ⟨rs, o, hF⟩ | ⟨q, y, Ψ, hF, hT, hq, hM⟩
      · have hexec := s1_binder_exec ctx heap memo place u t _ hn hfb hF
        obtain ⟨rs', o', hdone, hforces⟩ := hforce.1 rs o hF
        refine ⟨?_, ?_⟩
        · intro s heap' h
          rw [hexec] at h
          have h' := s1_ok_inj h
          injection h' with h1 h2
          subst h1 h2
          refine ⟨List.prefix_refl _, hwf, s1_env_small henv, ⟨_, _, hdone⟩, ?_⟩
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
          exact ⟨List.prefix_refl _, hwf, s1_env_small henv, ⟨_, hq⟩, by omega⟩
        · intro M' rs'' o'' hext hs _
          cases hs with
          | binder ht hfM =>
            obtain rfl := hx' _ ht
            rcases s1_forces_cases hfM with ⟨v', hv, _, _⟩ | ⟨e', Ψ', hp, hrs, hMe'⟩
            · cases hv
            · cases hp
              subst hrs
              refine ⟨fun hc => absurd hM (hc ⟨Ψ, y⟩ (by simp)), fun _ => ?_⟩
              exact ⟨q, heap, ⟨Ψ, y⟩, hexec, hq, [], [], rfl, hM, by simp⟩
    · -- no binder is bound at `k`: no rule applies, and the rule panics
      have hnone : Φ.binders[k]? = none := by
        cases hh : Φ.binders[k]? with
        | none => rfl
        | some x => exact absurd ⟨x, hh⟩ hb
      have hfb := s1_frame_binder_none heap hfr u (by rw [hku]; exact hnone)
      refine ⟨?_, ?_⟩
      · intro s heap' h
        unfold eval.steps.step at h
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
