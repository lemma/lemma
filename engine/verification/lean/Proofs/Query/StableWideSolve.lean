module
public import Proofs.Query.StableWideRound
public import Proofs.Query.WorkStart

/-! The widening solve reuses its caller's world and finishes after the
initial round. No accepting-world place count enters this estimate. -/
@[expose] public section
open Lemma.plan.occurrences.Direct.Insts
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
namespace Lemma.Size
open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.WorldEnsure
open Lemma.Link.RequiredLoop Lemma.Ir.RequiredRule Lemma.Ir.Possible Classical

variable {z : Sizes} {P b gl k : Nat} {rt : Rate}
  {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
  {heap : eval.heap.Heap} {ps : List Place} {π₀ : Place}

/-- The broad per-call estimate is used only to instantiate the functional
solver invariant. The size proof itself uses the amortised widening bound. -/
theorem wide_cutEnv {I N L K width e t : Nat}
    (setup : Setup c c.ann) (fits : c.Fits) (precision : c.δ = δRust)
    (bounds : Bounds (c.widening c.ann) c.ann z.S P I N width L K)
    (caps : CapsOf z.C P I ((c.widening c.ann).forms c.ann z.S) L
      ((c.widening c.ann).elems c.ann z.S))
    (parts : NodesWithin nodes c.prog junctionLen e)
    (values : ∀ key rv, c.req key = some rv → rv.cost ≤ t)
    (world : z.w₀ = c.widening c.ann) :
    ∃ k, CutEnv nodes c none z P k := by
  refine ⟨ensureLen z.C e c.requestPaths t P N width K ((c.widening c.ann).asks c.ann z.S),?_,?_,?_⟩
  · intro w D stage cut calm table gs nd made
    obtain rfl := stage.wide (fun h => by cases cut.mp h)
    exact made_length (c := c) (seen_wide wide_table) bounds nd made
  · unfold ensureLen
    exact Nat.le_add_right _ _
  · intro w wd h ps p π stage cut calm R hp hm
    obtain rfl := stage.wide (fun h => by cases cut.mp h)
    rw [world] at R ⊢
    refine post_mono (ensure_size (n := 0) (stage_wide setup) fits precision bounds caps
      parts values (fun _ _ _ next _ _ => ?_) R wide_calm hp hm) ?_
    · obtain rfl := next.1 _root_.id
      exact seen_wide wide_table
    · rintro r ⟨size,_,done⟩
      refine ⟨size,fun id eq => ?_⟩
      obtain ⟨w',ps',a,b,d,f,g,h,i,j,_⟩ := done id eq
      exact ⟨w',ps',a,b,d,f,g,h,i,j⟩

theorem widening_solve_made (V : WideEnv z.C z.ctx nodes c z.S P rt b)
    (E : CutEnv nodes c none z P k) (B : VisitBound nodes c z P rt b gl)
    (R : Rest z.C z.ctx nodes c z.S W heap ps) (world : z.w₀ = c.widening c.ann)
    (made : ∀ σ, z.G σ → Late.MadeP (wide c) c.ann z.S σ)
    {place : eval.outcome.Place} (hp : PlaceRep nodes heap place π₀) (hm : z.G π₀) :
    Post (eval.query.machine.try_solve Lemma_irEvalQueryMachineRequiredBuffer W heap place false ()) fun r =>
      OnErr r.1 (Full (owes c z.S P rt b gl W heap ps + viabilityAllowance P z.C.insts)) ∧
      ∀ u, r.1 = .Ok u → (∃ ps', Goes z.C z.ctx nodes c z.S P rt b gl
        (viabilityAllowance P z.C.insts) W heap ps r.2.1 r.2.2.1 ps') ∧ u.1.made.val.length ≤ P := by
  have hZ : SzEnv (some z) nodes c none := fun _ h => by cases h; exact ⟨P,k,E⟩
  have hInG : InG (some z) π₀ := fun _ h => by cases h; exact hm
  have hg := (made _ hm).1
  have hs := CleanEntry.sortedP _root_.id (Late.goodP_whole.mp hg)
  unfold viabilityAllowance eval.query.machine.try_solve
  refine post_bind (post_true _) fun _ _ => ?_
  simp only [WorldStorage.try_id_eq,Std.bind_assoc,uncurry,bind_ok]
  refine post_bind (id_goes (gl := gl) (P := P) (rt := rt) (b := b) R hp) ?_
  rintro ⟨r,W1⟩ ⟨err,done⟩
  dsimp only at err done ⊢
  refine post_branch (fun id hr => ?_) (fun s hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr ⟨Full.mono err (by omega),fun _ h => by cases h⟩)
  obtain ⟨ps1,g,hr⟩ := done id rfl
  have hW1 : WState (some z) nodes c none W1 heap ps1 := by
    refine ⟨⟨wide c,stage_wide V.setup,⟨fun h => h.elim,fun h => by cases h⟩,
      g.rest.rep,wide_calm,?_⟩,g.rest.wf⟩
    intro z' eq
    cases eq
    rw [world]
    exact ⟨g.rest,made⟩
  simp only [bind_ok, eval.query.machine.Requireds.new]
  have noFlags : ∀ v : alloc.vec.Vec Bool, v.val = [] → ∀ σ, ¬ Flag v ps1 σ := fun v hv σ ⟨i, _, h⟩ => by
    simp [hv] at h
  have I : Rnd ⟨W,heap,ps⟩ false (some z) nodes c none (fun _ => Set.univ) (fun _ => Set.univ)
      { collect_keys := false, sets := alloc.vec.Vec.new eval.query.machine.KeySet, finished := alloc.vec.Vec.new Bool
        waiting := alloc.vec.Vec.new Bool, possible := alloc.vec.Vec.new Bool
        relied := alloc.vec.Vec.new Bool, changed := false, made := alloc.vec.Vec.new Usize }
      W1 heap ps1 := by
    refine ⟨⟨hW1, ⟨rfl, rfl, rfl, rfl, by simp, fun i σ ks _ h => by simp at h, fun _ _ _ _ => rfl,
      fun _ _ => rfl, fun i σ _ h => by simp at h,fun i σ _ h => by simp at h⟩⟩, ?_, ⟨rfl, fun i h => by simp at h,
      fun x h => by simp at h⟩, fun _ h => h, (fun h => by cases h), rfl, g.step⟩
    exact (Round.start c (Rc c none) _ _ _ _).mono (fun σ => iff_of_false (noFlags _ rfl σ) fun h => h)
      (fun _ h => h) fun _ h => h
  refine post_bind (post_and (post_spec (required_round_spec V.rep V.step hZ I
    (noFlags _ rfl) (noFlags _ rfl) hr hg hs hInG (fun _ h => absurd rfl h)))
    (widening_round_made V E B g.rest I (noFlags _ rfl) (noFlags _ rfl) hr hg hs hm
      (fun _ h => absurd rfl h))) ?_
  rintro ⟨r2,ms2,W2,heap2,⟨⟩⟩ ⟨post,err2,done2⟩
  dsimp only at post err2 done2 ⊢
  refine post_branch (fun u eq => ?_) (fun s eq => ?_) <;> subst eq
  · obtain ⟨N,S,ps2,I2,_⟩ := post
    obtain ⟨⟨ps2',g2⟩,count⟩ := done2 u rfl
    have unchanged := widening_unchanged (z := z.add N) I2
    unfold eval.query.machine.try_solve_loop
    rw [loop.eq_1]
    simp only [eval.query.machine.try_solve_loop.body,unchanged,Bool.false_eq_true,↓reduceIte]
    rw [bind_ok]
    exact post_ok.mpr ⟨trivial,fun _ h => by cases h; exact ⟨⟨ps2',g.trans g2⟩,count⟩⟩
  · have size := g.size
    exact post_residual (post_ok.mpr ⟨Full.mono err2 (by omega),fun _ h => by cases h⟩)

theorem widening_solve (V : WideEnv z.C z.ctx nodes c z.S P rt b)
    (E : CutEnv nodes c none z P k) (B : VisitBound nodes c z P rt b gl)
    (R : Rest z.C z.ctx nodes c z.S W heap ps) (world : z.w₀ = c.widening c.ann)
    (made : ∀ σ, z.G σ → Late.MadeP (wide c) c.ann z.S σ)
    {place : eval.outcome.Place} (hp : PlaceRep nodes heap place π₀) (hm : z.G π₀) :
    Post (eval.query.machine.try_solve Lemma_irEvalQueryMachineRequiredBuffer W heap place false ()) fun r =>
      OnErr r.1 (Full (owes c z.S P rt b gl W heap ps + viabilityAllowance P z.C.insts)) ∧
      ∀ u, r.1 = .Ok u → ∃ ps', Goes z.C z.ctx nodes c z.S P rt b gl
        (viabilityAllowance P z.C.insts) W heap ps r.2.1 r.2.2.1 ps' := by
  refine post_mono (widening_solve_made V E B R world made hp hm) ?_
  rintro r ⟨error,done⟩
  exact ⟨error,fun u ok => (done u ok).1⟩

end Lemma.Size
