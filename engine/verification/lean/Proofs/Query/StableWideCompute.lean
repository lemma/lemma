module
public import Proofs.Query.StableWideProject

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
namespace Lemma.Size
open plan.occurrences.Direct.Insts
open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.WorldEnsure
open Lemma.Link.RequiredLoop Lemma.Ir.RequiredRule Lemma.Ir.Possible Classical
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family

variable {z : Sizes} {P b gl k : Nat} {rt : Rate}
  {nodes : List ir.program.Node} {c : Ctx} {S : Place → Set Key}
  {ms : eval.query.machine.Requireds} {W : eval.query.world.World} {heap : eval.heap.Heap}
  {ps : List Place}

theorem wide_form (V : WideEnv z.C z.ctx nodes c z.S P rt b)
    (E : CutEnv nodes c none z P k) (world : z.w₀ = c.widening c.ann)
    (mode : ms.collect_keys = false) (T : St (some z) nodes c none S ms W heap ps)
    (hroom : heap.cells.val.length ≤ heapRoom)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hg : Gd c none π) (hm : z.G π)
    (hs : Sorted π.frame) (hw : ∀ σ, NG c none π σ → Wait ms ps σ → AtRow σ)
    {wanted : alloc.vec.Vec eval.outcome.Place} (hwanted : wanted.val = []) {n : ir.program.Node}
    (hn : nodes[p.expr.val]? = some n) :
    Post (eval.query.machine.Requireds.try_form_set Lemma_irEvalQueryMachineRequiredBuffer ms W heap p wanted ()) fun r =>
      Visit z.C z.ctx nodes c z.S P rt b gl W heap ps r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 := by
  have hn' : W.ctx.program.exprs.nodes.val[p.expr.val]? = some n := by rw [T.world.nodesEq]; exact hn
  by_cases h : ∃ e l ds ty, n = .Project e l ds ty
  · obtain ⟨e, l, ds, ty, rfl⟩ := h
    obtain ⟨Φ, x⟩ := π
    obtain ⟨hΦ, hx⟩ := hp
    dsimp only at hΦ hx hs
    unfold eval.query.machine.Requireds.try_form_set
    refine post_bind (post_true _) fun inst _ => ?_
    rw [vec_index_ok hn', bind_ok]
    cases hx with
    | project h he hl hds hty =>
      cases hn.symm.trans h
      exact wide_project V world T hΦ he hl hm hwanted
    | _ => simp_all
  · have h : ∀ e l ds ty, n ≠ .Project e l ds ty := fun e l ds ty he => h ⟨e,l,ds,ty,he⟩
    refine post_mono (post_and (post_spec (form_set_spec V.rep V.step
      (fun _ h => by cases h; exact ⟨P,k,E⟩) T hroom hp hg (fun _ h => by cases h; exact hm) hs hw hwanted))
      (form_read W heap ms p wanted mode hn' h)) ?_
    rintro ⟨r,ms1,W1,heap1,wanted1,⟨⟩⟩ ⟨hr,stop,eq,len,eqw⟩
    dsimp only at stop eq len eqw ⊢
    subst W1 wanted1
    have R := (widening_state T.world).1
    rw [world] at R
    refine ⟨stop.mono False.elim,fun no => ⟨?_,by rw [hwanted]; exact Nat.zero_le _⟩⟩
    cases r with
    | Ok ks =>
      obtain ⟨_,T1,step,_⟩ := hr
      exact ⟨ps,accepting_goes R step.world.heap T1.world.wf T1.world.small (by omega)⟩
    | Err e =>
      cases e with
      | Stop s => exact absurd rfl (no s)
      | Need q =>
        obtain ⟨_,T1,step,_⟩ := hr
        exact ⟨ps,accepting_goes R step.world.heap T1.world.wf T1.world.small (by omega)⟩

theorem wide_compute (V : WideEnv z.C z.ctx nodes c z.S P rt b)
    (E : CutEnv nodes c none z P k) (world : z.w₀ = c.widening c.ann)
    (mode : ms.collect_keys = false) (T : St (some z) nodes c none S ms W heap ps)
    (hroom : heap.cells.val.length ≤ heapRoom)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hg : Gd c none π) (hm : z.G π)
    (hs : Sorted π.frame) (hw : ∀ σ, NG c none π σ → Wait ms ps σ → AtRow σ)
    {wanted : alloc.vec.Vec eval.outcome.Place} (hwanted : wanted.val = []) :
    Post (eval.query.machine.Requireds.try_compute Lemma_irEvalQueryMachineRequiredBuffer ms W heap p wanted ()) fun r =>
      Visit z.C z.ctx nodes c z.S P rt b gl W heap ps r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 := by
  have hZ : SzEnv (some z) nodes c none := fun _ h => by cases h; exact ⟨P,k,E⟩
  obtain ⟨n, hn⟩ : ∃ n, nodes[p.expr.val]? = some n := by
    obtain ⟨Φ, x⟩ := π
    obtain ⟨-, hx⟩ := hp
    dsimp only at hx
    cases hx <;> exact ⟨_, by assumption⟩
  unfold eval.query.machine.Requireds.try_compute
  refine post_bind (wide_form V E world mode T hroom hp hg hm hs hw hwanted hn (gl := gl)) ?_
  rintro ⟨r,ms1,W1,heap1,wanted1,⟨⟩⟩ ⟨stop,done⟩
  dsimp only at stop done
  refine post_branch (fun k1 hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr ⟨stop,done⟩)
  obtain ⟨g,len⟩ := done fun _ h => by cases h
  dsimp only
  rw [vec_index_ok (by rw [T.world.nodesEq]; exact hn),bind_ok]
  refine post_bind (post_spec (QueryRequired.try_strict_parts_spec n (by
    rw [(QueryRequired.strictIds_rep hp.2 hn).length_eq]
    have h1 := QueryTop.strictParts_le_parts π.expr
    have h2 : π.expr.parts.length ≤ partRoom := QueryTop.goodParts (w := base c none) (π := π) V.rep.1 hg
    have := partRoom_eq
    have := usize_big
    omega))) ?_
  rintro ⟨status,⟨⟩⟩ ⟨parts,eq,-⟩
  dsimp only at eq
  subst status
  simp only [uncurry,eval.query.astep.lists.allocated,bind_ok,Lemma_irPlanPremisesTableBuffer.fresh,
    core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (post_true _) fun _ _ => post_bind (union_of_read _ _ _) ?_
  rintro ⟨r,ms2,W2,⟨⟩⟩ ⟨stop2,eq⟩
  dsimp only at stop2 eq
  subst W2
  refine post_branch (fun k2 hr => ?_) (fun e hr => ?_) <;> subst hr
  · refine written (direct_key_union_writes _ _) fun k3 => ?_
    simp only [uncurry,bind_ok]
    exact post_ok.mpr ⟨trivial,fun _ => ⟨g,len⟩⟩
  · exact post_residual (post_ok.mpr ⟨stop2.mono False.elim,fun _ => ⟨g,len⟩⟩)

end Lemma.Size
