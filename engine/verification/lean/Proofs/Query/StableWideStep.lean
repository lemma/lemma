module
public import Proofs.Query.StableWideCompute
import all Aeneas.Data.List.List

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
namespace Lemma.Size
open plan.occurrences.Direct.Insts
open Lemma.Link.QueryTable Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.WorldEnsure
open Lemma.Link.RequiredLoop Lemma.Ir.RequiredRule Lemma.Ir.Possible Classical

theorem wide_advance {nodes : List ir.program.Node} {c : Ctx} {z : Sizes}
    {P b gl k : Nat} {rt : Rate} (V : WideEnv z.C z.ctx nodes c z.S P rt b)
    (E : CutEnv nodes c none z P k) (world : z.w₀ = c.widening c.ann)
     {S : Place → Set Key}
    {origin : SolveStart} {ms : eval.query.machine.Requireds}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {S0 : Place → Set Key} (I : Rnd origin false (some z) nodes c none S0 S ms W heap ps)
    (hroom : heap.cells.val.length ≤ heapRoom)
    {id : Usize} {π : Place} (hi : ps[id.val]? = some π) (hg : Gd c none π) (hm : z.G π)
    (hs : Sorted π.frame) (hw : ∀ σ, NG c none π σ → Wait ms ps σ ∨ σ = π → AtRow σ)
    {wanted : alloc.vec.Vec eval.outcome.Place} (hwanted : wanted.val = []) :
    Post (eval.query.machine.Requireds.try_advance Lemma_irEvalQueryMachineRequiredBuffer ms W heap id wanted ()) fun r =>
      Visit z.C z.ctx nodes c z.S P rt b gl W heap ps r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 := by
  have hidl := (List.getElem?_eq_some_iff.mp hi).1
  unfold eval.query.machine.Requireds.try_advance
  refine post_bind (post_spec (placeTable_place_spec I.st.world.table hi)) ?_
  rintro p ⟨hp, -⟩
  refine post_bind (post_spec (gv_frame_instance hp.1)) fun i hinst => ?_
  refine post_bind (post_spec (gv_instance_path hinst)) fun path hpath => ?_
  obtain ⟨⟨pf,W1⟩,read,hpf,hW1,hst1⟩ := spec_imp_exists (facts_spec I.st.world path hpath)
  obtain ⟨paths,call,rfl⟩ := read_path_direct read
  let W1 := { W with paths := paths }
  erw [call,bind_ok]
  simp only [uncurry,eval.query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  dsimp only at hpf hW1 hst1
  have R1 := (widening_state hW1).1
  rw [world] at R1
  have g : Goes z.C z.ctx nodes c z.S P rt b gl 0 W heap ps W1 heap ps := by
    exact ⟨R1,Nat.le_refl _,hst1,fun h => h⟩
  refine post_bind (post_spec (try_hold_spec I.st.requireds I.st.world.room id hidl)) ?_
  rintro ⟨status,ms1,⟨⟩⟩ ⟨eq,M1,hpad,hlt⟩
  dsimp only at eq M1 hpad hlt
  subst status
  simp only [uncurry,bind_ok]
  have hs1 : Stp nodes ms W heap ps ms1 W1 heap ps := ⟨hst1, hpad⟩
  have I1 : Rnd origin false (some z) nodes c none S0 S ms1 W1 heap ps := I.step ⟨hW1, M1⟩ hs1
  have hlw : id.val < ms1.waiting.val.length := by rw [M1.waitingLen]; exact hlt
  have hlp : id.val < ms1.possible.val.length := by rw [M1.possibleLen]; exact hlt
  rw [vec_index_mut_ok (List.getElem?_eq_getElem hlw), bind_ok]
  simp only [uncurry]
  rw [vec_index_mut_ok (List.getElem?_eq_getElem hlp), bind_ok]
  simp only [uncurry]
  have I2 := I1.mark hi hlt (b := pf.possible) hpf.possible.mpr
  refine post_bind (wide_compute (gl := gl) V E world I2.mode I2.st hroom hp hg hm hs (fun σ h1 h2 =>
    hw σ h1 (((flag_set hi hlw σ).trans (or_congr_left (hs1.wait I.st σ))).mp h2)) hwanted) ?_
  rintro ⟨r,ms3,W3,heap3,wanted3,⟨⟩⟩ ⟨stop,done⟩
  dsimp only at stop done
  have visit : Visit z.C z.ctx nodes c z.S P rt b gl W heap ps r W3 heap3 wanted3 := by
    refine ⟨stop.mono (fun f => f.mono (by have := g.size; omega)),fun no => ?_⟩
    obtain ⟨⟨ps3,g3⟩,len⟩ := done no
    exact ⟨⟨ps3,(g.trans g3).mono (by omega)⟩,len⟩
  refine post_branch (fun ks hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr ⟨visit.1,fun hs => visit.2 fun s h => hs s (by cases h; rfl)⟩)
  refine written (possible_writes _ _) fun set => ?_
  simp only [uncurry,bind_ok]
  refine post_bind (post_true _) fun _ _ => ?_
  refine post_bind (P := fun q => q.2.1 = W3 ∧ q.2.2.1 = heap3 ∧ q.2.2.2.1 = wanted3) ?_ ?_
  · split
    · refine post_bind (post_true _) fun _ _ => ?_
      split
      · exact post_ok.mpr ⟨rfl,rfl,rfl⟩
      · exact post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ =>
          post_bind (post_true _) fun _ _ => post_ok.mpr ⟨rfl,rfl,rfl⟩
    · exact post_ok.mpr ⟨rfl,rfl,rfl⟩
  rintro ⟨changed, W4, heap4, wanted4, ⟨⟩⟩ ⟨rfl, rfl, rfl⟩
  simp only [uncurry,Lemma_irPlanTypingSlot.store,Std.bind_assoc,bind_ok]
  refine post_bind (post_true _) fun x1 _ => ?_
  refine post_bind (post_true _) fun x2 _ => ?_
  refine post_bind (post_true _) fun x3 _ => ?_
  refine post_bind (post_true _) fun _ _ => ?_
  exact post_ok.mpr ⟨trivial,fun _ => visit.2 fun _ h => by cases h⟩

theorem wide_visit {nodes : List ir.program.Node} {c : Ctx} {z : Sizes}
    {P b gl k : Nat} {rt : Rate}
    (V : WideEnv z.C z.ctx nodes c z.S P rt b) (E : CutEnv nodes c none z P k)
    (world : z.w₀ = c.widening c.ann) :
    VisitBound nodes c z P rt b gl := by
  intro N S0 S π₀ origin ms W heap ps st act stack I hne
  have hZ : SzEnv (more (some z) N) nodes c none := fun _ h => by cases h; exact ⟨P,k,cut_add E N⟩
  have R := (widening_state (z := z.add N) I.rnd.st.world).1
  change Rested z.C z.ctx nodes c (wide c) z.w₀ z.S W heap ps at R
  rw [world] at R
  obtain ⟨π, st, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hsl : stack.val.length = st.length + 1 := by simpa using I.ids.length_eq
  have hheld : held W heap ≤ owes c z.S P rt b gl W heap ps := held_le_owes _ _ _
  have hcells : heap.cells.val.length ≤ held W heap := by unfold held; omega
  unfold eval.query.machine.try_required_step
  dsimp only
  refine post_bind (post_and (post_spec (Machine.room_spec _)) (eval_storage_room _)) ?_
  rintro r ⟨hr, h1⟩
  rw [show (alloc.vec.Vec.len heap.cells).val = heap.cells.val.length by simp] at h1
  refine post_branch (fun _ hr' => ?_) (fun s hr' => ?_) <;> subst hr'
  swap
  · exact post_residual (post_ok.mpr ⟨Full.mono h1 (by omega), fun _ h => by cases h⟩)
  have hroom : heap.cells.val.length ≤ heapRoom := by simpa using hr
  refine post_bind (eval_query_table_PlaceTable_len _) fun n hn => ?_
  refine post_bind (eval_storage_room _) fun r h2 => ?_
  refine post_branch (fun _ hr' => ?_) (fun s hr' => ?_) <;> subst hr'
  swap
  · exact post_residual (post_ok.mpr ⟨Full.mono h2 (by unfold held at hheld; omega), fun _ h => by cases h⟩)
  refine post_bind (eval_storage_room _) fun r h3 => ?_
  rw [show (alloc.vec.Vec.len stack).val = stack.val.length by simp] at h3
  refine post_branch (fun _ hr' => ?_) (fun s hr' => ?_) <;> subst hr'
  swap
  · exact post_residual (post_ok.mpr ⟨Full.mono h3 (by omega), fun _ h => by cases h⟩)
  refine post_bind (post_spec (Usize.sub_spec (by scalar_tac))) fun i3 hi3 => ?_
  have hi3' : i3.val = st.length := by
    have := hi3.1
    simp at this
    omega
  obtain ⟨top, htop, htopπ⟩ : ∃ top, stack.val[i3.val]? = some top ∧ ps[top.val]? = some π := by
    have h := I.ids
    unfold Ids at h
    cases hl : stack.val.reverse with
    | nil => rw [hl] at h; cases h
    | cons a l =>
      rw [hl] at h
      cases h with
      | cons h1 h2 =>
        refine ⟨a, ?_, h1⟩
        have h3 : stack.val = l.reverse ++ [a] := by
          rw [← List.reverse_reverse stack.val, hl, List.reverse_cons]
        rw [h3, hi3', ← h2.length_eq]
        simp
  rw [vec_index_ok htop, bind_ok]
  refine post_bind (post_spec (try_hold_spec I.rnd.st.requireds I.rnd.st.world.room top
    (List.getElem?_eq_some_iff.mp htopπ).1)) ?_
  rintro ⟨status,ms1,⟨⟩⟩ ⟨eq,M1,hpad,hlt⟩
  dsimp only at eq M1 hpad hlt
  subst status
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  have hs1 : Stp nodes ms W heap ps ms1 W heap ps := ⟨hstep_refl I.rnd.st.world.wf, hpad⟩
  have I1 : Rnd origin false (more (some z) N) nodes c none S0 S ms1 W heap ps := I.rnd.step ⟨I.rnd.st.world, M1⟩ hs1
  obtain ⟨fb, hb⟩ : ∃ fb, ms1.finished.val[top.val]? = some fb :=
    ⟨_, List.getElem?_eq_getElem (by rw [M1.finishedLen]; exact hlt)⟩
  rw [vec_index_ok hb, bind_ok]
  have pop : Post (alloc.vec.Vec.resize core.clone.CloneUsize stack i3 0#usize) fun v =>
      v.val.length ≤ stack.val.length := by
    refine post_mono (post_spec (alloc.vec.Vec.resize_spec core.clone.CloneUsize stack i3 0#usize (by rfl))) ?_
    intro v hv
    rw [hv]
    simp [List.resize]
    omega
  split
  · exact post_bind pop fun v hv => post_ok.mpr ⟨trivial, fun _ _ => ⟨ps,(Goes.refl R).mono (Nat.zero_le _), by dsimp only; omega⟩⟩
  have hnf1 : ¬ Fin ms1 ps π := fun h => by
    rw [(flag_at I1.nodup htopπ).mp h] at hb
    cases hb
    simp_all
  obtain ⟨hgd, hsrt, hmd⟩ := I.good π (by simp)
  have hmd := hmd (z.add N) rfl
  have hnf : ¬ Fin ms ps π := fun h => hnf1 ((hs1.fin I.rnd.st π).mpr h)
  simp only [activeCost,exists_on_top,hnf,↓reduceIte,Nat.one_mul,visitAllowance]
  have hrows : ∀ σ, NG c none π σ → Wait ms1 ps σ ∨ σ = π → AtRow σ := fun σ h h' =>
    required_rows I h (h'.imp_left (hs1.wait I.rnd.st σ).mp)
  have hnew : (alloc.vec.Vec.new eval.outcome.Place).val = [] := by simp
  refine post_bind (post_and (post_spec (advance_spec V.rep V.step hZ I1 hroom htopπ hgd
    (fun _ h => by cases h; exact hmd) hsrt hnf1 hrows hnew))
    (wide_advance (gl := gl) (z := z.add N) V (cut_add E N) world I1 hroom htopπ hgd hmd hsrt hrows hnew)) ?_
  rintro ⟨r, ms2, W2, heap2, more, ⟨⟩⟩ ⟨hr, g1, g2⟩
  dsimp only [Sizes.add] at g1 g2 ⊢
  cases r with
  | Ok u3 =>
    obtain ⟨⟨ps2,g⟩,_⟩ := g2 fun _ h => by cases h
    exact post_bind pop fun v hv => post_ok.mpr ⟨trivial,fun _ _ => ⟨ps2,g.mono (by omega),by dsimp only; omega⟩⟩
  | Err h =>
  cases h with
  | Stop s => exact post_ok.mpr ⟨Full.mono (stopOf_stop.mp (onStop_err.mp g1)) (by omega), fun _ h => by cases h⟩
  | Need q =>
  obtain ⟨⟨ps2,g⟩,len⟩ := g2 fun _ h => by cases h
  obtain ⟨_,_,_,_,_,_,_,hq⟩ := hr
  refine post_bind (eval_storage_room _) fun r h4 => ?_
  rw [show (alloc.vec.Vec.len more).val = more.val.length by simp] at h4
  refine post_branch (fun _ hr' => ?_) (fun s hr' => ?_) <;> subst hr'
  swap
  · exact post_residual (post_ok.mpr ⟨Full.mono h4 (by omega), fun _ h => by cases h⟩)
  refine post_bind (push_needs_goes (gl := gl) (P := P) (rt := rt) (b := b) g.rest
    (fun p h => (hq p (by rw [Lemma.Proofs.deref_val] at h; exact h)).imp fun _ x => x.1) stack) ?_
  rintro ⟨r,W3,st3,⟨⟩⟩ ⟨err,done⟩
  rw [Lemma.Proofs.deref_val] at err done
  dsimp only at err done
  refine post_branch (fun u eq => ?_) (fun s eq => ?_) <;> subst eq
  · obtain ⟨ps3,g3,len3⟩ := done u rfl
    exact post_ok.mpr ⟨trivial,fun _ _ => ⟨ps3,(g.trans g3).mono (by omega),by dsimp only; omega⟩⟩
  · have size := g.size
    exact post_residual (post_ok.mpr ⟨Full.mono err (by omega), fun _ h => by cases h⟩)

end Lemma.Size
